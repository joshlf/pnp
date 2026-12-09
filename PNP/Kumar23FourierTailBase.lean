/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hastad14CircuitCollapseCore

/-!
# Fourier tails of Boolean functions under random restrictions (Tal 2017 toolkit)

This module develops, in pure `ℚ` with finite sums only (no real exponentials, logarithms, real
powers, or infinite series), the abstract Fourier-analytic toolkit used in Section 4.4 of Vinayak M. Kumar,
*"Tight Correlation Bounds for Circuits Between AC⁰ and TC⁰"* (CCC 2023,
https://doi.org/10.4230/LIPIcs.CCC.2023.18), inlining the needed parts of Avishay Tal,
*"Tight Bounds on the Fourier Spectrum of AC⁰"* (CCC 2017, https://doi.org/10.4230/LIPIcs.CCC.2017.15).
Everything here holds for an arbitrary Boolean function `f : (Fin n → Bool) → Bool`; the `GC⁰(k)`
instantiation lives in `Kumar23FourierSpectrumCore`.

1. **Characters and coefficients (Section 1).** `chiS`, `fcoef`, Fourier inversion
   (`fourier_inversion`), Plancherel (`sum_fcoef_mul`), and Parseval (`parseval_bool`). Boolean
   coefficients are Håstad's correlations `fourierQ f S = corr f (parityOn S)`
   (`fourierQ_eq_fcoef`). Tail weights `fourierWeightGe` / `qWeightGe` and level weights
   `fourierWeightEq` / `qWeightWhere`.
2. **Random restrictions (Section 2).** Product restriction weights `prodWeight ps` (coordinate `i`
   live with probability `ps i`), which specialize to `restrWeight p`. The restricted-coefficient
   formula `fcoef_restr` factorizes over coordinates, giving **Tal's Fact 6** (`tal_fact6_mean`,
   `tal_fact6_sq`) and **Fact 7** in tail and exact-level form (`tal_fact7_ge`, `tal_fact7_eq`, and
   their Boolean forms) for arbitrary product distributions (`sum_prodWeight_qWeightWhere`).
3. **Decision trees and restriction trees (Section 3).** DT vanishing via `dt_parityOn_corr_zero`
   (`fourierWeightGe_restr_eq_zero_of_hasDTDepth`), the bad-event bound
   `sum_restrWeight_fourierWeightGe_le_restrProb`, **Tal's Lemma 11** (`tal_lem11`) and
   **Lemma 13** for restriction trees encoded as `DT n Unit` (`rtLeaves`, `tal_lem13`).
4. **Influences (Section 4).** `infK f k = ∑_S C(|S|, k) f̂(S)^2` (Tal's Eq. (2), taken as the
   definition), **Lemma 28** (`tal_lem28`), and **Lemma 29** via the finite Pascal identity
   `geom_choose_identity` and the Bernoulli bound `one_sub_half_inv_pow_ge` instead of Tal's
   infinite-series Fact 30 (`[P2-KUM23-SCOPE-LOC]`): `tal_lem29`, `tal_lem29_floor`.
5. **Granularity, degree, SLTP, L1 (Section 5).** Top-level granularity of Boolean coefficients
   (`fourierQ_top_int`, the part of **Fact 9** used here), `fdeg`, `fact9_weight_at_fdeg`, the
   exact binomial law of live counts (`restrProb_liveOn_eq_binom`, giving Fact 7 in Tal's binomial
   form `tal_fact7_binom_bool`), **Lemma 32** (`tal_lem32_core`, `tal_lem32`), and **Lemma 34**
   (`tal_lem34`).
6. **Symmetric correlation (Section 6).** Plancherel for `corr`, permutation-invariant (symmetric)
   functions `IsSymmetricFn`, `fourierQ_sq_mul_choose_le_one`, `pow_le_pow_mul_choose`, and the
   abstract pure-`ℚ` form of Kumar's Theorem 50 (`corr_symmetric_le`), where `(1 + 1/ℓ)^ℓ ≤ e` is
   replaced by `ℓ ≤ 2^{ℓ - 1}` and every square root is kept in squared form.

Scope: Fact 9 is proved only for top-level coefficients (granularity `2^{-|T|}` of `f̂(T)` when
all higher coefficients vanish), which is exactly what Lemma 32 consumes. Tal's Lemmas 31, 33, 35
and Fact 30 are not formalized.
-/

set_option autoImplicit false

namespace PNP.Kumar23FourierTailBase

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore

/-! ## Section 1: Characters, Fourier coefficients, inversion, and Parseval -/

/-- Uniform expectation of a rational-valued function on the Boolean cube `{0,1}^n`. -/
def cubeExp {n : Nat} (F : (Fin n → Bool) → ℚ) : ℚ :=
  (∑ x : Fin n → Bool, F x) / (2 : ℚ) ^ n

/-- The Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. -/
def chiS {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ S, chi (x i)

/-- The Fourier coefficient `F̂(S) = 𝔼_x[F(x) χ_S(x)]` of a rational-valued function. -/
def fcoef {n : Nat} (F : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) : ℚ :=
  cubeExp (fun x => F x * chiS S x)

/-- `chi b * chi b = 1`. -/
theorem chi_mul_self (b : Bool) : chi b * chi b = 1 := by
  cases b <;> norm_num [chi]

/-- `chi a * chi b = -1` whenever `a ≠ b`. -/
theorem chi_mul_chi_of_ne {a b : Bool} (h : a ≠ b) : chi a * chi b = -1 := by
  cases a <;> cases b <;> simp_all [chi]

/-- `chi (a ⊕ b) = chi a * chi b`. -/
theorem chi_xor (a b : Bool) : chi (xor a b) = chi a * chi b := by
  cases a <;> cases b <;> norm_num [chi]

/-- Character kernel identity: `∑_S χ_S(x) χ_S(y) = 2^n · [x = y]`. -/
theorem sum_chiS_mul_chiS {n : Nat} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chiS S x * chiS S y = if x = y then (2 : ℚ) ^ n else 0 := by
  have h1 : ∀ S : Finset (Fin n), chiS S x * chiS S y = ∏ i ∈ S, (chi (x i) * chi (y i)) := by
    intro S; unfold chiS; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  have hpow := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => chi (x i) * chi (y i))
  rw [Finset.powerset_univ] at hpow
  rw [← hpow]
  split_ifs with hxy
  · subst hxy
    simp only [chi_mul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; exact hxy (funext fun i => by_contra fun hne => h ⟨i, hne⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [chi_mul_chi_of_ne hi]; ring

/-- Linearity of `fcoef` in finite rational combinations of functions. -/
theorem fcoef_sum {n : Nat} {ι : Type} (s : Finset ι) (c : ι → ℚ)
    (G : ι → (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fcoef (fun x => ∑ u ∈ s, c u * G u x) S = ∑ u ∈ s, c u * fcoef (G u) S := by
  unfold fcoef cubeExp
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl; intro u _
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro x _
  ring

/-- **Fourier inversion:** `F(x) = ∑_S F̂(S) χ_S(x)`. -/
theorem fourier_inversion {n : Nat} (F : (Fin n → Bool) → ℚ) (x : Fin n → Bool) :
    F x = ∑ S : Finset (Fin n), fcoef F S * chiS S x := by
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  have hexp : ∑ S : Finset (Fin n), fcoef F S * chiS S x =
      (∑ y : Fin n → Bool, F y * ∑ S : Finset (Fin n), chiS S y * chiS S x) / (2 : ℚ) ^ n := by
    unfold fcoef cubeExp
    rw [Finset.sum_div]
    simp_rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [hexp]
  simp_rw [sum_chiS_mul_chiS]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp

/-- **Plancherel:** `∑_S F̂(S) Ĝ(S) = 𝔼_x[F(x) G(x)]`. -/
theorem sum_fcoef_mul {n : Nat} (F G : (Fin n → Bool) → ℚ) :
    ∑ S : Finset (Fin n), fcoef F S * fcoef G S = cubeExp (fun x => F x * G x) := by
  have hG : (fun x => F x * G x) =
      fun x => ∑ S : Finset (Fin n), fcoef G S * (F x * chiS S x) := by
    funext x
    conv_lhs => rw [fourier_inversion G x]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  rw [hG]
  unfold cubeExp
  show _ = (∑ x, ∑ S, fcoef G S * (F x * chiS S x)) / 2 ^ n
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl; intro S _
  unfold fcoef cubeExp
  rw [← Finset.mul_sum, mul_div_assoc, mul_comm]

/-- **Parseval:** `∑_S F̂(S)^2 = 𝔼_x[F(x)^2]`. -/
theorem parseval_q {n : Nat} (F : (Fin n → Bool) → ℚ) :
    ∑ S : Finset (Fin n), fcoef F S ^ 2 = cubeExp (fun x => F x ^ 2) := by
  have h := sum_fcoef_mul F F
  simp only [← sq] at h
  exact h

/-- The `±1` encoding `x ↦ (-1)^{f(x)}` of a Boolean function as a rational-valued function. -/
def boolChi {n : Nat} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → ℚ :=
  fun x => chi (f x)

private theorem chi_foldl_parity {n : Nat} (U : Finset (Fin n)) (x : Fin n → Bool)
    (l : List (Fin n)) (init : Bool) :
    chi (l.foldl (fun acc i => if i ∈ U then xor acc (x i) else acc) init) =
      chi init * (l.map (fun i => if i ∈ U then chi (x i) else 1)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih]
      split_ifs
      · rw [chi_xor]; ring
      · ring

/-- `chi (parityOn U x) = χ_U(x)`. -/
theorem chi_parityOn {n : Nat} (U : Finset (Fin n)) (x : Fin n → Bool) :
    chi (parityOn U x) = chiS U x := by
  unfold parityOn
  rw [chi_foldl_parity, ← Fin.prod_univ_def]
  unfold chiS
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp [chi]

/-- The Fourier coefficient of a Boolean function, via Håstad's correlation with `parityOn S`. -/
def fourierQ {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℚ :=
  corr f (parityOn S)

/-- `fourierQ f S` is the Fourier coefficient of the `±1` encoding `boolChi f`. -/
theorem fourierQ_eq_fcoef {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourierQ f S = fcoef (boolChi f) S := by
  unfold fourierQ corr fcoef cubeExp boolChi
  congr 1
  apply Finset.sum_congr rfl; intro x _
  rw [chi_xor, chi_parityOn]

/-- `(boolChi f x)^2 = 1`. -/
theorem boolChi_sq {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolChi f x ^ 2 = 1 := by
  unfold boolChi; rw [sq, chi_mul_self]

/-- `𝔼_x[1] = 1`. -/
theorem cubeExp_one {n : Nat} : cubeExp (fun _ : Fin n → Bool => (1 : ℚ)) = 1 := by
  unfold cubeExp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- **Parseval for Boolean functions:** `∑_S f̂(S)^2 = 1`. -/
theorem parseval_bool {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourierQ f S ^ 2 = 1 := by
  simp_rw [fourierQ_eq_fcoef]
  rw [parseval_q]
  simp_rw [boolChi_sq]
  exact cubeExp_one

/-- Fourier weight of `F` on the sets `S` whose cardinality satisfies the predicate `Q`. -/
def qWeightWhere {n : Nat} (F : (Fin n → Bool) → ℚ) (Q : Nat → Prop) [DecidablePred Q] : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Q S.card), fcoef F S ^ 2

/-- Fourier tail weight `W^{≥ ℓ}[F] = ∑_{|S| ≥ ℓ} F̂(S)^2` of a rational-valued function. -/
def qWeightGe {n : Nat} (F : (Fin n → Bool) → ℚ) (ℓ : Nat) : ℚ :=
  qWeightWhere F (fun m => ℓ ≤ m)

/-- Fourier tail weight `W^{≥ ℓ}[f] = ∑_{|S| ≥ ℓ} f̂(S)^2` of a Boolean function. -/
def fourierWeightGe {n : Nat} (f : (Fin n → Bool) → Bool) (ℓ : Nat) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ℓ ≤ S.card), fourierQ f S ^ 2

/-- Exact-level Fourier weight `W^{= d}[f] = ∑_{|S| = d} f̂(S)^2` of a Boolean function. -/
def fourierWeightEq {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = d), fourierQ f S ^ 2

/-- The Boolean tail weight is the tail weight of the `±1` encoding. -/
theorem fourierWeightGe_eq_qWeightGe {n : Nat} (f : (Fin n → Bool) → Bool) (ℓ : Nat) :
    fourierWeightGe f ℓ = qWeightGe (boolChi f) ℓ := by
  unfold fourierWeightGe qWeightGe qWeightWhere
  simp_rw [fourierQ_eq_fcoef]

/-- The Boolean exact-level weight is the `(· = d)` weight of the `±1` encoding. -/
theorem fourierWeightEq_eq_qWeightWhere {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) :
    fourierWeightEq f d = qWeightWhere (boolChi f) (fun m => m = d) := by
  unfold fourierWeightEq qWeightWhere
  simp_rw [fourierQ_eq_fcoef]

/-- Fourier weights are non-negative. -/
theorem qWeightWhere_nonneg {n : Nat} (F : (Fin n → Bool) → ℚ) (Q : Nat → Prop)
    [DecidablePred Q] : 0 ≤ qWeightWhere F Q :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Boolean tail weights are non-negative. -/
theorem fourierWeightGe_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) (ℓ : Nat) :
    0 ≤ fourierWeightGe f ℓ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Boolean exact-level weights are non-negative. -/
theorem fourierWeightEq_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) :
    0 ≤ fourierWeightEq f d :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Any partial Fourier weight of a Boolean function is at most `1` (Parseval). -/
theorem sum_filter_fourierQ_sq_le_one {n : Nat} (f : (Fin n → Bool) → Bool)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ S ∈ Finset.univ.filter P, fourierQ f S ^ 2 ≤ 1 := by
  rw [← parseval_bool f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)

/-- `W^{≥ ℓ}[f] ≤ 1` for every Boolean function. -/
theorem fourierWeightGe_le_one {n : Nat} (f : (Fin n → Bool) → Bool) (ℓ : Nat) :
    fourierWeightGe f ℓ ≤ 1 :=
  sum_filter_fourierQ_sq_le_one f _

/-- `W^{= d}[f] ≤ 1` for every Boolean function. -/
theorem fourierWeightEq_le_one {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) :
    fourierWeightEq f d ≤ 1 :=
  sum_filter_fourierQ_sq_le_one f _

/-- Tail weights are antitone in the cutoff: `ℓ ≤ ℓ' → W^{≥ ℓ'}[F] ≤ W^{≥ ℓ}[F]`. -/
theorem qWeightGe_anti {n : Nat} (F : (Fin n → Bool) → ℚ) {ℓ ℓ' : Nat} (h : ℓ ≤ ℓ') :
    qWeightGe F ℓ' ≤ qWeightGe F ℓ := by
  unfold qWeightGe qWeightWhere
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  · intro _ _ _; exact sq_nonneg _

/-- Boolean tail weights are antitone in the cutoff. -/
theorem fourierWeightGe_anti {n : Nat} (f : (Fin n → Bool) → Bool) {ℓ ℓ' : Nat} (h : ℓ ≤ ℓ') :
    fourierWeightGe f ℓ' ≤ fourierWeightGe f ℓ := by
  rw [fourierWeightGe_eq_qWeightGe, fourierWeightGe_eq_qWeightGe]
  exact qWeightGe_anti _ h

/-! ## Section 2: Product restrictions and Tal's Facts 6 and 7 -/

/-- Product weight of a restriction when coordinate `i` is left live with probability `ps i` and
otherwise fixed to a uniform bit. The uniform distribution `R_p` is `ps = fun _ => p`. -/
def prodWeight {n : Nat} (ps : Fin n → ℚ) (ρ : Restr n) : ℚ :=
  ∏ i, coordWeight (ps i) (ρ i)

/-- `restrWeight p` is the constant-parameter product weight. -/
theorem restrWeight_eq_prodWeight {n : Nat} (p : ℚ) (ρ : Restr n) :
    restrWeight p ρ = prodWeight (fun _ => p) ρ :=
  restrWeight_eq_prod p ρ

/-- Factorization of product expectations: `𝔼_ρ[∏_i g_i(ρ_i)] = ∏_i 𝔼[g_i]`. -/
theorem sum_prodWeight_mul_prod {n : Nat} (ps : Fin n → ℚ) (g : Fin n → Option Bool → ℚ) :
    ∑ ρ : Restr n, prodWeight ps ρ * ∏ i, g i (ρ i) =
      ∏ i, ∑ o : Option Bool, coordWeight (ps i) o * g i o := by
  unfold prodWeight
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i o => coordWeight (ps i) o * g i o)).symm

/-- Factorization of cube sums: `∑_x ∏_i h_i(x_i) = ∏_i (h_i(1) + h_i(0))`. -/
theorem sum_cube_prod {n : Nat} (h : Fin n → Bool → ℚ) :
    ∑ x : Fin n → Bool, ∏ i, h i (x i) = ∏ i, (h i true + h i false) := by
  rw [← Fintype.prod_sum h]
  simp only [Fintype.sum_bool]

/-- Probability of an event under the product weight `prodWeight ps`. -/
def pwProb {n : Nat} (ps : Fin n → ℚ) (P : Restr n → Prop) [DecidablePred P] : ℚ :=
  ∑ ρ : Restr n, if P ρ then prodWeight ps ρ else 0

/-- `restrProb p` is the constant-parameter `pwProb`. -/
theorem restrProb_eq_pwProb {n : Nat} (p : ℚ) (P : Restr n → Prop) [DecidablePred P] :
    restrProb p P = pwProb (fun _ => p) P := by
  unfold restrProb pwProb
  simp_rw [restrWeight_eq_prodWeight]

/-- `coordWeight q o ≥ 0` for `0 ≤ q ≤ 1`. -/
theorem coordWeight_nonneg {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (o : Option Bool) :
    0 ≤ coordWeight q o := by
  cases o with
  | none => exact h0
  | some _ => simp only [coordWeight]; linarith

/-- Product weights are non-negative when every `ps i ∈ [0, 1]`. -/
theorem prodWeight_nonneg {n : Nat} {ps : Fin n → ℚ} (hps : ∀ i, 0 ≤ ps i ∧ ps i ≤ 1)
    (ρ : Restr n) : 0 ≤ prodWeight ps ρ :=
  Finset.prod_nonneg (fun i _ => coordWeight_nonneg (hps i).1 (hps i).2 _)

/-- Product weights sum to `1`. -/
theorem sum_prodWeight {n : Nat} (ps : Fin n → ℚ) : ∑ ρ : Restr n, prodWeight ps ρ = 1 := by
  have h := sum_prodWeight_mul_prod ps (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, sum_coordWeight] at h
  exact h

/-- `pwProb ps P ≥ 0`. -/
theorem pwProb_nonneg {n : Nat} {ps : Fin n → ℚ} (hps : ∀ i, 0 ≤ ps i ∧ ps i ≤ 1)
    (P : Restr n → Prop) [DecidablePred P] : 0 ≤ pwProb ps P :=
  Finset.sum_nonneg (fun ρ _ => by split_ifs <;> simp [prodWeight_nonneg hps ρ])

/-- `pwProb ps P + pwProb ps (¬ P) = 1`. -/
theorem pwProb_add_not {n : Nat} (ps : Fin n → ℚ) (P : Restr n → Prop) [DecidablePred P] :
    pwProb ps P + pwProb ps (fun ρ => ¬ P ρ) = 1 := by
  unfold pwProb
  rw [← Finset.sum_add_distrib, ← sum_prodWeight ps]
  apply Finset.sum_congr rfl; intro ρ _
  by_cases h : P ρ <;> simp [h]

/-- `pwProb` is monotone under implication of events. -/
theorem pwProb_mono {n : Nat} {ps : Fin n → ℚ} (hps : ∀ i, 0 ≤ ps i ∧ ps i ≤ 1)
    {P P' : Restr n → Prop} [DecidablePred P] [DecidablePred P'] (h : ∀ ρ, P ρ → P' ρ) :
    pwProb ps P ≤ pwProb ps P' := by
  unfold pwProb
  apply Finset.sum_le_sum; intro ρ _
  by_cases hP : P ρ
  · simp [hP, h ρ hP]
  · by_cases hP' : P' ρ <;> simp [hP, hP', prodWeight_nonneg hps ρ]

/-- Rewriting `pwProb` as a weighted sum of `0/1` indicators. -/
theorem pwProb_eq_sum_mul {n : Nat} (ps : Fin n → ℚ) (P : Restr n → Prop) [DecidablePred P] :
    pwProb ps P = ∑ ρ : Restr n, prodWeight ps ρ * (if P ρ then 1 else 0) := by
  unfold pwProb
  apply Finset.sum_congr rfl; intro ρ _
  split_ifs <;> simp

/-- `χ_S(y) = ∏_i [i ∈ S ? χ(y_i) : 1]`. -/
theorem chiS_eq_prod_ite {n : Nat} (S : Finset (Fin n)) (y : Fin n → Bool) :
    chiS S y = ∏ i, if i ∈ S then chi (y i) else 1 := by
  unfold chiS
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Single-coordinate factor of the Fourier coefficient of a restricted character. -/
def alphaC {n : Nat} (U S : Finset (Fin n)) (i : Fin n) (o : Option Bool) : ℚ :=
  ((if i ∈ U then chi (o.getD true) else 1) * (if i ∈ S then chi true else 1) +
    (if i ∈ U then chi (o.getD false) else 1) * (if i ∈ S then chi false else 1)) / 2

/-- Coefficient of a restricted character: `(χ_U ∘ ρ)^(S) = ∏_i alphaC U S i (ρ i)`. -/
theorem fcoef_chiS_restr {n : Nat} (U S : Finset (Fin n)) (ρ : Restr n) :
    fcoef (fun x => chiS U (applyRestr ρ x)) S = ∏ i, alphaC U S i (ρ i) := by
  unfold fcoef cubeExp
  have hx : ∀ x : Fin n → Bool, chiS U (applyRestr ρ x) * chiS S x =
      ∏ i, ((if i ∈ U then chi ((ρ i).getD (x i)) else 1) *
        (if i ∈ S then chi (x i) else 1)) := by
    intro x
    rw [chiS_eq_prod_ite, chiS_eq_prod_ite, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hx]
  rw [sum_cube_prod (fun i b => (if i ∈ U then chi ((ρ i).getD b) else 1) *
    (if i ∈ S then chi b else 1))]
  unfold alphaC
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Restricted Fourier coefficients:** `(F ∘ ρ)^(S) = ∑_U F̂(U) ∏_i alphaC U S i (ρ i)`. -/
theorem fcoef_restr {n : Nat} (F : (Fin n → Bool) → ℚ) (ρ : Restr n) (S : Finset (Fin n)) :
    fcoef (fun x => F (applyRestr ρ x)) S =
      ∑ U : Finset (Fin n), fcoef F U * ∏ i, alphaC U S i (ρ i) := by
  have hF : (fun x => F (applyRestr ρ x)) =
      fun x => ∑ U : Finset (Fin n), fcoef F U * chiS U (applyRestr ρ x) := by
    funext x; exact fourier_inversion F (applyRestr ρ x)
  rw [hF, fcoef_sum]
  simp_rw [fcoef_chiS_restr]

/-- Value of `alphaC` at a live coordinate. -/
theorem alphaC_none {n : Nat} (U S : Finset (Fin n)) (i : Fin n) :
    alphaC U S i none = if (i ∈ U ↔ i ∈ S) then 1 else 0 := by
  unfold alphaC
  by_cases hU : i ∈ U <;> by_cases hS : i ∈ S <;> simp [hU, hS, chi]

/-- Value of `alphaC` at a fixed coordinate. -/
theorem alphaC_some {n : Nat} (U S : Finset (Fin n)) (i : Fin n) (b : Bool) :
    alphaC U S i (some b) = if i ∈ S then 0 else (if i ∈ U then chi b else 1) := by
  unfold alphaC
  by_cases hU : i ∈ U <;> by_cases hS : i ∈ S <;> simp [hU, hS, chi]

/-- The pair-correlation coordinate factor `𝔼_o[alphaC U S i o · alphaC V S i o]`. -/
theorem sum_coord_alphaC_mul {n : Nat} (q : ℚ) (U V S : Finset (Fin n)) (i : Fin n) :
    ∑ o : Option Bool, coordWeight q o * (alphaC U S i o * alphaC V S i o) =
      if (i ∈ U ↔ i ∈ V) then
        (if i ∈ S then (if i ∈ U then q else 0) else (if i ∈ U then 1 - q else 1))
      else 0 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, alphaC_none, alphaC_some, coordWeight]
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> by_cases hS : i ∈ S <;>
    simp [hU, hV, hS, chi]

/-- The single-coordinate first-moment factor `𝔼_o[alphaC U S i o]`. -/
theorem sum_coord_alphaC {n : Nat} (q : ℚ) (U S : Finset (Fin n)) (i : Fin n) :
    ∑ o : Option Bool, coordWeight q o * alphaC U S i o =
      if (i ∈ U ↔ i ∈ S) then (if i ∈ S then q else 1) else 0 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, alphaC_none, alphaC_some, coordWeight]
  by_cases hU : i ∈ U <;> by_cases hS : i ∈ S <;> simp [hU, hS, chi]

/-- `piW ps U S = Pr_{ρ ~ prodWeight ps}[{i ∈ U : ρ i = *} = S]` in closed product form. -/
def piW {n : Nat} (ps : Fin n → ℚ) (U S : Finset (Fin n)) : ℚ :=
  ∏ i, if i ∈ S then (if i ∈ U then ps i else 0) else (if i ∈ U then 1 - ps i else 1)

/-- Orthogonality over random restrictions:
`𝔼_ρ[A_U(ρ) A_V(ρ)] = [U = V] · piW ps U S` where `A_U(ρ) = (χ_U ∘ ρ)^(S)`. -/
theorem sum_prodWeight_alpha_mul_alpha {n : Nat} (ps : Fin n → ℚ) (U V S : Finset (Fin n)) :
    ∑ ρ : Restr n, prodWeight ps ρ *
        ((∏ i, alphaC U S i (ρ i)) * (∏ i, alphaC V S i (ρ i))) =
      if U = V then piW ps U S else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_prodWeight_mul_prod ps (fun i o => alphaC U S i o * alphaC V S i o)]
  simp_rw [sum_coord_alphaC_mul]
  split_ifs with hUV
  · subst hUV
    unfold piW
    apply Finset.prod_congr rfl; intro i _
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ U ↔ i ∈ V) := by
      by_contra h
      exact hUV (Finset.ext fun i => by_contra fun hne => h ⟨i, hne⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- **Tal's Fact 6 (second moment, product restrictions):**
`𝔼_ρ[(F ∘ ρ)^(S)^2] = ∑_U F̂(U)^2 · piW ps U S`. -/
theorem sum_prodWeight_fcoef_restr_sq {n : Nat} (ps : Fin n → ℚ) (F : (Fin n → Bool) → ℚ)
    (S : Finset (Fin n)) :
    ∑ ρ : Restr n, prodWeight ps ρ * fcoef (fun x => F (applyRestr ρ x)) S ^ 2 =
      ∑ U : Finset (Fin n), fcoef F U ^ 2 * piW ps U S := by
  simp_rw [fcoef_restr, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro U _
  rw [Finset.sum_comm]
  have hUV : ∀ V : Finset (Fin n), ∑ ρ : Restr n, prodWeight ps ρ *
      ((fcoef F U * ∏ i, alphaC U S i (ρ i)) * (fcoef F V * ∏ i, alphaC V S i (ρ i))) =
      fcoef F U * fcoef F V * (if U = V then piW ps U S else 0) := by
    intro V
    rw [← sum_prodWeight_alpha_mul_alpha, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ρ _; ring
  simp_rw [hUV]
  rw [Finset.sum_eq_single U]
  · simp
  · intro V _ hV; simp [Ne.symm hV]
  · intro h; exact absurd (Finset.mem_univ U) h

/-- **Tal's Fact 6 (first moment, product restrictions):**
`𝔼_ρ[(F ∘ ρ)^(S)] = F̂(S) · ∏_{i ∈ S} ps i`. -/
theorem sum_prodWeight_fcoef_restr {n : Nat} (ps : Fin n → ℚ) (F : (Fin n → Bool) → ℚ)
    (S : Finset (Fin n)) :
    ∑ ρ : Restr n, prodWeight ps ρ * fcoef (fun x => F (applyRestr ρ x)) S =
      fcoef F S * ∏ i ∈ S, ps i := by
  simp_rw [fcoef_restr, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hU : ∀ U : Finset (Fin n), ∑ ρ : Restr n, prodWeight ps ρ *
      (fcoef F U * ∏ i, alphaC U S i (ρ i)) =
      fcoef F U * ∏ i, (if (i ∈ U ↔ i ∈ S) then (if i ∈ S then ps i else 1) else 0) := by
    intro U
    rw [← Finset.prod_congr rfl (fun i _ => sum_coord_alphaC (ps i) U S i),
      ← sum_prodWeight_mul_prod, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ρ _; ring
  simp_rw [hU]
  rw [Finset.sum_eq_single S]
  · congr 1
    rw [show ∏ i ∈ S, ps i = ∏ i, if i ∈ S then ps i else 1 by
      rw [Finset.prod_ite_mem, Finset.univ_inter]]
    apply Finset.prod_congr rfl; intro i _
    simp
  · intro U _ hU
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ U ↔ i ∈ S) := by
      by_contra h
      exact hU (Finset.ext fun i => by_contra fun hne => h ⟨i, hne⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ S) h

/-- `piW ps U S` is the probability that the live part of `U` is exactly `S`. -/
theorem piW_eq_pwProb {n : Nat} (ps : Fin n → ℚ) (U S : Finset (Fin n)) :
    piW ps U S = pwProb ps (fun ρ => U.filter (fun i => ρ i = none) = S) := by
  rw [pwProb_eq_sum_mul]
  have hind : ∀ ρ : Restr n, (if U.filter (fun i => ρ i = none) = S then (1 : ℚ) else 0) =
      ∏ i, (if (i ∈ U ∧ ρ i = none ↔ i ∈ S) then 1 else 0) := by
    intro ρ
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i _
      rw [← h]; simp [Finset.mem_filter]
    · intro h
      ext i
      have := h i (Finset.mem_univ i)
      simp only [Finset.mem_filter]
      exact this
  simp_rw [hind]
  rw [sum_prodWeight_mul_prod ps (fun i o => if (i ∈ U ∧ o = none ↔ i ∈ S) then 1 else 0)]
  unfold piW
  apply Finset.prod_congr rfl; intro i _
  simp only [Fintype.sum_option, Fintype.sum_bool, coordWeight]
  by_cases hU : i ∈ U <;> by_cases hS : i ∈ S <;> simp [hU, hS]

/-- Summing `piW` over the sets of admissible cardinality gives the probability that the live part of
`U` has admissible cardinality. -/
theorem sum_piW_filter {n : Nat} (ps : Fin n → ℚ) (U : Finset (Fin n)) (Q : Nat → Prop)
    [DecidablePred Q] :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Q S.card), piW ps U S =
      pwProb ps (fun ρ => Q (liveOn U ρ)) := by
  simp_rw [piW_eq_pwProb, pwProb_eq_sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ρ _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  have : ∀ S : Finset (Fin n), (if Q S.card then (if U.filter (fun i => ρ i = none) = S
      then (1 : ℚ) else 0) else 0) =
      if U.filter (fun i => ρ i = none) = S then (if Q S.card then 1 else 0) else 0 := by
    intro S; split_ifs <;> rfl
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  simp [liveOn]; rfl

/-- **Tal's Fact 7 (product restrictions, arbitrary cardinality predicate):**
`𝔼_ρ[W^Q[F ∘ ρ]] = ∑_U F̂(U)^2 · Pr_ρ[Q(|{i ∈ U : ρ i = *}|)]`. -/
theorem sum_prodWeight_qWeightWhere {n : Nat} (ps : Fin n → ℚ) (F : (Fin n → Bool) → ℚ)
    (Q : Nat → Prop) [DecidablePred Q] :
    ∑ ρ : Restr n, prodWeight ps ρ * qWeightWhere (fun x => F (applyRestr ρ x)) Q =
      ∑ U : Finset (Fin n), fcoef F U ^ 2 * pwProb ps (fun ρ => Q (liveOn U ρ)) := by
  unfold qWeightWhere
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_prodWeight_fcoef_restr_sq, ← sum_piW_filter, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Tal's Fact 6 (mean, `R_p`):** `𝔼_{ρ ~ R_p}[(F ∘ ρ)^(S)] = F̂(S) · p^{|S|}`. -/
theorem tal_fact6_mean {n : Nat} (p : ℚ) (F : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    ∑ ρ : Restr n, restrWeight p ρ * fcoef (fun x => F (applyRestr ρ x)) S =
      fcoef F S * p ^ S.card := by
  simp_rw [restrWeight_eq_prodWeight]
  rw [sum_prodWeight_fcoef_restr, Finset.prod_const]

/-- **Tal's Fact 6 (second moment, `R_p`):**
`𝔼_{ρ ~ R_p}[(F ∘ ρ)^(S)^2] = ∑_U F̂(U)^2 · Pr_{ρ ~ R_p}[{i ∈ U : ρ i = *} = S]`. -/
theorem tal_fact6_sq {n : Nat} (p : ℚ) (F : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    ∑ ρ : Restr n, restrWeight p ρ * fcoef (fun x => F (applyRestr ρ x)) S ^ 2 =
      ∑ U : Finset (Fin n), fcoef F U ^ 2 *
        restrProb p (fun ρ => U.filter (fun i => ρ i = none) = S) := by
  simp_rw [restrWeight_eq_prodWeight, restrProb_eq_pwProb, ← piW_eq_pwProb]
  exact sum_prodWeight_fcoef_restr_sq _ F S

/-- **Tal's Fact 7 (tail form, `R_p`):**
`𝔼_{ρ ~ R_p}[W^{≥ j}[F ∘ ρ]] = ∑_U F̂(U)^2 · Pr_{ρ ~ R_p}[|U ∩ live(ρ)| ≥ j]`. -/
theorem tal_fact7_ge {n : Nat} (p : ℚ) (F : (Fin n → Bool) → ℚ) (j : Nat) :
    ∑ ρ : Restr n, restrWeight p ρ * qWeightGe (fun x => F (applyRestr ρ x)) j =
      ∑ U : Finset (Fin n), fcoef F U ^ 2 * restrProb p (fun ρ => j ≤ liveOn U ρ) := by
  simp_rw [restrWeight_eq_prodWeight, restrProb_eq_pwProb]
  exact sum_prodWeight_qWeightWhere _ F _

/-- **Tal's Fact 7 (exact-level form, `R_p`):**
`𝔼_{ρ ~ R_p}[W^{= d}[F ∘ ρ]] = ∑_U F̂(U)^2 · Pr_{ρ ~ R_p}[|U ∩ live(ρ)| = d]`. -/
theorem tal_fact7_eq {n : Nat} (p : ℚ) (F : (Fin n → Bool) → ℚ) (d : Nat) :
    ∑ ρ : Restr n, restrWeight p ρ * qWeightWhere (fun x => F (applyRestr ρ x)) (fun m => m = d) =
      ∑ U : Finset (Fin n), fcoef F U ^ 2 * restrProb p (fun ρ => liveOn U ρ = d) := by
  simp_rw [restrWeight_eq_prodWeight, restrProb_eq_pwProb]
  exact sum_prodWeight_qWeightWhere _ F _

/-- **Tal's Fact 7 for Boolean functions (tail form):**
`𝔼_{ρ ~ R_p}[W^{≥ j}[f|ρ]] = ∑_U f̂(U)^2 · Pr_{ρ ~ R_p}[|U ∩ live(ρ)| ≥ j]`. -/
theorem tal_fact7_ge_bool {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) (j : Nat) :
    ∑ ρ : Restr n, restrWeight p ρ * fourierWeightGe (fun x => f (applyRestr ρ x)) j =
      ∑ U : Finset (Fin n), fourierQ f U ^ 2 * restrProb p (fun ρ => j ≤ liveOn U ρ) := by
  simp_rw [fourierWeightGe_eq_qWeightGe, fourierQ_eq_fcoef]
  exact tal_fact7_ge p (boolChi f) j

/-- **Tal's Fact 7 for Boolean functions (exact-level form):**
`𝔼_{ρ ~ R_p}[W^{= d}[f|ρ]] = ∑_U f̂(U)^2 · Pr_{ρ ~ R_p}[|U ∩ live(ρ)| = d]`. -/
theorem tal_fact7_eq_bool {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) (d : Nat) :
    ∑ ρ : Restr n, restrWeight p ρ * fourierWeightEq (fun x => f (applyRestr ρ x)) d =
      ∑ U : Finset (Fin n), fourierQ f U ^ 2 * restrProb p (fun ρ => liveOn U ρ = d) := by
  simp_rw [fourierWeightEq_eq_qWeightWhere, fourierQ_eq_fcoef]
  exact tal_fact7_eq p (boolChi f) d

/-! ## Section 3: Decision-tree vanishing and Tal's Lemmas 11 and 13 -/

/-- A depth-`≤ D` decision tree has no Fourier weight at level `≥ D + 1`
(from `dt_parityOn_corr_zero`). -/
theorem fourierWeightGe_dt_eq_zero {n D : Nat} (T : DT n Bool) (hT : T.depth ≤ D) :
    fourierWeightGe T.eval (D + 1) = 0 := by
  unfold fourierWeightGe
  apply Finset.sum_eq_zero; intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  unfold fourierQ
  rw [dt_parityOn_corr_zero S T (by omega)]
  ring

/-- **DT vanishing under restrictions:** `HasDTDepth f ρ D → W^{≥ D + 1}[f|ρ] = 0`. -/
theorem fourierWeightGe_restr_eq_zero_of_hasDTDepth {n D : Nat} {f : (Fin n → Bool) → Bool}
    {ρ : Restr n} (h : HasDTDepth f ρ D) :
    fourierWeightGe (fun x => f (applyRestr ρ x)) (D + 1) = 0 := by
  obtain ⟨T, hT, hTe⟩ := h
  have hfun : (fun x => f (applyRestr ρ x)) = T.eval := funext fun x => (hTe x).symm
  rw [hfun]
  exact fourierWeightGe_dt_eq_zero T hT

/-- `𝔼_{ρ ~ R_p}[W^{≥ D + 1}[f|ρ]] ≤ Pr_{ρ ~ R_p}[f|ρ has no depth-`D` decision tree]`, for any
decidability instance `dP` of the bad event. -/
theorem sum_restrWeight_fourierWeightGe_le_restrProb {n D : Nat} {p : ℚ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : (Fin n → Bool) → Bool) (dP : DecidablePred (fun ρ => ¬ HasDTDepth f ρ D)) :
    ∑ ρ : Restr n, restrWeight p ρ * fourierWeightGe (fun x => f (applyRestr ρ x)) (D + 1) ≤
      @restrProb n p (fun ρ => ¬ HasDTDepth f ρ D) dP := by
  unfold restrProb
  apply Finset.sum_le_sum; intro ρ _
  have hw := restrWeight_nonneg hp0 hp1 ρ
  by_cases h : HasDTDepth f ρ D
  · rw [fourierWeightGe_restr_eq_zero_of_hasDTDepth h]
    simp [h]
  · have hle := fourierWeightGe_le_one (fun x => f (applyRestr ρ x)) (D + 1)
    simp only [h, not_false_eq_true, ↓reduceIte]
    nlinarith

/-- The restriction fixing coordinate `v` to `b` and leaving every other coordinate live. -/
def pinRestr {n : Nat} (v : Fin n) (b : Bool) : Restr n :=
  Function.update (emptyRestr n) v (some b)

/-- Star probabilities for the single-bit restriction: coordinate `v` is fixed, all others live. -/
def pinPs {n : Nat} (v : Fin n) : Fin n → ℚ :=
  fun i => if i = v then 0 else 1

private theorem prodWeight_pinPs_pin {n : Nat} (v : Fin n) (b : Bool) :
    prodWeight (pinPs v) (pinRestr v b) = 1 / 2 := by
  unfold prodWeight
  rw [Fintype.prod_eq_single v]
  · simp [pinPs, pinRestr, coordWeight]
  · intro i hi
    simp [pinPs, pinRestr, coordWeight, hi, emptyRestr]

private theorem prodWeight_pinPs_other {n : Nat} (v : Fin n) (ρ : Restr n)
    (ht : ρ ≠ pinRestr v true) (hf : ρ ≠ pinRestr v false) :
    prodWeight (pinPs v) ρ = 0 := by
  unfold prodWeight
  cases hv : ρ v with
  | none =>
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [pinPs, hv, coordWeight]
  | some b =>
      obtain ⟨i, hi⟩ : ∃ i, ρ i ≠ pinRestr v b i := by
        by_contra h
        have hρ : ρ = pinRestr v b := funext fun i => by_contra fun hne => h ⟨i, hne⟩
        cases b
        · exact hf hρ
        · exact ht hρ
      have hiv : i ≠ v := by
        intro h; subst h; simp [pinRestr, hv] at hi
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hpin : pinRestr v b i = none := by simp [pinRestr, hiv, emptyRestr]
      rw [hpin] at hi
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hi
      simp [pinPs, hiv, hc, coordWeight]

/-- Averaging over the single-bit restriction distribution `pinPs v` is the average of the two
pinned restrictions. -/
theorem sum_prodWeight_pinPs {n : Nat} (v : Fin n) (Φ : Restr n → ℚ) :
    ∑ ρ : Restr n, prodWeight (pinPs v) ρ * Φ ρ =
      Φ (pinRestr v true) / 2 + Φ (pinRestr v false) / 2 := by
  have hne : pinRestr v true ≠ pinRestr v false := by
    intro h
    have := congrFun h v
    simp [pinRestr] at this
  rw [Fintype.sum_eq_add (pinRestr v true) (pinRestr v false) hne]
  · rw [prodWeight_pinPs_pin, prodWeight_pinPs_pin]; ring
  · intro ρ ⟨ht, hf⟩
    rw [prodWeight_pinPs_other v ρ ht hf, zero_mul]

private theorem liveOn_pinRestr_ge {n : Nat} (U : Finset (Fin n)) (v : Fin n) (b : Bool) :
    U.card - 1 ≤ liveOn U (pinRestr v b) := by
  unfold liveOn
  refine le_trans (Finset.pred_card_le_card_erase (a := v)) (Finset.card_le_card ?_)
  intro i hi
  rw [Finset.mem_erase] at hi
  rw [Finset.mem_filter]
  exact ⟨hi.2, by rw [pinRestr, Function.update_of_ne hi.1]; rfl⟩

/-- **Tal's Lemma 11:** for any `F` and coordinate `v`,
`W^{≥ k}[F] ≤ ½ W^{≥ k - 1}[F|_{x_v = 1}] + ½ W^{≥ k - 1}[F|_{x_v = 0}]`. -/
theorem tal_lem11 {n : Nat} (F : (Fin n → Bool) → ℚ) (v : Fin n) (k : Nat) :
    qWeightGe F k ≤
      qWeightGe (fun x => F (applyRestr (pinRestr v true) x)) (k - 1) / 2 +
        qWeightGe (fun x => F (applyRestr (pinRestr v false) x)) (k - 1) / 2 := by
  rw [← sum_prodWeight_pinPs v (fun ρ => qWeightGe (fun x => F (applyRestr ρ x)) (k - 1))]
  unfold qWeightGe
  rw [sum_prodWeight_qWeightWhere]
  unfold qWeightWhere
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum; intro U _
  have hps : ∀ i, 0 ≤ pinPs v i ∧ pinPs v i ≤ 1 := by
    intro i; unfold pinPs; split_ifs <;> norm_num
  split_ifs with hU
  · have h1 : pwProb (pinPs v) (fun ρ => k - 1 ≤ liveOn U ρ) = 1 := by
      rw [pwProb_eq_sum_mul, sum_prodWeight_pinPs]
      have ht := liveOn_pinRestr_ge U v true
      have hf := liveOn_pinRestr_ge U v false
      have ht' : k - 1 ≤ liveOn U (pinRestr v true) := by omega
      have hf' : k - 1 ≤ liveOn U (pinRestr v false) := by omega
      simp only [ht', hf', ↓reduceIte]
      norm_num
    rw [h1, mul_one]
  · exact mul_nonneg (sq_nonneg _) (pwProb_nonneg hps _)

/-- Boolean form of **Tal's Lemma 11**. -/
theorem tal_lem11_bool {n : Nat} (f : (Fin n → Bool) → Bool) (v : Fin n) (k : Nat) :
    fourierWeightGe f k ≤
      fourierWeightGe (fun x => f (applyRestr (pinRestr v true) x)) (k - 1) / 2 +
        fourierWeightGe (fun x => f (applyRestr (pinRestr v false) x)) (k - 1) / 2 := by
  simp only [fourierWeightGe_eq_qWeightGe]
  exact tal_lem11 (boolChi f) v k

/-- Leaf restrictions of a restriction tree (a `DT n Unit`): the path assignments composed
root-first via `compRestr`. -/
def rtLeaves {n : Nat} : DT n Unit → List (Restr n)
  | .leaf _ => [emptyRestr n]
  | .branch v lo hi =>
      (rtLeaves lo).map (compRestr (pinRestr v false)) ++
        (rtLeaves hi).map (compRestr (pinRestr v true))

/-- **Tal's Lemma 13 (restriction trees):** if every leaf restriction `τ` of a depth-`D`
restriction tree satisfies `W^{≥ k}[F|τ] ≤ ε`, then `W^{≥ k + D}[F] ≤ ε`. -/
theorem tal_lem13 {n : Nat} (T : DT n Unit) (F : (Fin n → Bool) → ℚ) (k : Nat) (ε : ℚ)
    (h : ∀ ρ ∈ rtLeaves T, qWeightGe (fun x => F (applyRestr ρ x)) k ≤ ε) :
    qWeightGe F (k + T.depth) ≤ ε := by
  induction T generalizing F with
  | leaf u =>
      have h0 := h (emptyRestr n) (by simp [rtLeaves])
      simpa [DT.depth] using h0
  | branch v lo hi ihlo ihhi =>
      have h11 := tal_lem11 F v (k + (1 + max lo.depth hi.depth))
      have hk : k + (1 + max lo.depth hi.depth) - 1 = k + max lo.depth hi.depth := by omega
      rw [hk] at h11
      have hlo := ihlo (fun x => F (applyRestr (pinRestr v false) x)) (fun ρ hρ => by
        have := h (compRestr (pinRestr v false) ρ)
          (List.mem_append_left _ (List.mem_map_of_mem hρ))
        simpa only [applyRestr_compRestr] using this)
      have hhi := ihhi (fun x => F (applyRestr (pinRestr v true) x)) (fun ρ hρ => by
        have := h (compRestr (pinRestr v true) ρ)
          (List.mem_append_right _ (List.mem_map_of_mem hρ))
        simpa only [applyRestr_compRestr] using this)
      have hlo' := qWeightGe_anti (fun x => F (applyRestr (pinRestr v false) x))
        (show k + lo.depth ≤ k + max lo.depth hi.depth by omega)
      have hhi' := qWeightGe_anti (fun x => F (applyRestr (pinRestr v true) x))
        (show k + hi.depth ≤ k + max lo.depth hi.depth by omega)
      show qWeightGe F (k + (1 + max lo.depth hi.depth)) ≤ ε
      linarith

/-- Boolean form of **Tal's Lemma 13**. -/
theorem tal_lem13_bool {n : Nat} (T : DT n Unit) (f : (Fin n → Bool) → Bool) (k : Nat) (ε : ℚ)
    (h : ∀ ρ ∈ rtLeaves T, fourierWeightGe (fun x => f (applyRestr ρ x)) k ≤ ε) :
    fourierWeightGe f (k + T.depth) ≤ ε := by
  rw [fourierWeightGe_eq_qWeightGe]
  exact tal_lem13 T (boolChi f) k ε (fun ρ hρ => by
    have := h ρ hρ
    rwa [fourierWeightGe_eq_qWeightGe] at this)

/-! ## Section 4: Total degree-`k` influence and Tal's Lemmas 28 and 29 (finite sums) -/

/-- Total degree-`k` influence in Fourier form (Tal's Eq. (2)): `Inf^k[f] = ∑_S C(|S|, k) f̂(S)^2`. -/
def infK {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : ℚ :=
  ∑ S : Finset (Fin n), (S.card.choose k : ℚ) * fourierQ f S ^ 2

/-- `Inf^k[f] ≥ 0`. -/
theorem infK_nonneg {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : 0 ≤ infK f k :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))

/-- Hockey-stick identity: `∑_{d < m} C(d, j) = C(m, j + 1)`. -/
theorem sum_range_choose_eq (m j : Nat) :
    ∑ d ∈ Finset.range m, (d.choose j : ℚ) = (m.choose (j + 1) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' m j]
      push_cast; ring

/-- **Tal's Lemma 28:** `Inf^k[f] = ∑_{d < n} W^{≥ d + 1}[f] · C(d, k - 1)` for `k ≥ 1`. -/
theorem tal_lem28 {n : Nat} (f : (Fin n → Bool) → Bool) {k : Nat} (hk : 1 ≤ k) :
    infK f k = ∑ d ∈ Finset.range n, fourierWeightGe f (d + 1) * (d.choose (k - 1) : ℚ) := by
  unfold infK fourierWeightGe
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hfil : (Finset.range n).filter (fun d => d + 1 ≤ S.card) = Finset.range S.card := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil, sum_range_choose_eq, show k - 1 + 1 = k by omega, mul_comm]

/-- Finite telescoping identity for binomial-geometric sums:
`(1 - a) ∑_{d ≤ N} C(d, j+1) a^d + C(N, j+1) a^{N+1} = a ∑_{d < N} C(d, j) a^d`. -/
theorem geom_choose_identity (a : ℚ) (j N : Nat) :
    (1 - a) * ∑ d ∈ Finset.range (N + 1), (d.choose (j + 1) : ℚ) * a ^ d +
        (N.choose (j + 1) : ℚ) * a ^ (N + 1) =
      a * ∑ d ∈ Finset.range N, (d.choose j : ℚ) * a ^ d := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ (fun d => (d.choose (j + 1) : ℚ) * a ^ d) (N + 1),
        Finset.sum_range_succ (fun d => (d.choose j : ℚ) * a ^ d) N, Nat.choose_succ_succ' N j]
      push_cast
      linear_combination ih

/-- Finite Pascal/Bernoulli replacement for Tal's Fact 30:
`(1 - a)^{j+1} ∑_{d < N} C(d, j) a^d ≤ a^j` for `0 ≤ a < 1`. -/
theorem geom_choose_bound {a : ℚ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∀ j N : Nat, (1 - a) ^ (j + 1) * ∑ d ∈ Finset.range N, (d.choose j : ℚ) * a ^ d ≤ a ^ j := by
  intro j
  induction j with
  | zero =>
      intro N
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one, pow_zero]
      have hg := geom_sum_mul a N
      have hN : 0 ≤ a ^ N := pow_nonneg ha0 N
      nlinarith
  | succ j ih =>
      intro N
      cases N with
      | zero => simp; positivity
      | succ M =>
          have hid := geom_choose_identity a j M
          have hM := ih M
          have hc : 0 ≤ (M.choose (j + 1) : ℚ) * a ^ (M + 1) := by positivity
          have h1a : 0 ≤ 1 - a := by linarith
          have hpow : 0 ≤ (1 - a) ^ (j + 1) := pow_nonneg h1a _
          have hstep : (1 - a) * ∑ d ∈ Finset.range (M + 1), (d.choose (j + 1) : ℚ) * a ^ d ≤
              a * ∑ d ∈ Finset.range M, (d.choose j : ℚ) * a ^ d := by linarith
          calc
            (1 - a) ^ (j + 1 + 1) * ∑ d ∈ Finset.range (M + 1), (d.choose (j + 1) : ℚ) * a ^ d
                = (1 - a) ^ (j + 1) *
                    ((1 - a) * ∑ d ∈ Finset.range (M + 1), (d.choose (j + 1) : ℚ) * a ^ d) := by
                  ring
            _ ≤ (1 - a) ^ (j + 1) * (a * ∑ d ∈ Finset.range M, (d.choose j : ℚ) * a ^ d) :=
                  mul_le_mul_of_nonneg_left hstep hpow
            _ = a * ((1 - a) ^ (j + 1) * ∑ d ∈ Finset.range M, (d.choose j : ℚ) * a ^ d) := by
                  ring
            _ ≤ a * a ^ j := mul_le_mul_of_nonneg_left hM ha0
            _ = a ^ (j + 1) := by ring

/-- **Tal's Lemma 29 (finite, pure `ℚ`):** if `W^{≥ d}[f] ≤ C a^d` for all `d ≥ 1` with
`0 ≤ a < 1`, then `Inf^k[f] ≤ C (a / (1 - a))^k` for every `k ≥ 1`. -/
theorem tal_lem29 {n : Nat} (f : (Fin n → Bool) → Bool) {C a : ℚ} (hC : 0 ≤ C) (ha0 : 0 ≤ a)
    (ha1 : a < 1) (hW : ∀ d, 1 ≤ d → fourierWeightGe f d ≤ C * a ^ d) {k : Nat} (hk : 1 ≤ k) :
    infK f k ≤ C * (a / (1 - a)) ^ k := by
  rw [tal_lem28 f hk]
  have h1a : 0 < 1 - a := by linarith
  have hbound := geom_choose_bound ha0 ha1 (k - 1) n
  rw [show k - 1 + 1 = k by omega] at hbound
  have hG : ∑ d ∈ Finset.range n, (d.choose (k - 1) : ℚ) * a ^ d ≤ a ^ (k - 1) / (1 - a) ^ k := by
    rw [le_div_iff₀ (pow_pos h1a k)]; linarith
  calc
    ∑ d ∈ Finset.range n, fourierWeightGe f (d + 1) * (d.choose (k - 1) : ℚ)
        ≤ ∑ d ∈ Finset.range n, C * a ^ (d + 1) * (d.choose (k - 1) : ℚ) := by
          apply Finset.sum_le_sum; intro d _
          exact mul_le_mul_of_nonneg_right (hW (d + 1) (by omega)) (by positivity)
    _ = C * a * ∑ d ∈ Finset.range n, (d.choose (k - 1) : ℚ) * a ^ d := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ C * a * (a ^ (k - 1) / (1 - a) ^ k) :=
          mul_le_mul_of_nonneg_left hG (mul_nonneg hC ha0)
    _ = C * (a / (1 - a)) ^ k := by
          rw [div_pow]
          have hk' : a * a ^ (k - 1) = a ^ k := by
            rw [← pow_succ']; congr 1; omega
          rw [← hk']; ring

/-- Bernoulli: `(1 - 1/(2T))^T ≥ 1/2` for `T ≥ 1`. -/
theorem one_sub_half_inv_pow_ge {T : Nat} (hT : 1 ≤ T) :
    (1 / 2 : ℚ) ≤ (1 - 1 / (2 * (T : ℚ))) ^ T := by
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT
  have hge : (-2 : ℚ) ≤ -(1 / (2 * (T : ℚ))) := by
    have : 1 / (2 * (T : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hb := one_add_mul_le_pow hge T
  have hmul : (T : ℚ) * -(1 / (2 * (T : ℚ))) = -(1 / 2) := by field_simp
  have hneg : (1 : ℚ) + -(1 / (2 * (T : ℚ))) = 1 - 1 / (2 * (T : ℚ)) := by ring
  rw [hmul, hneg] at hb
  linarith

/-- Floor-to-geometric conversion: `(1/2)^{⌊d/T⌋} ≤ 2 (1 - 1/(2T))^d` for `T ≥ 1`. -/
theorem half_pow_div_le_geom {T : Nat} (hT : 1 ≤ T) (d : Nat) :
    (1 / 2 : ℚ) ^ (d / T) ≤ 2 * (1 - 1 / (2 * (T : ℚ))) ^ d := by
  set a : ℚ := 1 - 1 / (2 * (T : ℚ)) with ha
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT
  have ha0 : 0 ≤ a := by
    have : 1 / (2 * (T : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have ha1 : a ≤ 1 := by have : 0 ≤ 1 / (2 * (T : ℚ)) := by positivity
                         linarith
  have hd : d ≤ T * (d / T + 1) := by
    have := Nat.div_add_mod d T
    have hm := Nat.mod_lt d (show 0 < T by omega)
    nlinarith
  have h1 : a ^ (T * (d / T + 1)) ≤ a ^ d := pow_le_pow_of_le_one ha0 ha1 hd
  have h2 : (1 / 2 : ℚ) ^ (d / T + 1) ≤ a ^ (T * (d / T + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (one_sub_half_inv_pow_ge hT) _
  have h3 : (1 / 2 : ℚ) ^ (d / T) = 2 * (1 / 2 : ℚ) ^ (d / T + 1) := by
    rw [pow_succ]; ring
  rw [h3]
  linarith

/-- **Tal's Lemma 29 (floor form):** if `W^{≥ d}[f] ≤ C · (1/2)^{⌊d/T⌋}` for all `d ≥ 1`, then
`Inf^k[f] ≤ 2C (2T - 1)^k` for every `k ≥ 1`. -/
theorem tal_lem29_floor {n : Nat} (f : (Fin n → Bool) → Bool) {C : ℚ} {T : Nat} (hC : 0 ≤ C)
    (hT : 1 ≤ T) (hW : ∀ d, 1 ≤ d → fourierWeightGe f d ≤ C * (1 / 2 : ℚ) ^ (d / T))
    {k : Nat} (hk : 1 ≤ k) :
    infK f k ≤ 2 * C * (2 * (T : ℚ) - 1) ^ k := by
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT
  set a : ℚ := 1 - 1 / (2 * (T : ℚ)) with ha
  have ha0 : 0 ≤ a := by
    have : 1 / (2 * (T : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have ha1 : a < 1 := by have : 0 < 1 / (2 * (T : ℚ)) := by positivity
                         linarith
  have hW' : ∀ d, 1 ≤ d → fourierWeightGe f d ≤ (2 * C) * a ^ d := by
    intro d hd
    have := half_pow_div_le_geom hT d
    calc
      fourierWeightGe f d ≤ C * (1 / 2 : ℚ) ^ (d / T) := hW d hd
      _ ≤ C * (2 * a ^ d) := mul_le_mul_of_nonneg_left this hC
      _ = 2 * C * a ^ d := by ring
  have h := tal_lem29 f (by linarith) ha0 ha1 hW' hk
  have hratio : a / (1 - a) = 2 * (T : ℚ) - 1 := by
    rw [ha]; field_simp; ring
  rwa [hratio] at h

/-! ## Section 5: Granularity (Fact 9), degree shrinkage (Lemma 32), and `InfK ⇒ L1` (Lemma 34) -/

/-- `chi b` is the image of the integer character `chiInt b`. -/
theorem chi_eq_cast (b : Bool) : chi b = ((chiInt b : ℤ) : ℚ) := by
  cases b <;> simp [chi, chiInt]

private theorem exists_int_sum {ι : Type} (s : Finset ι) (g : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, g i = z) : ∃ z : ℤ, ∑ i ∈ s, g i = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨z1, hz1⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨z2, hz2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact ⟨z1 + z2, by rw [Finset.sum_insert ha, hz1, hz2]; push_cast; ring⟩

/-- Characters are integer-valued. -/
theorem chiS_int {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    ∃ z : ℤ, chiS S x = z :=
  ⟨∏ i ∈ S, chiInt (x i), by unfold chiS; push_cast; simp_rw [chi_eq_cast]⟩

/-- **Granularity of local integer-valued functions:** if `G` is integer-valued and depends only on
the coordinates in `T`, then `Ĝ(T) · 2^{|T|} ∈ ℤ`. -/
theorem fcoef_mul_two_pow_card_int {n : Nat} (G : (Fin n → Bool) → ℚ) (T : Finset (Fin n))
    (hG : ∀ x, ∃ z : ℤ, G x = z)
    (hdep : ∀ x y : Fin n → Bool, (∀ i ∈ T, x i = y i) → G x = G y) :
    ∃ z : ℤ, fcoef G T * (2 : ℚ) ^ T.card = z := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ T) (fun _ => Bool)
  let H : (Fin n → Bool) → ℚ := fun x => G x * chiS T x
  have hagree : ∀ a b b', ∀ i ∈ T, e.symm (a, b) i = e.symm (a, b') i := by
    intro a b b' i hi
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hHdep : ∀ a b b', H (e.symm (a, b)) = H (e.symm (a, b')) := by
    intro a b b'
    simp only [H]
    rw [hdep _ _ (hagree a b b')]
    congr 1
    unfold chiS
    apply Finset.prod_congr rfl; intro i hi; rw [hagree a b b' i hi]
  have hsum : ∑ x, H x = (2 : ℚ) ^ (n - T.card) * ∑ a, H (e.symm (a, fun _ => false)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_congr rfl (fun b _ => hHdep a b (fun _ => false)), Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    simp [Finset.card_univ, Fintype.card_bool]
  obtain ⟨z, hz⟩ := exists_int_sum Finset.univ (fun a => H (e.symm (a, fun _ => false)))
    (fun a _ => by
      obtain ⟨z1, h1⟩ := hG (e.symm (a, fun _ => false))
      obtain ⟨z2, h2⟩ := chiS_int T (e.symm (a, fun _ => false))
      exact ⟨z1 * z2, by simp only [H, h1, h2]; push_cast; ring⟩)
  refine ⟨z, ?_⟩
  unfold fcoef cubeExp
  change (∑ x, H x) / 2 ^ n * 2 ^ T.card = z
  rw [hsum, hz]
  have hT : T.card ≤ n := by simpa using Finset.card_le_univ T
  have h2n : (2 : ℚ) ^ n = 2 ^ (n - T.card) * 2 ^ T.card := by
    rw [← pow_add, Nat.sub_add_cancel hT]
  rw [h2n]
  field_simp

/-- The restriction leaving exactly `T` live and fixing each `i ∉ T` to `x i`. -/
def pinOut {n : Nat} (x : Fin n → Bool) (T : Finset (Fin n)) : Restr n :=
  fun i => if i ∈ T then none else some (x i)

/-- Top-level coefficients are derivatives: if `F̂(U) = 0` whenever `|U| > |T|`, then
`F̂(T) = (F ∘ pinOut x T)^(T)` for every base point `x`. -/
theorem fcoef_top_eq_restr {n : Nat} (F : (Fin n → Bool) → ℚ) (T : Finset (Fin n))
    (x : Fin n → Bool) (htop : ∀ U : Finset (Fin n), T.card < U.card → fcoef F U = 0) :
    fcoef F T = fcoef (fun y => F (applyRestr (pinOut x T) y)) T := by
  rw [fcoef_restr, Finset.sum_eq_single T]
  · have h1 : ∏ i, alphaC T T i (pinOut x T i) = 1 := by
      apply Finset.prod_eq_one; intro i _
      unfold pinOut
      split_ifs with h
      · simp [alphaC_none]
      · simp [alphaC_some, h]
    rw [h1, mul_one]
  · intro U _ hU
    by_cases hsub : T ⊆ U
    · have hlt : T.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hU⟩)
      rw [htop U hlt, zero_mul]
    · obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [pinOut, hiT, alphaC_none, hiU]
  · intro h; exact absurd (Finset.mem_univ T) h

/-- **Tal's Fact 9 (top-level granularity):** if `f̂(U) = 0` for all `|U| > |T|`, then
`f̂(T) · 2^{|T|} ∈ ℤ`. -/
theorem fourierQ_top_int {n : Nat} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (htop : ∀ U : Finset (Fin n), T.card < U.card → fourierQ f U = 0) :
    ∃ z : ℤ, fourierQ f T * (2 : ℚ) ^ T.card = z := by
  rw [fourierQ_eq_fcoef, fcoef_top_eq_restr (boolChi f) T (fun _ => false)
    (fun U hU => by rw [← fourierQ_eq_fcoef]; exact htop U hU)]
  apply fcoef_mul_two_pow_card_int
  · intro y; exact ⟨chiInt (f _), by unfold boolChi; rw [chi_eq_cast]⟩
  · intro y y' hyy
    unfold boolChi
    congr 2
    funext i
    unfold applyRestr pinOut
    by_cases h : i ∈ T
    · simp [h, hyy i h]
    · simp [h]

private theorem one_le_int_sq {z : ℤ} (hz : z ≠ 0) : (1 : ℚ) ≤ (z : ℚ) ^ 2 := by
  have : (1 : ℤ) ≤ z ^ 2 := by
    rcases lt_or_gt_of_ne hz with h | h <;> nlinarith
  exact_mod_cast this

/-- Nonzero top-level coefficients are large: `f̂(T)^2 ≥ 4^{-|T|}`. -/
theorem fourierQ_top_sq_ge {n : Nat} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (htop : ∀ U : Finset (Fin n), T.card < U.card → fourierQ f U = 0)
    (hne : fourierQ f T ≠ 0) :
    (1 / 4 : ℚ) ^ T.card ≤ fourierQ f T ^ 2 := by
  obtain ⟨z, hz⟩ := fourierQ_top_int f T htop
  have h2 : (0 : ℚ) < (2 : ℚ) ^ T.card := by positivity
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hne
    simp only [Int.cast_zero, mul_eq_zero] at hz
    rcases hz with h | h
    · exact h
    · exact absurd h (ne_of_gt h2)
  have hq : fourierQ f T = z / 2 ^ T.card := by
    rw [eq_div_iff (ne_of_gt h2)]; exact hz
  have h4 : (1 / 4 : ℚ) ^ T.card = 1 / ((2 : ℚ) ^ T.card) ^ 2 := by
    rw [← pow_mul, show T.card * 2 = 2 * T.card by ring, pow_mul, one_div_pow]; norm_num
  rw [hq, h4, div_pow]
  exact div_le_div_of_nonneg_right (one_le_int_sq hz0) (by positivity)

/-- Fourier degree of a Boolean function: the largest `|S|` with `f̂(S) ≠ 0`. -/
def fdeg {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.filter (fun S : Finset (Fin n) => fourierQ f S ≠ 0)).sup Finset.card

/-- Coefficients above the degree vanish. -/
theorem fourierQ_eq_zero_of_fdeg_lt {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (h : fdeg f < S.card) : fourierQ f S = 0 := by
  by_contra hne
  have : S.card ≤ fdeg f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
  omega

/-- Some coefficient at level `fdeg f` is nonzero (Parseval rules out `f̂ ≡ 0`). -/
theorem exists_fourierQ_ne_zero_at_fdeg {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ S : Finset (Fin n), S.card = fdeg f ∧ fourierQ f S ≠ 0 := by
  have hne : (Finset.univ.filter (fun S : Finset (Fin n) => fourierQ f S ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have hp := parseval_bool f
    rw [Finset.sum_eq_zero (fun S _ => by
      have := h (Finset.mem_univ S)
      rw [not_not] at this
      rw [this]; ring)] at hp
    norm_num at hp
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, hSeq.symm, (Finset.mem_filter.mp hS).2⟩

/-- **Tal's Fact 9 (granularity consequence):** `W^{= deg f}[f] ≥ 4^{-deg f}`. -/
theorem fact9_weight_at_fdeg {n : Nat} (f : (Fin n → Bool) → Bool) :
    (1 / 4 : ℚ) ^ fdeg f ≤ fourierWeightEq f (fdeg f) := by
  obtain ⟨S, hS, hne⟩ := exists_fourierQ_ne_zero_at_fdeg f
  have htop : ∀ U : Finset (Fin n), S.card < U.card → fourierQ f U = 0 := by
    intro U hU; exact fourierQ_eq_zero_of_fdeg_lt f U (by omega)
  have h1 := fourierQ_top_sq_ge f S htop hne
  rw [hS] at h1
  refine le_trans h1 ?_
  unfold fourierWeightEq
  exact Finset.single_le_sum (f := fun S => fourierQ f S ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper bound on the live-part probability under `R_p`: `piW ≤ [S ⊆ U] · p^{|S|}`. -/
theorem piW_const_le {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U S : Finset (Fin n)) :
    piW (fun _ => p) U S ≤ if S ⊆ U then p ^ S.card else 0 := by
  split_ifs with hSU
  · unfold piW
    calc
      ∏ i, (if i ∈ S then (if i ∈ U then p else 0) else (if i ∈ U then 1 - p else 1))
          ≤ ∏ i, (if i ∈ S then p else 1) := by
            apply Finset.prod_le_prod₀
            · intro i _; split_ifs <;> linarith
            · intro i _; split_ifs <;> linarith
      _ = p ^ S.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · obtain ⟨i, hiS, hiU⟩ := Finset.not_subset.mp hSU
    unfold piW
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hiU])]

/-- Binomial tail bound: `Pr_{ρ ~ R_p}[|U ∩ live(ρ)| = d] ≤ C(|U|, d) p^d`. -/
theorem restrProb_liveOn_eq_le {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) (d : Nat) :
    restrProb p (fun ρ => liveOn U ρ = d) ≤ (U.card.choose d : ℚ) * p ^ d := by
  rw [restrProb_eq_pwProb, ← sum_piW_filter (fun _ => p) U (fun m => m = d)]
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = d), piW (fun _ => p) U S
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = d),
            (if S ⊆ U then p ^ S.card else 0) :=
          Finset.sum_le_sum (fun S _ => piW_const_le hp0 hp1 U S)
    _ = ∑ S ∈ U.powersetCard d, p ^ d := by
          rw [← Finset.sum_filter]
          have hset : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = d)).filter
              (fun S => S ⊆ U) = U.powersetCard d := by
            ext S; simp [Finset.mem_powersetCard, and_comm]
          rw [hset]
          apply Finset.sum_congr rfl; intro S hS
          rw [(Finset.mem_powersetCard.mp hS).2]
    _ = (U.card.choose d : ℚ) * p ^ d := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Exact live-part probability under `R_p`: `piW = [S ⊆ U] · p^{|S|} (1 - p)^{|U| - |S|}`. -/
theorem piW_const_eq {n : Nat} (p : ℚ) (U S : Finset (Fin n)) :
    piW (fun _ => p) U S = if S ⊆ U then p ^ S.card * (1 - p) ^ (U.card - S.card) else 0 := by
  unfold piW
  split_ifs with hSU
  · have hf : ∀ i : Fin n,
        (if i ∈ S then (if i ∈ U then p else 0) else (if i ∈ U then 1 - p else 1)) =
          (if i ∈ S then p else 1) * (if i ∈ U \ S then 1 - p else 1) := by
      intro i
      by_cases hS : i ∈ S
      · simp [hS, hSU hS]
      · by_cases hU : i ∈ U <;> simp [hS, hU]
    rw [Finset.prod_congr rfl (fun i _ => hf i), Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const, Finset.card_sdiff_of_subset hSU]
  · obtain ⟨i, hiS, hiU⟩ := Finset.not_subset.mp hSU
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hiU])]

/-- **Exact binomial law of the live count:**
`Pr_{ρ ~ R_p}[|U ∩ live(ρ)| = d] = C(|U|, d) p^d (1 - p)^{|U| - d}`. -/
theorem restrProb_liveOn_eq_binom {n : Nat} (p : ℚ) (U : Finset (Fin n)) (d : Nat) :
    restrProb p (fun ρ => liveOn U ρ = d) =
      (U.card.choose d : ℚ) * (p ^ d * (1 - p) ^ (U.card - d)) := by
  rw [restrProb_eq_pwProb, ← sum_piW_filter (fun _ => p) U (fun m => m = d)]
  simp_rw [piW_const_eq]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = d)).filter
      (fun S => S ⊆ U) = U.powersetCard d := by
    ext S; simp [Finset.mem_powersetCard, and_comm]
  rw [hset, Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- **Tal's Fact 7 (binomial form):**
`𝔼_{ρ ~ R_p}[W^{= d}[f|ρ]] = ∑_U f̂(U)^2 · C(|U|, d) p^d (1 - p)^{|U| - d}`. -/
theorem tal_fact7_binom_bool {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) (d : Nat) :
    ∑ ρ : Restr n, restrWeight p ρ * fourierWeightEq (fun x => f (applyRestr ρ x)) d =
      ∑ U : Finset (Fin n), fourierQ f U ^ 2 *
        ((U.card.choose d : ℚ) * (p ^ d * (1 - p) ^ (U.card - d))) := by
  rw [tal_fact7_eq_bool]
  simp_rw [restrProb_liveOn_eq_binom]

/-- **Tal's Lemma 32 (core):** `Pr_{ρ ~ R_p}[deg(f|ρ) = d] ≤ 4^d · 𝔼_ρ[W^{= d}[f|ρ]]
≤ (4p)^d · Inf^d[f]`. -/
theorem tal_lem32_core {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) (d : Nat) :
    restrProb p (fun ρ => fdeg (fun x => f (applyRestr ρ x)) = d) ≤
      (4 * p) ^ d * infK f d := by
  have h1 : restrProb p (fun ρ => fdeg (fun x => f (applyRestr ρ x)) = d) ≤
      4 ^ d * ∑ ρ : Restr n, restrWeight p ρ *
        fourierWeightEq (fun x => f (applyRestr ρ x)) d := by
    unfold restrProb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro ρ _
    have hw := restrWeight_nonneg hp0 hp1 ρ
    have hW := fourierWeightEq_nonneg (fun x => f (applyRestr ρ x)) d
    split_ifs with h
    · have hg := fact9_weight_at_fdeg (fun x => f (applyRestr ρ x))
      rw [h] at hg
      have h4 : (4 : ℚ) ^ d * (1 / 4) ^ d = 1 := by rw [← mul_pow]; norm_num
      have h4' : (0 : ℚ) ≤ 4 ^ d := by positivity
      calc
        restrWeight p ρ = restrWeight p ρ * (4 ^ d * (1 / 4) ^ d) := by rw [h4, mul_one]
        _ ≤ restrWeight p ρ * (4 ^ d * fourierWeightEq (fun x => f (applyRestr ρ x)) d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg h4') hw
        _ = 4 ^ d * (restrWeight p ρ * fourierWeightEq (fun x => f (applyRestr ρ x)) d) := by
            ring
    · positivity
  have h2 : ∑ ρ : Restr n, restrWeight p ρ * fourierWeightEq (fun x => f (applyRestr ρ x)) d ≤
      p ^ d * infK f d := by
    rw [tal_fact7_eq_bool]
    unfold infK
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro U _
    have hb := restrProb_liveOn_eq_le hp0 hp1 U d
    have hsq := sq_nonneg (fourierQ f U)
    calc
      fourierQ f U ^ 2 * restrProb p (fun ρ => liveOn U ρ = d)
          ≤ fourierQ f U ^ 2 * ((U.card.choose d : ℚ) * p ^ d) :=
            mul_le_mul_of_nonneg_left hb hsq
      _ = p ^ d * ((U.card.choose d : ℚ) * fourierQ f U ^ 2) := by ring
  calc
    _ ≤ 4 ^ d * ∑ ρ : Restr n, restrWeight p ρ *
          fourierWeightEq (fun x => f (applyRestr ρ x)) d := h1
    _ ≤ 4 ^ d * (p ^ d * infK f d) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (4 * p) ^ d * infK f d := by rw [mul_pow]; ring

/-- **Tal's Lemma 32 (ESFT ⇒ SLTP, floor form):** if `W^{≥ d}[f] ≤ C (1/2)^{⌊d/T⌋}` for all
`d ≥ 1`, then `Pr_{ρ ~ R_p}[deg(f|ρ) = e] ≤ 2C (4p(2T - 1))^e` for every `e ≥ 1`. -/
theorem tal_lem32 {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (Fin n → Bool) → Bool)
    {C : ℚ} {T : Nat} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hW : ∀ d, 1 ≤ d → fourierWeightGe f d ≤ C * (1 / 2 : ℚ) ^ (d / T)) {e : Nat} (he : 1 ≤ e) :
    restrProb p (fun ρ => fdeg (fun x => f (applyRestr ρ x)) = e) ≤
      2 * C * (4 * p * (2 * (T : ℚ) - 1)) ^ e := by
  have h1 := tal_lem32_core hp0 hp1 f e
  have h2 := tal_lem29_floor f hC hT hW he
  calc
    _ ≤ (4 * p) ^ e * infK f e := h1
    _ ≤ (4 * p) ^ e * (2 * C * (2 * (T : ℚ) - 1) ^ e) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * C * (4 * p * (2 * (T : ℚ) - 1)) ^ e := by rw [mul_pow (4 * p)]; ring

/-- Level-`k` spectral norm `L_{1,k}[f] = ∑_{|S| = k} |f̂(S)|`. -/
def specNormLevel {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), |fourierQ f S|

/-- Star probabilities leaving exactly the coordinates in `T` live. -/
def liveSetPs {n : Nat} (T : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ T then 1 else 0

private theorem live_of_prodWeight_liveSetPs_ne_zero {n : Nat} (T : Finset (Fin n)) (ρ : Restr n)
    (h : prodWeight (liveSetPs T) ρ ≠ 0) (i : Fin n) : (ρ i = none ↔ i ∈ T) := by
  by_contra hi
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold liveSetPs
  cases hρ : ρ i <;> by_cases hiT : i ∈ T <;> simp_all [coordWeight]

private theorem piW_liveSetPs {n : Nat} (T U : Finset (Fin n)) :
    piW (liveSetPs T) U T = if T ⊆ U then 1 else 0 := by
  unfold piW liveSetPs
  split_ifs with h
  · apply Finset.prod_eq_one; intro i _
    by_cases hiT : i ∈ T
    · simp [hiT, h hiT]
    · by_cases hiU : i ∈ U <;> simp [hiT, hiU]
  · obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiT, hiU])

private theorem abs_le_two_pow_mul_sq {c : ℚ} {t : Nat} {z : ℤ} (h : c * (2 : ℚ) ^ t = z) :
    |c| ≤ (2 : ℚ) ^ t * c ^ 2 := by
  have h2 : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
  have hz : (|z| : ℚ) ≤ (z : ℚ) ^ 2 := by
    have : |z| ≤ z ^ 2 := by
      rcases eq_or_ne z 0 with h0 | h0
      · simp [h0]
      · have h1 : 1 ≤ |z| := Int.one_le_abs h0
        nlinarith [sq_abs z, abs_nonneg z]
    exact_mod_cast this
  have habs : |c| * (2 : ℚ) ^ t = |(z : ℚ)| := by
    rw [← h, abs_mul, abs_of_pos h2]
  have hsq : (2 : ℚ) ^ t * c ^ 2 * (2 : ℚ) ^ t = (z : ℚ) ^ 2 := by rw [← h]; ring
  have hcast : |(z : ℚ)| = ((|z| : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast] at habs
  nlinarith

/-- Derivative bound behind **Tal's Lemma 34**: `|f̂(T)| ≤ 2^{|T|} ∑_{U ⊇ T} f̂(U)^2`. -/
theorem abs_fourierQ_le_two_pow_mul {n : Nat} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n)) :
    |fourierQ f T| ≤
      (2 : ℚ) ^ T.card * ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => T ⊆ U),
        fourierQ f U ^ 2 := by
  have hps : ∀ i, 0 ≤ liveSetPs T i ∧ liveSetPs T i ≤ 1 := by
    intro i; unfold liveSetPs; split_ifs <;> norm_num
  have hmean := sum_prodWeight_fcoef_restr (liveSetPs T) (boolChi f) T
  have hprod : ∏ i ∈ T, liveSetPs T i = 1 :=
    Finset.prod_eq_one (fun i hi => by simp [liveSetPs, hi])
  rw [hprod, mul_one] at hmean
  have hsq := sum_prodWeight_fcoef_restr_sq (liveSetPs T) (boolChi f) T
  simp_rw [piW_liveSetPs] at hsq
  rw [fourierQ_eq_fcoef, ← hmean]
  have hpt : ∀ ρ : Restr n, |prodWeight (liveSetPs T) ρ *
      fcoef (fun x => boolChi f (applyRestr ρ x)) T| ≤
      (2 : ℚ) ^ T.card * (prodWeight (liveSetPs T) ρ *
        fcoef (fun x => boolChi f (applyRestr ρ x)) T ^ 2) := by
    intro ρ
    have hw := prodWeight_nonneg hps ρ
    rw [abs_mul, abs_of_nonneg hw]
    by_cases hw0 : prodWeight (liveSetPs T) ρ = 0
    · simp [hw0]
    · have hlive := live_of_prodWeight_liveSetPs_ne_zero T ρ hw0
      obtain ⟨z, hz⟩ := fcoef_mul_two_pow_card_int (fun x => boolChi f (applyRestr ρ x)) T
        (fun x => ⟨chiInt (f _), by unfold boolChi; rw [chi_eq_cast]⟩)
        (fun x y hxy => by
          unfold boolChi
          congr 2
          funext i
          unfold applyRestr
          by_cases hiT : i ∈ T
          · rw [(hlive i).mpr hiT]; simp [hxy i hiT]
          · cases hρ : ρ i with
            | none => exact absurd ((hlive i).mp hρ) hiT
            | some b => rfl)
      have := abs_le_two_pow_mul_sq hz
      calc
        prodWeight (liveSetPs T) ρ * |fcoef (fun x => boolChi f (applyRestr ρ x)) T|
            ≤ prodWeight (liveSetPs T) ρ *
                ((2 : ℚ) ^ T.card * fcoef (fun x => boolChi f (applyRestr ρ x)) T ^ 2) :=
              mul_le_mul_of_nonneg_left this hw
        _ = _ := by ring
  calc
    |∑ ρ : Restr n, prodWeight (liveSetPs T) ρ * fcoef (fun x => boolChi f (applyRestr ρ x)) T|
        ≤ ∑ ρ : Restr n, |prodWeight (liveSetPs T) ρ *
            fcoef (fun x => boolChi f (applyRestr ρ x)) T| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ : Restr n, (2 : ℚ) ^ T.card * (prodWeight (liveSetPs T) ρ *
            fcoef (fun x => boolChi f (applyRestr ρ x)) T ^ 2) :=
          Finset.sum_le_sum (fun ρ _ => hpt ρ)
    _ = (2 : ℚ) ^ T.card * ∑ U : Finset (Fin n), fcoef (boolChi f) U ^ 2 *
          (if T ⊆ U then 1 else 0) := by rw [← Finset.mul_sum, hsq]
    _ = _ := by
          congr 1
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro U _
          rw [fourierQ_eq_fcoef]
          split_ifs <;> ring

/-- **Tal's Lemma 34 (`InfK ⇒ L1`):** for Boolean `f`, `L_{1,k}[f] ≤ 2^k · Inf^k[f]`. -/
theorem tal_lem34 {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) :
    specNormLevel f k ≤ (2 : ℚ) ^ k * infK f k := by
  unfold specNormLevel
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), |fourierQ f S|
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
            (2 : ℚ) ^ k * ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U),
              fourierQ f U ^ 2 := by
          apply Finset.sum_le_sum; intro S hS
          have hk := (Finset.mem_filter.mp hS).2
          have := abs_fourierQ_le_two_pow_mul f S
          rwa [hk] at this
    _ = (2 : ℚ) ^ k * infK f k := by
          rw [← Finset.mul_sum]
          congr 1
          unfold infK
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun U => U.powersetCard k)]
          · apply Finset.sum_congr rfl; intro U _
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          · intro S U
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
              and_true]
            tauto

/-! ## Section 6: Correlation with symmetric functions (abstract form of Kumar's Theorem 50) -/

/-- **Plancherel for correlation:** `corr f g = ∑_S f̂(S) ĝ(S)`. -/
theorem corr_eq_sum_fourierQ_mul {n : Nat} (f g : (Fin n → Bool) → Bool) :
    corr f g = ∑ S : Finset (Fin n), fourierQ f S * fourierQ g S := by
  simp_rw [fourierQ_eq_fcoef]
  rw [sum_fcoef_mul]
  unfold corr cubeExp boolChi
  congr 1
  apply Finset.sum_congr rfl; intro x _
  rw [chi_xor]

/-- A Boolean function is symmetric if it is invariant under every permutation of coordinates. -/
def IsSymmetricFn {n : Nat} (g : (Fin n → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), g (x ∘ σ) = g x

/-- Precomposition with a permutation of coordinates, as an equivalence of the cube. -/
def cubePermEquiv {n : Nat} (σ : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Fourier coefficients of a symmetric function are permutation-invariant. -/
theorem fourierQ_map_perm {n : Nat} {g : (Fin n → Bool) → Bool} (hg : IsSymmetricFn g)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    fourierQ g (S.map σ.toEmbedding) = fourierQ g S := by
  rw [fourierQ_eq_fcoef, fourierQ_eq_fcoef]
  unfold fcoef cubeExp
  congr 1
  rw [← (cubePermEquiv σ).sum_comp (fun x => boolChi g x * chiS S x)]
  apply Finset.sum_congr rfl; intro x _
  have h1 : boolChi g (cubePermEquiv σ x) = boolChi g x := by
    unfold boolChi; simp only [cubePermEquiv, Equiv.coe_fn_mk]; rw [hg σ x]
  have h2 : chiS (S.map σ.toEmbedding) x = chiS S (cubePermEquiv σ x) := by
    unfold chiS
    rw [Finset.prod_map]
    rfl
  beta_reduce
  rw [h1, h2]

/-- Any two coordinate sets of equal size are related by a permutation. -/
theorem exists_perm_map_eq {n : Nat} {S T : Finset (Fin n)} (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  classical
  have h1 : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ T} := by simp [h]
  have h2 : Fintype.card {x // ¬ x ∈ S} = Fintype.card {x // ¬ x ∈ T} :=
    Fintype.card_compl_eq_card_compl _ _ h1
  let e := Fintype.equivOfCardEq h1
  let f := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e f, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    simp only [Equiv.toEmbedding_apply, Equiv.subtypeCongr, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (e ⟨a, ha⟩).2
  · rw [Finset.card_map, h]

/-- Symmetric functions have small coefficients: `ĝ(S)^2 · C(n, |S|) ≤ 1`. -/
theorem fourierQ_sq_mul_choose_le_one {n : Nat} {g : (Fin n → Bool) → Bool}
    (hg : IsSymmetricFn g) (S : Finset (Fin n)) :
    fourierQ g S ^ 2 * (n.choose S.card : ℚ) ≤ 1 := by
  have hall : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
      fourierQ g T ^ 2 = fourierQ g S ^ 2 := by
    intro T hT
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (Finset.mem_filter.mp hT).2.symm
    rw [← hσ, fourierQ_map_perm hg]
  have hsum := sum_filter_fourierQ_sq_le_one g (fun T : Finset (Fin n) => T.card = S.card)
  rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card)).card =
      n.choose S.card := by
    have := Finset.card_powersetCard S.card (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext T; simp [Finset.mem_powersetCard]
  rw [hcard] at hsum
  linarith

/-- `n^ℓ ≤ ℓ^ℓ · C(n, ℓ)` for `ℓ ≤ n`, i.e. `C(n, ℓ) ≥ (n/ℓ)^ℓ`. -/
theorem pow_le_pow_mul_choose {n ℓ : Nat} (h : ℓ ≤ n) :
    (n : ℚ) ^ ℓ ≤ (ℓ : ℚ) ^ ℓ * (n.choose ℓ : ℚ) := by
  have key : ∀ j, j ≤ ℓ →
      (n : ℚ) ^ j * (ℓ.descFactorial j : ℚ) ≤ (ℓ : ℚ) ^ j * (n.descFactorial j : ℚ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hjl : j < ℓ := by omega
        push_cast [Nat.cast_sub (show j ≤ ℓ by omega), Nat.cast_sub (show j ≤ n by omega)]
        have hfac : (n : ℚ) * ((ℓ : ℚ) - j) ≤ (ℓ : ℚ) * ((n : ℚ) - j) := by
          have : (ℓ : ℚ) ≤ n := by exact_mod_cast h
          have : (0 : ℚ) ≤ j := by positivity
          nlinarith
        have h0 : (0 : ℚ) ≤ (ℓ : ℚ) - j := by
          have : (j : ℚ) < ℓ := by exact_mod_cast hjl
          linarith
        have hA : (0 : ℚ) ≤ (n : ℚ) ^ j * (ℓ.descFactorial j : ℚ) := by positivity
        have hB : (0 : ℚ) ≤ (ℓ : ℚ) ^ j * (n.descFactorial j : ℚ) := by positivity
        calc
          (n : ℚ) ^ (j + 1) * (((ℓ : ℚ) - j) * (ℓ.descFactorial j : ℚ))
              = ((n : ℚ) * ((ℓ : ℚ) - j)) * ((n : ℚ) ^ j * (ℓ.descFactorial j : ℚ)) := by ring
          _ ≤ ((ℓ : ℚ) * ((n : ℚ) - j)) * ((ℓ : ℚ) ^ j * (n.descFactorial j : ℚ)) :=
              mul_le_mul hfac ih' hA (by nlinarith)
          _ = (ℓ : ℚ) ^ (j + 1) * (((n : ℚ) - j) * (n.descFactorial j : ℚ)) := by ring
  have hk := key ℓ le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hk
  push_cast at hk
  have hf : (0 : ℚ) < (ℓ.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos ℓ
  nlinarith

private theorem nat_le_two_pow_pred (ℓ : Nat) : (ℓ : ℚ) ≤ 2 ^ (ℓ - 1) := by
  have : ℓ ≤ 2 ^ (ℓ - 1) := by
    induction ℓ with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
            simp only [Nat.add_sub_cancel] at ih ⊢
            rw [pow_succ]; omega
  exact_mod_cast this

/-- Per-level bound for symmetric `g` in squared `ℚ` form: if `1 ≤ |S| ≤ L`, `8K²L ≤ n`, and
`K² ≤ δ² n`, then `(K^{|S|} ĝ(S))^2 ≤ (δ (1/2)^{|S| - 1})^2`. -/
theorem symm_level_sq_le {n L : Nat} {g : (Fin n → Bool) → Bool} (hg : IsSymmetricFn g)
    {K δ : ℚ} (hn : 8 * K ^ 2 * (L : ℚ) ≤ n) (hδ : K ^ 2 ≤ δ ^ 2 * n)
    (S : Finset (Fin n)) (h1 : 1 ≤ S.card) (hL : S.card ≤ L) :
    (K ^ S.card * fourierQ g S) ^ 2 ≤ (δ * (1 / 2 : ℚ) ^ (S.card - 1)) ^ 2 := by
  set ℓ := S.card with hℓ
  have hℓn : ℓ ≤ n := by simpa [hℓ] using Finset.card_le_univ S
  have hnpos : (0 : ℚ) < n := by have : 1 ≤ n := by omega
                                 exact_mod_cast this
  have hC : 0 < (n.choose ℓ : ℚ) := by exact_mod_cast Nat.choose_pos hℓn
  have hsym := fourierQ_sq_mul_choose_le_one hg S
  have hg2 : fourierQ g S ^ 2 ≤ 1 / (n.choose ℓ : ℚ) := by
    rw [le_div_iff₀ hC]; exact hsym
  have hbin := pow_le_pow_mul_choose hℓn
  have hinv : 1 / (n.choose ℓ : ℚ) ≤ (ℓ : ℚ) ^ ℓ / (n : ℚ) ^ ℓ := by
    rw [div_le_div_iff₀ hC (by positivity)]; linarith
  have hℓL : (ℓ : ℚ) ≤ L := by exact_mod_cast hL
  have hpowℓ : (ℓ : ℚ) ^ ℓ ≤ (ℓ : ℚ) * (L : ℚ) ^ (ℓ - 1) := by
    have : (ℓ : ℚ) ^ (ℓ - 1) ≤ (L : ℚ) ^ (ℓ - 1) := pow_le_pow_left₀ (by positivity) hℓL _
    calc
      (ℓ : ℚ) ^ ℓ = (ℓ : ℚ) * (ℓ : ℚ) ^ (ℓ - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ (ℓ : ℚ) * (L : ℚ) ^ (ℓ - 1) := mul_le_mul_of_nonneg_left this (by positivity)
  have hratio : K ^ 2 * (L : ℚ) / n ≤ 1 / 8 := by
    rw [div_le_iff₀ hnpos]; linarith
  have hr0 : 0 ≤ K ^ 2 * (L : ℚ) / n := by positivity
  calc
    (K ^ ℓ * fourierQ g S) ^ 2 = (K ^ 2) ^ ℓ * fourierQ g S ^ 2 := by rw [mul_pow, ← pow_mul,
        ← pow_mul, mul_comm ℓ 2]
    _ ≤ (K ^ 2) ^ ℓ * ((ℓ : ℚ) ^ ℓ / (n : ℚ) ^ ℓ) :=
        mul_le_mul_of_nonneg_left (le_trans hg2 hinv) (by positivity)
    _ ≤ (K ^ 2) ^ ℓ * ((ℓ : ℚ) * (L : ℚ) ^ (ℓ - 1) / (n : ℚ) ^ ℓ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hpowℓ (by positivity)
    _ = (K ^ 2 / n) * (ℓ : ℚ) * (K ^ 2 * (L : ℚ) / n) ^ (ℓ - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        rw [div_pow, mul_pow, pow_succ, pow_succ]
        field_simp
        ring
    _ ≤ (K ^ 2 / n) * (ℓ : ℚ) * (1 / 8 : ℚ) ^ (ℓ - 1) := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hratio _) (by positivity)
    _ ≤ (K ^ 2 / n) * (1 / 4 : ℚ) ^ (ℓ - 1) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 := nat_le_two_pow_pred ℓ
        calc
          (ℓ : ℚ) * (1 / 8 : ℚ) ^ (ℓ - 1) ≤ 2 ^ (ℓ - 1) * (1 / 8 : ℚ) ^ (ℓ - 1) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (1 / 4 : ℚ) ^ (ℓ - 1) := by rw [← mul_pow]; norm_num
    _ ≤ δ ^ 2 * (1 / 4 : ℚ) ^ (ℓ - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ hnpos]; exact hδ
    _ = (δ * (1 / 2 : ℚ) ^ (ℓ - 1)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (ℓ - 1) 2, pow_mul]; norm_num

/-- **Kumar's Theorem 50 (abstract pure-`ℚ` form).** Let `g` be symmetric and `f` Boolean. Suppose
for a cutoff `L ≥ 1` and parameters `B, δ, η ≥ 0`, `K > 0`:
`L_{1,ℓ}[f] ≤ B K^ℓ` for `1 ≤ ℓ < L`, `W^{≥ L}[f] ≤ η^2`, `8 K^2 L ≤ n`, and `K^2 ≤ δ^2 n`
(i.e. `δ ≥ K/√n`). Then `|corr(f, g)| ≤ |ĝ(∅)| + 2Bδ + η`. -/
theorem corr_symmetric_le {n L : Nat} (f g : (Fin n → Bool) → Bool) (hg : IsSymmetricFn g)
    {B K δ η : ℚ} (hB : 0 ≤ B) (hK : 0 < K) (hδ0 : 0 ≤ δ) (hη : 0 ≤ η)
    (hL1 : ∀ ℓ, 1 ≤ ℓ → ℓ < L → specNormLevel f ℓ ≤ B * K ^ ℓ)
    (hW : fourierWeightGe f L ≤ η ^ 2) (hn : 8 * K ^ 2 * (L : ℚ) ≤ n)
    (hδ : K ^ 2 ≤ δ ^ 2 * n) :
    |corr f g| ≤ |fourierQ g ∅| + 2 * B * δ + η := by
  rw [corr_eq_sum_fourierQ_mul]
  set h : Finset (Fin n) → ℚ := fun S => fourierQ f S * fourierQ g S with hh
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => L ≤ S.card)]
  set top := Finset.univ.filter (fun S : Finset (Fin n) => L ≤ S.card) with htopdef
  set low := Finset.univ.filter (fun S : Finset (Fin n) => ¬ L ≤ S.card) with hlowdef
  have htop : |∑ S ∈ top, fourierQ f S * fourierQ g S| ≤ η := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq top (fourierQ f) (fourierQ g)
    have hg1 := sum_filter_fourierQ_sq_le_one g (fun S : Finset (Fin n) => L ≤ S.card)
    have hf1 : ∑ S ∈ top, fourierQ f S ^ 2 ≤ η ^ 2 := hW
    have hsq : (∑ S ∈ top, fourierQ f S * fourierQ g S) ^ 2 ≤ η ^ 2 :=
      calc
        _ ≤ _ := hcs
        _ ≤ η ^ 2 * 1 := mul_le_mul hf1 hg1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            (sq_nonneg η)
        _ = η ^ 2 := mul_one _
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hη] at this
  rw [← Finset.sum_filter_add_sum_filter_not low (fun S : Finset (Fin n) => S = ∅) h]
  set M0 := low.filter (fun S : Finset (Fin n) => S = ∅) with hM0
  set M := low.filter (fun S : Finset (Fin n) => ¬ S = ∅) with hM
  have hempty : |∑ S ∈ M0, h S| ≤ |fourierQ g ∅| := by
    have hsub : M0 ⊆ {∅} := by
      intro S hS; simp only [hM0, Finset.mem_filter] at hS; simp [hS.2]
    calc
      |∑ S ∈ M0, h S| ≤ ∑ S ∈ M0, |h S| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ ({∅} : Finset (Finset (Fin n))), |h S| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = |fourierQ f ∅| * |fourierQ g ∅| := by rw [Finset.sum_singleton, hh, abs_mul]
      _ ≤ 1 * |fourierQ g ∅| :=
          mul_le_mul_of_nonneg_right (abs_corr_le_one f (parityOn ∅)) (abs_nonneg _)
      _ = |fourierQ g ∅| := one_mul _
  have hmemM : ∀ S ∈ M, 1 ≤ S.card ∧ S.card < L := by
    intro S hS
    simp only [hM, hlowdef, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS.2), by omega⟩
  set c : Nat → ℚ := fun ℓ => δ * (1 / 2 : ℚ) ^ (ℓ - 1) / K ^ ℓ with hc
  have hgS : ∀ S ∈ M, |fourierQ g S| ≤ c S.card := by
    intro S hS
    obtain ⟨h1, h2⟩ := hmemM S hS
    have hsq := symm_level_sq_le hg hn hδ S h1 h2.le
    have habs := sq_le_sq.mp hsq
    have hKp : (0 : ℚ) < K ^ S.card := pow_pos hK _
    rw [abs_mul, abs_of_pos hKp, abs_of_nonneg (mul_nonneg hδ0 (by positivity))] at habs
    rw [hc, le_div_iff₀ hKp]
    linarith
  have hmid : |∑ S ∈ M, h S| ≤ 2 * B * δ := by
    have hgeo : ∑ ℓ ∈ Finset.Ico 1 L, (1 / 2 : ℚ) ^ (ℓ - 1) ≤ 2 := by
      have hI := sum_Icc_pow_le_two_mul (α := (1 / 2 : ℚ)) (by norm_num) (by norm_num) 1 L
      have hsub : ∑ ℓ ∈ Finset.Ico 1 L, (1 / 2 : ℚ) ^ ℓ ≤ ∑ ℓ ∈ Finset.Icc 1 L, (1 / 2 : ℚ) ^ ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
          (fun _ _ _ => by positivity)
      have heq : ∑ ℓ ∈ Finset.Ico 1 L, (1 / 2 : ℚ) ^ (ℓ - 1) =
          2 * ∑ ℓ ∈ Finset.Ico 1 L, (1 / 2 : ℚ) ^ ℓ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ hℓ
        have hℓ1 : ℓ = (ℓ - 1) + 1 := by have := (Finset.mem_Ico.mp hℓ).1; omega
        conv_rhs => rw [hℓ1]
        rw [pow_succ]; ring
      rw [heq]; linarith
    calc
      |∑ S ∈ M, h S| ≤ ∑ S ∈ M, |h S| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ M, |fourierQ f S| * c S.card := by
          apply Finset.sum_le_sum; intro S hS
          rw [hh, abs_mul]
          exact mul_le_mul_of_nonneg_left (hgS S hS) (abs_nonneg _)
      _ = ∑ ℓ ∈ Finset.Ico 1 L, ∑ S ∈ M.filter (fun S => S.card = ℓ), |fourierQ f S| * c S.card :=
          (Finset.sum_fiberwise_of_maps_to (fun S hS => by
            have := hmemM S hS; rw [Finset.mem_Ico]; omega) _).symm
      _ = ∑ ℓ ∈ Finset.Ico 1 L, c ℓ * specNormLevel f ℓ := by
          apply Finset.sum_congr rfl; intro ℓ hℓ
          have hℓ' := Finset.mem_Ico.mp hℓ
          have hfil : M.filter (fun S => S.card = ℓ) =
              Finset.univ.filter (fun S : Finset (Fin n) => S.card = ℓ) := by
            ext S
            simp only [hM, hlowdef, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, hS⟩; exact hS
            · intro hS
              refine ⟨⟨by omega, ?_⟩, hS⟩
              intro h0; rw [h0, Finset.card_empty] at hS; omega
          rw [hfil, specNormLevel, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S hS
          rw [(Finset.mem_filter.mp hS).2]; ring
      _ ≤ ∑ ℓ ∈ Finset.Ico 1 L, B * δ * (1 / 2 : ℚ) ^ (ℓ - 1) := by
          apply Finset.sum_le_sum; intro ℓ hℓ
          have hℓ' := Finset.mem_Ico.mp hℓ
          have hc0 : 0 ≤ c ℓ := by
            rw [hc]; exact div_nonneg (mul_nonneg hδ0 (by positivity)) (by positivity)
          have hKp : (0 : ℚ) < K ^ ℓ := pow_pos hK _
          calc
            c ℓ * specNormLevel f ℓ ≤ c ℓ * (B * K ^ ℓ) :=
                mul_le_mul_of_nonneg_left (hL1 ℓ hℓ'.1 hℓ'.2) hc0
            _ = B * δ * (1 / 2 : ℚ) ^ (ℓ - 1) := by
                rw [hc]; field_simp
      _ = B * δ * ∑ ℓ ∈ Finset.Ico 1 L, (1 / 2 : ℚ) ^ (ℓ - 1) := by rw [Finset.mul_sum]
      _ ≤ B * δ * 2 := mul_le_mul_of_nonneg_left hgeo (mul_nonneg hB hδ0)
      _ = 2 * B * δ := by ring
  calc
    |∑ S ∈ top, fourierQ f S * fourierQ g S + (∑ S ∈ M0, h S + ∑ S ∈ M, h S)|
        ≤ |∑ S ∈ top, fourierQ f S * fourierQ g S| + (|∑ S ∈ M0, h S| + |∑ S ∈ M, h S|) :=
          le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ η + (|fourierQ g ∅| + 2 * B * δ) := add_le_add htop (add_le_add hempty hmid)
    _ = |fourierQ g ∅| + 2 * B * δ + η := by ring

end PNP.Kumar23FourierTailBase
