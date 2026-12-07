/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GR00SmolenskyTailAndExponentialLBCore
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.CharP.Lemmas

/-!
# Ben-Or Interpolation Sharpness Contrast and Executable Witnesses

This module proves that fixed finite-field cardinality is strictly necessary for the
Grigoriev–Razborov (2000) exponential non-homogeneous depth-3 `ΣΠΣ` lower bound
(`doi:10.1007/s002009900021`; *39th IEEE FOCS*, 1998, `doi:10.1109/sfcs.1998.743456`),
by formalizing Michael Ben-Or's `O(n²)` non-homogeneous `ΣΠΣ` interpolation upper bound for
all elementary symmetric polynomials `ESym_d` over any field with `|𝔽| > n`, contrasting it
directly with the `2^{Ω(n)}` exponential lower bound for the exact same polynomial family
`ESym_{2^k}` over `ZMod 2`, and providing concrete `decide`-verified witnesses.

## Main Results

1. **Ben-Or Interpolation Upper Bound (`gr00_ben_or_esym_poly_depth3_large_field`):**
   Over any field `K` possessing `n + 1` distinct elements `α : Fin (n + 1) → K`, every
   elementary symmetric polynomial `esym n d` (`d ≤ n`) is computed identically by an explicit
   non-homogeneous depth-3 `ΣΠΣ` circuit (`benOrCircuit n d α`) of top fan-in `n + 1` and
   `n * (n + 1)` affine linear factors (`O(n²)` total size). Instantiated concretely over `ℚ`
   (`gr00_ben_or_esym_rat`) and over every large prime field `ZMod p` with `n < p`
   (`gr00_ben_or_esym_zmod_large_prime`).
2. **Exact Same-Family Sharpness Dichotomy (`gr00_ben_or_large_field_contrast`):**
   Proves via the Frobenius identity `(1 + X)^{2^k} = 1 + X^{2^k}` in `(ZMod 2)[X]` that
   `esym (2^(k + 1) - 1) (2^k) = weightThreshold 2 (2^(k + 1) - 1)` on `Fin (2^(k + 1) - 1) → ZMod 2`.
   Hence the *exact same* polynomial family `esym n d` has top fan-in `n + 1` over every prime
   field `ZMod p` with `p > n` (and over `ℚ`), yet requires top fan-in at least `2 ^ (n / 80)`
   over `ZMod 2` for `n = 2^(k + 1) - 1` (`k ≥ 9`).
3. **Executable `decide`-Verified Witnesses:**
   - Rank-`2` product over `ZMod 2` (`n = 3`) achieving exact support `2 = 2 ^ (3 - 2)`
     (`gr00_witness_f2_rank2_support_exact`);
   - Rank-`2` product over `ZMod 3` (`n = 3`) achieving exact support `12 = (3 - 1)^2 * 3^(3 - 2)`
     (`gr00_witness_f3_rank2_support_exact`);
   - Concrete 4-term Ben-Or `Depth3Circuit 5 3` over `ZMod 5` computing `esym 3 2` identically on
     all `125` inputs (`gr00_witness_ben_or_zmod5_esym2`);
   - Concrete 2-term `Depth3Circuit 3 3` over `ZMod 3` computing 3-bit parity on `{0, 1}^3` while
     its rank-`3` factor `∏ (x_i + 1)` never vanishes on `{0, 1}^3`
     (`gr00_witness_f3_parity_subcube_size2`); and
   - Top fan-in `1` `Depth3Circuit 2 n` computing `n`-variable parity over `ZMod 2`
     (`gr00_witness_f2_parity_topFanIn_one`).
-/

namespace PNP.GR00BenOrSharpnessAndWitnessTheorem

open scoped BigOperators Polynomial
open PNP.GR00Depth3RankSupportAndDegreeCore
open PNP.GR00SmolenskyTailAndExponentialLBCore

/-! ## Section 1: Elementary Symmetric Polynomials and Ben-Or's Interpolation Theorem -/

/-- The `d`-th elementary symmetric polynomial `ESym_d(x_0, ..., x_{n-1}) = ∑_{|S|=d} ∏_{i ∈ S} x_i`
over any commutative ring `K`. -/
def esym {K : Type*} [CommRing K] (n d : ℕ) (x : Fin n → K) : K :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ S, x i

/-- `esym n 0 x = 1` for every `n` and `x`. -/
theorem esym_zero {K : Type*} [CommRing K] (n : ℕ) (x : Fin n → K) :
    esym n 0 x = 1 := by
  simp [esym]

/-- `esym n d x = 0` whenever `n < d`. -/
theorem esym_eq_zero_of_gt {K : Type*} [CommRing K] {n d : ℕ} (h : n < d) (x : Fin n → K) :
    esym n d x = 0 := by
  unfold esym
  have hempty : (Finset.univ : Finset (Fin n)).powersetCard d = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa [Fintype.card_fin] using h
  rw [hempty, Finset.sum_empty]

/-- Pascal recurrence for elementary symmetric polynomials under `Fin.snoc`:
`esym (n + 1) (d + 1) (Fin.snoc x a) = esym n (d + 1) x + a * esym n d x`. -/
theorem esym_succ_snoc {K : Type*} [CommRing K] (n d : ℕ) (x : Fin n → K) (a : K) :
    esym (n + 1) (d + 1) (Fin.snoc x a) = esym n (d + 1) x + a * esym n d x := by
  classical
  unfold esym
  let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard (d + 1)
  let P_out := P.filter (fun S => Fin.last n ∉ S)
  let P_in := P.filter (fun S => Fin.last n ∈ S)
  have hpart :
      ∑ S ∈ P, ∏ i ∈ S, Fin.snoc x a i =
        (∑ S ∈ P_out, ∏ i ∈ S, Fin.snoc x a i) +
          ∑ S ∈ P_in, ∏ i ∈ S, Fin.snoc x a i := by
    have hdisj : Disjoint P_out P_in := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : P_out ∪ P_in = P := by
      ext S
      simp only [P_out, P_in, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.sum_union hdisj]
  rw [hpart]
  have hout :
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d + 1), ∏ i ∈ T, x i =
        ∑ S ∈ P_out, ∏ i ∈ S, Fin.snoc x a i := by
    refine Finset.sum_bij (fun T _ => T.image Fin.castSucc) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [P_out, P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hT ⊢
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
        exact hT
      · simp only [Finset.mem_image, not_exists, not_and]
        intro i _
        exact Fin.castSucc_ne_last i
    · intro T₁ _ T₂ _ hEq
      ext i
      have := Finset.ext_iff.mp hEq i.castSucc
      simpa [Finset.mem_image, Fin.castSucc_inj] using this
    · intro S hS
      simp only [P_out, P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS
      let T : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ S)
      have himg : T.image Fin.castSucc = S := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hS.2,
            iff_false, not_exists, not_and]
          intro i _
          exact Fin.castSucc_ne_last i
        · simp [T, Fin.castSucc_inj]
      refine ⟨T, ?_, himg⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [← Finset.card_image_of_injective T (Fin.castSucc_injective n), himg]
      exact hS.1
    · intro T _
      rw [Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Fin.snoc_castSucc]
  have hin :
      a * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ i ∈ T, x i =
        ∑ S ∈ P_in, ∏ i ∈ S, Fin.snoc x a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun T _ => insert (Fin.last n) (T.image Fin.castSucc)) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [P_in, P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_insert, true_or, and_true] at hT ⊢
      have hnotmem : Fin.last n ∉ T.image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (Fin.castSucc_injective n), hT]
    · intro T₁ _ T₂ _ hEq
      ext i
      have := Finset.ext_iff.mp hEq i.castSucc
      simpa [Finset.mem_insert, Finset.mem_image, Fin.castSucc_ne_last, Fin.castSucc_inj] using this
    · intro S hS
      simp only [P_in, P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hS
      let T : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ S)
      have hnotmem : Fin.last n ∉ T.image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      have himg : insert (Fin.last n) (T.image Fin.castSucc) = S := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [hS.2]
        · simp [T, Fin.castSucc_ne_last, Fin.castSucc_inj]
      refine ⟨T, ?_, himg⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hcard : (insert (Fin.last n) (T.image Fin.castSucc)).card = d + 1 := by
        rw [himg]; exact hS.1
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective T (Fin.castSucc_injective n)] at hcard
      omega
    · intro T _
      have hnotmem : Fin.last n ∉ T.image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro i _; exact Fin.castSucc_ne_last i
      rw [Finset.prod_insert hnotmem, Fin.snoc_last,
        Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Fin.snoc_castSucc]
  rw [← hout, ← hin]

/-- Univariate generating polynomial identity for elementary symmetric polynomials:
`∏ j : Fin n, (X + C (x j)) = ∑ d ∈ Finset.range (n + 1), C (esym n d x) * X ^ (n - d)`. -/
theorem prod_X_add_C_eq_sum_esym {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (x : Fin n → K),
      ∏ j : Fin n, (Polynomial.X + Polynomial.C (x j)) =
        ∑ d ∈ Finset.range (n + 1), Polynomial.C (esym n d x) * Polynomial.X ^ (n - d)
  | 0, x => by simp [esym_zero]
  | n + 1, x => by
    let x' : Fin n → K := fun i => x i.castSucc
    let a : K := x (Fin.last n)
    have hsnoc : Fin.snoc x' a = x := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [a]
      · simp [x']
    rw [Fin.prod_univ_castSucc, prod_X_add_C_eq_sum_esym n x']
    change (∑ d ∈ Finset.range (n + 1), Polynomial.C (esym n d x') * Polynomial.X ^ (n - d)) *
        (Polynomial.X + Polynomial.C a) =
      ∑ d ∈ Finset.range (n + 2), Polynomial.C (esym (n + 1) d x) * Polynomial.X ^ (n + 1 - d)
    rw [mul_add, Finset.sum_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : Polynomial.C (esym (n + 1) 0 x) * Polynomial.X ^ (n + 1 - 0) =
        Polynomial.C (esym n 0 x') * Polynomial.X ^ n * Polynomial.X := by
      simp [esym_zero, pow_succ]
    rw [Finset.sum_range_succ' (f := fun d => Polynomial.C (esym n d x') * Polynomial.X ^ (n - d) *
      Polynomial.X)]
    rw [Finset.sum_range_succ (f := fun d => Polynomial.C (esym n d x') * Polynomial.X ^ (n - d) *
      Polynomial.C a)]
    have hlast :
        Polynomial.C (esym n n x') * Polynomial.X ^ (n - n) * Polynomial.C a =
          Polynomial.C (esym (n + 1) (n + 1) x) * Polynomial.X ^ (n + 1 - (n + 1)) := by
      rw [← hsnoc, esym_succ_snoc, esym_eq_zero_of_gt (Nat.lt_succ_self n), zero_add]
      simp [map_mul, mul_comm]
    rw [Finset.sum_range_succ (f := fun k =>
      Polynomial.C (esym (n + 1) (k + 1) x) * Polynomial.X ^ (n + 1 - (k + 1)))]
    have hmid :
        (∑ k ∈ Finset.range n,
          Polynomial.C (esym n (k + 1) x') * Polynomial.X ^ (n - (k + 1)) * Polynomial.X) +
        (∑ k ∈ Finset.range n,
          Polynomial.C (esym n k x') * Polynomial.X ^ (n - k) * Polynomial.C a) =
        ∑ k ∈ Finset.range n,
          Polynomial.C (esym (n + 1) (k + 1) x) * Polynomial.X ^ (n + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [← hsnoc, esym_succ_snoc, map_add, map_mul, add_mul]
      have hexp1 : n + 1 - (k + 1) = n - k := by omega
      have hexp2 : n - (k + 1) + 1 = n - k := by omega
      rw [hexp1, mul_assoc, ← pow_succ, hexp2]
      ring
    calc
      (∑ k ∈ Finset.range n,
          Polynomial.C (esym n (k + 1) x') * Polynomial.X ^ (n - (k + 1)) * Polynomial.X) +
        Polynomial.C (esym n 0 x') * Polynomial.X ^ (n - 0) * Polynomial.X +
        ((∑ k ∈ Finset.range n,
          Polynomial.C (esym n k x') * Polynomial.X ^ (n - k) * Polynomial.C a) +
        Polynomial.C (esym n n x') * Polynomial.X ^ (n - n) * Polynomial.C a)
        = ((∑ k ∈ Finset.range n,
            Polynomial.C (esym n (k + 1) x') * Polynomial.X ^ (n - (k + 1)) * Polynomial.X) +
          (∑ k ∈ Finset.range n,
            Polynomial.C (esym n k x') * Polynomial.X ^ (n - k) * Polynomial.C a)) +
          Polynomial.C (esym n n x') * Polynomial.X ^ (n - n) * Polynomial.C a +
          Polynomial.C (esym n 0 x') * Polynomial.X ^ n * Polynomial.X := by
            simp only [Nat.sub_zero]; ring
      _ = (∑ k ∈ Finset.range n,
            Polynomial.C (esym (n + 1) (k + 1) x) * Polynomial.X ^ (n + 1 - (k + 1))) +
          Polynomial.C (esym (n + 1) (n + 1) x) * Polynomial.X ^ (n + 1 - (n + 1)) +
          Polynomial.C (esym (n + 1) 0 x) * Polynomial.X ^ (n + 1 - 0) := by
            rw [hmid, hlast, h0]

/-- Extracting the `(n - d)`-th coefficient of `∏ j, (X + C (x j))` recovers `esym n d x`. -/
theorem coeff_prod_X_add_C {K : Type*} [CommRing K] {n d : ℕ} (hd : d ≤ n) (x : Fin n → K) :
    (∏ j : Fin n, (Polynomial.X + Polynomial.C (x j))).coeff (n - d) = esym n d x := by
  rw [prod_X_add_C_eq_sum_esym, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single d]
  · simp [Polynomial.coeff_C_mul]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have hneq : n - k ≠ n - d := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hneq]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- The univariate polynomial `∏ j : Fin n, (X + C (x j))` has degree strictly less than `n + 1`. -/
theorem degree_prod_X_add_C_lt {K : Type*} [CommRing K] [Nontrivial K] (n : ℕ) (x : Fin n → K) :
    (∏ j : Fin n, (Polynomial.X + Polynomial.C (x j))).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have hle : (∏ j : Fin n, (Polynomial.X + Polynomial.C (x j))).degree ≤ (n : WithBot ℕ) := by
    refine le_trans (Polynomial.degree_prod_le _ _) ?_
    have hfac : ∀ j : Fin n, (Polynomial.X + Polynomial.C (x j)).degree ≤ (1 : WithBot ℕ) := by
      intro j
      refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.degree_X]
      · exact le_trans Polynomial.degree_C_le (by exact_mod_cast Nat.zero_le 1)
    have hsum : ∑ j : Fin n, (Polynomial.X + Polynomial.C (x j)).degree ≤
        ∑ _j : Fin n, (1 : WithBot ℕ) :=
      Finset.sum_le_sum (fun j _ => hfac j)
    exact le_trans hsum (by simp)
  exact lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self n)

/-- An affine linear form over an arbitrary commutative ring `K` in `n` variables. -/
structure FieldAffineForm (K : Type*) [CommRing K] (n : ℕ) where
  coeff : Fin n → K
  const : K

/-- Evaluates a `FieldAffineForm` at `x : Fin n → K`. -/
def FieldAffineForm.eval {K : Type*} [CommRing K] {n : ℕ}
    (L : FieldAffineForm K n) (x : Fin n → K) : K :=
  (∑ i : Fin n, L.coeff i * x i) + L.const

/-- A product gate (`Π`-gate) over an arbitrary commutative ring `K`. -/
structure FieldProductGate (K : Type*) [CommRing K] (n : ℕ) where
  scale : K
  factors : List (FieldAffineForm K n)

/-- Evaluates a `FieldProductGate` at `x : Fin n → K`. -/
def FieldProductGate.eval {K : Type*} [CommRing K] {n : ℕ}
    (G : FieldProductGate K n) (x : Fin n → K) : K :=
  G.scale * (G.factors.map (fun L => L.eval x)).prod

/-- An unrestricted (non-homogeneous) depth-3 `ΣΠΣ` arithmetic circuit over a ring `K`. -/
structure FieldDepth3Circuit (K : Type*) [CommRing K] (n : ℕ) where
  terms : List (FieldProductGate K n)

/-- Top fan-in of a `FieldDepth3Circuit`. -/
def FieldDepth3Circuit.topFanIn {K : Type*} [CommRing K] {n : ℕ}
    (C : FieldDepth3Circuit K n) : ℕ :=
  C.terms.length

/-- Total number of affine linear factor occurrences in a `FieldDepth3Circuit`. -/
def FieldDepth3Circuit.totalFactors {K : Type*} [CommRing K] {n : ℕ}
    (C : FieldDepth3Circuit K n) : ℕ :=
  (C.terms.map (fun G => G.factors.length)).sum

/-- Evaluates a `FieldDepth3Circuit` at `x : Fin n → K`. -/
def FieldDepth3Circuit.eval {K : Type*} [CommRing K] {n : ℕ}
    (C : FieldDepth3Circuit K n) (x : Fin n → K) : K :=
  (C.terms.map (fun G => G.eval x)).sum

/-- Ben-Or's explicit `(n + 1)`-term non-homogeneous depth-3 `ΣΠΣ` circuit computing `esym n d`
over any field `K` with `n + 1` distinct evaluation nodes `α : Fin (n + 1) → K`:
`∑ i : Fin (n + 1), c_{d, i} * ∏ j : Fin n, (x j + α i)`. -/
noncomputable def benOrCircuit {K : Type*} [Field K] [DecidableEq K]
    (n d : ℕ) (α : Fin (n + 1) → K) : FieldDepth3Circuit K n where
  terms := (List.finRange (n + 1)).map (fun i =>
    { scale := (Lagrange.basis Finset.univ α i).coeff (n - d)
      factors := (List.finRange n).map (fun j =>
        { coeff := fun k => if k = j then 1 else 0
          const := α i }) })

/-- Top fan-in of `benOrCircuit n d α` is exactly `n + 1`. -/
theorem benOrCircuit_topFanIn {K : Type*} [Field K] [DecidableEq K]
    (n d : ℕ) (α : Fin (n + 1) → K) :
    (benOrCircuit n d α).topFanIn = n + 1 := by
  simp [benOrCircuit, FieldDepth3Circuit.topFanIn]

/-- Total number of affine linear factors in `benOrCircuit n d α` is `n * (n + 1)`. -/
theorem benOrCircuit_totalFactors {K : Type*} [Field K] [DecidableEq K]
    (n d : ℕ) (α : Fin (n + 1) → K) :
    (benOrCircuit n d α).totalFactors = n * (n + 1) := by
  simp [benOrCircuit, FieldDepth3Circuit.totalFactors, List.map_map, Function.comp_def,
    mul_comm]

/-- **Ben-Or's Interpolation Theorem (General Large Field `K`):**
Over any field `K` with `n + 1` distinct elements `α : Fin (n + 1) → K`, the explicit
non-homogeneous depth-3 `ΣΠΣ` circuit `benOrCircuit n d α` of top fan-in `n + 1` and
`n * (n + 1)` linear factors computes `esym n d` identically for every `d ≤ n`. -/
theorem gr00_ben_or_esym_poly_depth3_large_field {K : Type*} [Field K] [DecidableEq K]
    {n d : ℕ} (hd : d ≤ n) (α : Fin (n + 1) → K) (hα : Function.Injective α) :
    (benOrCircuit n d α).topFanIn = n + 1 ∧
    (benOrCircuit n d α).totalFactors = n * (n + 1) ∧
    ∀ x : Fin n → K, (benOrCircuit n d α).eval x = esym n d x := by
  refine ⟨benOrCircuit_topFanIn n d α, benOrCircuit_totalFactors n d α, fun x => ?_⟩
  let f : Polynomial K := ∏ j : Fin n, (Polynomial.X + Polynomial.C (x j))
  have hdeg : f.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    simpa [Fintype.card_fin] using degree_prod_X_add_C_lt n x
  have hinj : Set.InjOn α (Finset.univ : Finset (Fin (n + 1))) := fun _ _ _ _ h => hα h
  have hinterp : f = Lagrange.interpolate Finset.univ α (fun i => f.eval (α i)) :=
    Lagrange.eq_interpolate hinj hdeg
  have hcoeff : f.coeff (n - d) =
      ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ α i).coeff (n - d) * f.eval (α i) := by
    conv_lhs => rw [hinterp]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.coeff_C_mul, mul_comm]
  have hfeval : ∀ i : Fin (n + 1), f.eval (α i) = ∏ j : Fin n, (x j + α i) := by
    intro i
    unfold f
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [add_comm]
  have heval_circuit :
      (benOrCircuit n d α).eval x =
        ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ α i).coeff (n - d) *
          ∏ j : Fin n, (x j + α i) := by
    unfold benOrCircuit FieldDepth3Circuit.eval
    rw [List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Function.comp_apply, FieldProductGate.eval, List.map_map]
    congr 1
    rw [← Fin.prod_univ_def]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [FieldAffineForm.eval]
  rw [heval_circuit, ← coeff_prod_X_add_C hd x, hcoeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hfeval i]

/-- **Ben-Or Upper Bound Over `ℚ`:**
Over `ℚ`, every elementary symmetric polynomial `esym n d` (`d ≤ n`) is computed by a
non-homogeneous depth-3 `ΣΠΣ` circuit of top fan-in `n + 1` and `n * (n + 1)` linear factors. -/
theorem gr00_ben_or_esym_rat {n d : ℕ} (hd : d ≤ n) :
    ∃ C : FieldDepth3Circuit ℚ n,
      C.topFanIn = n + 1 ∧
      C.totalFactors = n * (n + 1) ∧
      ∀ x : Fin n → ℚ, C.eval x = esym n d x := by
  let α : Fin (n + 1) → ℚ := fun i => (i.val : ℚ)
  have hα : Function.Injective α := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℚ) hij)
  exact ⟨benOrCircuit n d α, gr00_ben_or_esym_poly_depth3_large_field hd α hα⟩

/-- Explicit Ben-Or `Depth3Circuit p n` over a large prime field `ZMod p` (`n < p`), directly
in the File-1 `Depth3Circuit` representation. -/
noncomputable def benOrZModCircuit (p n d : ℕ) [Fact (Nat.Prime p)] : Depth3Circuit p n where
  terms := (List.finRange (n + 1)).map (fun i =>
    { scale := (Lagrange.basis Finset.univ (fun k : Fin (n + 1) => (k.val : ZMod p)) i).coeff (n - d)
      factors := (List.finRange n).map (fun j =>
        { coeff := fun k => if k = j then 1 else 0
          const := (i.val : ZMod p) }) })

/-- **Ben-Or Upper Bound Over Large Prime Fields `ZMod p` (`n < p`):**
Whenever `p` is prime and `n < p`, `benOrZModCircuit p n d` is a non-homogeneous
`Depth3Circuit p n` of top fan-in `n + 1` and `n * (n + 1)` linear factors computing `esym n d`
identically on all of `Fin n → ZMod p`. -/
theorem gr00_ben_or_esym_zmod_large_prime {p n d : ℕ} [Fact (Nat.Prime p)]
    (hnp : n < p) (hd : d ≤ n) :
    (benOrZModCircuit p n d).topFanIn = n + 1 ∧
    (benOrZModCircuit p n d).totalFactors = n * (n + 1) ∧
    ∀ x : Fin n → ZMod p, (benOrZModCircuit p n d).eval x = esym n d x := by
  let α : Fin (n + 1) → ZMod p := fun i => (i.val : ZMod p)
  have hα : Function.Injective α := by
    intro i j hij
    have hi : i.val < p := lt_of_lt_of_le i.isLt hnp
    have hj : j.val < p := lt_of_lt_of_le j.isLt hnp
    have hv : i.val = j.val := by
      have h1 := congrArg ZMod.val hij
      simpa [α, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using h1
    exact Fin.ext hv
  have hgen := gr00_ben_or_esym_poly_depth3_large_field (K := ZMod p) hd α hα
  refine ⟨by simp [benOrZModCircuit, Depth3Circuit.topFanIn],
    by simp [benOrZModCircuit, Depth3Circuit.totalFactors, List.map_map, Function.comp_def,
      mul_comm],
    fun x => ?_⟩
  have hsame : (benOrZModCircuit p n d).eval x = (benOrCircuit n d α).eval x := by
    unfold benOrZModCircuit benOrCircuit Depth3Circuit.eval FieldDepth3Circuit.eval
    rw [List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left (fun i _ => ?_)
    simp only [Function.comp_apply, ProductGate.eval, FieldProductGate.eval, List.map_map]
    congr 2
  rw [hsame]
  exact hgen.2.2 x

/-! ## Section 2: Frobenius/Lucas Identity and Exact Same-Family Sharpness Dichotomy -/

/-- Over `ZMod 2`, `esym n d x` depends only on the Hamming weight `hammingWeightZMod x` via
`esym n d x = (Nat.choose (hammingWeightZMod x) d : ZMod 2)`. -/
theorem esym_f2_eq_choose (n d : ℕ) (x : Fin n → ZMod 2) :
    esym n d x = (Nat.choose (hammingWeightZMod x) d : ZMod 2) := by
  classical
  let supp : Finset (Fin n) := Finset.univ.filter (fun i => x i = 1)
  have hwt : hammingWeightZMod x = supp.card := by
    unfold hammingWeightZMod supp
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases zmod2_eq_zero_or_one (x i) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hprod : ∀ S : Finset (Fin n),
      ∏ i ∈ S, x i = if S ⊆ supp then (1 : ZMod 2) else 0 := by
    intro S
    by_cases hsub : S ⊆ supp
    · simp only [hsub, ↓reduceIte]
      refine Finset.prod_eq_one (fun i hi => ?_)
      exact (Finset.mem_filter.mp (hsub hi)).2
    · simp only [hsub, ↓reduceIte]
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨i, hiS, hiNot⟩
      refine Finset.prod_eq_zero hiS ?_
      have hne1 : x i ≠ 1 := by
        intro h1
        exact hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · exact h0
      · exact absurd h1 hne1
  unfold esym
  rw [Finset.sum_congr rfl (fun S _ => hprod S)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun S => S ⊆ supp) =
        supp.powersetCard d := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hfilt, Finset.card_powersetCard, hwt]

/-- Frobenius/Lucas bit-extraction identity in `ZMod 2`: for every `k : ℕ` and `w < 2 ^ (k + 1)`,
`(Nat.choose w (2 ^ k) : ZMod 2) = if 2 ^ k ≤ w then 1 else 0`. -/
theorem choose_pow2_zmod2 {k w : ℕ} (hw : w < 2 ^ (k + 1)) :
    (Nat.choose w (2 ^ k) : ZMod 2) = if 2 ^ k ≤ w then 1 else 0 := by
  by_cases hle : 2 ^ k ≤ w
  · simp only [hle, ↓reduceIte]
    let r := w - 2 ^ k
    have hr_lt : r < 2 ^ k := by
      rw [pow_succ] at hw
      omega
    have hw_eq : w = 2 ^ k + r := by omega
    have hcoeff_lhs : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ w).coeff (2 ^ k) =
        (Nat.choose w (2 ^ k) : ZMod 2) := by
      rw [add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (2 ^ k)]
      · simp [Polynomial.coeff_X_pow]
      · intro j hj hne
        simp [Polynomial.coeff_X_pow, Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hfrob : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k) =
        Polynomial.X ^ (2 ^ k) + 1 := by
      have h := add_pow_char_pow (R := Polynomial (ZMod 2)) Polynomial.X 1 2 k
      simpa using h
    have hcoeff_rhs : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ w).coeff (2 ^ k) = 1 := by
      rw [hw_eq, pow_add, hfrob, add_mul, one_mul, Polynomial.coeff_add]
      have h1 : (Polynomial.X ^ (2 ^ k) * (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r).coeff
          (2 ^ k) = 1 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [Polynomial.coeff_zero_eq_eval_zero]
      have h2 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r).coeff (2 ^ k) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hdeg : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r).natDegree ≤ r := by
          refine le_trans (Polynomial.natDegree_pow_le) ?_
          have h1deg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            simp
          have := Nat.mul_le_mul_left r h1deg
          omega
        omega
      rw [h1, h2, add_zero]
    exact hcoeff_lhs.symm.trans hcoeff_rhs
  · simp only [hle, ↓reduceIte]
    have hlt : w < 2 ^ k := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- On `n = 2 ^ (k + 1) - 1` variables over `ZMod 2`, the elementary symmetric polynomial
`esym n (2 ^ k)` equals the majority function `weightThreshold 2 n` identically. -/
theorem esym_pow2_eq_weightThreshold_f2 (k : ℕ) (x : Fin (2 ^ (k + 1) - 1) → ZMod 2) :
    esym (2 ^ (k + 1) - 1) (2 ^ k) x = weightThreshold 2 (2 ^ (k + 1) - 1) x := by
  have hwt_lt : hammingWeightZMod x < 2 ^ (k + 1) := by
    have hle : hammingWeightZMod x ≤ 2 ^ (k + 1) - 1 := by
      unfold hammingWeightZMod
      calc
        ∑ i : Fin (2 ^ (k + 1) - 1), (x i).val
          ≤ ∑ _i : Fin (2 ^ (k + 1) - 1), 1 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have := ZMod.val_lt (x i)
            omega
        _ = 2 ^ (k + 1) - 1 := by simp
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    omega
  rw [esym_f2_eq_choose, choose_pow2_zmod2 hwt_lt]
  unfold weightThreshold
  have hthresh : (2 - 1) * (2 ^ (k + 1) - 1) / 2 + 1 = 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  rw [hthresh]

/-- **Exponential `ΣΠΣ` Lower Bound for `ESym_{2^k}` Over `ZMod 2`:**
For every `k ≥ 9`, every non-homogeneous `Depth3Circuit 2 (2 ^ (k + 1) - 1)` computing
`esym (2 ^ (k + 1) - 1) (2 ^ k)` has top fan-in at least `2 ^ ((2 ^ (k + 1) - 1) / 80)`. -/
theorem gr00_esym_f2_exp_lower_bound {k : ℕ} (hk : 9 ≤ k)
    (C : Depth3Circuit 2 (2 ^ (k + 1) - 1))
    (hC : ∀ x : Fin (2 ^ (k + 1) - 1) → ZMod 2, C.eval x = esym (2 ^ (k + 1) - 1) (2 ^ k) x) :
    2 ^ ((2 ^ (k + 1) - 1) / 80) ≤ C.topFanIn := by
  have h720 : 720 ≤ 2 ^ (k + 1) - 1 := by
    have hpow : 2 ^ 10 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine gr00_maj_f2_depth3_exp_lb h720 C (fun x => ?_)
  rw [hC x, esym_pow2_eq_weightThreshold_f2 k x]

/-- **Flagship Sharpness Dichotomy (Ben-Or vs. Grigoriev–Razborov on `ESym`):**
Fixed finite-field cardinality is strictly necessary for Grigoriev–Razborov's exponential
non-homogeneous depth-3 lower bound:
1. Over any prime field `ZMod p` with `p > n` (and over `ℚ`), every `esym n d` (`d ≤ n`) is
   computed by a non-homogeneous `ΣΠΣ` circuit of top fan-in `n + 1` and `n * (n + 1)` factors;
2. Over `ZMod 2`, for `n = 2 ^ (k + 1) - 1` (`k ≥ 9`) and `d = 2 ^ k`, every non-homogeneous
   `Depth3Circuit 2 n` computing `esym n d` requires top fan-in at least `2 ^ (n / 80)`. -/
theorem gr00_ben_or_large_field_contrast :
    (∀ {p n d : ℕ} [Fact (Nat.Prime p)], n < p → d ≤ n →
      ∃ C : Depth3Circuit p n,
        C.topFanIn = n + 1 ∧
        C.totalFactors = n * (n + 1) ∧
        ∀ x : Fin n → ZMod p, C.eval x = esym n d x) ∧
    (∀ {n d : ℕ}, d ≤ n →
      ∃ C : FieldDepth3Circuit ℚ n,
        C.topFanIn = n + 1 ∧
        C.totalFactors = n * (n + 1) ∧
        ∀ x : Fin n → ℚ, C.eval x = esym n d x) ∧
    (∀ {k : ℕ}, 9 ≤ k →
      ∀ C : Depth3Circuit 2 (2 ^ (k + 1) - 1),
        (∀ x : Fin (2 ^ (k + 1) - 1) → ZMod 2,
          C.eval x = esym (2 ^ (k + 1) - 1) (2 ^ k) x) →
        2 ^ ((2 ^ (k + 1) - 1) / 80) ≤ C.topFanIn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p n d _ hnp hd
    exact ⟨benOrZModCircuit p n d, gr00_ben_or_esym_zmod_large_prime hnp hd⟩
  · intro n d hd
    exact gr00_ben_or_esym_rat hd
  · intro k hk C hC
    exact gr00_esym_f2_exp_lower_bound hk C hC

/-! ## Section 3: Concrete Executable `decide`-Verified Witnesses -/

/-- Witness 1 product gate over `ZMod 2` in `n = 3` variables: `(x_0 + 1)(x_1 + x_2 + 1)`. -/
def witnessGateF2Rank2 : ProductGate 2 3 where
  scale := 1
  factors :=
    [ { coeff := ![1, 0, 0], const := 1 }
    , { coeff := ![0, 1, 1], const := 1 } ]

/-- **Witness 1 (`decide`-verified):** Over `ZMod 2` (`n = 3`), the rank-`2` product gate
`(x_0 + 1)(x_1 + x_2 + 1)` has exact support cardinality `2 = 2 ^ (3 - 2)`. -/
theorem gr00_witness_f2_rank2_support_exact :
    witnessGateF2Rank2.support.card = 2 := by
  decide

/-- Witness 2 product gate over `ZMod 3` in `n = 3` variables: `x_0 * (x_1 + x_2)`. -/
def witnessGateF3Rank2 : ProductGate 3 3 where
  scale := 1
  factors :=
    [ { coeff := ![1, 0, 0], const := 0 }
    , { coeff := ![0, 1, 1], const := 0 } ]

/-- **Witness 2 (`decide`-verified):** Over `ZMod 3` (`n = 3`), the rank-`2` product gate
`x_0 * (x_1 + x_2)` has exact support cardinality `12 = (3 - 1) ^ 2 * 3 ^ (3 - 2)`. -/
theorem gr00_witness_f3_rank2_support_exact :
    witnessGateF3Rank2.support.card = 12 := by
  decide

/-- Concrete 4-term Ben-Or `Depth3Circuit 5 3` over `ZMod 5` computing
`esym 3 2 x = x_0 x_1 + x_0 x_2 + x_1 x_2` via Lagrange weights `[4, 3, 1, 2]` at nodes
`α = [0, 1, 2, 3]`. -/
def witnessBenOrZMod5Esym2 : Depth3Circuit 5 3 where
  terms :=
    [ { scale := 4
        factors :=
          [ { coeff := ![1, 0, 0], const := 0 }
          , { coeff := ![0, 1, 0], const := 0 }
          , { coeff := ![0, 0, 1], const := 0 } ] }
    , { scale := 3
        factors :=
          [ { coeff := ![1, 0, 0], const := 1 }
          , { coeff := ![0, 1, 0], const := 1 }
          , { coeff := ![0, 0, 1], const := 1 } ] }
    , { scale := 1
        factors :=
          [ { coeff := ![1, 0, 0], const := 2 }
          , { coeff := ![0, 1, 0], const := 2 }
          , { coeff := ![0, 0, 1], const := 2 } ] }
    , { scale := 2
        factors :=
          [ { coeff := ![1, 0, 0], const := 3 }
          , { coeff := ![0, 1, 0], const := 3 }
          , { coeff := ![0, 0, 1], const := 3 } ] } ]

/-- **Witness 3 (`decide`-verified):** `witnessBenOrZMod5Esym2` has top fan-in `4` and computes
`x_0 x_1 + x_0 x_2 + x_1 x_2` identically on all `125` inputs of `Fin 3 → ZMod 5`. -/
theorem gr00_witness_ben_or_zmod5_esym2 :
    witnessBenOrZMod5Esym2.topFanIn = 4 ∧
    ∀ x : Fin 3 → ZMod 5,
      witnessBenOrZMod5Esym2.eval x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  refine ⟨rfl, fun x => ?_⟩
  have hpoly : ∀ a b c : ZMod 5,
      4 * (a * b * c) + 3 * ((a + 1) * (b + 1) * (c + 1)) +
        1 * ((a + 2) * (b + 2) * (c + 2)) + 2 * ((a + 3) * (b + 3) * (c + 3)) =
      a * b + a * c + b * c := by
    decide
  have heval : witnessBenOrZMod5Esym2.eval x =
      4 * (x 0 * x 1 * x 2) + 3 * ((x 0 + 1) * (x 1 + 1) * (x 2 + 1)) +
        1 * ((x 0 + 2) * (x 1 + 2) * (x 2 + 2)) + 2 * ((x 0 + 3) * (x 1 + 3) * (x 2 + 3)) := by
    simp [witnessBenOrZMod5Esym2, Depth3Circuit.eval, ProductGate.eval, AffineForm.eval,
      Fin.sum_univ_three]
    ring
  rw [heval]
  exact hpoly (x 0) (x 1) (x 2)

/-- Concrete 2-term `Depth3Circuit 3 3` over `ZMod 3` computing `2 + ∏_{i<3} (x_i + 1)`, which
equals 3-bit parity on the Boolean subcube `{0, 1}^3 ⊆ (ZMod 3)^3`. -/
def witnessF3ParitySubcube : Depth3Circuit 3 3 where
  terms :=
    [ { scale := 2, factors := [] }
    , { scale := 1
        factors :=
          [ { coeff := ![1, 0, 0], const := 1 }
          , { coeff := ![0, 1, 0], const := 1 }
          , { coeff := ![0, 0, 1], const := 1 } ] } ]

/-- **Witness 4 (`decide`-verified):** Over `ZMod 3`, `witnessF3ParitySubcube` has top fan-in `2`
and computes 3-bit parity on all `8` Boolean inputs `{0, 1}^3 ⊆ (ZMod 3)^3`, while its rank-`3`
product gate `∏_{i<3} (x_i + 1)` never vanishes on `{0, 1}^3` (explaining why odd-characteristic
lower bounds must act on all of `(ZMod p)^n` rather than `{0, 1}^n`). -/
theorem gr00_witness_f3_parity_subcube_size2 :
    witnessF3ParitySubcube.topFanIn = 2 ∧
    (∀ x : Fin 3 → ZMod 3, (∀ i, x i = 0 ∨ x i = 1) →
      witnessF3ParitySubcube.eval x =
        if ((x 0).val + (x 1).val + (x 2).val) % 2 = 1 then 1 else 0) ∧
    (∀ x : Fin 3 → ZMod 3, (∀ i, x i = 0 ∨ x i = 1) →
      (x 0 + 1) * (x 1 + 1) * (x 2 + 1) ≠ 0) := by
  decide

/-- Single-term `Depth3Circuit 2 n` computing `n`-variable Boolean parity `∑ i, x i` over `ZMod 2`. -/
def parityDepth3CircuitF2 (n : ℕ) : Depth3Circuit 2 n :=
  Depth3Circuit.singleForm { coeff := fun _ => 1, const := 0 }

/-- **Witness 5:** Over `ZMod 2`, `n`-variable parity has a top fan-in `1` non-homogeneous
`Depth3Circuit 2 n` (contrasting with `mod3Indicator n`, which requires `2 ^ ((n - 2) / 20)`). -/
theorem gr00_witness_f2_parity_topFanIn_one (n : ℕ) :
    (parityDepth3CircuitF2 n).topFanIn = 1 ∧
    ∀ x : Fin n → ZMod 2, (parityDepth3CircuitF2 n).eval x = ∑ i : Fin n, x i := by
  refine ⟨rfl, fun x => ?_⟩
  simp [parityDepth3CircuitF2, AffineForm.eval]

end PNP.GR00BenOrSharpnessAndWitnessTheorem
