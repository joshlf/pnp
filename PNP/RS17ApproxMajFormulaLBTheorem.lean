/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS17ProbPolyFormulaCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential `AC⁰[MOD_p]` Formula Lower Bounds for Approximate Majority (Rossman–Srinivasan '17)

This module proves the formula lower-bound half of Rossman & Srinivasan (*Separation of
`AC⁰[⊕]` Formulas and Circuits*, ICALP 2017, `doi:10.4230/LIPIcs.ICALP.2017.50`; ECCC TR17-022):

1. **Approximate Majority & Fubini Averaging (`Section 1`):**
   - Defines `IsApproxMaj eps f` (`Pr_x[f x ≠ majBool n x] ≤ eps`) and strict-inequality
     `IsApproxMajStrict eps f` (`|x|_1 > n / 2`), and proves the exact binomial-strip transfer
     `isApproxMaj_of_strict` via `central_binom_sq_upper_bound`.
   - Proves `probPoly_exists_det_approx`: any `eps`-error probabilistic polynomial `P` for `f`
     contains at least one deterministic seed polynomial `P.poly ω ∈ PolyLe F n D` with total
     Boolean disagreement fraction at most `eps`.
2. **`Corollary 5` — Approximate Majority Polynomial Degree Lower Bound (`Section 2`):**
   - Over every field `F` (arbitrary characteristic), combines the triangle inequality with
     `Smol93AC0pLinearAlgebraLBTheorem.smol93_maj_universal_field_approx_lb` to show that any
     `(1 / 4 - δ)`-approximating polynomial (`0 < δ ≤ 1 / 4`) for a `(1 / 4, n)`-Approximate
     Majority requires degree `Ω_δ(√n)` (`rs17_approx_maj_poly_lb`, plus the explicit `eps = 1 / 8`
     bound `n + 1 < 25 * (2 * D + 1)^2` and strict `MAJ_n` transfer).
3. **`Corollary 11` — Exponential `AC⁰[MOD_p]` Formula Lower Bound (`Section 3`):**
   - Combines `Theorem 10` (`rs17_ac0p_formula_prob_poly`), Fubini averaging, and `Corollary 5`
     to prove:
     * Depth-`1` impossibility for large `n` (`rs17_approx_maj_formula_depth1_impossible`),
     * Explicit `exp(Ω_p(d · n^(1 / (2 (d - 1)))))` leaf-size lower bounds for every prime `p`
       (`rs17_approx_maj_formula_exp_lb`) and absolute-constant `AC⁰[⊕]` (`p = 2`,
       `rs17_approx_maj_ac0xor_formula_exp_lb`) across `2 ≤ d ≤ α log₂ n`, plus the uncutoff
       `-(O(d))` bound (`rs17_approx_maj_formula_leaf_log_lb`) and strict `|x|_1 > n/2` bridge.
4. **Section 5 Extension — `PARITY_n` Depth Lower Bound Over Odd Prime Fields (`Section 4`):**
   - Combines `Smol93AC0pLinearAlgebraLBTheorem.smol93_mod_q_approx_lb_over_fp` (`q = 2`, prime
     `p ≠ 2`) with `Theorem 10` and `Real.log y ≤ 2 * Real.sqrt y` to prove that every
     polynomial-size `AC⁰[MOD_p]` formula computing `PARITY_n` must have depth `Ω_{p,k}(log n)`
     (`rs17_parity_ac0modp_formula_depth_lb`).
-/

set_option autoImplicit false

namespace PNP.RS17ApproxMajFormulaLBTheorem

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.RS17ProbPolyFormulaCore

/-! ## Section 1: Approximate Majority Predicates & Fubini Averaging -/

/-- Strict Majority function matching `[|x|_1 > n / 2]` (`n < 2 * hammingWeight x`). -/
def majStrictBool (n : Nat) (x : Cube n) : Bool :=
  decide (n < 2 * hammingWeight x)

/-- `(eps, n)`-Approximate Majority predicate relative to `Smol93ExactModAndMajDegreeCore.majBool`:
`Pr_{x ∈ {0,1}^n}[f x ≠ majBool n x] ≤ eps`. -/
def IsApproxMaj (eps : ℚ) {n : Nat} (f : Cube n → Bool) : Prop :=
  ((Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card : ℚ) ≤ eps * (2 ^ n : ℚ)

/-- `(eps, n)`-Approximate Majority predicate relative to strict Majority `|x|_1 > n / 2`. -/
def IsApproxMajStrict (eps : ℚ) {n : Nat} (f : Cube n → Bool) : Prop :=
  ((Finset.univ.filter (fun x : Cube n => f x ≠ majStrictBool n x)).card : ℚ) ≤ eps * (2 ^ n : ℚ)

/-- Monotonicity of `IsApproxMaj` in the error threshold `eps`. -/
theorem IsApproxMaj.mono {eps₁ eps₂ : ℚ} {n : Nat} {f : Cube n → Bool}
    (hf : IsApproxMaj eps₁ f) (hle : eps₁ ≤ eps₂) : IsApproxMaj eps₂ f := by
  exact hf.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- Exact Hamming-slice cardinality `#{x ∈ Cube n | |x| = k} = Nat.choose n k`. -/
theorem card_filter_hammingWeight_eq (n k : Nat) :
    (Finset.univ.filter (fun x : Cube n => hammingWeight x = k)).card = Nat.choose n k := by
  have hcp : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcp]
  symm
  apply Finset.card_bij (fun T _ => indicatorVec T)
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hammingWeight_indicatorVec T).trans hT.2⟩
  · intro T₁ _ T₂ _ hEq
    ext i
    have hi := congrFun hEq i
    simpa [indicatorVec] using hi
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨Finset.univ.filter (fun i : Fin n => x i = true),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · simpa [hammingWeight] using hx.2
    · funext i
      by_cases hxi : x i = true <;> simp [indicatorVec, hxi]

/-- Points where `majStrictBool n` and `majBool n` differ all have Hamming weight `n / 2`. -/
theorem majStrictBool_ne_majBool_card_le (n : Nat) :
    (Finset.univ.filter (fun x : Cube n => majStrictBool n x ≠ majBool n x)).card ≤
      Nat.choose n (n / 2) := by
  rw [← card_filter_hammingWeight_eq n (n / 2)]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, majStrictBool, majBool] at hx ⊢
  have hω : 2 * hammingWeight x = n := by
    by_cases hlt : n < 2 * hammingWeight x <;> by_cases hle : n ≤ 2 * hammingWeight x <;>
      simp_all <;> omega
  omega

/-- Central binomial gap bound: `IsApproxMajStrict eps f` implies `IsApproxMaj (eps + δ) f`
whenever `1 / m ≤ δ` (`1 ≤ m`) and `m^2 ≤ n + 1`. -/
theorem isApproxMaj_of_strict {eps δ : ℚ} {n m : Nat} {f : Cube n → Bool}
    (hf : IsApproxMajStrict eps f) (hm : 1 ≤ m) (hδ : (1 : ℚ) / (m : ℚ) ≤ δ)
    (hmn : m ^ 2 ≤ n + 1) : IsApproxMaj (eps + δ) f := by
  have hsub : Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x) ⊆
      Finset.univ.filter (fun x : Cube n => f x ≠ majStrictBool n x) ∪
        Finset.univ.filter (fun x : Cube n => majStrictBool n x ≠ majBool n x) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hnone
    push Not at hnone
    exact hx (hnone.1.trans hnone.2)
  have hcard : (Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card ≤
      (Finset.univ.filter (fun x : Cube n => f x ≠ majStrictBool n x)).card +
        Nat.choose n (n / 2) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (majStrictBool_ne_majBool_card_le n) _))
  have hcb_nat : Nat.choose n (n / 2) * m ≤ 2 ^ n := by
    have hsq : (Nat.choose n (n / 2) * m) ^ 2 ≤ (2 ^ n) ^ 2 := by
      calc (Nat.choose n (n / 2) * m) ^ 2
          = (Nat.choose n (n / 2)) ^ 2 * m ^ 2 := by ring
        _ ≤ (Nat.choose n (n / 2)) ^ 2 * (n + 1) := Nat.mul_le_mul_left _ hmn
        _ ≤ (2 ^ n) ^ 2 := central_binom_sq_upper_bound n
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hcb_q : (Nat.choose n (n / 2) : ℚ) ≤ δ * (2 ^ n : ℚ) := by
    have hmul_q : (Nat.choose n (n / 2) : ℚ) * (m : ℚ) ≤ (2 ^ n : ℚ) := by exact_mod_cast hcb_nat
    calc (Nat.choose n (n / 2) : ℚ) ≤ (2 ^ n : ℚ) / (m : ℚ) := (le_div_iff₀ hm_pos).mpr hmul_q
      _ = (1 / (m : ℚ)) * (2 ^ n : ℚ) := by ring
      _ ≤ δ * (2 ^ n : ℚ) := mul_le_mul_of_nonneg_right hδ (by positivity)
  have hq : ((Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card : ℚ) ≤
      ((Finset.univ.filter (fun x : Cube n => f x ≠ majStrictBool n x)).card : ℚ) +
        (Nat.choose n (n / 2) : ℚ) := by
    exact_mod_cast hcard
  dsimp only [IsApproxMaj, IsApproxMajStrict] at hf ⊢
  linarith [hf, hcb_q]

/-- Deterministic `eps`-approximating polynomial predicate over `F`: `P ∈ PolyLe F n D` and
`Pr_x[P x ≠ boolToField F (f x)] ≤ eps`. -/
def HasDetApproxPoly {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (P : FuncSpace F n) (f : Cube n → Bool) (eps : ℚ) : Prop :=
  P ∈ PolyLe F n D ∧
  ((Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x))).card : ℚ) ≤
    eps * (2 ^ n : ℚ)

/-- **Fubini / Pigeonhole Averaging (`probPoly_exists_det_approx`):**
Any `eps`-error probabilistic polynomial `P : ProbPoly F n D` computing `f : Cube n → Bool` contains
a fixed seed `ω : P.Ω` whose polynomial `P.poly ω ∈ PolyLe F n D` satisfies
`HasDetApproxPoly (P.poly ω) f eps`. -/
theorem probPoly_exists_det_approx {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    {P : ProbPoly F n D} {f : Cube n → Bool} {eps : ℚ}
    (hP : HasProbPolyError P f eps) :
    ∃ ω : P.Ω, HasDetApproxPoly (D := D) (P.poly ω) f eps := by
  classical
  let ind : P.Ω → Cube n → Nat :=
    fun ω x => if P.poly ω x ≠ boolToField F (f x) then 1 else 0
  have hrow : ∀ ω : P.Ω,
      (Finset.univ.filter (fun x : Cube n => P.poly ω x ≠ boolToField F (f x))).card =
        ∑ x : Cube n, ind ω x := by
    intro ω
    rw [Finset.card_filter]
  have hcol : ∀ x : Cube n,
      (Finset.univ.filter (fun ω : P.Ω => P.poly ω x ≠ boolToField F (f x))).card =
        ∑ ω : P.Ω, ind ω x := by
    intro x
    rw [Finset.card_filter]
  have hswap : (∑ ω : P.Ω,
      (Finset.univ.filter (fun x : Cube n => P.poly ω x ≠ boolToField F (f x))).card) =
      ∑ x : Cube n,
        (Finset.univ.filter (fun ω : P.Ω => P.poly ω x ≠ boolToField F (f x))).card := by
    simp_rw [hrow, hcol]
    exact Finset.sum_comm
  have hsum_bd : (∑ ω : P.Ω,
      ((Finset.univ.filter (fun x : Cube n => P.poly ω x ≠ boolToField F (f x))).card : ℚ)) ≤
      (Fintype.card P.Ω : ℚ) * (eps * (2 ^ n : ℚ)) := by
    have hq_swap : (∑ ω : P.Ω,
        ((Finset.univ.filter (fun x : Cube n => P.poly ω x ≠ boolToField F (f x))).card : ℚ)) =
        ∑ x : Cube n,
          ((Finset.univ.filter (fun ω : P.Ω => P.poly ω x ≠ boolToField F (f x))).card : ℚ) := by
      exact_mod_cast hswap
    rw [hq_swap]
    have hsum_le : (∑ x : Cube n,
        ((Finset.univ.filter (fun ω : P.Ω => P.poly ω x ≠ boolToField F (f x))).card : ℚ)) ≤
        ∑ _x : Cube n, eps * (Fintype.card P.Ω : ℚ) :=
      Finset.sum_le_sum fun x _ => hP x
    have hcard_cube : (Finset.univ : Finset (Cube n)).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Finset.sum_const, hcard_cube, nsmul_eq_mul] at hsum_le
    push_cast at hsum_le
    linarith [hsum_le]
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ ω ∈ (Finset.univ : Finset P.Ω),
      eps * (2 ^ n : ℚ) <
        ((Finset.univ.filter (fun x : Cube n => P.poly ω x ≠ boolToField F (f x))).card : ℚ) := by
    intro ω _
    by_contra hle
    push Not at hle
    exact hnone ω ⟨P.deg_le ω, hle⟩
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset P.Ω).Nonempty)
    hstrict
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith [hsum_bd, hlt]

/-! ## Section 2: `Corollary 5` — Approximate Majority Polynomial Degree Lower Bound -/

/-- **General `Corollary 5` (Rossman–Srinivasan '17 Over Every Field `F`):**
For any `0 ≤ eps < 1 / 4`, any `(1 / 4, n)`-Approximate Majority `f`, and any `P ∈ PolyLe F n D`
satisfying `HasDetApproxPoly P f eps`, setting `c := Nat.ceil (1 / (2 * (1 / 4 - eps))) + 1` gives
`n + 1 < c ^ 2 * (2 * D + 1) ^ 2` (and hence `1 ≤ D` and `√(n + 1) < 3 * c * D` when
`c ^ 2 ≤ n + 1`). -/
theorem rs17_approx_maj_poly_lb {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    {f : Cube n → Bool} {P : FuncSpace F n} {eps : ℚ}
    (hf : IsApproxMaj ((1 : ℚ) / 4) f) (_heps0 : 0 ≤ eps) (heps1 : eps < (1 : ℚ) / 4)
    (hP : HasDetApproxPoly (D := D) P f eps) :
    let c := Nat.ceil ((1 : ℚ) / (2 * ((1 : ℚ) / 4 - eps))) + 1
    n + 1 < c ^ 2 * (2 * D + 1) ^ 2 ∧
      (c ^ 2 ≤ n + 1 → 1 ≤ D ∧ Real.sqrt ((n + 1 : Nat) : ℝ) < (3 * c : ℝ) * (D : ℝ)) := by
  classical
  let δ : ℚ := (1 : ℚ) / 4 - eps
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let c : Nat := Nat.ceil ((1 : ℚ) / (2 * δ)) + 1
  let S : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => P x = majFun F n x)
  have hSc_sub : Sᶜ ⊆
      Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x)) ∪
        Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x) := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnone
    push Not at hnone
    exact hx (hnone.1.trans (congrArg (boolToField F) hnone.2))
  have hSc_card : (Sᶜ.card : ℚ) ≤ (eps + (1 : ℚ) / 4) * (2 ^ n : ℚ) := by
    have hnat : Sᶜ.card ≤
        (Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x))).card +
          (Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card :=
      (Finset.card_le_card hSc_sub).trans (Finset.card_union_le _ _)
    have hq : (Sᶜ.card : ℚ) ≤
        ((Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x))).card : ℚ) +
          ((Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card : ℚ) := by
      exact_mod_cast hnat
    have hP2 := hP.2
    dsimp only [IsApproxMaj] at hf
    linarith [hq, hP2, hf]
  have hc_lt : n + 1 < c ^ 2 * (2 * D + 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsmol := (smol93_maj_universal_field_approx_lb F P hP.1 S
      (fun x hx => (Finset.mem_filter.mp hx).2)).2.2.2.2.1 c hle
    have hc_pos : 1 ≤ c := by dsimp [c]; omega
    have hsmol_q : ((c - 1 : Nat) : ℚ) * (2 ^ n : ℚ) ≤ 2 * (c : ℚ) * (Sᶜ.card : ℚ) := by
      exact_mod_cast hsmol
    have hc_sub : ((c - 1 : Nat) : ℚ) = (c : ℚ) - 1 := by
      rw [Nat.cast_sub hc_pos]; norm_num
    rw [hc_sub] at hsmol_q
    have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    have hmul_rhs : 2 * (c : ℚ) * (Sᶜ.card : ℚ) ≤
        2 * (c : ℚ) * ((eps + (1 : ℚ) / 4) * (2 ^ n : ℚ)) :=
      mul_le_mul_of_nonneg_left hSc_card (by positivity)
    have hgap_q : 1 < 2 * (c : ℚ) * δ := by
      have hc_gt : (1 : ℚ) / (2 * δ) < (c : ℚ) := by
        have h1 : (1 : ℚ) / (2 * δ) ≤ (Nat.ceil ((1 : ℚ) / (2 * δ)) : ℚ) := Nat.le_ceil _
        dsimp [c]; push_cast; linarith
      have hmul := mul_lt_mul_of_pos_right hc_gt (by positivity : 0 < 2 * δ)
      have heq : (1 : ℚ) / (2 * δ) * (2 * δ) = 1 := by field_simp [hδ.ne']
      linarith [hmul, heq]
    have hcontra_q : 2 * (c : ℚ) * (eps + (1 : ℚ) / 4) < (c : ℚ) - 1 := by
      have h1 : 2 * (c : ℚ) * (eps + (1 : ℚ) / 4) + 2 * (c : ℚ) * δ = (c : ℚ) := by
        dsimp [δ]; ring
      linarith
    have h2n_lt := mul_lt_mul_of_pos_right hcontra_q h2n_pos
    linarith [hsmol_q, hmul_rhs, h2n_lt]
  refine ⟨hc_lt, fun hcn => ?_⟩
  have hD1 : 1 ≤ D := by
    by_contra hD0
    have hDz : D = 0 := by omega
    subst hDz
    change n + 1 < c ^ 2 * (2 * 0 + 1) ^ 2 at hc_lt
    change c ^ 2 ≤ n + 1 at hcn
    omega
  refine ⟨hD1, ?_⟩
  have h3D : 2 * D + 1 ≤ 3 * D := by omega
  have hsq : n + 1 < (3 * c * D) ^ 2 := by
    calc n + 1 < c ^ 2 * (2 * D + 1) ^ 2 := hc_lt
      _ ≤ c ^ 2 * (3 * D) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3D 2)
      _ = (3 * c * D) ^ 2 := by ring
  have hsq_r : ((n + 1 : Nat) : ℝ) < ((3 * (c : ℝ) * (D : ℝ)) ^ 2) := by
    exact_mod_cast hsq
  calc Real.sqrt ((n + 1 : Nat) : ℝ) < Real.sqrt ((3 * (c : ℝ) * (D : ℝ)) ^ 2) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hsq_r
    _ = 3 * (c : ℝ) * (D : ℝ) := Real.sqrt_sq (by positivity)

/-- **Crisp `eps = 1 / 8` `Corollary 5` Specialization Over Every Field `F`:**
Any `(1 / 8)`-approximating polynomial `P ∈ PolyLe F n D` for a `(1 / 4, n)`-Approximate Majority
satisfies `n + 1 < 25 * (2 * D + 1) ^ 2`, and whenever `25 ≤ n`, `1 ≤ D` and
`Real.sqrt (n : ℝ) < 15 * (D : ℝ)`. -/
theorem rs17_approx_maj_one_eighth_poly_lb {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    {f : Cube n → Bool} {P : FuncSpace F n}
    (hf : IsApproxMaj ((1 : ℚ) / 4) f)
    (hP : HasDetApproxPoly (D := D) P f ((1 : ℚ) / 8)) :
    n + 1 < 25 * (2 * D + 1) ^ 2 ∧
      (25 ≤ n → 1 ≤ D ∧ Real.sqrt (n : ℝ) < 15 * (D : ℝ)) := by
  have h := rs17_approx_maj_poly_lb hf (by norm_num) (by norm_num : (1 : ℚ) / 8 < 1 / 4) hP
  have hc : Nat.ceil ((1 : ℚ) / (2 * ((1 : ℚ) / 4 - 1 / 8))) + 1 = 5 := by norm_num
  rw [hc] at h
  have h25 : n + 1 < 25 * (2 * D + 1) ^ 2 := by simpa using h.1
  refine ⟨h25, fun hn => ?_⟩
  have hn1 : 5 ^ 2 ≤ n + 1 := by omega
  obtain ⟨hD1, hsq⟩ := h.2 hn1
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : Nat) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  norm_num at hsq
  have hsq' : Real.sqrt ((n + 1 : Nat) : ℝ) < 15 * (D : ℝ) := by
    push_cast
    exact hsq
  refine ⟨hD1, hsqrt_le.trans_lt hsq'⟩

/-- **`Corollary 5` Under Strict `MAJ_n` (`|x|_1 > n / 2`):**
For every `n ≥ 255` and every field `F`, any `(1 / 8)`-approximating polynomial `P ∈ PolyLe F n D`
for a `(1 / 4, n)`-`IsApproxMajStrict` function satisfies `n + 1 < 81 * (2 * D + 1)^2` and
`Real.sqrt (n : ℝ) < 27 * (D : ℝ)`. -/
theorem rs17_approx_maj_strict_one_eighth_poly_lb {F : Type*} [Field F] [DecidableEq F]
    {n D : Nat} {f : Cube n → Bool} {P : FuncSpace F n}
    (hn : 255 ≤ n) (hf : IsApproxMajStrict ((1 : ℚ) / 4) f)
    (hP : HasDetApproxPoly (D := D) P f ((1 : ℚ) / 8)) :
    n + 1 < 81 * (2 * D + 1) ^ 2 ∧ 1 ≤ D ∧ Real.sqrt (n : ℝ) < 27 * (D : ℝ) := by
  classical
  have hf_le := isApproxMaj_of_strict (δ := (1 : ℚ) / 16) hf (m := 16)
    (by decide) (by norm_num) (by omega)
  let S : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => P x = majFun F n x)
  have hSc_sub : Sᶜ ⊆
      Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x)) ∪
        Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x) := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnone
    push Not at hnone
    exact hx (hnone.1.trans (congrArg (boolToField F) hnone.2))
  have hSc_card : (Sᶜ.card : ℚ) ≤ ((1 : ℚ) / 8 + ((1 : ℚ) / 4 + 1 / 16)) * (2 ^ n : ℚ) := by
    have hnat : Sᶜ.card ≤
        (Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x))).card +
          (Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card :=
      (Finset.card_le_card hSc_sub).trans (Finset.card_union_le _ _)
    have hq : (Sᶜ.card : ℚ) ≤
        ((Finset.univ.filter (fun x : Cube n => P x ≠ boolToField F (f x))).card : ℚ) +
          ((Finset.univ.filter (fun x : Cube n => f x ≠ majBool n x)).card : ℚ) := by
      exact_mod_cast hnat
    have hP2 := hP.2
    dsimp only [IsApproxMaj] at hf_le
    linarith [hq, hP2, hf_le]
  have hc_lt : n + 1 < 81 * (2 * D + 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsmol := (smol93_maj_universal_field_approx_lb F P hP.1 S
      (fun x hx => (Finset.mem_filter.mp hx).2)).2.2.2.2.1 9 (by omega)
    have hsmol_q : (8 : ℚ) * (2 ^ n : ℚ) ≤ 18 * (Sᶜ.card : ℚ) := by
      have hnat : 8 * 2 ^ n ≤ 18 * Sᶜ.card := by simpa using hsmol
      exact_mod_cast hnat
    have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    linarith [hsmol_q, hSc_card]
  have hD1 : 1 ≤ D := by
    by_contra hD0
    have hDz : D = 0 := by omega
    subst hDz; omega
  have h3D : 2 * D + 1 ≤ 3 * D := by omega
  have hsq : n + 1 < (27 * D) ^ 2 := by
    calc n + 1 < 81 * (2 * D + 1) ^ 2 := hc_lt
      _ ≤ 81 * (3 * D) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3D 2)
      _ = (27 * D) ^ 2 := by ring
  have hsq_r : (n : ℝ) < ((27 * (D : ℝ)) ^ 2) := by
    have : ((n + 1 : Nat) : ℝ) < (27 * (D : ℝ)) ^ 2 := by exact_mod_cast hsq
    push_cast at this; linarith
  have hsqrt : Real.sqrt (n : ℝ) < 27 * (D : ℝ) := by
    calc Real.sqrt (n : ℝ) < Real.sqrt ((27 * (D : ℝ)) ^ 2) :=
          Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hsq_r
      _ = 27 * (D : ℝ) := Real.sqrt_sq (by positivity)
  exact ⟨hc_lt, hD1, hsqrt⟩

/-! ## Section 3: `Corollary 11` — Exponential `AC⁰[MOD_p]` Formula Size Lower Bounds -/

/-- **Depth-`1` Impossibility (`rs17_approx_maj_formula_depth1_impossible`):**
No depth-`≤ 1` `RS17Formula n p` computes a `(1 / 4, n)`-Approximate Majority once
`n + 1 ≥ 25 * (6 * (p - 1) + 1) ^ 2`. -/
theorem rs17_approx_maj_formula_depth1_impossible {n p : Nat} [Fact p.Prime]
    (F : RS17Formula n p) (hdep : F.depth ≤ 1) (hf : IsApproxMaj ((1 : ℚ) / 4) F.eval) :
    n + 1 < 25 * (6 * (p - 1) + 1) ^ 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨D, hD_bd, P, hP⟩ := rs17_ac0p_formula_prob_poly_exists 0 F (by omega)
  obtain ⟨ω, hω⟩ := probPoly_exists_det_approx hP
  have hlb := (rs17_approx_maj_one_eighth_poly_lb hf hω).1
  have hD_le : D ≤ 3 * (p - 1) := by
    have h0 : (D : ℝ) ≤ 3 * ((p : ℝ) - 1) := by
      simpa [thm10Bound] using hD_bd
    have hp1 : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hnat_r : (D : ℝ) ≤ ((3 * (p - 1) : Nat) : ℝ) := by
      push_cast; rw [hp1]; exact h0
    exact_mod_cast hnat_r
  have hmul : 2 * D + 1 ≤ 6 * (p - 1) + 1 := by omega
  calc n + 1 < 25 * (2 * D + 1) ^ 2 := hlb
    _ ≤ 25 * (6 * (p - 1) + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmul 2)

private theorem rs17_formula_leaf_log_of_sqrt_lb {n p d M : Nat} [Fact p.Prime]
    (hM1 : 1 ≤ M) (hd : 2 ≤ d) (F : RS17Formula n p) (hdep : F.depth ≤ d)
    (hsqrt_bd : ∀ P : FuncSpace (ZMod p) n, ∀ D : Nat,
      HasDetApproxPoly (D := D) P F.eval ((1 : ℚ) / 8) →
      Real.sqrt (n : ℝ) < (M : ℝ) * (D : ℝ)) :
    ((d - 1 : Nat) : ℝ) *
        ((n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) /
          ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) - 1) ≤
      Real.logb 2 (F.leafSize : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
  let k := d - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  obtain ⟨D, hD_bd, P, hP⟩ := rs17_ac0p_formula_prob_poly_exists k F (by dsimp [k]; omega)
  obtain ⟨ω, hω⟩ := probPoly_exists_det_approx hP
  have hsqrt : Real.sqrt (n : ℝ) < (M : ℝ) * (D : ℝ) := hsqrt_bd (P.poly ω) D hω
  have hs1 : (1 : ℝ) ≤ (F.leafSize : ℝ) := by exact_mod_cast F.one_le_leafSize
  have hlog_nn : 0 ≤ Real.logb 2 (F.leafSize : ℝ) := Real.logb_nonneg (by norm_num) hs1
  let B := 60 * ((p : ℝ) - 1) * ((1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have h3M_ge1 : 1 ≤ 3 * (M : ℝ) * ((p : ℝ) - 1) := by nlinarith [hp1_ge1, hM_ge1]
  have h3M_pow : 3 * (M : ℝ) * ((p : ℝ) - 1) ≤ (3 * (M : ℝ) * ((p : ℝ) - 1)) ^ k :=
    le_self_pow₀ h3M_ge1 (Nat.ne_of_gt hk1)
  have hpow_bd : (n : ℝ) ^ (1 / (2 : ℝ)) ≤
      ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 *
        ((1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1)) ^ k := by
    calc (n : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
      _ ≤ (M : ℝ) * (D : ℝ) := hsqrt.le
      _ ≤ (M : ℝ) * thm10Bound p F.leafSize k :=
          mul_le_mul_of_nonneg_left hD_bd (Nat.cast_nonneg _)
      _ = (3 * (M : ℝ) * ((p : ℝ) - 1)) * B ^ k := by unfold thm10Bound; dsimp [B]; ring
      _ ≤ (3 * (M : ℝ) * ((p : ℝ) - 1)) ^ k * B ^ k :=
          mul_le_mul_of_nonneg_right h3M_pow (by positivity)
      _ = (3 * (M : ℝ) * ((p : ℝ) - 1) * B) ^ k := (mul_pow _ _ k).symm
      _ = ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 *
            ((1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1)) ^ k := by
          dsimp [B]; ring
  have hroot := Real.rpow_le_rpow (by positivity) hpow_bd (by positivity : 0 ≤ 1 / (k : ℝ))
  have hlhs_rpow : ((n : ℝ) ^ (1 / (2 : ℝ))) ^ (1 / (k : ℝ)) =
      (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; ring
  have hrhs_rpow :
      (((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 *
        ((1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1)) ^ k : ℝ) ^ (1 / (k : ℝ)) =
      (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 *
        ((1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ) + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hmul1 : ((k : ℝ) * (1 / (k : ℝ))) = 1 := mul_one_div_cancel hk_pos.ne'
    rw [hmul1, Real.rpow_one]
  rw [hlhs_rpow, hrhs_rpow] at hroot
  have hden_pos : 0 < (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 := by positivity
  have hdiv : (n : ℝ) ^ (1 / (2 * (k : ℝ))) / ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) - 1 ≤
      (1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]
    linarith [hroot]
  have hmul_k := mul_le_mul_of_nonneg_left hdiv hk_pos.le
  have hk_cancel : (k : ℝ) * ((1 / (k : ℝ)) * Real.logb 2 (F.leafSize : ℝ)) =
      Real.logb 2 (F.leafSize : ℝ) := by
    field_simp [hk_pos.ne']
  linarith [hmul_k, hk_cancel]

private theorem rs17_formula_exp_of_leaf_log {n p d M : Nat} [Fact p.Prime]
    (hM1 : 1 ≤ M) (hd : 2 ≤ d) (F : RS17Formula n p)
    (hd_log : (d : ℝ) ≤
      Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)))
    (hlog_fn :
      ((d - 1 : Nat) : ℝ) *
        ((n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) /
          ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) - 1) ≤
      Real.logb 2 (F.leafSize : ℝ)) :
    Real.exp ((Real.log 2 / (4 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) * (d : ℝ) *
        (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
      (F.leafSize : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hbase_gt1 : 1 < 2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 := by nlinarith [hp1_ge1, hM_ge1]
  have hlog_den_pos : 0 < 2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) hbase_gt1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hlogb_ge : 4 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) ≤
        Real.logb 2 (n : ℝ) := by
      have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hmul := mul_le_mul_of_nonneg_right (h2d.trans hd_log) hlog_den_pos.le
      have hdiv : Real.logb 2 (n : ℝ) /
            (2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) *
          (2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) = Real.logb 2 (n : ℝ) :=
        div_mul_cancel₀ _ hlog_den_pos.ne'
      linarith
    by_contra hn_le
    have hn0 : n = 0 := by
      by_contra hnz
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnz)
      exact hn_le hpos
    subst hn0
    simp only [Nat.cast_zero, Real.logb_zero] at hlogb_ge
    linarith
  let k := d - 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le_d : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have hroot_ge : 2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2 ≤
      (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    have hlog_ge : Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) ≤
        (1 / (2 * (k : ℝ))) * Real.logb 2 (n : ℝ) := by
      have h1 : (k : ℝ) * (2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) ≤
          Real.logb 2 (n : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right (hk_le_d.trans hd_log) hlog_den_pos.le
        have hd_eq : Real.logb 2 (n : ℝ) /
              (2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) *
            (2 * Real.logb 2 (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) =
            Real.logb 2 (n : ℝ) :=
          div_mul_cancel₀ _ hlog_den_pos.ne'
        linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ge
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
    have hrhs : (2 : ℝ) ^ ((1 / (2 * (k : ℝ))) * Real.logb 2 (n : ℝ)) =
        (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    linarith [hpow, hrhs]
  have hhalf_sub :
      (n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) ≤
      (n : ℝ) ^ (1 / (2 * (k : ℝ))) / ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) - 1 := by
    have h1 : 1 ≤ (n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) := by
      rw [one_le_div (by positivity)]; exact hroot_ge
    have h2 : (n : ℝ) ^ (1 / (2 * (k : ℝ))) / ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) =
        2 * ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) := by
      have hp_ne : ((p : ℝ) - 1) ≠ 0 := by linarith
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      field_simp [hp_ne, hM_ne]
    linarith
  have hd_half : (d : ℝ) / 2 ≤ (k : ℝ) := by
    have hk_eq : (k : ℝ) = (d : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub (by omega)]; norm_num
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hterm_nn : 0 ≤ (n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) := by
    positivity
  have hlogb_fin : (d : ℝ) / 2 *
      ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) ≤
      Real.logb 2 (F.leafSize : ℝ) := by
    calc (d : ℝ) / 2 *
          ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2))
        ≤ (k : ℝ) * ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hd_half hterm_nn
      _ ≤ (k : ℝ) * ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / ((M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2) - 1) :=
          mul_le_mul_of_nonneg_left hhalf_sub hk_pos.le
      _ ≤ Real.logb 2 (F.leafSize : ℝ) := hlog_fn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ln : (Real.log 2 / (4 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) * (d : ℝ) *
      (n : ℝ) ^ (1 / (2 * (k : ℝ))) ≤ Real.log (F.leafSize : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogb_fin hlog2_pos.le
    have hlhs : Real.log 2 * ((d : ℝ) / 2 *
        ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / (2 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2))) =
        (Real.log 2 / (4 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) * (d : ℝ) *
          (n : ℝ) ^ (1 / (2 * (k : ℝ))) := by
      have hp_ne : ((p : ℝ) - 1) ≠ 0 := by linarith
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      field_simp [hp_ne, hM_ne]; ring
    have hrhs : Real.log 2 * Real.logb 2 (F.leafSize : ℝ) = Real.log (F.leafSize : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
    linarith
  have hs_pos : (0 : ℝ) < (F.leafSize : ℝ) := Nat.cast_pos.mpr F.one_le_leafSize
  calc Real.exp ((Real.log 2 / (4 * (M : ℝ) * 180 * ((p : ℝ) - 1) ^ 2)) * (d : ℝ) *
          (n : ℝ) ^ (1 / (2 * (k : ℝ))))
      ≤ Real.exp (Real.log (F.leafSize : ℝ)) := Real.exp_le_exp.mpr hlog_ln
    _ = (F.leafSize : ℝ) := Real.exp_log hs_pos

/-- **Logarithmic Leaf-Size Lower Bound (`rs17_approx_maj_formula_leaf_log_lb`):**
For any prime `p`, depth `d ≥ 2`, `n ≥ 25`, and any `F : RS17Formula n p` of `F.depth ≤ d`
computing a `(1 / 4, n)`-Approximate Majority:
`((d - 1 : Nat) : ℝ) * (n ^ (1 / (2 * (d - 1))) / (2700 * (p - 1)^2) - 1) ≤ log₂(F.leafSize)`. -/
theorem rs17_approx_maj_formula_leaf_log_lb {n p d : Nat} [Fact p.Prime]
    (hd : 2 ≤ d) (hn : 25 ≤ n) (F : RS17Formula n p) (hdep : F.depth ≤ d)
    (hf : IsApproxMaj ((1 : ℚ) / 4) F.eval) :
    ((d - 1 : Nat) : ℝ) *
        ((n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) / (2700 * ((p : ℝ) - 1) ^ 2) - 1) ≤
      Real.logb 2 (F.leafSize : ℝ) := by
  have h := rs17_formula_leaf_log_of_sqrt_lb (n := n) (p := p) (d := d) (M := 15)
    (by decide) hd F hdep (fun P D hP => (rs17_approx_maj_one_eighth_poly_lb hf hP).2 hn |>.2)
  convert h using 4; norm_num

/-- **Main `Corollary 11` Over Arbitrary Prime Fields `ZMod p` (`rs17_approx_maj_formula_exp_lb`):**
For every prime `p`, whenever `2 ≤ d` and `d ≤ Real.logb 2 n / (2 * Real.logb 2 (5400 * (p - 1)^2))`,
every `RS17Formula n p` of depth `≤ d` computing a `(1 / 4, n)`-Approximate Majority has size:
`Real.exp ((Real.log 2 / (10800 * (p - 1)^2)) * d * n ^ (1 / (2 * (d - 1)))) ≤ F.leafSize`. -/
theorem rs17_approx_maj_formula_exp_lb {n p d : Nat} [Fact p.Prime]
    (hd : 2 ≤ d)
    (hd_log : (d : ℝ) ≤
      Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2)))
    (F : RS17Formula n p) (hdep : F.depth ≤ d)
    (hf : IsApproxMaj ((1 : ℚ) / 4) F.eval) :
    Real.exp ((Real.log 2 / (10800 * ((p : ℝ) - 1) ^ 2)) * (d : ℝ) *
        (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
      (F.leafSize : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
  have h5400_gt1 : 1 < 5400 * ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hlog_den_pos : 0 < 2 * Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2) :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) h5400_gt1)
  have hlogb_n_ge : 4 * Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2) ≤ Real.logb 2 (n : ℝ) := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hmul := mul_le_mul_of_nonneg_right (h2d.trans hd_log) hlog_den_pos.le
    have hdiv : Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2)) *
        (2 * Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2)) = Real.logb 2 (n : ℝ) :=
      div_mul_cancel₀ _ hlog_den_pos.ne'
    linarith
  have hn_gt25 : 25 ≤ n := by
    have hlog25 : Real.logb 2 (25 : ℝ) < 4 * Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2) := by
      have h5400_ge : 5400 ≤ 5400 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hlb : Real.logb 2 (25 : ℝ) < Real.logb 2 (5400 : ℝ) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      have hlb2 : Real.logb 2 (5400 : ℝ) ≤ Real.logb 2 (5400 * ((p : ℝ) - 1) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h5400_ge
      have hpos_lb : 0 < Real.logb 2 (5400 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
      linarith
    have hlt_log : Real.logb 2 (25 : ℝ) < Real.logb 2 (n : ℝ) := hlog25.trans_le hlogb_n_ge
    by_contra hn_le
    have hn_r : (n : ℝ) ≤ 25 := by exact_mod_cast Nat.le_of_not_ge hn_le
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, Real.logb_zero] at hlt_log
      have : 0 < Real.logb 2 (25 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
      linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hrev := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hn_r
      linarith
  have hlog_s := rs17_approx_maj_formula_leaf_log_lb hd hn_gt25 F hdep hf
  have hmain := rs17_formula_exp_of_leaf_log (M := 15) (by decide) hd F
    (by convert hd_log using 4; norm_num) (by convert hlog_s using 5; norm_num)
  convert hmain using 4; norm_num

/-- **`Corollary 11` Under Strict `MAJ_n` (`|x|_1 > n / 2`) (`rs17_approx_maj_strict_formula_exp_lb`):**
For every prime `p`, whenever `2 ≤ d` and `d ≤ Real.logb 2 n / (2 * Real.logb 2 (9720 * (p - 1)^2))`,
every `RS17Formula n p` of depth `≤ d` computing a `(1 / 4, n)`-`IsApproxMajStrict` function has size
`Real.exp ((Real.log 2 / (19440 * (p - 1)^2)) * d * n ^ (1 / (2 * (d - 1)))) ≤ F.leafSize`. -/
theorem rs17_approx_maj_strict_formula_exp_lb {n p d : Nat} [Fact p.Prime]
    (hd : 2 ≤ d)
    (hd_log : (d : ℝ) ≤
      Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2)))
    (F : RS17Formula n p) (hdep : F.depth ≤ d)
    (hf : IsApproxMajStrict ((1 : ℚ) / 4) F.eval) :
    Real.exp ((Real.log 2 / (19440 * ((p : ℝ) - 1) ^ 2)) * (d : ℝ) *
        (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
      (F.leafSize : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
  have h9720_gt1 : 1 < 9720 * ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hlog_den_pos : 0 < 2 * Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2) :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) h9720_gt1)
  have hlogb_n_ge : 4 * Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2) ≤ Real.logb 2 (n : ℝ) := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hmul := mul_le_mul_of_nonneg_right (h2d.trans hd_log) hlog_den_pos.le
    have hdiv : Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2)) *
        (2 * Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2)) = Real.logb 2 (n : ℝ) :=
      div_mul_cancel₀ _ hlog_den_pos.ne'
    linarith
  have hn_gt255 : 255 ≤ n := by
    have hlog255 : Real.logb 2 (255 : ℝ) < 4 * Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2) := by
      have h9720_ge : 9720 ≤ 9720 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hlb : Real.logb 2 (255 : ℝ) < Real.logb 2 (9720 : ℝ) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      have hlb2 : Real.logb 2 (9720 : ℝ) ≤ Real.logb 2 (9720 * ((p : ℝ) - 1) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h9720_ge
      have hpos_lb : 0 < Real.logb 2 (9720 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
      linarith
    have hlt_log : Real.logb 2 (255 : ℝ) < Real.logb 2 (n : ℝ) := hlog255.trans_le hlogb_n_ge
    by_contra hn_le
    have hn_r : (n : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_not_ge hn_le
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, Real.logb_zero] at hlt_log
      have : 0 < Real.logb 2 (255 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
      linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hrev := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hn_r
      linarith
  have hlog_s := rs17_formula_leaf_log_of_sqrt_lb (n := n) (p := p) (d := d) (M := 27)
    (by decide) hd F hdep
    (fun P D hP => (rs17_approx_maj_strict_one_eighth_poly_lb hn_gt255 hf hP).2.2)
  have hmain := rs17_formula_exp_of_leaf_log (M := 27) (by decide) hd F
    (by convert hd_log using 4; norm_num) hlog_s
  convert hmain using 4; norm_num

/-- **`Corollary 11` Specialised to `AC⁰[⊕]` (`p = 2`) with Explicit Absolute Constants:**
For `2 ≤ d` and `d ≤ (1 / 26) * Real.logb 2 n`, any depth-`≤ d` `AC⁰[⊕]` formula computing a
`(1 / 4, n)`-Approximate Majority satisfies
`Real.exp ((Real.log 2 / 10800) * d * n ^ (1 / (2 * (d - 1)))) ≤ F.leafSize`. -/
theorem rs17_approx_maj_ac0xor_formula_exp_lb {n d : Nat}
    (hd : 2 ≤ d) (hd_log : (d : ℝ) ≤ ((1 : ℝ) / 26) * Real.logb 2 (n : ℝ))
    (F : RS17Formula n 2) (hdep : F.depth ≤ d)
    (hf : IsApproxMaj ((1 : ℚ) / 4) F.eval) :
    Real.exp ((Real.log 2 / 10800) * (d : ℝ) * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
      (F.leafSize : ℝ) := by
  have h5400_lt : Real.logb 2 (5400 * ((2 : ℝ) - 1) ^ 2) ≤ 13 := by
    have hle : (5400 * ((2 : ℝ) - 1) ^ 2 : ℝ) ≤ (2 : ℝ) ^ (13 : Nat) := by norm_num
    have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hle
    have hr : Real.logb 2 ((2 : ℝ) ^ (13 : Nat)) = 13 := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog2_pos : 0 < 2 * Real.logb 2 (5400 * ((2 : ℝ) - 1) ^ 2) :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hn_pos : 0 ≤ Real.logb 2 (n : ℝ) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith [hd_nn, hd_log]
  have hd_log_p2 : (d : ℝ) ≤
      Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (5400 * ((2 : ℝ) - 1) ^ 2)) := by
    calc (d : ℝ) ≤ Real.logb 2 (n : ℝ) / 26 := by linarith
      _ ≤ Real.logb 2 (n : ℝ) / (2 * Real.logb 2 (5400 * ((2 : ℝ) - 1) ^ 2)) :=
          div_le_div_of_nonneg_left hn_pos hlog2_pos (by linarith)
  have hmain := rs17_approx_maj_formula_exp_lb (n := n) (p := 2) hd hd_log_p2 F hdep hf
  convert hmain using 4; norm_num

/-! ## Section 4: Section 5 Extension — Coprime `MOD_p` `PARITY_n` Formula Depth Lower Bound -/

/-- `modQFun (ZMod p) 2 n` agrees identically with `parityFun (ZMod p) n`. -/
theorem modQBool_two_eq_parityBool (n : Nat) (x : Cube n) :
    modQBool 2 n x = parityBool n x := by
  dsimp only [modQBool, parityBool]
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight x) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Any `(1 / 8)`-approximating polynomial over `ZMod p` (odd prime `p ≠ 2`) for `parityBool n`
satisfies `n + 1 < 9 * (D + 2)^2`. -/
theorem rs17_parity_approx_poly_lb {p n D : Nat} [Fact p.Prime] (hne : p ≠ 2)
    {P : FuncSpace (ZMod p) n} (hP : HasDetApproxPoly (D := D) P (parityBool n) ((1 : ℚ) / 8)) :
    n + 1 < 9 * (D + 2) ^ 2 := by
  classical
  let S : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => P x = parityFun (ZMod p) n x)
  have hagree : ∀ x ∈ S, P x = modQFun (ZMod p) 2 n x := by
    intro x hx
    have h1 := (Finset.mem_filter.mp hx).2
    simpa [parityFun, modQFun, modQBool_two_eq_parityBool] using h1
  have hSc_sub : Sᶜ ⊆ Finset.univ.filter (fun x : Cube n => P x ≠ boolToField (ZMod p) (parityBool n x)) := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
    exact hx
  have hSc_card : (Sᶜ.card : ℚ) ≤ ((1 : ℚ) / 8) * (2 ^ n : ℚ) := by
    have : Sᶜ.card ≤ (Finset.univ.filter (fun x : Cube n => P x ≠ boolToField (ZMod p) (parityBool n x))).card :=
      Finset.card_le_card hSc_sub
    exact (by exact_mod_cast this : (Sᶜ.card : ℚ) ≤ _).trans hP.2
  by_contra hle
  push Not at hle
  have hsmol := (smol93_mod_q_approx_lb_over_fp (p := p) (q := 2)
    Nat.prime_two hne (by omega : 0 ≤ n) P hP.1 S hagree).2.1 3 (by simpa using hle)
  have hsmol_q : (2 : ℚ) * (2 ^ n : ℚ) ≤ 6 * (Sᶜ.card : ℚ) := by
    have hnat : 2 * 2 ^ n ≤ 6 * Sᶜ.card := by simpa using hsmol
    exact_mod_cast hnat
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  linarith [hsmol_q, hSc_card]

/-- Elementary inequality `Real.log y ≤ 2 * Real.sqrt y` for every `0 < y`. -/
theorem rs17_real_log_le_two_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 := Real.log_le_sub_one_of_pos hs
  have hsq : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy.le).symm
  have hlog_eq : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [hsq]
    rw [Real.log_mul hs.ne' hs.ne']
    ring
  linarith

/-- Sub-logarithmic `Theorem 10` exponential bound:
`(B * (L / r + 1)) ^ r ≤ Real.exp (2 * Real.sqrt (B * r * (L + r)))` for `1 ≤ B`, `1 ≤ r`, `0 ≤ L`. -/
theorem rs17_thm10_sublog_bound {B r L : ℝ} (hB : 1 ≤ B) (hr : 1 ≤ r) (hL : 0 ≤ L) :
    (B * (L / r + 1)) ^ r ≤ Real.exp (2 * Real.sqrt (B * r * (L + r))) := by
  let y := B * (L / r + 1)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hr_pos : 0 < r := by linarith
  have hlog := rs17_real_log_le_two_sqrt hy_pos
  have hr_log : r * Real.log y ≤ 2 * Real.sqrt (B * r * (L + r)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog hr_pos.le
    have heq_sq : r * (2 * Real.sqrt y) = 2 * Real.sqrt (B * r * (L + r)) := by
      have hsq : Real.sqrt (r ^ 2 * y) = r * Real.sqrt y := by
        rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
      have hid : r ^ 2 * y = B * r * (L + r) := by
        dsimp [y]; field_simp [hr_pos.ne']
      rw [← mul_assoc, mul_comm r 2, mul_assoc, ← hsq, hid]
    linarith
  rw [Real.rpow_def_of_pos hy_pos]
  exact Real.exp_le_exp.mpr (by linarith [hr_log])

/-- **`Section 5` Extension (`PARITY_n` Depth Lower Bound Over Every Odd Prime `p ≠ 2`):**
For every odd prime `p ≠ 2`, polynomial size constant `A ≥ 1`, and exponent `k`, there exist explicit
positive `c > 0` and threshold `N₀ : Nat` such that every `n ≥ N₀` and every `F : RS17Formula n p`
computing `parityBool n` with `F.leafSize ≤ A * (n + 2)^k` satisfies `c * Real.log n ≤ F.depth`. -/
theorem rs17_parity_ac0modp_formula_depth_lb {p A k : Nat} [Fact p.Prime] (hne : p ≠ 2)
    (_hA : 1 ≤ A) :
    ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧
      ∀ (n : Nat), N₀ ≤ n →
        ∀ (F : RS17Formula n p),
          (∀ x : Cube n, F.eval x = parityBool n x) →
          F.leafSize ≤ A * (n + 2) ^ k →
          c * Real.log (n : ℝ) ≤ (F.depth : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_r : ((p - 1 : Nat) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1_ge1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    rw [← hp1_r]; exact_mod_cast (by omega : 1 ≤ p - 1)
  let c : ℝ := 1 / (16000 * ((p : ℝ) - 1) * ((k + 1 : Nat) : ℝ))
  let N₀ : Nat := max (max A 100) (max (9 * (3 * p) ^ 2) ((450 * p ^ 2) ^ 2 + 100))
  refine ⟨c, N₀, by dsimp [c]; positivity, fun n hn F heval hsz => ?_⟩
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_right A 100) (le_max_left _ _)) hn
  have hn_A : A ≤ n := le_trans (le_trans (le_max_left A 100) (le_max_left _ _)) hn
  have hn_d1 : 9 * (3 * p) ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_asym : (450 * p ^ 2) ^ 2 + 100 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hdepth2 : 2 ≤ F.depth := by
    by_contra hlt2
    have hdep1 : F.depth ≤ 0 + 1 := by omega
    obtain ⟨D, hD_bd, P, hP⟩ := rs17_ac0p_formula_prob_poly_exists 0 F hdep1
    obtain ⟨ω, hω⟩ := probPoly_exists_det_approx hP
    have hω_par : HasDetApproxPoly (D := D) (P.poly ω) (parityBool n) ((1 : ℚ) / 8) := by
      refine ⟨hω.1, ?_⟩
      simpa [fun x => heval x] using hω.2
    have hlb := rs17_parity_approx_poly_lb hne hω_par
    have hD_le : D ≤ 3 * (p - 1) := by
      have h0 : (D : ℝ) ≤ 3 * ((p : ℝ) - 1) := by simpa [thm10Bound] using hD_bd
      have hnat_r : (D : ℝ) ≤ ((3 * (p - 1) : Nat) : ℝ) := by push_cast; rw [hp1_r]; exact h0
      exact_mod_cast hnat_r
    have hmul : D + 2 ≤ 3 * p := by omega
    have hbd : n + 1 < 9 * (3 * p) ^ 2 :=
      hlb.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmul 2))
    omega
  by_contra hlt_dep
  push Not at hlt_dep
  let d := F.depth - 1
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hd_le_dep : (d : ℝ) ≤ (F.depth : ℝ) := by exact_mod_cast Nat.sub_le F.depth 1
  have hdep_eq : F.depth ≤ d + 1 := by dsimp [d]; omega
  obtain ⟨D, hD_bd, P, hP⟩ := rs17_ac0p_formula_prob_poly_exists d F hdep_eq
  obtain ⟨ω, hω⟩ := probPoly_exists_det_approx hP
  have hω_par : HasDetApproxPoly (D := D) (P.poly ω) (parityBool n) ((1 : ℚ) / 8) := by
    refine ⟨hω.1, ?_⟩
    simpa [fun x => heval x] using hω.2
  have hlb := rs17_parity_approx_poly_lb hne hω_par
  let Λ : ℝ := Real.log ((n + 2 : Nat) : ℝ)
  have hn2_ge3 : (3 : ℝ) ≤ ((n + 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2)
  have hΛ_pos : 0 < Λ := Real.log_pos (by linarith)
  have hc_lt_lam : (d : ℝ) < c * Λ := by
    have hlog_le : Real.log (n : ℝ) ≤ Λ :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 2))
    have hc_pos : 0 < c := by dsimp [c]; positivity
    linarith [hd_le_dep, hlt_dep, mul_le_mul_of_nonneg_left hlog_le hc_pos.le]
  let L : ℝ := Real.logb 2 (F.leafSize : ℝ)
  have hL_nn : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast F.one_le_leafSize)
  have hL_le : L ≤ 2 * ((k + 1 : Nat) : ℝ) * Λ := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsz_r : (F.leafSize : ℝ) ≤ ((n + 2 : Nat) : ℝ) ^ (k + 1) := by
      have hA_le : A ≤ n + 2 := by omega
      have h1 : F.leafSize ≤ (n + 2) * (n + 2) ^ k := hsz.trans (Nat.mul_le_mul_right _ hA_le)
      have h2 : (n + 2) * (n + 2) ^ k = (n + 2) ^ (k + 1) := by rw [pow_succ']
      exact_mod_cast h1.trans_eq h2
    have hlog_s : Real.log (F.leafSize : ℝ) ≤ ((k + 1 : Nat) : ℝ) * Λ := by
      have hs_pos : (0 : ℝ) < (F.leafSize : ℝ) := Nat.cast_pos.mpr F.one_le_leafSize
      calc Real.log (F.leafSize : ℝ)
          ≤ Real.log (((n + 2 : Nat) : ℝ) ^ (k + 1)) := Real.log_le_log hs_pos hsz_r
        _ = ((k + 1 : Nat) : ℝ) * Λ := Real.log_pow _ _
    dsimp [L]
    rw [Real.logb]
    calc Real.log (F.leafSize : ℝ) / Real.log 2
        ≤ Real.log (F.leafSize : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast F.one_le_leafSize))
            (by norm_num) hlog2_ge
      _ = 2 * Real.log (F.leafSize : ℝ) := by ring
      _ ≤ 2 * (((k + 1 : Nat) : ℝ) * Λ) := mul_le_mul_of_nonneg_left hlog_s (by norm_num)
      _ = 2 * ((k + 1 : Nat) : ℝ) * Λ := by ring
  let B : ℝ := 60 * ((p : ℝ) - 1)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hd_r1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hsub := rs17_thm10_sublog_bound hB1 hd_r1 hL_nn
  have hmul_c_le : B * (d : ℝ) * (L + (d : ℝ)) ≤ (1 / 64 : ℝ) * Λ ^ 2 := by
    have hc_le1 : c ≤ 1 := by
      dsimp [c]
      rw [div_le_one (by positivity)]
      have hk1_r : (1 : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      nlinarith [hp1_ge1, hk1_r]
    have hLd : L + (d : ℝ) ≤ 3 * ((k + 1 : Nat) : ℝ) * Λ := by
      have hk1_r : (1 : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have h1 : (d : ℝ) ≤ c * Λ := hc_lt_lam.le
      have h2 : c * Λ ≤ ((k + 1 : Nat) : ℝ) * Λ :=
        mul_le_mul_of_nonneg_right (hc_le1.trans hk1_r) hΛ_pos.le
      linarith [hL_le, h1, h2]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1 : B * (d : ℝ) ≤ B * (c * Λ) := mul_le_mul_of_nonneg_left hc_lt_lam.le (by positivity)
    have h2 : B * (d : ℝ) * (L + (d : ℝ)) ≤ (B * (c * Λ)) * (3 * ((k + 1 : Nat) : ℝ) * Λ) :=
      mul_le_mul h1 hLd (by positivity) (by positivity)
    have hid : (B * (c * Λ)) * (3 * ((k + 1 : Nat) : ℝ) * Λ) = (180 / 16000 : ℝ) * Λ ^ 2 := by
      have hk_ne : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have hp_ne : ((p : ℝ) - 1) ≠ 0 := by linarith
      dsimp [B, c]; field_simp [hk_ne, hp_ne]; ring
    linarith [h2, hid, sq_nonneg Λ]
  have hsqrt_bd : 2 * Real.sqrt (B * (d : ℝ) * (L + (d : ℝ))) ≤ Λ / 4 := by
    have h1 : Real.sqrt (B * (d : ℝ) * (L + (d : ℝ))) ≤ Real.sqrt ((Λ / 8) ^ 2) := by
      apply Real.sqrt_le_sqrt
      linarith [hmul_c_le]
    rw [Real.sqrt_sq (by linarith [hΛ_pos])] at h1
    linarith
  have hD_n14 : (D : ℝ) ≤ 3 * ((p : ℝ) - 1) * ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow_le : (B * (L / (d : ℝ) + 1)) ^ d ≤ ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsub' : (B * (L / (d : ℝ) + 1)) ^ (d : ℝ) ≤
          Real.exp (2 * Real.sqrt (B * (d : ℝ) * (L + (d : ℝ)))) := by
        simpa [Real.rpow_natCast] using hsub
      have h1 : (B * (L / (d : ℝ) + 1)) ^ (d : ℝ) ≤ Real.exp (Λ / 4) :=
        hsub'.trans (Real.exp_le_exp.mpr hsqrt_bd)
      have hrhs : Real.exp (Λ / 4) = ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos (by linarith [hn2_ge3])]
        congr 1; ring
      simpa [Real.rpow_natCast, hrhs] using h1
    calc (D : ℝ) ≤ thm10Bound p F.leafSize d := hD_bd
      _ = 3 * ((p : ℝ) - 1) * (B * (L / (d : ℝ) + 1)) ^ d := by
          unfold thm10Bound; dsimp [B, L]; ring_nf
      _ ≤ 3 * ((p : ℝ) - 1) * ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hD_big : (D : ℝ) + 2 ≤ 5 * (p : ℝ) * ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4) := by
    have hn1_le : (1 : ℝ) ≤ ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith [hn2_ge3]) (by norm_num)
    have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    nlinarith [hD_n14, hp_r, hn1_le]
  have hsq_n2 : (((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((n + 2 : Nat) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hn2_ge3]), Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hnlb_r : ((n + 1 : Nat) : ℝ) < 225 * (p : ℝ) ^ 2 * Real.sqrt ((n + 2 : Nat) : ℝ) := by
    have h1 : ((n + 1 : Nat) : ℝ) < 9 * ((D : ℝ) + 2) ^ 2 := by exact_mod_cast hlb
    have h2 : 9 * ((D : ℝ) + 2) ^ 2 ≤
        9 * (5 * (p : ℝ) * ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD_big 2) (by norm_num)
    have h3 : 9 * (5 * (p : ℝ) * ((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 =
        225 * (p : ℝ) ^ 2 * (((n + 2 : Nat) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
    rw [h3, hsq_n2] at h2
    linarith
  have hn_sq_contra : 225 * (p : ℝ) ^ 2 * Real.sqrt ((n + 2 : Nat) : ℝ) ≤ ((n + 1 : Nat) : ℝ) := by
    have hsqrt_le : Real.sqrt ((n + 2 : Nat) : ℝ) ≤ Real.sqrt (2 * ((n + 1 : Nat) : ℝ)) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have h2sq : (225 * (p : ℝ) ^ 2 * Real.sqrt (2 * ((n + 1 : Nat) : ℝ))) ^ 2 ≤
        (((n + 1 : Nat) : ℝ)) ^ 2 := by
      have hn1_pos : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by positivity
      have hsq_lhs : (225 * (p : ℝ) ^ 2 * Real.sqrt (2 * ((n + 1 : Nat) : ℝ))) ^ 2 =
          (2 * 225 ^ 2 * (p : ℝ) ^ 4) * ((n + 1 : Nat) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hbound_nat : 2 * 225 ^ 2 * p ^ 4 ≤ n + 1 := by
        calc 2 * 225 ^ 2 * p ^ 4 ≤ (450 * p ^ 2) ^ 2 := by nlinarith
          _ ≤ n + 1 := by omega
      have hbound_r : (2 * 225 ^ 2 * (p : ℝ) ^ 4 : ℝ) ≤ ((n + 1 : Nat) : ℝ) := by
        exact_mod_cast hbound_nat
      calc (225 * (p : ℝ) ^ 2 * Real.sqrt (2 * ((n + 1 : Nat) : ℝ))) ^ 2
          = (2 * 225 ^ 2 * (p : ℝ) ^ 4) * ((n + 1 : Nat) : ℝ) := hsq_lhs
        _ ≤ ((n + 1 : Nat) : ℝ) * ((n + 1 : Nat) : ℝ) :=
            mul_le_mul_of_nonneg_right hbound_r hn1_pos.le
        _ = ((n + 1 : Nat) : ℝ) ^ 2 := (sq _).symm
    have hmain := (abs_le_of_sq_le_sq' h2sq (by positivity)).2
    have hpos_left : 225 * (p : ℝ) ^ 2 * Real.sqrt ((n + 2 : Nat) : ℝ) ≤
        225 * (p : ℝ) ^ 2 * Real.sqrt (2 * ((n + 1 : Nat) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith
  linarith

end PNP.RS17ApproxMajFormulaLBTheorem
