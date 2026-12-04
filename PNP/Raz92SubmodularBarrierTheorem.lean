/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Raz92SubmodularMeasureCore
import PNP.Raz92LinearCeilingProofCore

/-!
# Razborov's Submodular Barrier Theorem, Tightness Witnesses, and Escape via Khrapchenko

This module establishes the main barrier theorem and matching tightness witnesses of Alexander A.
Razborov, *On Submodular Complexity Measures*, in *Boolean Function Complexity* (London
Mathematical Society Lecture Note Series 169, ed. M. S. Paterson, Cambridge University Press),
pp. 76–83 (1992), `doi:10.1017/cbo9780511526633.007`.

## Main Components

1. **Flagship Submodular Barrier Theorems (`Section 1`):**
   - `raz92_submodular_barrier` and `raz92_no_superlinear_lb_via_submodular`: every unit-normalized
     `SubmodularMeasure n` satisfies `μ(f) + μ(¬f) ≤ 4n - 2` (`1 ≤ n`), `μ(f) ≤ 4n`, `μ(f) ≤ 2n`
     for complement-symmetric measures (`≤ 2n - 1` when `1 ≤ n`), and `μ(f) + μ(¬f) ≤ 4` at `n = 2`.
     Hence no submodular formal complexity measure can certify a superlinear De Morgan formula,
     general formula, `B_2` formula, or DAG circuit lower bound exceeding `4n - 2`.
2. **Tightness I — Linear Attainment via `avgSens` and `parityBiasedMeasure` (`Section 2`):**
   - `avgSensMeasure n` is a `SymmetricSubmodularMeasure n` attaining `n` on `parityFn n`.
   - `parityBiasedMeasure n hn` (`2 ≤ n`), defined by `avgSens(f) + (n / 2^{n-1}) · (|f⁻¹(1) ∩ ODD|
     - |f⁻¹(1) ∩ EVEN|)`, is an explicit asymmetric `SubmodularMeasure n` attaining **`2n`** on
     `parityFn n` (matching the `n = 2` optimal ceiling `4` with equality and standing within `< 2`
     of `4n - 2` asymptotically).
3. **Tightness II — Quadratic `n²` Escape via Khrapchenko's Non-Submodular Measure (`Section 3`):**
   - Exact 1971 Khrapchenko measure `khrapchenkoMeasure n : FormalComplexityMeasure n` (`sup` of
     `|E(A, B)|² / (|A| · |B|)` over `A ⊆ f⁻¹(1)`, `B ⊆ f⁻¹(0)`), proved via Cauchy–Schwarz,
     attaining `n²` on `parityFn n` and explicitly violating submodularity at `n = 2` on
     `(fnVar 0, fnVar 1)` (`1 + 1 < 2 + 2`).
4. **Tightness III — Exponential Shannon Counting Contrast (`Section 4`):**
   - Constructive Shannon counting bounds proving existence of hard Boolean functions `f : BoolFn n`
     with `minDeMorganLeafSize f > 2^n / (4 (log₂ n + 4))` (`n ≥ 4`) and DAG circuit size
     `> 2^n / (4n)` (`n ≥ 10`), while every `SubmodularMeasure n` remains bounded by `4n - 2`.
-/

namespace PNP.Raz92SubmodularBarrierTheorem

open scoped BigOperators
open PNP.Raz92SubmodularMeasureCore
open PNP.Raz92LinearCeilingProofCore

/-! ## Section 1: Main Submodular Complexity Measure Barrier Theorems -/

/-- **Razborov's 1992 Submodular Barrier Theorem:**
Every unit-normalized `SubmodularMeasure n` is bounded unconditionally by `4n` (and `4n - 2`
for `1 ≤ n`), every `SymmetricSubmodularMeasure n` by `2n` (and `2n - 1` for `1 ≤ n`), and
at `n = 2` the pair `μ(f) + μ(¬f)` never exceeds `4 = 2n`. -/
theorem raz92_submodular_barrier (n : Nat) :
    (∀ (μ : SubmodularMeasure n) (f : BoolFn n),
      μ.val f ≤ 4 * (n : ℝ) ∧
      (1 ≤ n → μ.val f + μ.val (fnNot f) ≤ 4 * (n : ℝ) - 2 ∧ μ.val f ≤ 4 * (n : ℝ) - 2)) ∧
    (∀ (μ : SymmetricSubmodularMeasure n) (f : BoolFn n),
      μ.val f ≤ 2 * (n : ℝ) ∧ (1 ≤ n → μ.val f ≤ 2 * (n : ℝ) - 1)) := by
  refine ⟨fun μ f => ?_, fun μ f => ?_⟩
  · have h := raz92_linear_ceiling_sharp μ f
    exact ⟨h.2, h.1⟩
  · have h := raz92_symmetric_linear_ceiling μ f
    exact ⟨h.2, h.1⟩

/-- **Formula & Circuit Superlinear Barrier:**
No `SubmodularMeasure n` can yield a De Morgan formula leaf-size lower bound `T > 4n - 2`
(`1 ≤ n`) or `T > 4n` (all `n`). Moreover, every `B2FormalMeasure n` caps `parityFn n` at `n`,
even though `DeMorganFormula` lower bounds can reach `n²`. -/
theorem raz92_no_superlinear_lb_via_submodular (n : Nat) :
    (∀ (T : ℝ), (1 ≤ n → 4 * (n : ℝ) - 2 < T) → 4 * (n : ℝ) < T →
      ∀ (μ : SubmodularMeasure n) (f : BoolFn n), ¬(T ≤ μ.val f)) ∧
    (∀ (μ : SubmodularMeasure n) (φ : DeMorganFormula n),
      μ.val φ.eval ≤ (φ.leafSize : ℝ) ∧ μ.val φ.eval ≤ 4 * (n : ℝ)) ∧
    (∀ (μ : SubmodularMeasure n) (φ : GeneralFormula n),
      μ.val φ.eval ≤ (φ.leafSize : ℝ) ∧ μ.val φ.eval ≤ 4 * (n : ℝ)) ∧
    (∀ (μ : B2FormalMeasure n), μ.val (parityFn n) ≤ (n : ℝ)) := by
  refine ⟨fun T _ hT μ f hle => ?_, fun μ φ => ?_, fun μ φ => ?_, fun μ => ?_⟩
  · have h4 := (raz92_linear_ceiling_sharp μ f).2
    linarith
  · exact ⟨submodularMeasure_le_leafSize μ φ rfl, (raz92_linear_ceiling_sharp μ φ.eval).2⟩
  · exact ⟨formalMeasure_le_generalLeafSize μ.toFormalMeasure φ rfl,
      (raz92_linear_ceiling_sharp μ φ.eval).2⟩
  · exact b2FormalMeasure_parity_le μ

/-- Refuting superlinear lower bounds strictly above `4n - 2` for `1 ≤ n` via submodularity. -/
theorem raz92_barrier_above_4n_sub_2 {n : Nat} (hn : 1 ≤ n) (T : ℝ)
    (hT : 4 * (n : ℝ) - 2 < T) (μ : SubmodularMeasure n) (f : BoolFn n) :
    ¬(T ≤ μ.val f) := by
  intro hle
  have h := ((raz92_linear_ceiling_sharp μ f).1 hn).2
  linarith

/-- Matrix rank over any field, subspace-finrank connectivity over any field, and Shannon
mutual information all succumb unconditionally to the `4n - 2` / `2n - 1` linear ceiling. -/
theorem canonical_measures_capped_linear {n : Nat} (f : BoolFn n) :
    (∀ {U V F : Type} [Fintype U] [Fintype V] [Field F]
      (A : Matrix U V F) (πU : U → Fin n → Bool) (πV : V → Fin n → Bool),
      (matrixRankMeasure A πU πV).val f ≤ 4 * (n : ℝ)) ∧
    (∀ {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
      (vec : (Fin n → Bool) → V),
      (matroidConnMeasure (linearSubspaceRankFn (F := F) vec)).val f ≤ 2 * (n : ℝ)) ∧
    (∀ {m : Nat} (P : ProbDist (Fin m → Bool)) (S : (Fin n → Bool) → Finset (Fin m)),
      (shannonMutualInfoMeasure P S).val f ≤ 2 * (n : ℝ)) := by
  refine ⟨fun A πU πV => ?_, fun vec => ?_, fun P S => ?_⟩
  · exact (raz92_linear_ceiling_sharp (matrixRankMeasure A πU πV) f).2
  · exact (raz92_symmetric_linear_ceiling (matroidConnMeasure (linearSubspaceRankFn vec)) f).2
  · exact (raz92_symmetric_linear_ceiling (shannonMutualInfoMeasure P S) f).2

/-! ## Section 2: Tightness Witnesses Attaining `n` and `2n` on Parity -/

/-- Symmetric submodular tightness: `avgSensMeasure n` is a `SymmetricSubmodularMeasure n`
attaining exact value `n` on `parityFn n`. -/
theorem symmetric_avgSens_attains_n (n : Nat) :
    (avgSensMeasure n).val (parityFn n) = (n : ℝ) :=
  avgSens_parityFn n

/-- Number of inputs `x` with `f x = true` and odd Hamming weight (`parityFn n x = true`). -/
def oddTrueCount {n : Nat} (f : BoolFn n) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => f x && parityFn n x).card

/-- Number of inputs `x` with `f x = true` and even Hamming weight (`parityFn n x = false`). -/
def evenTrueCount {n : Nat} (f : BoolFn n) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => f x && !(parityFn n x)).card

private def dirOutCount {n : Nat} (f : BoolFn n) : Nat :=
  (Finset.univ.filter fun p : (Fin n → Bool) × Fin n => f p.1 && !(f (flipBit p.1 p.2))).card

private theorem edgeBoundaryCount_eq_two_dirOut {n : Nat} (f : BoolFn n) :
    edgeBoundaryCount f = 2 * dirOutCount f := by
  unfold edgeBoundaryCount dirOutCount
  let S := (Finset.univ : Finset ((Fin n → Bool) × Fin n)).filter
    fun p => f p.1 != f (flipBit p.1 p.2)
  let S₁ := S.filter fun p => f p.1
  let S₂ := S.filter fun p => !(f p.1)
  have hpart : S = S₁ ∪ S₂ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]; cases f p.1 <;> simp
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 => by
    simp_all
  have hS1 : S₁.card = (Finset.univ.filter fun p : (Fin n → Bool) × Fin n =>
      f p.1 && !(f (flipBit p.1 p.2))).card := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₁]
    cases f p.1 <;> cases f (flipBit p.1 p.2) <;> simp
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ => (flipBit p.1 p.2, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₁, S₂] at hp ⊢
      rw [flipBit_flipBit]
      rcases hp with ⟨hneq, htrue⟩
      cases hf2 : f (flipBit p.1 p.2)
      · exact ⟨by simp [htrue], rfl⟩
      · simp [htrue, hf2] at hneq
    · intro p₁ _ p₂ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      rw [h2] at h1
      exact Prod.ext (flipBit_injective p₂.2 h1) h2
    · intro q hq
      refine ⟨(flipBit q.1 q.2, q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S₁, S₂] at hq ⊢
        rw [flipBit_flipBit]
        rcases hq with ⟨hneq, hfalse⟩
        cases hq1 : f q.1
        · cases hf2 : f (flipBit q.1 q.2)
          · simp [hq1, hf2] at hneq
          · exact ⟨rfl, rfl⟩
        · simp [hq1] at hfalse
      · ext <;> simp
  change S.card = 2 * (Finset.univ.filter fun p : (Fin n → Bool) × Fin n =>
    f p.1 && !(f (flipBit p.1 p.2))).card
  rw [hpart, Finset.card_union_of_disjoint hdisj, ← hbij, hS1, two_mul]

private theorem odd_even_diff_le_dirOut {n : Nat} (f : BoolFn n) :
    oddTrueCount f * n ≤ dirOutCount f + evenTrueCount f * n ∧
    evenTrueCount f * n ≤ dirOutCount f + oddTrueCount f * n := by
  have hstep : ∀ (target : Bool),
      (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == target)).card * n ≤
      dirOutCount f +
      (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == !target)).card * n := by
    intro target
    let U := (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == target)) ×ˢ
      (Finset.univ : Finset (Fin n))
    let U₀ := U.filter fun p => !(f (flipBit p.1 p.2))
    let U₁ := U.filter fun p => f (flipBit p.1 p.2)
    let V := (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == !target)) ×ˢ
      (Finset.univ : Finset (Fin n))
    have hU : U.card =
        (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == target)).card * n := by
      simp [U, Finset.card_product]
    have hV : V.card =
        (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == !target)).card * n := by
      simp [V, Finset.card_product]
    have hsplit : U.card = U₀.card + U₁.card := by
      have hu : U = U₀ ∪ U₁ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, U₀, U₁]; cases f (flipBit p.1 p.2) <;> simp
      have hd : Disjoint U₀ U₁ := Finset.disjoint_filter.mpr fun p _ h1 h2 => by simp_all
      rw [hu, Finset.card_union_of_disjoint hd]
    have hU0 : U₀.card ≤ dirOutCount f := by
      unfold dirOutCount
      refine Finset.card_le_card fun p hp => ?_
      simp only [U₀, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hp.1.1).1, hp.2⟩
    have hU1 : U₁.card ≤ V.card := by
      refine Finset.card_le_card_of_injOn (fun p => (flipBit p.1 p.2, p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, U₁, U, V, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, and_true, Bool.and_eq_true, parityFn_flipBit] at hp ⊢
        rcases hp with ⟨⟨_, hpar⟩, hft⟩
        exact ⟨hft, by cases hpn : parityFn n p.1 <;> cases target <;> simp_all⟩
      · intro p₁ _ p₂ _ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rw [h2] at h1
        exact Prod.ext (flipBit_injective p₂.2 h1) h2
    omega
  have ho : oddTrueCount f =
      (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == true)).card := by
    unfold oddTrueCount; congr 1; ext x; cases f x <;> cases parityFn n x <;> simp
  have he : evenTrueCount f =
      (Finset.univ.filter fun x : Fin n → Bool => f x && (parityFn n x == false)).card := by
    unfold evenTrueCount; congr 1; ext x; cases f x <;> cases parityFn n x <;> simp
  rw [ho, he]
  exact ⟨hstep true, hstep false⟩

private theorem flipBit_count_balance {n : Nat} (f : BoolFn n) (k : Fin n)
    (hinv : ∀ x, f (flipBit x k) = f x) :
    oddTrueCount f = evenTrueCount f := by
  unfold oddTrueCount evenTrueCount
  refine Finset.card_bij (fun x _ => flipBit x k) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hx ⊢
    rw [hinv x, parityFn_flipBit]
    simp [hx.1, hx.2]
  · intro x _ y _ heq
    exact flipBit_injective k heq
  · intro y hy
    refine ⟨flipBit y k, ?_, flipBit_flipBit y k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hy ⊢
    rw [hinv y, parityFn_flipBit]
    cases hp : parityFn n y <;> simp_all

/-- Asymmetric parity-biased measure:
`avgSens(f) + ((oddTrueCount f - evenTrueCount f) * n) / 2^(n - 1)` (`0` when `n = 0`). -/
noncomputable def parityBiasedVal {n : Nat} (f : BoolFn n) : ℝ :=
  if n = 0 then 0 else
    avgSens f +
      (((oddTrueCount f : ℝ) - (evenTrueCount f : ℝ)) * (n : ℝ)) / ((2 ^ (n - 1) : Nat) : ℝ)

private theorem parityBiasedVal_nonneg {n : Nat} (f : BoolFn n) : 0 ≤ parityBiasedVal f := by
  unfold parityBiasedVal
  split_ifs with h0
  · exact le_refl 0
  · have hdiff := (odd_even_diff_le_dirOut f).2
    have hed := edgeBoundaryCount_eq_two_dirOut f
    have hnat : 2 * evenTrueCount f * n ≤ edgeBoundaryCount f + 2 * oddTrueCount f * n := by
      calc 2 * evenTrueCount f * n = 2 * (evenTrueCount f * n) := mul_assoc _ _ _
        _ ≤ 2 * (dirOutCount f + oddTrueCount f * n) := Nat.mul_le_mul_left 2 hdiff
        _ = 2 * dirOutCount f + 2 * oddTrueCount f * n := by ring
        _ = edgeBoundaryCount f + 2 * oddTrueCount f * n := by rw [hed]
    have hreal : 2 * (evenTrueCount f : ℝ) * (n : ℝ) ≤
        (edgeBoundaryCount f : ℝ) + 2 * (oddTrueCount f : ℝ) * (n : ℝ) := by
      exact_mod_cast hnat
    have hpow : (2 ^ n : Nat) = 2 * 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp [pow_succ, mul_comm]
    have hpos : (0 : ℝ) < ((2 ^ (n - 1) : Nat) : ℝ) := by positivity
    have havg : avgSens f = (edgeBoundaryCount f : ℝ) / (2 * ((2 ^ (n - 1) : Nat) : ℝ)) := by
      simp only [avgSens, h0, ↓reduceIte, hpow, Nat.cast_mul, Nat.cast_ofNat]
    rw [havg]
    have heq :
        (edgeBoundaryCount f : ℝ) / (2 * ((2 ^ (n - 1) : Nat) : ℝ)) +
          (((oddTrueCount f : ℝ) - (evenTrueCount f : ℝ)) * (n : ℝ)) / ((2 ^ (n - 1) : Nat) : ℝ) =
        ((edgeBoundaryCount f : ℝ) + 2 * (oddTrueCount f : ℝ) * (n : ℝ) -
          2 * (evenTrueCount f : ℝ) * (n : ℝ)) / (2 * ((2 ^ (n - 1) : Nat) : ℝ)) := by
      field_simp [hpos.ne']
      ring
    rw [heq]
    exact div_nonneg (by linarith) (by positivity)

private theorem oddEvenCount_modular {n : Nat} (f g : BoolFn n) :
    oddTrueCount (fnOr f g) + oddTrueCount (fnAnd f g) = oddTrueCount f + oddTrueCount g ∧
    evenTrueCount (fnOr f g) + evenTrueCount (fnAnd f g) = evenTrueCount f + evenTrueCount g := by
  have hmod : ∀ (sel : (Fin n → Bool) → Bool),
      (Finset.univ.filter fun x => fnOr f g x && sel x).card +
      (Finset.univ.filter fun x => fnAnd f g x && sel x).card =
      (Finset.univ.filter fun x => f x && sel x).card +
      (Finset.univ.filter fun x => g x && sel x).card := by
    intro sel
    let ind (h : BoolFn n) (x : Fin n → Bool) : Nat := if h x && sel x then 1 else 0
    have hc (h : BoolFn n) :
        (Finset.univ.filter fun x => h x && sel x).card = ∑ x : Fin n → Bool, ind h x := by
      rw [Finset.card_filter]
    rw [hc, hc, hc, hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ind, fnOr, fnAnd]
    rcases Bool.eq_false_or_eq_true (f x) with hf | hf <;>
      rcases Bool.eq_false_or_eq_true (g x) with hg | hg <;>
      rcases Bool.eq_false_or_eq_true (sel x) with hs | hs <;>
      · simp only [hf, hg, hs]; decide
  exact ⟨hmod (parityFn n), hmod (fun x => !(parityFn n x))⟩

private theorem parityBiasedVal_submod {n : Nat} (f g : BoolFn n) :
    parityBiasedVal (fnOr f g) + parityBiasedVal (fnAnd f g) ≤
      parityBiasedVal f + parityBiasedVal g := by
  unfold parityBiasedVal
  split_ifs with h0
  · norm_num
  · have havg := avgSens_submod f g
    obtain ⟨ho, he⟩ := oddEvenCount_modular f g
    have hoR : (oddTrueCount (fnOr f g) : ℝ) + (oddTrueCount (fnAnd f g) : ℝ) =
        (oddTrueCount f : ℝ) + (oddTrueCount g : ℝ) := by exact_mod_cast ho
    have heR : (evenTrueCount (fnOr f g) : ℝ) + (evenTrueCount (fnAnd f g) : ℝ) =
        (evenTrueCount f : ℝ) + (evenTrueCount g : ℝ) := by exact_mod_cast he
    have hmod :
        (((oddTrueCount (fnOr f g) : ℝ) - (evenTrueCount (fnOr f g) : ℝ)) * (n : ℝ)) /
          ((2 ^ (n - 1) : Nat) : ℝ) +
        (((oddTrueCount (fnAnd f g) : ℝ) - (evenTrueCount (fnAnd f g) : ℝ)) * (n : ℝ)) /
          ((2 ^ (n - 1) : Nat) : ℝ) =
        (((oddTrueCount f : ℝ) - (evenTrueCount f : ℝ)) * (n : ℝ)) /
          ((2 ^ (n - 1) : Nat) : ℝ) +
        (((oddTrueCount g : ℝ) - (evenTrueCount g : ℝ)) * (n : ℝ)) /
          ((2 ^ (n - 1) : Nat) : ℝ) := by
      have hdiff :
          ((oddTrueCount (fnOr f g) : ℝ) - (evenTrueCount (fnOr f g) : ℝ)) +
          ((oddTrueCount (fnAnd f g) : ℝ) - (evenTrueCount (fnAnd f g) : ℝ)) =
          ((oddTrueCount f : ℝ) - (evenTrueCount f : ℝ)) +
          ((oddTrueCount g : ℝ) - (evenTrueCount g : ℝ)) := by
        linarith [hoR, heR]
      rw [← add_div, ← add_div]
      congr 1
      rw [← add_mul, ← add_mul, hdiff]
    linarith

/-- For every `n ≥ 2`, `parityBiasedMeasure n hn` is a valid unit-normalized `SubmodularMeasure n`
attaining exact complexity `2 * n` on `parityFn n`. -/
noncomputable def parityBiasedMeasure (n : Nat) (hn : 2 ≤ n) : SubmodularMeasure n where
  val := parityBiasedVal
  nonneg := parityBiasedVal_nonneg
  zero_eq := by
    have hne : n ≠ 0 := by omega
    have h0o : oddTrueCount (fnZero n) = 0 := by
      unfold oddTrueCount; simp [fnZero]
    have h0e : evenTrueCount (fnZero n) = 0 := by
      unfold evenTrueCount; simp [fnZero]
    simp only [parityBiasedVal, hne, ↓reduceIte, avgSens_const.1, h0o, h0e, Nat.cast_zero, sub_self,
      zero_mul, zero_div, add_zero]
  one_eq := by
    have hne : n ≠ 0 := by omega
    have hbal := flipBit_count_balance (fnOne n) ⟨0, by omega⟩ (fun _ => rfl)
    simp only [parityBiasedVal, hne, ↓reduceIte, avgSens_const.2, hbal, sub_self, zero_mul,
      zero_div, add_zero]
  lit_le i pos := by
    have hne : n ≠ 0 := by omega
    let k : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hki : i ≠ k := by
      intro heq
      have hv : i.val = (i.val + 1) % n := congrArg Fin.val heq
      by_cases hi : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · have hieq : i.val + 1 = n := by omega
        rw [hieq, Nat.mod_self] at hv; omega
    have hbal := flipBit_count_balance (fnLit i pos) k fun x => by
      simp [fnLit, flipBit, Function.update_of_ne hki]
    simp only [parityBiasedVal, hne, ↓reduceIte, avgSens_lit i pos, hbal, sub_self, zero_mul,
      zero_div, add_zero, le_refl]
  submod := parityBiasedVal_submod

/-- **Tightness on Parity (`2n` vs `4n - 2`, Exact at `n = 2`):**
`(parityBiasedMeasure n hn).val (parityFn n) = 2 * n`. -/
theorem parityBiasedMeasure_parity (n : Nat) (hn : 2 ≤ n) :
    (parityBiasedMeasure n hn).val (parityFn n) = 2 * (n : ℝ) := by
  have hne : n ≠ 0 := by omega
  have heven : evenTrueCount (parityFn n) = 0 := by
    unfold evenTrueCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    cases parityFn n x <;> simp
  have hodd : oddTrueCount (parityFn n) = 2 ^ (n - 1) := by
    have hsum : oddTrueCount (parityFn n) + evenTrueCount (fnNot (parityFn n)) = 2 ^ n := by
      have h1 : (Finset.univ.filter fun x : Fin n → Bool => parityFn n x).card +
          (Finset.univ.filter fun x : Fin n → Bool => !(parityFn n x)).card = 2 ^ n := by
        have hu : (Finset.univ : Finset (Fin n → Bool)) =
            (Finset.univ.filter fun x => parityFn n x) ∪
            (Finset.univ.filter fun x => !(parityFn n x)) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
          cases parityFn n x <;> simp
        have hd : Disjoint (Finset.univ.filter fun x => parityFn n x)
            (Finset.univ.filter fun x => !(parityFn n x)) :=
          Finset.disjoint_filter.mpr fun x _ h1 h2 => by simp [h1] at h2
        rw [← Finset.card_union_of_disjoint hd, ← hu, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      have ho : oddTrueCount (parityFn n) =
          (Finset.univ.filter fun x : Fin n → Bool => parityFn n x).card := by
        unfold oddTrueCount; congr 1; ext x; cases parityFn n x <;> simp
      have he : evenTrueCount (fnNot (parityFn n)) =
          (Finset.univ.filter fun x : Fin n → Bool => !(parityFn n x)).card := by
        unfold evenTrueCount; congr 1; ext x; simp only [fnNot]; cases parityFn n x <;> simp
      rw [ho, he]; exact h1
    have hbij : oddTrueCount (parityFn n) = evenTrueCount (fnNot (parityFn n)) := by
      unfold oddTrueCount evenTrueCount
      refine Finset.card_bij (fun x _ => flipBit x ⟨0, by omega⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, fnNot,
          parityFn_flipBit] at hx ⊢
        simp [hx.1]
      · intro x _ y _ heq
        exact flipBit_injective ⟨0, by omega⟩ heq
      · intro y hy
        refine ⟨flipBit y ⟨0, by omega⟩, ?_, flipBit_flipBit y ⟨0, by omega⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, fnNot,
          parityFn_flipBit] at hy ⊢
        cases hp : parityFn n y <;> simp_all
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp [pow_succ, mul_comm]
    omega
  change parityBiasedVal (parityFn n) = 2 * (n : ℝ)
  simp only [parityBiasedVal, hne, ↓reduceIte, avgSens_parityFn n, heven, hodd, Nat.cast_zero,
    sub_zero]
  have hpos : ((2 ^ (n - 1) : Nat) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpos]
  ring

/-! ## Section 3: Non-Submodular Escape — Khrapchenko's `n²` Measure -/

/-- Bipartite Hamming-1 edge count between `A, B ⊆ (Fin n → Bool)`. -/
def rectEdges {n : Nat} (A B : Finset (Fin n → Bool)) : Nat :=
  ((Finset.univ : Finset ((Fin n → Bool) × Fin n)).filter
    fun p => p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B).card

/-- Khrapchenko edge-density quotient `|E(A, B)|² / (|A| · |B|)` (`0` if `A = ∅` or `B = ∅`). -/
noncomputable def rectKhrapchenko {n : Nat} (A B : Finset (Fin n → Bool)) : ℝ :=
  if A.card = 0 ∨ B.card = 0 then 0
  else ((rectEdges A B : ℝ) ^ 2) / ((A.card : ℝ) * (B.card : ℝ))

private theorem rectKhrapchenko_pos {n : Nat} {A B : Finset (Fin n → Bool)}
    (hA : A.card ≠ 0) (hB : B.card ≠ 0) :
    rectKhrapchenko A B = ((rectEdges A B : ℝ) ^ 2) / ((A.card : ℝ) * (B.card : ℝ)) := by
  unfold rectKhrapchenko
  split_ifs with h
  · exfalso; rcases h with h0 | h0 <;> [exact hA h0; exact hB h0]
  · rfl

private theorem rectKhrapchenko_zero_left {n : Nat} (A B : Finset (Fin n → Bool))
    (h : A.card = 0) : rectKhrapchenko A B = 0 := by
  unfold rectKhrapchenko
  split_ifs with h0
  · rfl
  · exfalso; exact h0 (Or.inl h)

private theorem rectKhrapchenko_zero_right {n : Nat} (A B : Finset (Fin n → Bool))
    (h : B.card = 0) : rectKhrapchenko A B = 0 := by
  unfold rectKhrapchenko
  split_ifs with h0
  · rfl
  · exfalso; exact h0 (Or.inr h)

private def khrapchenkoPairs {n : Nat} (f : BoolFn n) :
    Finset (Finset (Fin n → Bool) × Finset (Fin n → Bool)) :=
  ((Finset.univ : Finset (Fin n → Bool)).powerset ×ˢ
   (Finset.univ : Finset (Fin n → Bool)).powerset).filter
    fun p => (∀ x ∈ p.1, f x = true) ∧ (∀ y ∈ p.2, f y = false)

private theorem mem_khrapchenkoPairs_empty {n : Nat} (f : BoolFn n) :
    (∅, ∅) ∈ khrapchenkoPairs f := by
  simp [khrapchenkoPairs]

private theorem khrapchenkoPairs_nonempty {n : Nat} (f : BoolFn n) :
    (khrapchenkoPairs f).Nonempty :=
  ⟨(∅, ∅), mem_khrapchenkoPairs_empty f⟩

/-- Exact 1971 Khrapchenko complexity measure `K(f) := sup_{A ⊆ f⁻¹(1), B ⊆ f⁻¹(0)} |E(A,B)|² / (|A||B|)`. -/
noncomputable def khrapchenkoVal {n : Nat} (f : BoolFn n) : ℝ :=
  (khrapchenkoPairs f).sup' (khrapchenkoPairs_nonempty f) fun p => rectKhrapchenko p.1 p.2

private theorem rectKhrapchenko_nonneg {n : Nat} (A B : Finset (Fin n → Bool)) :
    0 ≤ rectKhrapchenko A B := by
  unfold rectKhrapchenko
  split_ifs <;> positivity

private theorem khrapchenkoVal_nonneg {n : Nat} (f : BoolFn n) : 0 ≤ khrapchenkoVal f :=
  le_trans (rectKhrapchenko_nonneg ∅ ∅)
    (Finset.le_sup' (s := khrapchenkoPairs f) (fun p => rectKhrapchenko p.1 p.2)
      (mem_khrapchenkoPairs_empty f))

private theorem cauchy_schwarz_ratio (a₁ a₂ b e₁ e₂ : ℝ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb : 0 < b)
    (hz₁ : a₁ = 0 → e₁ = 0) (hz₂ : a₂ = 0 → e₂ = 0) :
    (if a₁ + a₂ = 0 then (0 : ℝ) else (e₁ + e₂) ^ 2 / ((a₁ + a₂) * b)) ≤
      (if a₁ = 0 then 0 else e₁ ^ 2 / (a₁ * b)) +
      (if a₂ = 0 then 0 else e₂ ^ 2 / (a₂ * b)) := by
  by_cases h1 : a₁ = 0
  · subst h1
    have he1 := hz₁ rfl
    subst he1
    simp only [zero_add, ↓reduceIte, le_rfl]
  · by_cases h2 : a₂ = 0
    · subst h2
      have he2 := hz₂ rfl
      subst he2
      simp only [add_zero, ↓reduceIte, le_rfl]
    · have ha1 : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm h1)
      have ha2 : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm h2)
      have hsum : a₁ + a₂ ≠ 0 := by linarith
      simp only [hsum, h1, h2, ↓reduceIte]
      have hsq : 0 ≤ (a₂ * e₁ - a₁ * e₂) ^ 2 := sq_nonneg _
      have hden : 0 < a₁ * a₂ * ((a₁ + a₂) * b) := by positivity
      have hdiff :
          e₁ ^ 2 / (a₁ * b) + e₂ ^ 2 / (a₂ * b) - (e₁ + e₂) ^ 2 / ((a₁ + a₂) * b) =
            (a₂ * e₁ - a₁ * e₂) ^ 2 / (a₁ * a₂ * ((a₁ + a₂) * b)) := by
        field_simp [h1, h2, hsum, hb.ne']
        ring
      have hge : 0 ≤ e₁ ^ 2 / (a₁ * b) + e₂ ^ 2 / (a₂ * b) - (e₁ + e₂) ^ 2 / ((a₁ + a₂) * b) := by
        rw [hdiff]
        exact div_nonneg hsq hden.le
      linarith

private theorem rectEdges_empty_left {n : Nat} (B : Finset (Fin n → Bool)) :
    rectEdges ∅ B = 0 := by
  unfold rectEdges; simp

private theorem rectEdges_empty_right {n : Nat} (A : Finset (Fin n → Bool)) :
    rectEdges A ∅ = 0 := by
  unfold rectEdges; simp

private theorem khrapchenko_or_le {n : Nat} (f g : BoolFn n) :
    khrapchenkoVal (fnOr f g) ≤ khrapchenkoVal f + khrapchenkoVal g := by
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := Finset.exists_mem_eq_sup' (khrapchenkoPairs_nonempty (fnOr f g))
    (fun p => rectKhrapchenko p.1 p.2)
  have hval : khrapchenkoVal (fnOr f g) = rectKhrapchenko A B := hmax
  rw [hval]
  by_cases hzero : A.card = 0 ∨ B.card = 0
  · rcases hzero with hA | hB
    · rw [rectKhrapchenko_zero_left A B hA]
      exact add_nonneg (khrapchenkoVal_nonneg f) (khrapchenkoVal_nonneg g)
    · rw [rectKhrapchenko_zero_right A B hB]
      exact add_nonneg (khrapchenkoVal_nonneg f) (khrapchenkoVal_nonneg g)
  · push Not at hzero
    have hAB_spec := (Finset.mem_filter.mp hAB).2
    let A₁ := A.filter fun x => f x = true
    let A₂ := A.filter fun x => f x = false
    have hA1 : (A₁, B) ∈ khrapchenkoPairs f := by
      simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      refine ⟨fun x hx => (Finset.mem_filter.mp hx).2, fun y hy => ?_⟩
      have horg := hAB_spec.2 y hy
      simp only [fnOr, Bool.or_eq_false_iff] at horg
      exact horg.1
    have hA2 : (A₂, B) ∈ khrapchenkoPairs g := by
      simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have hxA := (Finset.mem_filter.mp hx).1
        have hxf := (Finset.mem_filter.mp hx).2
        have horg := hAB_spec.1 x hxA
        simp only [fnOr, Bool.or_eq_true, hxf] at horg
        exact horg.resolve_left (by simp)
      · have horg := hAB_spec.2 y hy
        simp only [fnOr, Bool.or_eq_false_iff] at horg
        exact horg.2
    have hA_card : A.card = A₁.card + A₂.card := by
      have hu : A = A₁ ∪ A₂ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, A₁, A₂]; cases f x <;> simp
      have hd : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun x _ h1 h2 => by simp_all
      rw [hu, Finset.card_union_of_disjoint hd]
    have hE_split : rectEdges A B = rectEdges A₁ B + rectEdges A₂ B := by
      unfold rectEdges
      let E := Finset.univ.filter fun p : (Fin n → Bool) × Fin n => p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B
      let E₁ := Finset.univ.filter fun p : (Fin n → Bool) × Fin n => p.1 ∈ A₁ ∧ flipBit p.1 p.2 ∈ B
      let E₂ := Finset.univ.filter fun p : (Fin n → Bool) × Fin n => p.1 ∈ A₂ ∧ flipBit p.1 p.2 ∈ B
      have hu : E = E₁ ∪ E₂ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          E, E₁, E₂, A₁, A₂]
        cases f p.1 <;> simp
      have hd : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Finset.mem_filter, E₁, E₂, A₁, A₂] at hp1 hp2
        exact absurd hp1.2.1.2 (by simp [hp2.2.1.2])
      change E.card = E₁.card + E₂.card
      rw [hu, Finset.card_union_of_disjoint hd]
    have hK1 : rectKhrapchenko A₁ B ≤ khrapchenkoVal f :=
      Finset.le_sup' (fun p => rectKhrapchenko p.1 p.2) hA1
    have hK2 : rectKhrapchenko A₂ B ≤ khrapchenkoVal g :=
      Finset.le_sup' (fun p => rectKhrapchenko p.1 p.2) hA2
    have hcs := cauchy_schwarz_ratio (A₁.card : ℝ) (A₂.card : ℝ) (B.card : ℝ)
      (rectEdges A₁ B : ℝ) (rectEdges A₂ B : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero.2))
      (fun h => by
        have h0 : A₁.card = 0 := by exact_mod_cast h
        rw [Finset.card_eq_zero.mp h0, rectEdges_empty_left]; simp)
      (fun h => by
        have h0 : A₂.card = 0 := by exact_mod_cast h
        rw [Finset.card_eq_zero.mp h0, rectEdges_empty_left]; simp)
    have hsum_ne : (A₁.card : ℝ) + (A₂.card : ℝ) ≠ 0 := by
      rw [← Nat.cast_add, ← hA_card]; exact Nat.cast_ne_zero.mpr hzero.1
    simp only [hsum_ne, ↓reduceIte] at hcs
    have hLHS : rectKhrapchenko A B =
        ((rectEdges A₁ B : ℝ) + (rectEdges A₂ B : ℝ)) ^ 2 /
          (((A₁.card : ℝ) + (A₂.card : ℝ)) * (B.card : ℝ)) := by
      rw [rectKhrapchenko_pos hzero.1 hzero.2, hA_card, hE_split]
      push_cast; rfl
    have hRHS1 :
        (if (A₁.card : ℝ) = 0 then 0 else
          (rectEdges A₁ B : ℝ) ^ 2 / ((A₁.card : ℝ) * (B.card : ℝ))) =
        rectKhrapchenko A₁ B := by
      by_cases h1 : A₁.card = 0
      · have h1R : (A₁.card : ℝ) = 0 := by exact_mod_cast h1
        rw [rectKhrapchenko_zero_left A₁ B h1]
        simp only [h1R, ↓reduceIte]
      · have h1R : (A₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
        rw [rectKhrapchenko_pos h1 hzero.2]
        simp only [h1R, ↓reduceIte]
    have hRHS2 :
        (if (A₂.card : ℝ) = 0 then 0 else
          (rectEdges A₂ B : ℝ) ^ 2 / ((A₂.card : ℝ) * (B.card : ℝ))) =
        rectKhrapchenko A₂ B := by
      by_cases h2 : A₂.card = 0
      · have h2R : (A₂.card : ℝ) = 0 := by exact_mod_cast h2
        rw [rectKhrapchenko_zero_left A₂ B h2]
        simp only [h2R, ↓reduceIte]
      · have h2R : (A₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
        rw [rectKhrapchenko_pos h2 hzero.2]
        simp only [h2R, ↓reduceIte]
    rw [← hLHS, hRHS1, hRHS2] at hcs
    exact hcs.trans (add_le_add hK1 hK2)

private theorem khrapchenko_and_le {n : Nat} (f g : BoolFn n) :
    khrapchenkoVal (fnAnd f g) ≤ khrapchenkoVal f + khrapchenkoVal g := by
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := Finset.exists_mem_eq_sup' (khrapchenkoPairs_nonempty (fnAnd f g))
    (fun p => rectKhrapchenko p.1 p.2)
  have hval : khrapchenkoVal (fnAnd f g) = rectKhrapchenko A B := hmax
  rw [hval]
  by_cases hzero : A.card = 0 ∨ B.card = 0
  · rcases hzero with hA | hB
    · rw [rectKhrapchenko_zero_left A B hA]
      exact add_nonneg (khrapchenkoVal_nonneg f) (khrapchenkoVal_nonneg g)
    · rw [rectKhrapchenko_zero_right A B hB]
      exact add_nonneg (khrapchenkoVal_nonneg f) (khrapchenkoVal_nonneg g)
  · push Not at hzero
    have hAB_spec := (Finset.mem_filter.mp hAB).2
    let B₁ := B.filter fun y => f y = false
    let B₂ := B.filter fun y => f y = true
    have hB1 : (A, B₁) ∈ khrapchenkoPairs f := by
      simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      refine ⟨fun x hx => ?_, fun y hy => (Finset.mem_filter.mp hy).2⟩
      have hand := hAB_spec.1 x hx
      simp only [fnAnd, Bool.and_eq_true] at hand
      exact hand.1
    have hB2 : (A, B₂) ∈ khrapchenkoPairs g := by
      simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have hand := hAB_spec.1 x hx
        simp only [fnAnd, Bool.and_eq_true] at hand
        exact hand.2
      · have hyB := (Finset.mem_filter.mp hy).1
        have hyf := (Finset.mem_filter.mp hy).2
        have hand := hAB_spec.2 y hyB
        simp only [fnAnd, Bool.and_eq_false_iff, hyf] at hand
        exact hand.resolve_left (by simp)
    have hB_card : B.card = B₁.card + B₂.card := by
      have hu : B = B₁ ∪ B₂ := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter, B₁, B₂]; cases f y <;> simp
      have hd : Disjoint B₁ B₂ := Finset.disjoint_filter.mpr fun y _ h1 h2 => by simp_all
      rw [hu, Finset.card_union_of_disjoint hd]
    have hE_split : rectEdges A B = rectEdges A B₁ + rectEdges A B₂ := by
      unfold rectEdges
      let E := Finset.univ.filter fun p : (Fin n → Bool) × Fin n => p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B
      let E₁ := Finset.univ.filter fun p : (Fin n → Bool) × Fin n => p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B₁
      let E₂ := Finset.univ.filter fun p : (Fin n → Bool) × Fin n => p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B₂
      have hu : E = E₁ ∪ E₂ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          E, E₁, E₂, B₁, B₂]
        cases f (flipBit p.1 p.2) <;> simp
      have hd : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Finset.mem_filter, E₁, E₂, B₁, B₂] at hp1 hp2
        exact absurd hp1.2.2.2 (by simp [hp2.2.2.2])
      change E.card = E₁.card + E₂.card
      rw [hu, Finset.card_union_of_disjoint hd]
    have hK1 : rectKhrapchenko A B₁ ≤ khrapchenkoVal f :=
      Finset.le_sup' (fun p => rectKhrapchenko p.1 p.2) hB1
    have hK2 : rectKhrapchenko A B₂ ≤ khrapchenkoVal g :=
      Finset.le_sup' (fun p => rectKhrapchenko p.1 p.2) hB2
    have hcs := cauchy_schwarz_ratio (B₁.card : ℝ) (B₂.card : ℝ) (A.card : ℝ)
      (rectEdges A B₁ : ℝ) (rectEdges A B₂ : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero.1))
      (fun h => by
        have h0 : B₁.card = 0 := by exact_mod_cast h
        rw [Finset.card_eq_zero.mp h0, rectEdges_empty_right]; simp)
      (fun h => by
        have h0 : B₂.card = 0 := by exact_mod_cast h
        rw [Finset.card_eq_zero.mp h0, rectEdges_empty_right]; simp)
    have hsum_ne : (B₁.card : ℝ) + (B₂.card : ℝ) ≠ 0 := by
      rw [← Nat.cast_add, ← hB_card]; exact Nat.cast_ne_zero.mpr hzero.2
    simp only [hsum_ne, ↓reduceIte] at hcs
    have hLHS : rectKhrapchenko A B =
        ((rectEdges A B₁ : ℝ) + (rectEdges A B₂ : ℝ)) ^ 2 /
          (((B₁.card : ℝ) + (B₂.card : ℝ)) * (A.card : ℝ)) := by
      rw [rectKhrapchenko_pos hzero.1 hzero.2, hB_card, hE_split]
      push_cast; ring
    have hRHS1 :
        (if (B₁.card : ℝ) = 0 then 0 else
          (rectEdges A B₁ : ℝ) ^ 2 / ((B₁.card : ℝ) * (A.card : ℝ))) =
        rectKhrapchenko A B₁ := by
      by_cases h1 : B₁.card = 0
      · have h1R : (B₁.card : ℝ) = 0 := by exact_mod_cast h1
        rw [rectKhrapchenko_zero_right A B₁ h1]
        simp only [h1R, ↓reduceIte]
      · have h1R : (B₁.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
        rw [rectKhrapchenko_pos hzero.1 h1, mul_comm (A.card : ℝ) (B₁.card : ℝ)]
        simp only [h1R, ↓reduceIte]
    have hRHS2 :
        (if (B₂.card : ℝ) = 0 then 0 else
          (rectEdges A B₂ : ℝ) ^ 2 / ((B₂.card : ℝ) * (A.card : ℝ))) =
        rectKhrapchenko A B₂ := by
      by_cases h2 : B₂.card = 0
      · have h2R : (B₂.card : ℝ) = 0 := by exact_mod_cast h2
        rw [rectKhrapchenko_zero_right A B₂ h2]
        simp only [h2R, ↓reduceIte]
      · have h2R : (B₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
        rw [rectKhrapchenko_pos hzero.1 h2, mul_comm (A.card : ℝ) (B₂.card : ℝ)]
        simp only [h2R, ↓reduceIte]
    rw [← hLHS, hRHS1, hRHS2] at hcs
    exact hcs.trans (add_le_add hK1 hK2)

/-- Exact 1971 Khrapchenko measure packaged as a genuine non-submodular `FormalComplexityMeasure n`. -/
noncomputable def khrapchenkoMeasure (n : Nat) : FormalComplexityMeasure n where
  val := khrapchenkoVal
  nonneg := khrapchenkoVal_nonneg
  zero_eq := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p hp => ?_
      have hpA := ((Finset.mem_filter.mp hp).2).1
      have hA0 : p.1 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        have := hpA x hx; simp [fnZero] at this
      simp [rectKhrapchenko, hA0]
    · exact khrapchenkoVal_nonneg (fnZero n)
  one_eq := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p hp => ?_
      have hpB := ((Finset.mem_filter.mp hp).2).2
      have hB0 : p.2 = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
        have := hpB y hy; simp [fnOne] at this
      simp [rectKhrapchenko, hB0]
    · exact khrapchenkoVal_nonneg (fnOne n)
  lit_le_one i pos := by
    refine Finset.sup'_le _ _ fun ⟨A, B⟩ hAB => ?_
    have hAB_spec := (Finset.mem_filter.mp hAB).2
    by_cases hz : A.card = 0 ∨ B.card = 0
    · rcases hz with hA | hB
      · rw [rectKhrapchenko_zero_left A B hA]; norm_num
      · rw [rectKhrapchenko_zero_right A B hB]; norm_num
    · push Not at hz
      have hAne : 0 < A.card := Nat.pos_of_ne_zero hz.1
      have hBne : 0 < B.card := Nat.pos_of_ne_zero hz.2
      have hcoord : ∀ p ∈ Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
          p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B), p.2 = i := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_contra hne
        have ha := hAB_spec.1 p.1 hp.1
        have hb := hAB_spec.2 (flipBit p.1 p.2) hp.2
        have hfl : fnLit i pos (flipBit p.1 p.2) = fnLit i pos p.1 := by
          simp [fnLit, flipBit, Function.update_of_ne (Ne.symm hne)]
        rw [hfl, ha] at hb
        cases hb
      have hleA : rectEdges A B ≤ A.card := by
        unfold rectEdges
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp hp).2.1
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Prod.ext heq ((hcoord p₁ hp₁).trans (hcoord p₂ hp₂).symm)
      have hleB : rectEdges A B ≤ B.card := by
        unfold rectEdges
        refine Finset.card_le_card_of_injOn (fun p => flipBit p.1 p.2) ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp hp).2.2
        · intro p₁ hp₁ p₂ hp₂ heq
          have hi1 := hcoord p₁ hp₁
          have hi2 := hcoord p₂ hp₂
          have heq' : flipBit p₁.1 i = flipBit p₂.1 i := by simpa [hi1, hi2] using heq
          exact Prod.ext (flipBit_injective i heq') (hi1.trans hi2.symm)
      have hsq : (rectEdges A B : ℝ) ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) := by
        have hn : rectEdges A B * rectEdges A B ≤ A.card * B.card := Nat.mul_le_mul hleA hleB
        have hR : (rectEdges A B : ℝ) * (rectEdges A B : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
          exact_mod_cast hn
        simpa [sq] using hR
      have hden : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
      rw [rectKhrapchenko_pos hz.1 hz.2]
      exact (div_le_one hden).mpr hsq
  or_le := khrapchenko_or_le
  and_le := khrapchenko_and_le

/-- **Quadratic `n²` Lower Bound on Parity (Breaking Submodularity's `4n` Ceiling):**
`khrapchenkoVal (parityFn n) = n ^ 2` for every `n : Nat`, giving `n ^ 2 ≤ minDeMorganLeafSize (parityFn n)`. -/
theorem khrapchenko_parity_eq_sq (n : Nat) :
    (khrapchenkoMeasure n).val (parityFn n) = (n : ℝ) ^ 2 ∧
    (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ) := by
  have hval : (khrapchenkoMeasure n).val (parityFn n) = (n : ℝ) ^ 2 := by
    dsimp only [khrapchenkoMeasure]
    by_cases hn : n = 0
    · subst hn
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun ⟨A, B⟩ _ => ?_
        by_cases hz : A.card = 0 ∨ B.card = 0
        · rcases hz with hA | hB
          · rw [rectKhrapchenko_zero_left A B hA]; exact sq_nonneg _
          · rw [rectKhrapchenko_zero_right A B hB]; exact sq_nonneg _
        · push Not at hz
          have he0 : rectEdges A B = 0 := by
            unfold rectEdges
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro ⟨_, i⟩ _; exact Fin.elim0 i
          rw [rectKhrapchenko_pos hz.1 hz.2, he0]
          norm_num
      · simpa using khrapchenkoVal_nonneg (parityFn 0)
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun ⟨A, B⟩ _ => ?_
        by_cases hz : A.card = 0 ∨ B.card = 0
        · rcases hz with hA | hB
          · rw [rectKhrapchenko_zero_left A B hA]; exact sq_nonneg _
          · rw [rectKhrapchenko_zero_right A B hB]; exact sq_nonneg _
        · push Not at hz
          have hAne : 0 < A.card := Nat.pos_of_ne_zero hz.1
          have hBne : 0 < B.card := Nat.pos_of_ne_zero hz.2
          have hleA : rectEdges A B ≤ A.card * n := by
            unfold rectEdges
            calc _ ≤ (A ×ˢ (Finset.univ : Finset (Fin n))).card :=
                    Finset.card_le_card fun p hp => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_product, and_true] at hp ⊢
                      exact hp.1
              _ = A.card * n := by simp [Finset.card_product]
          have hleB : rectEdges A B ≤ B.card * n := by
            unfold rectEdges
            refine (Finset.card_le_card_of_injOn (t := B ×ˢ (Finset.univ : Finset (Fin n)))
              (fun p => (flipBit p.1 p.2, p.2)) ?_ ?_).trans ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_product, and_true] at hp ⊢
              exact hp.2
            · intro p₁ _ p₂ _ heq
              obtain ⟨h1, h2⟩ := Prod.mk.inj heq
              rw [h2] at h1
              exact Prod.ext (flipBit_injective p₂.2 h1) h2
            · simp [Finset.card_product]
          have hsq : (rectEdges A B : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
            have hnNat : rectEdges A B * rectEdges A B ≤ (A.card * n) * (B.card * n) :=
              Nat.mul_le_mul hleA hleB
            have hR : (rectEdges A B : ℝ) * (rectEdges A B : ℝ) ≤
                ((A.card : ℝ) * (n : ℝ)) * ((B.card : ℝ) * (n : ℝ)) := by
              exact_mod_cast hnNat
            linarith [show ((A.card : ℝ) * (n : ℝ)) * ((B.card : ℝ) * (n : ℝ)) =
              (n : ℝ) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) by ring,
              show (rectEdges A B : ℝ) ^ 2 = (rectEdges A B : ℝ) * (rectEdges A B : ℝ) by ring]
          have hden : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
          rw [rectKhrapchenko_pos hz.1 hz.2]
          exact (div_le_iff₀ hden).mpr hsq
      · let A := Finset.univ.filter fun x : Fin n → Bool => parityFn n x = true
        let B := Finset.univ.filter fun y : Fin n → Bool => parityFn n y = false
        have hAB : (A, B) ∈ khrapchenkoPairs (parityFn n) := by
          simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
            Finset.subset_univ, true_and, A, B]
          exact ⟨fun _ hx => hx.2, fun _ hy => hy.2⟩
        have hA_eq_B : A.card = B.card := by
          refine Finset.card_bij (fun x _ => flipBit x ⟨0, Nat.pos_of_ne_zero hn⟩) ?_ ?_ ?_
          · intro x hx
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, parityFn_flipBit]
              at hx ⊢
            simp [hx]
          · intro x _ y _ heq
            exact flipBit_injective ⟨0, Nat.pos_of_ne_zero hn⟩ heq
          · intro y hy
            refine ⟨flipBit y ⟨0, Nat.pos_of_ne_zero hn⟩, ?_,
              flipBit_flipBit y ⟨0, Nat.pos_of_ne_zero hn⟩⟩
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, parityFn_flipBit]
              at hy ⊢
            simp [hy]
        have hsum : A.card + B.card = 2 ^ n := by
          have hfilt : A ∪ B = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
            cases parityFn n x <;> simp
          have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun x _ h1 h2 => by simp_all
          rw [← Finset.card_union_of_disjoint hdisj, hfilt, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          simp [pow_succ, mul_comm]
        have hAc : A.card = 2 ^ (n - 1) := by omega
        have hBc : B.card = 2 ^ (n - 1) := by omega
        have hE : rectEdges A B = A.card * n := by
          unfold rectEdges
          have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × Fin n =>
              p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B) = A ×ˢ (Finset.univ : Finset (Fin n)) := by
            ext ⟨x, i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
              A, B, parityFn_flipBit]
            cases parityFn n x <;> simp
          rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have hle : rectKhrapchenko A B ≤ khrapchenkoVal (parityFn n) :=
          Finset.le_sup' (s := khrapchenkoPairs (parityFn n)) (fun p => rectKhrapchenko p.1 p.2) hAB
        have hAne : A.card ≠ 0 := by rw [hAc]; positivity
        have hBne : B.card ≠ 0 := by rw [hBc]; positivity
        have hcalc : rectKhrapchenko A B = (n : ℝ) ^ 2 := by
          rw [rectKhrapchenko_pos hAne hBne, hE, Nat.cast_mul, hAc, hBc]
          have hneR : ((2 ^ (n - 1) : Nat) : ℝ) ≠ 0 := by positivity
          field_simp [hneR]
        exact le_trans hcalc.symm.le hle
  exact ⟨hval, hval ▸ formalMeasure_le_minDeMorganLeafSize (khrapchenkoMeasure n) (parityFn n)⟩

/-- **Explicit Non-Submodularity Witness:**
At `n = 2`, `(fnVar 0, fnVar 1)` violates submodularity for `khrapchenkoMeasure 2`:
`K(x_0 ∨ x_1) + K(x_0 ∧ x_1) ≥ 4 > 2 ≥ K(x_0) + K(x_1)`. -/
theorem khrapchenko_not_submodular :
    (khrapchenkoMeasure 2).val (fnVar 0) + (khrapchenkoMeasure 2).val (fnVar 1) <
    (khrapchenkoMeasure 2).val (fnOr (fnVar 0) (fnVar 1)) +
    (khrapchenkoMeasure 2).val (fnAnd (fnVar 0) (fnVar 1)) := by
  have hl0 : (khrapchenkoMeasure 2).val (fnVar 0) ≤ 1 := (khrapchenkoMeasure 2).lit_le_one 0 true
  have hl1 : (khrapchenkoMeasure 2).val (fnVar 1) ≤ 1 := (khrapchenkoMeasure 2).lit_le_one 1 true
  let v00 : Fin 2 → Bool := fun _ => false
  let v01 : Fin 2 → Bool := fun i => decide (i.val = 1)
  let v10 : Fin 2 → Bool := fun i => decide (i.val = 0)
  let v11 : Fin 2 → Bool := fun _ => true
  have hor_ge : 2 ≤ (khrapchenkoMeasure 2).val (fnOr (fnVar 0) (fnVar 1)) := by
    let A : Finset (Fin 2 → Bool) := {v01, v10}
    let B : Finset (Fin 2 → Bool) := {v00}
    have hAB : (A, B) ∈ khrapchenkoPairs (fnOr (fnVar 0) (fnVar 1)) := by
      simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> decide
      · simp only [B, Finset.mem_singleton] at hy; subst hy; decide
    have hAc : A.card = 2 := by
      have hne : v01 ≠ v10 := by decide
      simp [A, Finset.card_pair hne]
    have hBc : B.card = 1 := by simp [B]
    have hE : 2 ≤ rectEdges A B := by
      unfold rectEdges
      have hsub : {(v01, (1 : Fin 2)), (v10, (0 : Fin 2))} ⊆
          (Finset.univ.filter fun p : (Fin 2 → Bool) × Fin 2 =>
            p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
          have hfl : flipBit v01 1 = v00 := by ext i; fin_cases i <;> decide
          simp [B, hfl]
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          have hfl : flipBit v10 0 = v00 := by ext i; fin_cases i <;> decide
          simp [B, hfl]
      have hne : (v01, (1 : Fin 2)) ≠ (v10, (0 : Fin 2)) := by decide
      calc 2 = ({(v01, (1 : Fin 2)), (v10, (0 : Fin 2))} : Finset _).card :=
              (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hR : 2 ≤ rectKhrapchenko A B := by
      rw [rectKhrapchenko_pos (by omega) (by omega), hAc, hBc]
      have hE2 : (4 : ℝ) ≤ (rectEdges A B : ℝ) ^ 2 := by
        have h : (2 : ℝ) ≤ (rectEdges A B : ℝ) := by exact_mod_cast hE
        nlinarith
      norm_num at hE2 ⊢
      linarith
    have hsup : rectKhrapchenko A B ≤ khrapchenkoVal (fnOr (fnVar 0) (fnVar 1)) :=
      Finset.le_sup' (s := khrapchenkoPairs (fnOr (fnVar 0) (fnVar 1)))
        (fun p => rectKhrapchenko p.1 p.2) hAB
    exact hR.trans hsup
  have hand_ge : 2 ≤ (khrapchenkoMeasure 2).val (fnAnd (fnVar 0) (fnVar 1)) := by
    let A : Finset (Fin 2 → Bool) := {v11}
    let B : Finset (Fin 2 → Bool) := {v01, v10}
    have hAB : (A, B) ∈ khrapchenkoPairs (fnAnd (fnVar 0) (fnVar 1)) := by
      simp only [khrapchenkoPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · simp only [A, Finset.mem_singleton] at hx; subst hx; decide
      · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> decide
    have hAc : A.card = 1 := by simp [A]
    have hBc : B.card = 2 := by
      have hne : v01 ≠ v10 := by decide
      simp [B, Finset.card_pair hne]
    have hE : 2 ≤ rectEdges A B := by
      unfold rectEdges
      have hsub : {(v11, (0 : Fin 2)), (v11, (1 : Fin 2))} ⊆
          (Finset.univ.filter fun p : (Fin 2 → Bool) × Fin 2 =>
            p.1 ∈ A ∧ flipBit p.1 p.2 ∈ B) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, ?_⟩
          have hfl : flipBit v11 0 = v01 := by ext i; fin_cases i <;> decide
          simp [B, hfl]
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, ?_⟩
          have hfl : flipBit v11 1 = v10 := by ext i; fin_cases i <;> decide
          simp [B, hfl]
      have hne : (v11, (0 : Fin 2)) ≠ (v11, (1 : Fin 2)) := by decide
      calc 2 = ({(v11, (0 : Fin 2)), (v11, (1 : Fin 2))} : Finset _).card :=
              (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hR : 2 ≤ rectKhrapchenko A B := by
      rw [rectKhrapchenko_pos (by omega) (by omega), hAc, hBc]
      have hE2 : (4 : ℝ) ≤ (rectEdges A B : ℝ) ^ 2 := by
        have h : (2 : ℝ) ≤ (rectEdges A B : ℝ) := by exact_mod_cast hE
        nlinarith
      norm_num at hE2 ⊢
      linarith
    have hsup : rectKhrapchenko A B ≤ khrapchenkoVal (fnAnd (fnVar 0) (fnVar 1)) :=
      Finset.le_sup' (s := khrapchenkoPairs (fnAnd (fnVar 0) (fnVar 1)))
        (fun p => rectKhrapchenko p.1 p.2) hAB
    exact hR.trans hsup
  linarith

/-! ## Section 4: Shannon Exponential Hard-Function Contrast -/

private inductive CFDeMorgan (n : Nat) : Type where
  | lit (i : Fin n) (pos : Bool) : CFDeMorgan n
  | and (l r : CFDeMorgan n) : CFDeMorgan n
  | or (l r : CFDeMorgan n) : CFDeMorgan n
  deriving DecidableEq, Repr

private def CFDeMorgan.eval {n : Nat} : CFDeMorgan n → BoolFn n
  | .lit i pos, x => fnLit i pos x
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

private def CFDeMorgan.leafSize {n : Nat} : CFDeMorgan n → Nat
  | .lit _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

private def cfCombineAnd {n : Nat} :
    Sum Bool (CFDeMorgan n) → Sum Bool (CFDeMorgan n) → Sum Bool (CFDeMorgan n)
  | Sum.inl false, _ => Sum.inl false
  | _, Sum.inl false => Sum.inl false
  | Sum.inl true, s => s
  | s, Sum.inl true => s
  | Sum.inr l, Sum.inr r => Sum.inr (.and l r)

private def cfCombineOr {n : Nat} :
    Sum Bool (CFDeMorgan n) → Sum Bool (CFDeMorgan n) → Sum Bool (CFDeMorgan n)
  | Sum.inl true, _ => Sum.inl true
  | _, Sum.inl true => Sum.inl true
  | Sum.inl false, s => s
  | s, Sum.inl false => s
  | Sum.inr l, Sum.inr r => Sum.inr (.or l r)

private def dmToCF {n : Nat} : DeMorganFormula n → Sum Bool (CFDeMorgan n)
  | .const b => Sum.inl b
  | .lit i pos => Sum.inr (.lit i pos)
  | .and l r => cfCombineAnd (dmToCF l) (dmToCF r)
  | .or l r => cfCombineOr (dmToCF l) (dmToCF r)

private theorem toCF_spec {n : Nat} (φ : DeMorganFormula n) :
    match dmToCF φ with
    | Sum.inl b => (fun _ => b) = φ.eval
    | Sum.inr ψ => ψ.eval = φ.eval ∧ ψ.leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => exact ⟨rfl, le_refl 1⟩
  | and l r ihl ihr =>
      dsimp only [dmToCF, cfCombineAnd, DeMorganFormula.eval, DeMorganFormula.leafSize]
      rcases hl : dmToCF l with bl | ψl <;> rcases hr : dmToCF r with br | ψr <;>
        rw [hl] at ihl <;> rw [hr] at ihr
      · cases bl <;> cases br <;>
          · funext x
            have h1 := congrFun ihl x
            have h2 := congrFun ihr x
            simp [← h1, ← h2]
      · cases bl
        · funext x
          have h1 := congrFun ihl x
          simp [← h1]
        · refine ⟨funext fun x => ?_, Nat.le_trans ihr.2 (Nat.le_add_left _ _)⟩
          have h1 := congrFun ihl x
          have h2 := congrFun ihr.1 x
          simp [← h1, h2]
      · cases br
        · funext x
          have h2 := congrFun ihr x
          simp [← h2]
        · refine ⟨funext fun x => ?_, Nat.le_trans ihl.2 (Nat.le_add_right _ _)⟩
          have h1 := congrFun ihl.1 x
          have h2 := congrFun ihr x
          simp [h1, ← h2]
      · refine ⟨funext fun x => ?_, Nat.add_le_add ihl.2 ihr.2⟩
        have h1 := congrFun ihl.1 x
        have h2 := congrFun ihr.1 x
        simp [CFDeMorgan.eval, h1, h2]
  | or l r ihl ihr =>
      dsimp only [dmToCF, cfCombineOr, DeMorganFormula.eval, DeMorganFormula.leafSize]
      rcases hl : dmToCF l with bl | ψl <;> rcases hr : dmToCF r with br | ψr <;>
        rw [hl] at ihl <;> rw [hr] at ihr
      · cases bl <;> cases br <;>
          · funext x
            have h1 := congrFun ihl x
            have h2 := congrFun ihr x
            simp [← h1, ← h2]
      · cases bl
        · refine ⟨funext fun x => ?_, Nat.le_trans ihr.2 (Nat.le_add_left _ _)⟩
          have h1 := congrFun ihl x
          have h2 := congrFun ihr.1 x
          simp [← h1, h2]
        · funext x
          have h1 := congrFun ihl x
          simp [← h1]
      · cases br
        · refine ⟨funext fun x => ?_, Nat.le_trans ihl.2 (Nat.le_add_right _ _)⟩
          have h1 := congrFun ihl.1 x
          have h2 := congrFun ihr x
          simp [h1, ← h2]
        · funext x
          have h2 := congrFun ihr x
          simp [← h2]
      · refine ⟨funext fun x => ?_, Nat.add_le_add ihl.2 ihr.2⟩
        have h1 := congrFun ihl.1 x
        have h2 := congrFun ihr.1 x
        simp [CFDeMorgan.eval, h1, h2]

private def CFDeMorgan.preorder {n : Nat} : CFDeMorgan n → List (Fin (2 * n + 2))
  | .lit i pos =>
      have hi : i.val < n := i.isLt
      [⟨2 * i.val + (if pos then 0 else 1), by cases pos <;> dsimp <;> omega⟩]
  | .and l r => ⟨2 * n, by omega⟩ :: (l.preorder ++ r.preorder)
  | .or l r => ⟨2 * n + 1, by omega⟩ :: (l.preorder ++ r.preorder)

private theorem cf_preorder_append_inj {n : Nat} (ψ₁ : CFDeMorgan n) :
    ∀ (ψ₂ : CFDeMorgan n) (r₁ r₂ : List (Fin (2 * n + 2))),
      ψ₁.preorder ++ r₁ = ψ₂.preorder ++ r₂ → ψ₁ = ψ₂ ∧ r₁ = r₂ := by
  induction ψ₁ with
  | lit i₁ p₁ =>
      intro ψ₂ r₁ r₂ heq
      cases ψ₂ with
      | lit i₂ p₂ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨hhead, htail⟩
          have hval : 2 * i₁.val + (if p₁ then 0 else 1) = 2 * i₂.val + (if p₂ then 0 else 1) :=
            congrArg Fin.val hhead
          have hi : i₁ = i₂ := Fin.ext (by
            cases p₁ <;> cases p₂ <;> simp at hval <;> omega)
          have hp : p₁ = p₂ := by
            cases p₁ <;> cases p₂ <;> simp at hval <;> first | rfl | omega
          exact ⟨by subst hi; subst hp; rfl, htail⟩
      | and _ _ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hval : 2 * i₁.val + (if p₁ then 0 else 1) = 2 * n := congrArg Fin.val heq.1
          have := i₁.isLt
          cases p₁ <;> simp at hval <;> omega
      | or _ _ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hval : 2 * i₁.val + (if p₁ then 0 else 1) = 2 * n + 1 := congrArg Fin.val heq.1
          have := i₁.isLt
          cases p₁ <;> simp at hval <;> omega
  | and l₁ r₁' ihl ihr =>
      intro ψ₂ r₁ r₂ heq
      cases ψ₂ with
      | lit i₂ p₂ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.cons.injEq] at heq
          have hval : 2 * n = 2 * i₂.val + (if p₂ then 0 else 1) := congrArg Fin.val heq.1
          have := i₂.isLt
          cases p₂ <;> simp at hval <;> omega
      | and l₂ r₂' =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.cons.injEq, List.append_assoc]
            at heq
          obtain ⟨hl, hrest⟩ := ihl l₂ (r₁'.preorder ++ r₁) (r₂'.preorder ++ r₂) heq.2
          obtain ⟨hr, htail⟩ := ihr r₂' r₁ r₂ hrest
          exact ⟨by subst hl; subst hr; rfl, htail⟩
      | or _ _ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.cons.injEq] at heq
          have hval : 2 * n = 2 * n + 1 := congrArg Fin.val heq.1
          omega
  | or l₁ r₁' ihl ihr =>
      intro ψ₂ r₁ r₂ heq
      cases ψ₂ with
      | lit i₂ p₂ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.cons.injEq] at heq
          have hval : 2 * n + 1 = 2 * i₂.val + (if p₂ then 0 else 1) := congrArg Fin.val heq.1
          have := i₂.isLt
          cases p₂ <;> simp at hval <;> omega
      | and _ _ =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.cons.injEq] at heq
          have hval : 2 * n + 1 = 2 * n := congrArg Fin.val heq.1
          omega
      | or l₂ r₂' =>
          simp only [CFDeMorgan.preorder, List.cons_append, List.cons.injEq, List.append_assoc]
            at heq
          obtain ⟨hl, hrest⟩ := ihl l₂ (r₁'.preorder ++ r₁) (r₂'.preorder ++ r₂) heq.2
          obtain ⟨hr, htail⟩ := ihr r₂' r₁ r₂ hrest
          exact ⟨by subst hl; subst hr; rfl, htail⟩

private theorem cf_preorder_inj {n : Nat} {ψ₁ ψ₂ : CFDeMorgan n}
    (h : ψ₁.preorder = ψ₂.preorder) : ψ₁ = ψ₂ := by
  have h' : ψ₁.preorder ++ [] = ψ₂.preorder ++ [] := by simpa using h
  exact (cf_preorder_append_inj ψ₁ ψ₂ [] [] h').1

private theorem cf_preorder_length_strong {n : Nat} (ψ : CFDeMorgan n) :
    1 ≤ ψ.leafSize ∧ ψ.preorder.length + 1 ≤ 2 * ψ.leafSize := by
  induction ψ with
  | lit _ _ => simp [CFDeMorgan.preorder, CFDeMorgan.leafSize]
  | and l r ihl ihr =>
      simp only [CFDeMorgan.preorder, CFDeMorgan.leafSize, List.length_cons, List.length_append]
      omega
  | or l r ihl ihr =>
      simp only [CFDeMorgan.preorder, CFDeMorgan.leafSize, List.length_cons, List.length_append]
      omega

private theorem cf_preorder_length {n : Nat} (ψ : CFDeMorgan n) :
    ψ.preorder.length ≤ 2 * ψ.leafSize :=
  Nat.le_trans (Nat.le_succ _) (cf_preorder_length_strong ψ).2

private theorem two_mul_add_two_le_pow {n : Nat} (_hn : 1 ≤ n) :
    2 * n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hmul : 2 * n + 2 ≤ 2 * 2 ^ (Nat.log 2 n + 1) := by omega
  simpa [pow_succ, Nat.mul_comm] using hmul

private theorem shannon_formula_count_lt {n : Nat} (hn : 4 ≤ n) :
    let B := 2 ^ n / (4 * (Nat.log 2 n + 4))
    2 + (2 * B + 1) * (2 * n + 2) ^ (2 * B) < 2 ^ (2 ^ n) := by
  intro B
  let k := Nat.log 2 n
  have hk_mul : 2 * B * (k + 2) ≤ 2 ^ (n - 1) := by
    have hdiv : B * (4 * (k + 4)) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (4 * (k + 4))
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [pow_succ, mul_comm]
    have h1 : 2 * (2 * B * (k + 2)) ≤ 2 * 2 ^ (n - 1) := by
      calc 2 * (2 * B * (k + 2)) = B * (4 * k + 8) := by ring
        _ ≤ B * (4 * (k + 4)) := Nat.mul_le_mul_left B (by omega)
        _ ≤ 2 ^ n := hdiv
        _ = 2 * 2 ^ (n - 1) := hpow
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hbase : (2 * n + 2) ^ (2 * B) ≤ 2 ^ (2 ^ (n - 1)) := by
    calc (2 * n + 2) ^ (2 * B)
        ≤ (2 ^ (k + 2)) ^ (2 * B) := Nat.pow_le_pow_left (two_mul_add_two_le_pow (by omega)) _
      _ = 2 ^ ((k + 2) * (2 * B)) := (Nat.pow_mul 2 (k + 2) (2 * B)).symm
      _ ≤ 2 ^ (2 ^ (n - 1)) := Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact hk_mul)
  have hpref : 2 + (2 * B + 1) < 2 ^ (2 ^ (n - 1)) := by
    have hBle : B ≤ 2 ^ n / 16 := by
      refine Nat.div_le_div_left ?_ (by omega)
      have hk0 : 0 ≤ k := Nat.zero_le k
      omega
    have hlin : 2 + (2 * B + 1) ≤ 2 ^ n := by
      have h16 : 16 * (2 ^ n / 16) ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) 16
      have hge16 : 16 ≤ 2 ^ n := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    have hhalf_lt : 2 ^ n < 2 ^ (2 ^ (n - 1)) := by
      refine Nat.pow_lt_pow_right (by omega) ?_
      clear hk_mul hbase hBle hlin
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have hm1 : 2 ^ (m - 1) = 2 ^ (m - 1) := rfl
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - 1 ≠ 0)
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            simp [pow_succ, mul_comm]
          have hge2 : 2 ≤ 2 ^ (m - 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at ih ⊢
          omega
    omega
  have h2n : 2 ^ (2 ^ (n - 1)) * 2 ^ (2 ^ (n - 1)) = 2 ^ (2 ^ n) := by
    rw [← pow_add, ← two_mul]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ, mul_comm]
  calc 2 + (2 * B + 1) * (2 * n + 2) ^ (2 * B)
      ≤ 2 + (2 * B + 1) * 2 ^ (2 ^ (n - 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hbase) 2
    _ ≤ (2 + (2 * B + 1)) * 2 ^ (2 ^ (n - 1)) := by
        have hpos : 1 ≤ 2 ^ (2 ^ (n - 1)) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ < 2 ^ (2 ^ (n - 1)) * 2 ^ (2 ^ (n - 1)) :=
        Nat.mul_lt_mul_of_pos_right hpref (Nat.pow_pos (by omega))
    _ = 2 ^ (2 ^ n) := h2n

/-- **Shannon Exponential Lower Bound vs. Linear Submodular Ceiling (Formulas):**
For every `n ≥ 4`, there exists an explicit truth table `f : BoolFn n` whose minimum De Morgan
formula size exceeds `2^n / (4 * (Nat.log 2 n + 4))`, yet every `SubmodularMeasure n`
satisfies `μ.val f ≤ 4 * n - 2`. -/
theorem shannon_exponential_formula_contrast {n : Nat} (hn : 4 ≤ n) :
    ∃ f : BoolFn n,
      2 ^ n / (4 * (Nat.log 2 n + 4)) < minDeMorganLeafSize f ∧
      (∀ μ : SubmodularMeasure n, μ.val f ≤ 4 * (n : ℝ) - 2) := by
  let B := 2 ^ n / (4 * (Nat.log 2 n + 4))
  let Code := Bool ⊕ (Fin (2 * B + 1) × (Fin (2 * B) → Fin (2 * n + 2)))
  let decode : Code → BoolFn n
    | Sum.inl false => fnZero n
    | Sum.inl true => fnOne n
    | Sum.inr ⟨len, seq⟩ =>
        let xs := ((List.finRange (2 * B)).take len.val).map seq
        letI := Classical.propDecidable (∃ ψ : CFDeMorgan n, ψ.preorder = xs)
        if h : ∃ ψ : CFDeMorgan n, ψ.preorder = xs then (Classical.choose h).eval else fnZero n
  have hnot_surj : ¬Function.Surjective decode := by
    intro hsurj
    have hcard_le : Fintype.card (BoolFn n) ≤ Fintype.card Code :=
      Fintype.card_le_of_surjective decode hsurj
    have hcode : Fintype.card Code = 2 + (2 * B + 1) * (2 * n + 2) ^ (2 * B) := by
      simp [Code, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [card_boolFn, hcode] at hcard_le
    exact absurd hcard_le (Nat.not_le_of_gt (shannon_formula_count_lt hn))
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨f, hf_miss⟩ := hnot_surj
  refine ⟨f, ?_, fun μ => ((raz92_linear_ceiling_sharp μ f).1 (by omega)).2⟩
  by_contra hle
  push Not at hle
  obtain ⟨φ, hφ_ev, hφ_sz⟩ := minDeMorganLeafSize_achievable f
  have hcf := toCF_spec φ
  rcases hcf_eq : dmToCF φ with b | ψ
  · rw [hcf_eq] at hcf
    have hhit : decode (Sum.inl b) = f := by
      cases b <;> (rw [← hφ_ev]; exact hcf)
    exact hf_miss (Sum.inl b) hhit
  · rw [hcf_eq] at hcf
    have hlen : ψ.preorder.length ≤ 2 * B :=
      (cf_preorder_length ψ).trans (Nat.mul_le_mul_left 2 (hcf.2.trans (hφ_sz ▸ hle)))
    let lenFin : Fin (2 * B + 1) := ⟨ψ.preorder.length, Nat.lt_succ_of_le hlen⟩
    let seq : Fin (2 * B) → Fin (2 * n + 2) := fun k => ψ.preorder.getD k.val ⟨0, by omega⟩
    have hseq : ((List.finRange (2 * B)).take lenFin.val).map seq = ψ.preorder := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_take, List.length_finRange, lenFin,
          Nat.min_eq_left hlen]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
        simp only [seq, List.getD_eq_getElem?_getD, Fin.val_cast]
        rw [List.getElem?_eq_getElem hj2]
        rfl
    have hex : ∃ ψ' : CFDeMorgan n, ψ'.preorder = ((List.finRange (2 * B)).take lenFin.val).map seq :=
      ⟨ψ, hseq.symm⟩
    have hchoose : Classical.choose hex = ψ :=
      cf_preorder_inj ((Classical.choose_spec hex).trans hseq)
    have hhit : decode (Sum.inr ⟨lenFin, seq⟩) = f := by
      dsimp only [decode]
      simp only [hex, ↓reduceDIte, hchoose, hcf.1, hφ_ev]
    exact hf_miss (Sum.inr ⟨lenFin, seq⟩) hhit

private theorem dag_n_le_pow {n : Nat} (hn : 10 ≤ n) : n ≤ 2 ^ (n - 5) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have h1 : m + 1 - 5 = (m - 5) + 1 := by omega
      have hge : 1 ≤ 2 ^ (m - 5) := Nat.one_le_pow _ _ (by omega)
      rw [h1, pow_succ']
      omega

private theorem dag_pref_exp_le {n : Nat} (hn : 10 ≤ n) :
    2 * (n - 4) + 1 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have h1 : m + 1 - 4 = (m - 4) + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [h1, h2, hpow]
      omega

private theorem shannon_dag_count_lt {n : Nat} (hn : 10 ≤ n) :
    let S := 2 ^ n / (4 * n)
    2 + (S + 1) * (n + S) * (16 * (n + S) ^ 2) ^ S < 2 ^ (2 ^ n) := by
  intro S
  have hS_le : S ≤ 2 ^ (n - 5) := by
    have h1 : 32 ≤ 4 * n := by omega
    have hdiv : S ≤ 2 ^ n / 32 := Nat.div_le_div_left h1 (by omega)
    have hpow : 2 ^ n = 2 ^ (n - 5) * 32 := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      subst hm
      simp [pow_add]
    rw [hpow, Nat.mul_div_cancel _ (by omega)] at hdiv
    exact hdiv
  have hn_le : n ≤ 2 ^ (n - 5) := dag_n_le_pow hn
  have hnS : n + S ≤ 2 ^ (n - 4) := by
    have h2 : 2 ^ (n - 4) = 2 * 2 ^ (n - 5) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 5 := ⟨n - 5, by omega⟩
      simp [pow_succ, mul_comm]
    omega
  have hstep_base : 16 * (n + S) ^ 2 ≤ 2 ^ (2 * n - 4) := by
    calc 16 * (n + S) ^ 2
        ≤ 16 * (2 ^ (n - 4)) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnS 2)
      _ = 2 ^ 4 * 2 ^ (2 * (n - 4)) := by rw [← Nat.pow_mul, mul_comm (n - 4) 2]; norm_num
      _ = 2 ^ (2 * n - 4) := by rw [← pow_add]; congr 1; omega
  have hexp : (2 * n - 4) * S ≤ 2 ^ (n - 1) := by
    have hdiv : S * (4 * n) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (4 * n)
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [pow_succ, mul_comm]
    have h1 : 2 * ((2 * n - 4) * S) ≤ 2 * 2 ^ (n - 1) := by
      calc 2 * ((2 * n - 4) * S) ≤ 2 * ((2 * n) * S) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S (by omega))
        _ = S * (4 * n) := by ring
        _ ≤ 2 ^ n := hdiv
        _ = 2 * 2 ^ (n - 1) := hpow
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hpowS : (16 * (n + S) ^ 2) ^ S ≤ 2 ^ (2 ^ (n - 1)) := by
    calc (16 * (n + S) ^ 2) ^ S
        ≤ (2 ^ (2 * n - 4)) ^ S := Nat.pow_le_pow_left hstep_base S
      _ = 2 ^ ((2 * n - 4) * S) := (Nat.pow_mul 2 _ _).symm
      _ ≤ 2 ^ (2 ^ (n - 1)) := Nat.pow_le_pow_right (by omega) hexp
  have hpref : 2 + (S + 1) * (n + S) < 2 ^ (2 ^ (n - 1)) := by
    have h1 : (S + 1) * (n + S) ≤ 2 ^ (n - 4) * 2 ^ (n - 4) := by
      have hS1 : S + 1 ≤ 2 ^ (n - 4) := by omega
      exact Nat.mul_le_mul hS1 hnS
    have h2 : 2 + 2 ^ (n - 4) * 2 ^ (n - 4) < 2 ^ (2 ^ (n - 1)) := by
      rw [← pow_add]
      have hlt : 2 * (n - 4) + 1 ≤ 2 ^ (n - 1) := dag_pref_exp_le hn
      have hdoub : 2 * 2 ^ (n - 4 + (n - 4)) ≤ 2 ^ (2 ^ (n - 1)) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hbig : 4 ≤ 2 ^ (n - 4 + (n - 4)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n - 4 + (n - 4)) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp1 : 2 + 2 ^ (n - 4 + (n - 4)) < 2 * 2 ^ (n - 4 + (n - 4)) := by omega
      exact lt_of_lt_of_le hp1 hdoub
    omega
  have h2n : 2 ^ (2 ^ (n - 1)) * 2 ^ (2 ^ (n - 1)) = 2 ^ (2 ^ n) := by
    rw [← pow_add, ← two_mul]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ, mul_comm]
  calc 2 + (S + 1) * (n + S) * (16 * (n + S) ^ 2) ^ S
      ≤ 2 + (S + 1) * (n + S) * 2 ^ (2 ^ (n - 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hpowS) 2
    _ ≤ (2 + (S + 1) * (n + S)) * 2 ^ (2 ^ (n - 1)) := by
        have hpos : 1 ≤ 2 ^ (2 ^ (n - 1)) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ < 2 ^ (2 ^ (n - 1)) * 2 ^ (2 ^ (n - 1)) :=
        Nat.mul_lt_mul_of_pos_right hpref (Nat.pow_pos (by omega))
    _ = 2 ^ (2 ^ n) := h2n

/-- **Shannon Exponential Lower Bound vs. Linear Submodular Ceiling (DAG Circuits):**
For every `n ≥ 10`, there exists `f : BoolFn n` requiring well-formed `BoolDAG n` circuit size
strictly greater than `2^n / (4 * n)`, while every `SubmodularMeasure n` stays `≤ 4 * n - 2`. -/
theorem shannon_exponential_dag_contrast {n : Nat} (hn : 10 ≤ n) :
    ∃ f : BoolFn n,
      (∀ C : BoolDAG n, C.WellFormed → C.eval = f → 2 ^ n / (4 * n) < C.size) ∧
      (∀ μ : SubmodularMeasure n, μ.val f ≤ 4 * (n : ℝ) - 2) := by
  let S := 2 ^ n / (4 * n)
  let B2Code := Fin 2 × Fin 2 × Fin 2 × Fin 2
  let GateCode := B2Code × Fin (n + S) × Fin (n + S)
  let DAGCode := Bool ⊕ (Fin (S + 1) × Fin (n + S) × (Fin S → GateCode))
  let toB2Op : B2Code → B2Op := fun c =>
    { f00 := c.1.val == 1
      f01 := c.2.1.val == 1
      f10 := c.2.2.1.val == 1
      f11 := c.2.2.2.val == 1 }
  let ofB2Op : B2Op → B2Code := fun op =>
    (if op.f00 then 1 else 0, if op.f01 then 1 else 0,
     if op.f10 then 1 else 0, if op.f11 then 1 else 0)
  have hB2_inv : ∀ op : B2Op, toB2Op (ofB2Op op) = op := fun op => by
    cases op with | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  let decodeDAG : DAGCode → BoolFn n
    | Sum.inl b => ({ gates := [], out := 0, outConst := some b } : BoolDAG n).eval
    | Sum.inr ⟨len, out, pad⟩ =>
        ({ gates := ((List.finRange S).take len.val).map fun k =>
              let g := pad k
              (toB2Op g.1, g.2.1.val, g.2.2.val)
           out := out.val
           outConst := none } : BoolDAG n).eval
  have hnot_surj : ¬Function.Surjective decodeDAG := by
    intro hsurj
    have hcard_le : Fintype.card (BoolFn n) ≤ Fintype.card DAGCode :=
      Fintype.card_le_of_surjective decodeDAG hsurj
    have hcard_b2 : Fintype.card B2Code = 16 := by
      simp [B2Code, Fintype.card_prod]
    have hcard_gate : Fintype.card GateCode = 16 * (n + S) ^ 2 := by
      simp [GateCode, Fintype.card_prod, hcard_b2, Fintype.card_fin]
      ring
    have hcard_code : Fintype.card DAGCode = 2 + (S + 1) * (n + S) * (16 * (n + S) ^ 2) ^ S := by
      simp [DAGCode, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        hcard_gate]
      ring
    rw [card_boolFn, hcard_code] at hcard_le
    exact absurd hcard_le (Nat.not_le_of_gt (shannon_dag_count_lt hn))
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨f, hf_miss⟩ := hnot_surj
  refine ⟨f, fun C hwf hev => ?_, fun μ => ((raz92_linear_ceiling_sharp μ f).1 (by omega)).2⟩
  by_contra hle
  push Not at hle
  cases hc : C.outConst with
  | some b =>
      have hhit : decodeDAG (Sum.inl b) = f := by
        rw [← hev]
        funext x
        simp [decodeDAG, BoolDAG.eval, hc]
      exact hf_miss (Sum.inl b) hhit
  | none =>
      dsimp only [BoolDAG.WellFormed] at hwf
      have hlen_lt : C.gates.length < S + 1 := Nat.lt_succ_of_le hle
      have hout_lt : C.out < n + S := lt_of_lt_of_le (hwf.1 hc) (Nat.add_le_add_left hle n)
      let lenFin : Fin (S + 1) := ⟨C.gates.length, hlen_lt⟩
      let outFin : Fin (n + S) := ⟨C.out, hout_lt⟩
      let pad : Fin S → GateCode := fun k =>
        if hk : k.val < C.gates.length then
          let g := C.gates[k.val]'hk
          let hg := hwf.2 k.val hk
          (ofB2Op g.1,
           ⟨g.2.1, lt_trans hg.1 (Nat.add_lt_add_left k.isLt n)⟩,
           ⟨g.2.2, lt_trans hg.2 (Nat.add_lt_add_left k.isLt n)⟩)
        else
          ((0, 0, 0, 0), ⟨0, by omega⟩, ⟨0, by omega⟩)
      have hgates : (((List.finRange S).take lenFin.val).map fun k =>
            let g := pad k
            (toB2Op g.1, g.2.1.val, g.2.2.val)) = C.gates := by
        apply List.ext_getElem
        · simp only [List.length_map, List.length_take, List.length_finRange, lenFin,
            Nat.min_eq_left (show C.gates.length ≤ S from hle)]
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
          dsimp only [pad]
          simp only [Fin.val_cast, hj2, ↓reduceDIte]
          ext
          · exact hB2_inv C.gates[j].1
          · rfl
          · rfl
      have hdag_eq :
          ({ gates := ((List.finRange S).take lenFin.val).map fun k =>
                let g := pad k
                (toB2Op g.1, g.2.1.val, g.2.2.val)
             out := outFin.val
             outConst := none } : BoolDAG n) = C := by
        cases C with | mk gs o oc =>
        dsimp only at hc hgates
        subst hc
        dsimp only [outFin]
        rw [hgates]
      have hhit : decodeDAG (Sum.inr ⟨lenFin, outFin, pad⟩) = f := by
        dsimp only [decodeDAG]
        rw [hdag_eq, hev]
      exact hf_miss (Sum.inr ⟨lenFin, outFin, pad⟩) hhit

end PNP.Raz92SubmodularBarrierTheorem
