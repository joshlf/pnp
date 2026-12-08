/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.SublinearWitnessRefuterCore

/-!
# Approximate Linear-Sum XOR Lemma (`[0,1]Sum ◦ 𝒞`) and Average-of-Product (`CLW '20`)

This module formalizes the core linear-sum circuit machinery from Sections 3, 6, and Appendix A
of Lijie Chen, Xin Lyu, and R. Ryan Williams, *Almost Everywhere Circuit Lower Bounds from
Non-Trivial Derandomization*, *FOCS '20* (`doi:10.1109/focs46700.2020.00009`):

1. **Typical Circuit Classes & `[0,1]Sum ◦ 𝒞` Circuits (`Definition 3.1`, `Section 1`):**
   - Defines `TypicalCircuitClass` wrapping `PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass`
     with negation, prefix restriction, postfix restriction, and constant-`1` operations.
   - Defines `LinearSumCircuit 𝒞` (`Sum ◦ 𝒞` with exact `ℚ` coefficients), `l1Norm`,
     `circSize`, `complexity`, `[0,1]` range bounding (`IsUnitBounded`), `L_1` approximation
     (`l1Dist`), and `CAPP` mean preservation (`capp_expectation_preservation`).
2. **Average-of-Product Lemma & Quartic Range/Booleanity Bounds (`Lemma 6.2`, `Section 2`):**
   - Proves exact multilinear expectation expansion (`avg_prod_capp_error_bound`): estimating
     `E_x[⋀_{j=1}^d C_j(x)]` within `ε` estimates `E_x[∏_{j=1}^d H_j(x)]` within
     `(∏_j ‖H_j‖_1) · ε`.
   - Proves the degree-4 quartic inequalities `dist_unitInterval_sq_le_quartic` and
     `min_sq_le_four_quartic`, plus finite Cauchy–Schwarz controlling `L_1` distance to `[0, 1]`
     and `{0, 1}` via `E_x[H(x)^2 * (1 - H(x))^2]` (`AND_4 ◦ 𝒞` checks).
3. **Exact Linear-Sum Rescaling & Appendix A Normalization Counterexample (`Section 3`):**
   - Formalizes Chen–Lyu–Williams Appendix A rescaling `rCLW := (2 + δ) * ε_k / (2 * (1 - δ))`
     and `D'(y) := 1/2 + (D(y) - 1/2) / (2 * rCLW)` (strictly avoiding the erroneous extra
     factor-of-`2` division in `rDoubleDiv := (2 + δ) * ε_k / (1 - δ)`).
   - Proves `[0,1]` preservation, correlation lift `Cor(D', f) ≥ (2 - 3δ) / (2 + δ)`, and
     `L_1(D', f) ≤ 2δ / (2 + δ) < δ`, together with an explicit `norm_num` negative witness at
     `δ = 1 / 100` showing `rDoubleDiv` violates `L_1 ≤ δ`.
4. **Uniform Chernoff Sampling & Full `[0,1]Sum ◦ 𝒞` XOR Lemma (`Lemma 3.8` / `Thm 1.14`, `Section 4`):**
   - Bridges to `PNP.IK10MomentMethodChernoffCore.ik10_hoeffding_two_sided` to prove existence of
     a `⌈(n + 2) / (2 η^2)⌉ + 1`-term uniform sample approximating `I_A(y)` within
     `η = δ ε_k / (2(1 - δ))`.
   - Proves the full two-case inductive XOR reduction (`clw20_lemma3_8_xor_step` and
     `clw20_thm1_14_approx_lin_sum_xor_lemma`).

**Scope boundary.** All rational identities, `CAPP` error bounds, quartic inequalities, rescaling
and counterexample checks, Chernoff sampling existence, and inductive XOR reductions are proved
unconditionally in Lean (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace PNP.ApproxLinearSumXORLemmaCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.MW18NQPNotInACC0AndCircuitSATCore (CircuitClass)
open PNP.SublinearWitnessRefuterCore (Word natToWord wordToNat natToWord_length wordToNat_lt_two_pow
  wordToNat_natToWord_of_lt natToWord_wordToNat)

/-! ## Section 1: Typical Circuit Classes (`Definition 3.1`) & `[0,1]Sum ◦ 𝒞` Circuits -/

section LinearSumCircuits

/-- Boolean `{0, 1}` indicator in `ℚ`. -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

/-- Boolean `{-1, +1}` indicator `(2 * b - 1)` in `ℚ`. -/
def boolToSign (b : Bool) : ℚ :=
  if b then 1 else -1

/-- Relating `boolToSign` and `boolToRat`: `boolToSign b = 2 * boolToRat b - 1`. -/
theorem boolToSign_eq (b : Bool) : boolToSign b = 2 * boolToRat b - 1 := by
  cases b <;> norm_num [boolToSign, boolToRat]

/-- Uniform average of a `ℚ`-valued function over all `2 ^ n` words of length `n`. -/
def avgWordRat (n : Nat) (F : Word → ℚ) : ℚ :=
  (((List.range (2 ^ n)).map fun i => F (natToWord n i)).sum) / (2 ^ n : ℚ)

/-- Uniform average of a Boolean predicate (`[0, 1]` probability) over `{0, 1}^n`. -/
def probWordRat (n : Nat) (P : Word → Bool) : ℚ :=
  avgWordRat n (fun x => boolToRat (P x))

/-- Pointwise nonnegativity of `avgWordRat`. -/
theorem avgWordRat_nonneg {n : Nat} {F : Word → ℚ} (h : ∀ x : Word, x.length = n → 0 ≤ F x) :
    0 ≤ avgWordRat n F := by
  unfold avgWordRat
  apply div_nonneg _ (by positivity)
  apply List.sum_nonneg
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨i, _, rfl⟩ := hy
  exact h _ (natToWord_length n i)

private theorem list_map_const_sum (c : ℚ) :
    ∀ xs : List Nat, (xs.map fun _ => c).sum = (xs.length : ℚ) * c
  | [] => by simp
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, list_map_const_sum c xs]
      push_cast
      ring

/-- Uniform average of a constant `c` equals `c`. -/
theorem avgWordRat_const (n : Nat) (c : ℚ) : avgWordRat n (fun _ => c) = c := by
  unfold avgWordRat
  rw [list_map_const_sum, List.length_range]
  have hden : (2 ^ n : ℚ) ≠ 0 := by positivity
  push_cast
  exact mul_div_cancel_left₀ c hden

/-- Linearity of `avgWordRat` under addition. -/
theorem avgWordRat_add (n : Nat) (F G : Word → ℚ) :
    avgWordRat n (fun x => F x + G x) = avgWordRat n F + avgWordRat n G := by
  unfold avgWordRat
  have hsum : ∀ xs : List Nat,
      (xs.map fun i => F (natToWord n i) + G (natToWord n i)).sum =
        (xs.map fun i => F (natToWord n i)).sum + (xs.map fun i => G (natToWord n i)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih]; ring
  rw [hsum, add_div]

/-- Linearity of `avgWordRat` under scalar multiplication. -/
theorem avgWordRat_const_mul (n : Nat) (c : ℚ) (F : Word → ℚ) :
    avgWordRat n (fun x => c * F x) = c * avgWordRat n F := by
  unfold avgWordRat
  have hsum : ∀ xs : List Nat,
      (xs.map fun i => c * F (natToWord n i)).sum =
        c * (xs.map fun i => F (natToWord n i)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih]; ring
  rw [hsum, mul_div_assoc']

/-- Linearity of `avgWordRat` under subtraction. -/
theorem avgWordRat_sub (n : Nat) (F G : Word → ℚ) :
    avgWordRat n (fun x => F x - G x) = avgWordRat n F - avgWordRat n G := by
  have h1 : (fun x => F x - G x) = (fun x => F x + (-1) * G x) := by funext x; ring
  have hconst : avgWordRat n (fun x => (-1) * G x) = (-1) * avgWordRat n G :=
    avgWordRat_const_mul n (-1) G
  rw [h1, avgWordRat_add, hconst]
  ring

/-- Monotonicity of `avgWordRat` on length-`n` words. -/
theorem avgWordRat_mono {n : Nat} {F G : Word → ℚ}
    (h : ∀ x : Word, x.length = n → F x ≤ G x) :
    avgWordRat n F ≤ avgWordRat n G := by
  unfold avgWordRat
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : ∀ xs : List Nat, (∀ i ∈ xs, F (natToWord n i) ≤ G (natToWord n i)) →
      (xs.map fun i => F (natToWord n i)).sum ≤ (xs.map fun i => G (natToWord n i)).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hxs a (by simp)
        have has := ih (fun i hi => hxs i (by simp [hi]))
        linarith
  exact hsum _ (fun i _ => h _ (natToWord_length n i))

/-- Triangle inequality `|avgWordRat n F| ≤ avgWordRat n (fun x => |F x|)`. -/
theorem abs_avgWordRat_le (n : Nat) (F : Word → ℚ) :
    |avgWordRat n F| ≤ avgWordRat n (fun x => |F x|) := by
  unfold avgWordRat
  have hden : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  rw [abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  induction (List.range (2 ^ n)) with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)

/-- **CLW20 Definition 3.1 (`TypicalCircuitClass`):**
A circuit class `base : CircuitClass` closed under negation (`neg`, with overhead `negPad`),
constant-`1` circuits (`constOne`, size `≤ constPad`), prefix input-fixing (`restrictPrefix`),
and suffix input-fixing (`restrictSuffix`) preserving size. -/
structure TypicalCircuitClass where
  -- Underlying non-uniform circuit class.
  base : CircuitClass
  -- Additive gate-count overhead of output negation.
  negPad : Nat
  -- Maximum size of constant-`1` circuits.
  constPad : Nat
  -- Constant-`1` circuit of exact arity `n`.
  constOne : Nat → base.Circ
  -- Arity of `constOne n`.
  constOne_var : ∀ n, base.varCount (constOne n) = n
  -- Size of `constOne n`.
  constOne_size : ∀ n, base.size (constOne n) ≤ constPad
  -- Soundness of `constOne n`.
  constOne_eval : ∀ n (x : Word), x.length = n → base.eval (constOne n) x = true
  -- Output negation of a circuit `C`.
  neg : base.Circ → base.Circ
  -- Negation preserves input arity.
  neg_var : ∀ C, base.varCount (neg C) = base.varCount C
  -- Negation increases gate count by at most `negPad`.
  neg_size : ∀ C, base.size (neg C) ≤ base.size C + negPad
  -- Negation flips Boolean output on words of matching length.
  neg_eval : ∀ C (x : Word), x.length = base.varCount C → base.eval (neg C) x = !(base.eval C x)
  -- Prefix projection fixing the first `y.length` variables to `y`.
  restrictPrefix : base.Circ → Word → base.Circ
  -- Prefix projection arity.
  restrictPrefix_var : ∀ C y, y.length ≤ base.varCount C →
    base.varCount (restrictPrefix C y) = base.varCount C - y.length
  -- Prefix projection size monotonicity.
  restrictPrefix_size : ∀ C y, base.size (restrictPrefix C y) ≤ base.size C
  -- Prefix projection evaluation.
  restrictPrefix_eval : ∀ C (y z : Word), y.length + z.length = base.varCount C →
    base.eval (restrictPrefix C y) z = base.eval C (y ++ z)
  -- Suffix projection fixing the last `z.length` variables to `z`.
  restrictSuffix : base.Circ → Word → base.Circ
  -- Suffix projection arity.
  restrictSuffix_var : ∀ C z, z.length ≤ base.varCount C →
    base.varCount (restrictSuffix C z) = base.varCount C - z.length
  -- Suffix projection size monotonicity.
  restrictSuffix_size : ∀ C z, base.size (restrictSuffix C z) ≤ base.size C
  -- Suffix projection evaluation.
  restrictSuffix_eval : ∀ C (y z : Word), y.length + z.length = base.varCount C →
    base.eval (restrictSuffix C z) y = base.eval C (y ++ z)

/-- Concrete `Sum ◦ 𝒞` linear combination of circuits from `𝒞 : CircuitClass` over `ℚ`. -/
structure LinearSumCircuit (𝒞 : CircuitClass) where
  -- Input bit-length.
  varCount : Nat
  -- Weighted list of `(coefficient, circuit)` terms.
  terms : List (ℚ × 𝒞.Circ)

/-- Well-formedness of a `LinearSumCircuit`: every component circuit has arity `L.varCount`. -/
def LinearSumCircuit.WellFormed {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) : Prop :=
  ∀ p ∈ L.terms, 𝒞.varCount p.2 = L.varCount

/-- Evaluation of `L : LinearSumCircuit 𝒞` on input `x`: `∑_i α_i · C_i(x) ∈ ℚ`. -/
def LinearSumCircuit.eval {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) (x : Word) : ℚ :=
  (L.terms.map fun p => p.1 * boolToRat (𝒞.eval p.2 x)).sum

/-- Total `ℓ₁` coefficient weight `∑_i |α_i|` of `L`. -/
def LinearSumCircuit.l1Norm {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) : ℚ :=
  (L.terms.map fun p => |p.1|).sum

/-- Total circuit gate count `∑_i SIZE(C_i)` of `L`. -/
def LinearSumCircuit.circSize {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) : Nat :=
  (L.terms.map fun p => 𝒞.size p.2).sum

/-- CLW20 complexity measure `max(∑ |α_i|, ∑ SIZE(C_i))` (`CLW20` Definition 3.1). -/
def LinearSumCircuit.complexity {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) : ℚ :=
  max L.l1Norm (L.circSize : ℚ)

/-- `[0,1]Sum ◦ 𝒞` range promise: `L(x) ∈ [0, 1]` for every `x ∈ {0, 1}^{L.varCount}`. -/
def LinearSumCircuit.IsUnitBounded {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) : Prop :=
  ∀ x : Word, x.length = L.varCount → 0 ≤ L.eval x ∧ L.eval x ≤ 1

/-- Uniform `L_1` distance `E_x[|L(x) - f(x)|]` between `L : LinearSumCircuit 𝒞` and a
Boolean function `f : Word → Bool`. -/
def l1Dist {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) (f : Word → Bool) : ℚ :=
  avgWordRat L.varCount (fun x => |L.eval x - boolToRat (f x)|)

/-- `𝒞`-weighted expectation preservation under `CAPP`: if `est` estimates each
`probWordRat L.varCount (𝒞.eval C)` within `ε`, then `∑ α_i · est C_i` estimates
`E_x[L(x)]` within `L.l1Norm · ε`. -/
theorem capp_expectation_preservation {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞)
    (hwf : L.WellFormed) (est : 𝒞.Circ → ℚ) {ε : ℚ}
    (hest : ∀ p ∈ L.terms, |est p.2 - probWordRat L.varCount (𝒞.eval p.2)| ≤ ε) :
    let estL := (L.terms.map fun p => p.1 * est p.2).sum
    |estL - avgWordRat L.varCount L.eval| ≤ L.l1Norm * ε := by
  dsimp only
  suffices h : ∀ ts : List (ℚ × 𝒞.Circ),
      (∀ p ∈ ts, 𝒞.varCount p.2 = L.varCount) →
      (∀ p ∈ ts, |est p.2 - probWordRat L.varCount (𝒞.eval p.2)| ≤ ε) →
      |(ts.map fun p => p.1 * est p.2).sum -
          avgWordRat L.varCount (fun x => (ts.map fun p => p.1 * boolToRat (𝒞.eval p.2 x)).sum)| ≤
        (ts.map fun p => |p.1|).sum * ε from
    h L.terms hwf hest
  intro ts
  induction ts with
  | nil =>
      intro _ _
      have hzero : avgWordRat L.varCount (fun _ => (0 : ℚ)) = 0 :=
        avgWordRat_const L.varCount 0
      simp [hzero]
  | cons p ps ih =>
      intro hwf' hest'
      simp only [List.map_cons, List.sum_cons]
      have hsplit : avgWordRat L.varCount (fun x =>
          p.1 * boolToRat (𝒞.eval p.2 x) + (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum) =
          p.1 * avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x)) +
          avgWordRat L.varCount (fun x => (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum) := by
        rw [avgWordRat_add, avgWordRat_const_mul]
      rw [hsplit]
      have hp_est := hest' p (by simp)
      have ih' := ih (fun q hq => hwf' q (by simp [hq])) (fun q hq => hest' q (by simp [hq]))
      have htri : |p.1 * est p.2 + (ps.map fun q => q.1 * est q.2).sum -
          (p.1 * avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x)) +
            avgWordRat L.varCount (fun x => (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum))| ≤
          |p.1 * (est p.2 - avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x)))| +
          |(ps.map fun q => q.1 * est q.2).sum -
            avgWordRat L.varCount (fun x => (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum)| := by
        have hre : p.1 * est p.2 + (ps.map fun q => q.1 * est q.2).sum -
            (p.1 * avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x)) +
              avgWordRat L.varCount (fun x => (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum)) =
            p.1 * (est p.2 - avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x))) +
            ((ps.map fun q => q.1 * est q.2).sum -
              avgWordRat L.varCount (fun x => (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum)) := by ring
        rw [hre]
        exact abs_add_le _ _
      have hhead : |p.1 * (est p.2 - avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x)))| ≤
          |p.1| * ε := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hp_est (abs_nonneg _)
      exact le_trans htri (by
        calc |p.1 * (est p.2 - avgWordRat L.varCount (fun x => boolToRat (𝒞.eval p.2 x)))| +
                |(ps.map fun q => q.1 * est q.2).sum -
                  avgWordRat L.varCount (fun x => (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum)|
            ≤ |p.1| * ε + (ps.map fun q => |q.1|).sum * ε := add_le_add hhead ih'
          _ = (|p.1| + (ps.map fun q => |q.1|).sum) * ε := by ring)

/-- Uniform `L_1`-approximation preserves total expectation within `l1Dist L f` (`CLW20` Eq. (1)):
`|E_x[L(x)] - E_x[f(x)]| ≤ L_1(L, f)`. -/
theorem approx_mean_preservation {𝒞 : CircuitClass} (L : LinearSumCircuit 𝒞) (f : Word → Bool) :
    |avgWordRat L.varCount L.eval - probWordRat L.varCount f| ≤ l1Dist L f := by
  have hdiff : avgWordRat L.varCount L.eval - probWordRat L.varCount f =
      avgWordRat L.varCount (fun x => L.eval x - boolToRat (f x)) := by
    rw [show probWordRat L.varCount f = avgWordRat L.varCount (fun x => boolToRat (f x)) from rfl]
    rw [avgWordRat_sub]
  rw [hdiff]
  exact abs_avgWordRat_le L.varCount _

end LinearSumCircuits

/-! ## Section 2: Average-of-Product (`Lemma 6.2`) & Degree-4 `[0,1]`/Booleanity Checks -/

section AverageOfProduct

/-- Product evaluation of a list of `LinearSumCircuit 𝒞` on input `x`. -/
def evalProd {𝒞 : CircuitClass} (Hs : List (LinearSumCircuit 𝒞)) (x : Word) : ℚ :=
  (Hs.map fun H => H.eval x).prod

/-- Product of `ℓ₁` norms `∏_j ‖H_j‖_1`. -/
def l1NormProd {𝒞 : CircuitClass} (Hs : List (LinearSumCircuit 𝒞)) : ℚ :=
  (Hs.map LinearSumCircuit.l1Norm).prod

/-- `l1NormProd Hs` is always nonnegative. -/
theorem l1NormProd_nonneg {𝒞 : CircuitClass} (Hs : List (LinearSumCircuit 𝒞)) :
    0 ≤ l1NormProd Hs := by
  unfold l1NormProd
  apply List.prod_nonneg
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨H, _, rfl⟩ := hy
  unfold LinearSumCircuit.l1Norm
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨p, _, rfl⟩ := ha
  exact abs_nonneg _

/-- Boolean conjunction evaluation of a list of `𝒞`-circuits (`AND_d ◦ 𝒞`). -/
def andCircEval {𝒞 : CircuitClass} (Cs : List 𝒞.Circ) (x : Word) : Bool :=
  Cs.all (fun C => 𝒞.eval C x)

/-- Product of Boolean `0/1` indicators equals the indicator of the conjunction `andCircEval`. -/
theorem prod_boolToRat_eq_andCircEval {𝒞 : CircuitClass} (Cs : List 𝒞.Circ) (x : Word) :
    (Cs.map fun C => boolToRat (𝒞.eval C x)).prod = boolToRat (andCircEval Cs x) := by
  induction Cs with
  | nil => simp [andCircEval, boolToRat]
  | cons C Cs ih =>
      simp only [List.map_cons, List.prod_cons, andCircEval, List.all_cons] at ih ⊢
      rw [ih]
      cases 𝒞.eval C x <;> cases Cs.all (fun D => 𝒞.eval D x) <;> norm_num [boolToRat]

/-- Recursive `CAPP`-backed estimator for `E_x[∏_{j=1}^d H_j(x) · ∏_{C ∈ acc} C(x)]` using
an `AND ◦ 𝒞` estimator `estAnd`. -/
def avgProdEstimator {𝒞 : CircuitClass} (estAnd : List 𝒞.Circ → ℚ) :
    List (LinearSumCircuit 𝒞) → List 𝒞.Circ → ℚ
  | [], acc => estAnd acc.reverse
  | H :: Hs, acc => (H.terms.map fun p => p.1 * avgProdEstimator estAnd Hs (p.2 :: acc)).sum

private theorem avgProdEstimator_aux {𝒞 : CircuitClass} (n : Nat) (estAnd : List 𝒞.Circ → ℚ)
    {ε : ℚ} (hε : 0 ≤ ε) :
    ∀ (Hs : List (LinearSumCircuit 𝒞)) (acc : List 𝒞.Circ),
      (∀ Cs : List 𝒞.Circ, Cs.length = Hs.length + acc.length →
        (∀ C ∈ Cs, 𝒞.varCount C = n) →
        |estAnd Cs - probWordRat n (andCircEval Cs)| ≤ ε) →
      (∀ C ∈ acc, 𝒞.varCount C = n) →
      (∀ H ∈ Hs, H.varCount = n ∧ H.WellFormed) →
      |avgProdEstimator estAnd Hs acc -
          avgWordRat n (fun x => evalProd Hs x * boolToRat (andCircEval acc.reverse x))| ≤
        l1NormProd Hs * ε
  | [], acc, hest, hacc, _ => by
      simp only [avgProdEstimator, evalProd, List.map_nil, List.prod_nil, one_mul, l1NormProd]
      have hlen : acc.reverse.length = ([] : List (LinearSumCircuit 𝒞)).length + acc.length := by
        simp
      have hmem : ∀ C ∈ acc.reverse, 𝒞.varCount C = n := fun C hC =>
        hacc C (List.mem_reverse.mp hC)
      exact hest acc.reverse hlen hmem
  | H :: Hs, acc, hest, hacc, hHs => by
      have hH : H.varCount = n ∧ H.WellFormed := hHs H (by simp)
      have hHs' : ∀ K ∈ Hs, K.varCount = n ∧ K.WellFormed := fun K hK => hHs K (by simp [hK])
      have hbase_step : ∀ (ts : List (ℚ × 𝒞.Circ)),
          (∀ p ∈ ts, 𝒞.varCount p.2 = n) →
          |(ts.map fun p => p.1 * avgProdEstimator estAnd Hs (p.2 :: acc)).sum -
              avgWordRat n (fun x =>
                (ts.map fun p => p.1 * boolToRat (𝒞.eval p.2 x)).sum *
                  evalProd Hs x * boolToRat (andCircEval acc.reverse x))| ≤
            (ts.map fun p => |p.1|).sum * (l1NormProd Hs * ε) := by
        intro ts hts
        induction ts with
        | nil =>
            have h0 : avgWordRat n (fun _ => (0 : ℚ)) = 0 := avgWordRat_const n 0
            simp [h0]
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            have hlin : avgWordRat n (fun x =>
                (p.1 * boolToRat (𝒞.eval p.2 x) +
                  (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum) *
                  evalProd Hs x * boolToRat (andCircEval acc.reverse x)) =
                p.1 * avgWordRat n (fun x =>
                  evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)) +
                avgWordRat n (fun x =>
                  (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                    evalProd Hs x * boolToRat (andCircEval acc.reverse x)) := by
              have hfun1 : (fun x =>
                  (p.1 * boolToRat (𝒞.eval p.2 x) +
                    (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum) *
                    evalProd Hs x * boolToRat (andCircEval acc.reverse x)) =
                  (fun x =>
                    p.1 * (evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)) +
                    (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                      evalProd Hs x * boolToRat (andCircEval acc.reverse x)) := by
                funext x
                have hand : boolToRat (𝒞.eval p.2 x) * boolToRat (andCircEval acc.reverse x) =
                    boolToRat (andCircEval (p.2 :: acc).reverse x) := by
                  simp only [List.reverse_cons, andCircEval, List.all_append, List.all_cons,
                    List.all_nil, Bool.and_true]
                  cases 𝒞.eval p.2 x <;> cases acc.reverse.all (fun D => 𝒞.eval D x) <;>
                    norm_num [boolToRat]
                calc (p.1 * boolToRat (𝒞.eval p.2 x) +
                        (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum) *
                        evalProd Hs x * boolToRat (andCircEval acc.reverse x)
                    = p.1 * (evalProd Hs x *
                        (boolToRat (𝒞.eval p.2 x) * boolToRat (andCircEval acc.reverse x))) +
                      (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                        evalProd Hs x * boolToRat (andCircEval acc.reverse x) := by ring
                  _ = _ := by rw [hand]
              rw [hfun1, avgWordRat_add, avgWordRat_const_mul]
            rw [hlin]
            have hp_vc : 𝒞.varCount p.2 = n := hts p (by simp)
            have ih_hs := avgProdEstimator_aux n estAnd hε Hs (p.2 :: acc)
              (fun Cs hlen hCs => hest Cs (by simp only [List.length_cons] at hlen ⊢; omega) hCs)
              (fun C hC => by
                simp only [List.mem_cons] at hC
                rcases hC with rfl | hC'; exact hp_vc; exact hacc C hC')
              hHs'
            have ih_ps := ih (fun q hq => hts q (by simp [hq]))
            have htri : |p.1 * avgProdEstimator estAnd Hs (p.2 :: acc) +
                (ps.map fun q => q.1 * avgProdEstimator estAnd Hs (q.2 :: acc)).sum -
                (p.1 * avgWordRat n (fun x =>
                  evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)) +
                avgWordRat n (fun x =>
                  (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                    evalProd Hs x * boolToRat (andCircEval acc.reverse x)))| ≤
                |p.1 * (avgProdEstimator estAnd Hs (p.2 :: acc) -
                  avgWordRat n (fun x =>
                    evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)))| +
                |(ps.map fun q => q.1 * avgProdEstimator estAnd Hs (q.2 :: acc)).sum -
                  avgWordRat n (fun x =>
                    (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                      evalProd Hs x * boolToRat (andCircEval acc.reverse x))| := by
              have hre : p.1 * avgProdEstimator estAnd Hs (p.2 :: acc) +
                  (ps.map fun q => q.1 * avgProdEstimator estAnd Hs (q.2 :: acc)).sum -
                  (p.1 * avgWordRat n (fun x =>
                    evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)) +
                  avgWordRat n (fun x =>
                    (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                      evalProd Hs x * boolToRat (andCircEval acc.reverse x))) =
                  p.1 * (avgProdEstimator estAnd Hs (p.2 :: acc) -
                    avgWordRat n (fun x =>
                      evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x))) +
                  ((ps.map fun q => q.1 * avgProdEstimator estAnd Hs (q.2 :: acc)).sum -
                    avgWordRat n (fun x =>
                      (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                        evalProd Hs x * boolToRat (andCircEval acc.reverse x))) := by ring
              rw [hre]
              exact abs_add_le _ _
            have hhead : |p.1 * (avgProdEstimator estAnd Hs (p.2 :: acc) -
                avgWordRat n (fun x =>
                  evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)))| ≤
                |p.1| * (l1NormProd Hs * ε) := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ih_hs (abs_nonneg _)
            exact le_trans htri (by
              calc |p.1 * (avgProdEstimator estAnd Hs (p.2 :: acc) -
                      avgWordRat n (fun x =>
                        evalProd Hs x * boolToRat (andCircEval (p.2 :: acc).reverse x)))| +
                    |(ps.map fun q => q.1 * avgProdEstimator estAnd Hs (q.2 :: acc)).sum -
                      avgWordRat n (fun x =>
                        (ps.map fun q => q.1 * boolToRat (𝒞.eval q.2 x)).sum *
                          evalProd Hs x * boolToRat (andCircEval acc.reverse x))|
                  ≤ |p.1| * (l1NormProd Hs * ε) +
                      (ps.map fun q => |q.1|).sum * (l1NormProd Hs * ε) := add_le_add hhead ih_ps
                _ = (|p.1| + (ps.map fun q => |q.1|).sum) * (l1NormProd Hs * ε) := by ring)
      have hres := hbase_step H.terms (fun p hp => by rw [hH.2 p hp, hH.1])
      have hl1eq : (H.terms.map fun p => |p.1|).sum * (l1NormProd Hs * ε) =
          l1NormProd (H :: Hs) * ε := by
        simp only [l1NormProd, List.map_cons, List.prod_cons, LinearSumCircuit.l1Norm]
        ring
      have hevaleq : (fun x =>
          (H.terms.map fun p => p.1 * boolToRat (𝒞.eval p.2 x)).sum *
            evalProd Hs x * boolToRat (andCircEval acc.reverse x)) =
          (fun x => evalProd (H :: Hs) x * boolToRat (andCircEval acc.reverse x)) := by
        funext x
        simp only [evalProd, List.map_cons, List.prod_cons, LinearSumCircuit.eval]
      rw [hl1eq, hevaleq] at hres
      exact hres

/-- **CLW20 Lemma 6.2 (`avg_prod_capp_error_bound` — Average-of-Product via `AND_d ◦ 𝒞` `CAPP`):**
If `estAnd` approximates the acceptance probability of every `d`-conjunction `⋀_{j=1}^d C_j`
(`d = Hs.length`, each `C_j ∈ 𝒞` on `n` inputs) within additive error `ε ≥ 0`, then
`avgProdEstimator estAnd Hs []` approximates `E_x[∏_{j=1}^d H_j(x)]` within additive error
`(∏_{j=1}^d ‖H_j‖_1) · ε`. -/
theorem avg_prod_capp_error_bound {𝒞 : CircuitClass} (n : Nat) (estAnd : List 𝒞.Circ → ℚ)
    (Hs : List (LinearSumCircuit 𝒞)) (hHs : ∀ H ∈ Hs, H.varCount = n ∧ H.WellFormed)
    {ε : ℚ} (hε : 0 ≤ ε)
    (hest : ∀ Cs : List 𝒞.Circ, Cs.length = Hs.length → (∀ C ∈ Cs, 𝒞.varCount C = n) →
      |estAnd Cs - probWordRat n (andCircEval Cs)| ≤ ε) :
    |avgProdEstimator estAnd Hs [] - avgWordRat n (evalProd Hs)| ≤ l1NormProd Hs * ε := by
  have haux := avgProdEstimator_aux n estAnd hε Hs []
    (fun Cs hlen hCs => hest Cs (by simpa using hlen) hCs)
    (fun _ h => by cases h)
    hHs
  have h1 : (fun x => evalProd Hs x * boolToRat (andCircEval ([] : List 𝒞.Circ).reverse x)) =
      evalProd Hs := by
    funext x
    simp [andCircEval, boolToRat]
  rw [h1] at haux
  exact haux

/-- Distance from `z : ℚ` to the unit interval `[0, 1]`. -/
def distUnitInterval (z : ℚ) : ℚ :=
  if z < 0 then -z else if 1 < z then z - 1 else 0

/-- `distUnitInterval` is always nonnegative. -/
theorem distUnitInterval_nonneg (z : ℚ) : 0 ≤ distUnitInterval z := by
  unfold distUnitInterval
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact le_rfl

/-- Distance from `z : ℚ` to `{0, 1}`. -/
def distBoolean (z : ℚ) : ℚ :=
  min |z| |1 - z|

/-- Pointwise quartic bound for `[0, 1]` containment (`CLW20` Lemma 6.2 / Appendix C):
for every `z : ℚ`, `(distUnitInterval z)^2 ≤ z^2 * (1 - z)^2`. -/
theorem dist_unitInterval_sq_le_quartic (z : ℚ) :
    (distUnitInterval z) ^ 2 ≤ z ^ 2 * (1 - z) ^ 2 := by
  unfold distUnitInterval
  split_ifs with h1 h2
  · have h1z : 1 ≤ 1 - z := by linarith
    have hsq1 : 1 ≤ (1 - z) ^ 2 := by nlinarith
    have hneg : (-z) ^ 2 = z ^ 2 := by ring
    nlinarith [sq_nonneg z]
  · have hz1 : 1 ≤ z := by linarith
    have hsq1 : 1 ≤ z ^ 2 := by nlinarith
    have hsub : (z - 1) ^ 2 = (1 - z) ^ 2 := by ring
    nlinarith [sq_nonneg (1 - z)]
  · norm_num
    exact mul_nonneg (sq_nonneg z) (sq_nonneg (1 - z))

/-- Pointwise quartic bound for Booleanity (`{0, 1}` closeness):
for every `z : ℚ`, `(distBoolean z)^2 ≤ 4 * z^2 * (1 - z)^2`. -/
theorem min_sq_le_four_quartic (z : ℚ) :
    (distBoolean z) ^ 2 ≤ 4 * z ^ 2 * (1 - z) ^ 2 := by
  unfold distBoolean
  by_cases h : z ≤ 1 / 2
  · have h1 : 1 / 2 ≤ 1 - z := by linarith
    have h4 : 1 ≤ 4 * (1 - z) ^ 2 := by nlinarith
    have hle : min |z| |1 - z| ≤ |z| := min_le_left _ _
    have hmin_nn : 0 ≤ min |z| |1 - z| := le_min (abs_nonneg _) (abs_nonneg _)
    have hsq_le : (min |z| |1 - z|) ^ 2 ≤ z ^ 2 := by
      calc (min |z| |1 - z|) ^ 2 ≤ |z| ^ 2 := sq_le_sq' (by linarith) hle
        _ = z ^ 2 := sq_abs z
    nlinarith [sq_nonneg z]
  · have hz : 1 / 2 < z := by linarith
    have h4 : 1 ≤ 4 * z ^ 2 := by nlinarith
    have hle : min |z| |1 - z| ≤ |1 - z| := min_le_right _ _
    have hmin_nn : 0 ≤ min |z| |1 - z| := le_min (abs_nonneg _) (abs_nonneg _)
    have hsq_le : (min |z| |1 - z|) ^ 2 ≤ (1 - z) ^ 2 := by
      calc (min |z| |1 - z|) ^ 2 ≤ |1 - z| ^ 2 := sq_le_sq' (by linarith) hle
        _ = (1 - z) ^ 2 := sq_abs (1 - z)
    nlinarith [sq_nonneg (1 - z)]

private theorem list_sum_sq_cauchy_schwarz :
    ∀ (l : List ℚ), l.sum ^ 2 ≤ (l.length : ℚ) * (l.map (· ^ 2)).sum
  | [] => by simp
  | a :: xs => by
      have ih := list_sum_sq_cauchy_schwarz xs
      have hdiff : ∀ b : ℚ, 0 ≤ (b - a) ^ 2 := fun b => sq_nonneg _
      have hpair : 2 * a * xs.sum ≤ (xs.length : ℚ) * a ^ 2 + (xs.map (· ^ 2)).sum := by
        clear ih
        induction xs with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.sum_cons, List.map_cons, List.length_cons] at ihb ⊢
            have hba := hdiff b
            push_cast
            nlinarith
      simp only [List.sum_cons, List.length_cons, List.map_cons]
      push_cast
      nlinarith

/-- Finite Jensen / Cauchy–Schwarz inequality on uniform word averages:
`(avgWordRat n F)^2 ≤ avgWordRat n (fun x => (F x)^2)`. -/
theorem avgWordRat_sq_le (n : Nat) (F : Word → ℚ) :
    (avgWordRat n F) ^ 2 ≤ avgWordRat n (fun x => (F x) ^ 2) := by
  unfold avgWordRat
  have hlen : ((List.range (2 ^ n)).map fun i => F (natToWord n i)).length = 2 ^ n := by simp
  have hcs := list_sum_sq_cauchy_schwarz ((List.range (2 ^ n)).map fun i => F (natToWord n i))
  rw [hlen] at hcs
  have hmap_eq : (((List.range (2 ^ n)).map fun i => F (natToWord n i)).map (· ^ 2)) =
      ((List.range (2 ^ n)).map fun i => (F (natToWord n i)) ^ 2) := by
    simp [List.map_map, Function.comp_def]
  rw [hmap_eq] at hcs
  push_cast at hcs
  have hden : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hden) hden]
  nlinarith

/-- Bounding average `[0, 1]`-distance directly from the `AND_4 ◦ 𝒞` quartic expectation
`E_x[H(x)^2 * (1 - H(x))^2]` (`CLW20` Lemma 6.2 application). -/
theorem avg_dist_unitInterval_sq_le_quartic {𝒞 : CircuitClass} (H : LinearSumCircuit 𝒞) :
    (avgWordRat H.varCount (fun x => distUnitInterval (H.eval x))) ^ 2 ≤
      avgWordRat H.varCount (fun x => H.eval x ^ 2 * (1 - H.eval x) ^ 2) := by
  refine le_trans (avgWordRat_sq_le _ _) ?_
  exact avgWordRat_mono (fun x _ => dist_unitInterval_sq_le_quartic (H.eval x))

/-- Bounding average `{0, 1}`-distance directly from `E_x[H(x)^2 * (1 - H.eval x)^2]`. -/
theorem avg_dist_boolean_sq_le_four_quartic {𝒞 : CircuitClass} (H : LinearSumCircuit 𝒞) :
    (avgWordRat H.varCount (fun x => distBoolean (H.eval x))) ^ 2 ≤
      4 * avgWordRat H.varCount (fun x => H.eval x ^ 2 * (1 - H.eval x) ^ 2) := by
  calc (avgWordRat H.varCount (fun x => distBoolean (H.eval x))) ^ 2
      ≤ avgWordRat H.varCount (fun x => (distBoolean (H.eval x)) ^ 2) := avgWordRat_sq_le _ _
    _ ≤ avgWordRat H.varCount (fun x => 4 * (H.eval x ^ 2 * (1 - H.eval x) ^ 2)) :=
        avgWordRat_mono (fun x _ => by
          have := min_sq_le_four_quartic (H.eval x); linarith)
    _ = 4 * avgWordRat H.varCount (fun x => H.eval x ^ 2 * (1 - H.eval x) ^ 2) :=
        avgWordRat_const_mul _ 4 _

end AverageOfProduct

/-! ## Section 3: Exact Linear-Sum Rescaling & Appendix A Normalization Counterexample -/

section RescalingAndCounterexample

/-- Inductively decaying advantage target `ε_k = (1 / 2) * (1 - δ)^k` (`CLW20` Appendix A). -/
def epsK (δ : ℚ) (k : Nat) : ℚ :=
  (1 / 2 : ℚ) * (1 - δ) ^ k

/-- Uniform sampling tolerance `η = δ * ε / (2 * (1 - δ))`. -/
def etaStep (δ ε : ℚ) : ℚ :=
  δ * ε / (2 * (1 - δ))

/-- **Exact CLW20 Appendix A Normalization Radius (`rCLW`):**
`r_CLW = (2 + δ) * ε / (2 * (1 - δ)) = ε / (1 - δ) + η`.
Using `2 * r_CLW` in the denominator of `D'(y) = 1/2 + (D(y) - 1/2) / (2 * r_CLW)` guarantees BOTH
`D'(y) ∈ [0, 1]` and `L_1(D', f) ≤ 2δ / (2 + δ) < δ`. -/
def rCLW (δ ε : ℚ) : ℚ :=
  (2 + δ) * ε / (2 * (1 - δ))

/-- Pointwise affine rescaling `D'(y) := 1/2 + (D(y) - 1/2) / (2 * r)` mapping `[-r, r] + 1/2`
into `[0, 1]`. -/
def rescaleUnit (r dy : ℚ) : ℚ :=
  1 / 2 + (dy - 1 / 2) / (2 * r)

/-- Exact identity `rCLW δ ε = ε / (1 - δ) + etaStep δ ε`. -/
theorem rCLW_eq_bias_add_eta (δ ε : ℚ) :
    rCLW δ ε = ε / (1 - δ) + etaStep δ ε := by
  unfold rCLW etaStep
  by_cases h1 : 1 - δ = 0
  · simp [h1]
  · field_simp [h1]

/-- Positivity of `epsK δ k` whenever `δ < 1`. -/
theorem epsK_pos {δ : ℚ} (hδ1 : δ < 1) (k : Nat) : 0 < epsK δ k := by
  unfold epsK
  have h1δ : 0 < 1 - δ := by linarith
  positivity

/-- Positivity of `rCLW δ ε` whenever `0 < δ < 1` and `0 < ε`. -/
theorem rCLW_pos {δ ε : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    0 < rCLW δ ε := by
  unfold rCLW
  have h1δ : 0 < 1 - δ := by linarith
  have h2δ : 0 < 2 + δ := by linarith
  positivity

/-- Containment `rescaleUnit r dy ∈ [0, 1]` whenever `0 < r` and `|dy - 1/2| ≤ r`. -/
theorem rescaleUnit_mem_unitInterval {r dy : ℚ} (hr : 0 < r) (hbd : |dy - 1 / 2| ≤ r) :
    0 ≤ rescaleUnit r dy ∧ rescaleUnit r dy ≤ 1 := by
  unfold rescaleUnit
  rcases abs_le.mp hbd with ⟨hlo, hhi⟩
  have h2r : 0 < 2 * r := by linarith
  constructor
  · have hdiv : -(1 / 2 : ℚ) ≤ (dy - 1 / 2) / (2 * r) := by
      rw [le_div_iff₀ h2r]
      linarith
    linarith
  · have hdiv : (dy - 1 / 2) / (2 * r) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2r]
      linarith
    linarith

/-- Rational correlation `Cor(G, f) := E_y[(2 * G(y) - 1) * (2 * f(y) - 1)]` (`CLW20` Eq. (5)). -/
def corrRat (n : Nat) (G : Word → ℚ) (f : Word → Bool) : ℚ :=
  avgWordRat n (fun y => (2 * G y - 1) * boolToSign (f y))

/-- Exact scaling law `Cor(rescaleUnit r ∘ D, f) = Cor(D, f) / (2 * r)` whenever `r ≠ 0`. -/
theorem corrRat_rescaleUnit (n : Nat) {r : ℚ} (hr : r ≠ 0) (D : Word → ℚ) (f : Word → Bool) :
    corrRat n (fun y => rescaleUnit r (D y)) f = corrRat n D f / (2 * r) := by
  unfold corrRat rescaleUnit
  have hfun : (fun y => (2 * (1 / 2 + (D y - 1 / 2) / (2 * r)) - 1) * boolToSign (f y)) =
      (fun y => (1 / (2 * r)) * ((2 * D y - 1) * boolToSign (f y))) := by
    funext y
    field_simp [hr]
    ring
  rw [hfun, avgWordRat_const_mul]
  ring

/-- Pointwise identity `|g - f| = (1 - (2 * g - 1) * (2 * f - 1)) / 2` whenever `g ∈ [0, 1]`
and `f ∈ {0, 1}`. -/
theorem abs_sub_bool_eq_one_sub_corr_div_two {g : ℚ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (f : Bool) :
    |g - boolToRat f| = (1 - (2 * g - 1) * boolToSign f) / 2 := by
  cases f
  · simp only [boolToRat, boolToSign, Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [abs_of_nonneg hg0]
    ring
  · simp only [boolToRat, boolToSign, ↓reduceIte]
    have hneg : g - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    ring

/-- Congruence of `avgWordRat` on words of exact length `n`. -/
theorem avgWordRat_congr {n : Nat} {F G : Word → ℚ}
    (h : ∀ x : Word, x.length = n → F x = G x) :
    avgWordRat n F = avgWordRat n G :=
  le_antisymm (avgWordRat_mono (fun x hx => le_of_eq (h x hx)))
    (avgWordRat_mono (fun x hx => le_of_eq (h x hx).symm))

/-- Average identity `E_y[|G(y) - f(y)|] = (1 - Cor(G, f)) / 2` for any `[0, 1]`-valued `G`. -/
theorem l1_eq_one_sub_corrRat_div_two (n : Nat) {G : Word → ℚ}
    (hunit : ∀ y : Word, y.length = n → 0 ≤ G y ∧ G y ≤ 1) (f : Word → Bool) :
    avgWordRat n (fun y => |G y - boolToRat (f y)|) = (1 - corrRat n G f) / 2 := by
  have hpt := avgWordRat_congr (n := n)
    (F := fun y => |G y - boolToRat (f y)|)
    (G := fun y => (1 / 2 : ℚ) * (1 - (2 * G y - 1) * boolToSign (f y)))
    (fun y hy => by
      have hg := hunit y hy
      rw [abs_sub_bool_eq_one_sub_corr_div_two hg.1 hg.2]
      ring)
  rw [hpt, avgWordRat_const_mul, avgWordRat_sub, avgWordRat_const]
  unfold corrRat
  ring

/-- **Exact CLW20 Appendix A Normalization Theorem (`clw20_f2_rescaling_correct`):**
Given `0 < δ < 1`, `0 < ε`, and a `ℚ`-valued predictor `D` satisfying:
1. `∀ y, |y| = n → |D y - 1/2| ≤ rCLW δ ε` (uniform bias + Chernoff error `ε / (1 - δ) + η`),
2. `corrRat n D f ≥ 2 * ε - 2 * etaStep δ ε` (`= (2 - 3 * δ) * ε / (1 - δ)`),
the exact rescaled circuit `D'(y) := 1/2 + (D(y) - 1/2) / (2 * rCLW δ ε)` satisfies:
- `0 ≤ D'(y) ≤ 1` (`[0, 1]Sum ◦ 𝒞` invariant),
- `corrRat n D' f ≥ (2 - 3 * δ) / (2 + δ)`, and
- `L_1(D', f) ≤ 2 * δ / (2 + δ) < δ`. -/
theorem clw20_f2_rescaling_correct (n : Nat) {δ ε : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (D : Word → ℚ) (f : Word → Bool)
    (hbd : ∀ y : Word, y.length = n → |D y - 1 / 2| ≤ rCLW δ ε)
    (hcorr : 2 * ε - 2 * etaStep δ ε ≤ corrRat n D f) :
    let D' := fun y => rescaleUnit (rCLW δ ε) (D y)
    (∀ y : Word, y.length = n → 0 ≤ D' y ∧ D' y ≤ 1) ∧
      (2 - 3 * δ) / (2 + δ) ≤ corrRat n D' f ∧
      avgWordRat n (fun y => |D' y - boolToRat (f y)|) ≤ 2 * δ / (2 + δ) ∧
      avgWordRat n (fun y => |D' y - boolToRat (f y)|) < δ := by
  intro D'
  have hr_pos : 0 < rCLW δ ε := rCLW_pos hδ0 hδ1 hε
  have hunit : ∀ y : Word, y.length = n → 0 ≤ D' y ∧ D' y ≤ 1 := fun y hy =>
    rescaleUnit_mem_unitInterval hr_pos (hbd y hy)
  have h1δ : (1 - δ) ≠ 0 := by linarith
  have h2δ : 0 < 2 + δ := by linarith
  have hcorr_id : 2 * ε - 2 * etaStep δ ε = (2 - 3 * δ) * ε / (1 - δ) := by
    unfold etaStep
    field_simp [h1δ]
    ring
  have h2r_eq : 2 * rCLW δ ε = (2 + δ) * ε / (1 - δ) := by
    unfold rCLW
    field_simp [h1δ]
  have hcorr' : (2 - 3 * δ) / (2 + δ) ≤ corrRat n D' f := by
    rw [show corrRat n D' f = corrRat n D f / (2 * rCLW δ ε) from
      corrRat_rescaleUnit n (ne_of_gt hr_pos) D f]
    have hlo : (2 - 3 * δ) * ε / (1 - δ) ≤ corrRat n D f := hcorr_id ▸ hcorr
    have hdiv : ((2 - 3 * δ) * ε / (1 - δ)) / (2 * rCLW δ ε) ≤ corrRat n D f / (2 * rCLW δ ε) :=
      div_le_div_of_nonneg_right hlo (by linarith)
    have hsimp : ((2 - 3 * δ) * ε / (1 - δ)) / (2 * rCLW δ ε) = (2 - 3 * δ) / (2 + δ) := by
      rw [h2r_eq]
      field_simp [h1δ, ne_of_gt hε, ne_of_gt h2δ]
    linarith
  have hl1 : avgWordRat n (fun y => |D' y - boolToRat (f y)|) ≤ 2 * δ / (2 + δ) := by
    rw [l1_eq_one_sub_corrRat_div_two n hunit f]
    have hbd1 : (1 - corrRat n D' f) / 2 ≤ (1 - (2 - 3 * δ) / (2 + δ)) / 2 := by linarith
    have hsimp : (1 - (2 - 3 * δ) / (2 + δ)) / 2 = 2 * δ / (2 + δ) := by
      field_simp [ne_of_gt h2δ]
      ring
    linarith
  have hlt : 2 * δ / (2 + δ) < δ := by
    rw [div_lt_iff₀ h2δ]
    nlinarith
  exact ⟨hunit, hcorr', hl1, lt_of_le_of_lt hl1 hlt⟩

/-- Erroneous doubled radius `r_bad = (2 + δ) * ε / (1 - δ) = 2 * r_CLW` (`Appendix A` pitfall). -/
def rDoubleDiv (δ ε : ℚ) : ℚ :=
  (2 + δ) * ε / (1 - δ)

/-- **Mandatory Negative Witness Refuting the Extra-Factor-of-2 Normalization Bug:**
At `δ = 1 / 100`, `k = 2`, `ε = epsK δ 2`, and valid Case-2 sample `dy := 1 / 2 + ε - etaStep δ ε`
against `f ≡ true`:
- `dy` satisfies BOTH the uniform bias bound `|dy - 1/2| ≤ rCLW δ ε` and the correlation bound
  `2 ε - 2 η ≤ (2 dy - 1) * 1`;
- exact `rescaleUnit (rCLW δ ε) dy = 199 / 201` gives `L_1 = 2 / 201 < 1 / 100 = δ`;
- whereas dividing by `2 * rDoubleDiv δ ε` (`4 * rCLW`) yields `599 / 804 < 99 / 100`, violating
  `L_1 ≤ δ` with error `205 / 804 > 1 / 100`. -/
theorem clw20_f2_double_div_counterexample :
    let δ : ℚ := 1 / 100
    let ε : ℚ := epsK δ 2
    let dy : ℚ := 1 / 2 + ε - etaStep δ ε
    |dy - 1 / 2| ≤ rCLW δ ε ∧
    2 * ε - 2 * etaStep δ ε ≤ (2 * dy - 1) * boolToSign true ∧
    rescaleUnit (rCLW δ ε) dy = 199 / 201 ∧
    |rescaleUnit (rCLW δ ε) dy - boolToRat true| < δ ∧
    rescaleUnit (rDoubleDiv δ ε) dy = 599 / 804 ∧
    δ < |rescaleUnit (rDoubleDiv δ ε) dy - boolToRat true| := by
  dsimp only
  norm_num [epsK, etaStep, rCLW, rDoubleDiv, rescaleUnit, boolToSign, boolToRat]

end RescalingAndCounterexample

/-! ## Section 4: Uniform Chernoff Sampling (`IK10`) & Full `[0,1]Sum ◦ 𝒞` XOR Lemma -/

section UniformSamplingAndXORLemma

private theorem sum_fin_eq_list_range_sum :
    ∀ (N : Nat) (g : Nat → ℝ), (∑ a : Fin N, g a.val) = ((List.range N).map g).sum
  | 0, g => by simp
  | N + 1, g => by
      rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
      simp only [Fin.val_castSucc, Fin.val_last, sum_fin_eq_list_range_sum N g]

private theorem probWordRat_cast_real (n : Nat) (P : Word → Bool) :
    (probWordRat n P : ℝ) =
      (∑ a : Fin (2 ^ n), boolInd (P (natToWord n a.val))) / (2 ^ n : ℝ) := by
  unfold probWordRat avgWordRat
  have hsum_q : (((List.range (2 ^ n)).map fun i => boolToRat (P (natToWord n i))).sum : ℝ) =
      ((List.range (2 ^ n)).map fun i => boolInd (P (natToWord n i))).sum := by
    induction (List.range (2 ^ n)) with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
        congr 1
        cases P (natToWord n i) <;> simp [boolToRat, boolInd]
  rw [Rat.cast_div, hsum_q, ← sum_fin_eq_list_range_sum]
  push_cast
  rfl

private theorem unif_product_hasAllSubsetProdBound (m N : Nat) (hN : 0 < N) (Q : Fin N → Bool) :
    let Ω := Fin m → Fin N
    let _ : Nonempty Ω := ⟨fun _ => ⟨0, hN⟩⟩
    let D := unifProbDist Ω
    let X : Fin m → Ω → Bool := fun i ω => Q (ω i)
    let μ : ℝ := (∑ a : Fin N, boolInd (Q a)) / (N : ℝ)
    HasAllSubsetProdBound D X μ ∧
      HasAllSubsetProdBound D (fun i ω => !(X i ω)) (1 - μ) := by
  intro Ω instNe D X μ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard : (Fintype.card Ω : ℝ) = (N : ℝ) ^ m := by
    simp [Ω, Fintype.card_fin]
  have hsingle : ∀ (Q' : Fin N → Bool),
      HasAllSubsetProdBound D (fun i ω => Q' (ω i)) ((∑ a : Fin N, boolInd (Q' a)) / (N : ℝ)) := by
    intro Q' S
    let μ' : ℝ := (∑ a : Fin N, boolInd (Q' a)) / (N : ℝ)
    change expect D (subsetProd (fun i ω => Q' (ω i)) S) ≤ μ' ^ S.card
    unfold expect subsetProd D unifProbDist
    dsimp only
    rw [← Finset.mul_sum, hcard]
    have hrew : ∀ ω : Ω, (∏ i ∈ S, boolInd (Q' (ω i))) =
        ∏ i : Fin m, (if i ∈ S then boolInd (Q' (ω i)) else 1) := by
      intro ω
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hf : Finset.univ.filter (fun i => i ∈ S) = S := by
        ext i; simp
      rw [hf]
    simp_rw [hrew]
    have hprod_sum : (∑ ω : Ω, ∏ i : Fin m, (if i ∈ S then boolInd (Q' (ω i)) else (1 : ℝ))) =
        ∏ i : Fin m, ∑ a : Fin N, (if i ∈ S then boolInd (Q' a) else (1 : ℝ)) :=
      (Fintype.prod_sum (fun (i : Fin m) (a : Fin N) =>
        if i ∈ S then boolInd (Q' a) else (1 : ℝ))).symm
    rw [hprod_sum]
    have hinner : ∀ i : Fin m,
        (∑ a : Fin N, (if i ∈ S then boolInd (Q' a) else (1 : ℝ))) =
          if i ∈ S then (N : ℝ) * μ' else (N : ℝ) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, μ']
        rw [mul_div_cancel₀ _ (ne_of_gt hNpos)]
      · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
    simp_rw [hinner, Finset.prod_ite, Finset.prod_const]
    have hf1 : (Finset.univ.filter (fun i => i ∈ S)).card = S.card := by
      have : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
      rw [this]
    have hf2 : (Finset.univ.filter (fun i => ¬ i ∈ S)).card = m - S.card := by
      have hcomp : Finset.univ.filter (fun i : Fin m => ¬ i ∈ S) = Sᶜ := by ext i; simp
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
    rw [hf1, hf2]
    have hSle : S.card ≤ m := by
      simpa using Finset.card_le_univ S
    have hNpow : (N : ℝ) ^ S.card * (N : ℝ) ^ (m - S.card) = (N : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hSle]
    have hpow : ((N : ℝ) ^ m)⁻¹ * (((N : ℝ) * μ') ^ S.card * (N : ℝ) ^ (m - S.card)) =
        μ' ^ S.card := by
      calc ((N : ℝ) ^ m)⁻¹ * (((N : ℝ) * μ') ^ S.card * (N : ℝ) ^ (m - S.card))
          = ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ S.card * (N : ℝ) ^ (m - S.card)) * μ' ^ S.card := by
            rw [mul_pow]; ring
        _ = ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m * μ' ^ S.card := by rw [hNpow]
        _ = μ' ^ S.card := by field_simp [ne_of_gt hNpos]
    rw [hpow]
  have hμ_not : (∑ a : Fin N, boolInd (!(Q a))) / (N : ℝ) = 1 - μ := by
    have hsum : (∑ a : Fin N, boolInd (!(Q a))) = (N : ℝ) - ∑ a : Fin N, boolInd (Q a) := by
      simp_rw [boolInd_not, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, sub_div, div_self (ne_of_gt hNpos)]
  refine ⟨hsingle Q, ?_⟩
  have hcomp := hsingle (fun a => !(Q a))
  rwa [hμ_not] at hcomp

private theorem probEvent_exists_fin_le {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) :
    ∀ (N : Nat) (E : Fin N → Ω → Prop) [∀ j, DecidablePred (E j)]
      [DecidablePred (fun ω => ∃ j : Fin N, E j ω)],
      probEvent D (fun ω => ∃ j : Fin N, E j ω) ≤ ∑ j : Fin N, probEvent D (E j) := by
  intro N E _ _
  unfold probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hex : ∃ j : Fin N, E j ω
  · have hex' : ∃ j : Fin N, E j ω := hex
    obtain ⟨j₀, hj₀⟩ := hex
    simp only [hex', ↓reduceIte]
    have hpos : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (if E j ω then D.p ω else 0) := fun j _ => by
      split_ifs; exact D.nonneg ω; exact le_rfl
    have hle := Finset.single_le_sum hpos (Finset.mem_univ j₀)
    simpa [hj₀] using hle
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs; exact D.nonneg ω; exact le_rfl

/-- **Uniform Chernoff Sampling Lemma (`chernoff_uniform_xor_sample_exists`):**
Given `n₁ n₂ : Nat`, a Boolean predicate `P : Word → Word → Bool`, and rational `η > 0` such that
`η ≤ probWordRat n₂ (P y) ≤ 1 - η` for every `y ∈ {0,1}^{n₁}`, there exists a nonempty list `zs`
of `m ≤ Nat.ceil ((n₁ + 2 : ℝ) / (2 * (η : ℝ)^2)) + 1` strings in `{0, 1}^{n₂}` whose
empirical average approximates `probWordRat n₂ (P y)` within `η` simultaneously for ALL
`y ∈ {0, 1}^{n₁}`. -/
theorem chernoff_uniform_xor_sample_exists (n₁ n₂ : Nat) (P : Word → Word → Bool) {η : ℚ}
    (hη : 0 < η)
    (hμ : ∀ y : Word, y.length = n₁ →
      η ≤ probWordRat n₂ (P y) ∧ probWordRat n₂ (P y) + η ≤ 1) :
    ∃ zs : List Word,
      0 < zs.length ∧
      zs.length ≤ Nat.ceil (((n₁ : ℝ) + 2) / (2 * (η : ℝ) ^ 2)) + 1 ∧
      (∀ z ∈ zs, z.length = n₂) ∧
      ∀ y : Word, y.length = n₁ →
        |((zs.map fun z => boolToRat (P y z)).sum / (zs.length : ℚ)) - probWordRat n₂ (P y)| ≤ η := by
  have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  let m : Nat := Nat.ceil (((n₁ : ℝ) + 2) / (2 * (η : ℝ) ^ 2)) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_bound : ((n₁ : ℝ) + 1) < 2 * (η : ℝ) ^ 2 * (m : ℝ) := by
    have hden : 0 < 2 * (η : ℝ) ^ 2 := by positivity
    have hceil : ((n₁ : ℝ) + 2) / (2 * (η : ℝ) ^ 2) ≤
        (Nat.ceil (((n₁ : ℝ) + 2) / (2 * (η : ℝ) ^ 2)) : ℝ) :=
      Nat.le_ceil _
    have hlt : ((n₁ : ℝ) + 2) / (2 * (η : ℝ) ^ 2) < (m : ℝ) := by
      dsimp only [m]
      push_cast
      linarith
    have hmul := (div_lt_iff₀ hden).mp hlt
    linarith
  have hNpos : 0 < 2 ^ n₂ := Nat.two_pow_pos n₂
  let Ω := Fin m → Fin (2 ^ n₂)
  let _ : Nonempty Ω := ⟨fun _ => ⟨0, hNpos⟩⟩
  let D := unifProbDist Ω
  let bad : Fin (2 ^ n₁) → Ω → Prop := fun j ω =>
    let y := natToWord n₁ j.val
    (η : ℝ) * (m : ℝ) ≤
      |(hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℝ) -
        (probWordRat n₂ (P y) : ℝ) * (m : ℝ)|
  have hsingle_bad : ∀ j : Fin (2 ^ n₁),
      probEvent D (bad j) ≤ 2 * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ)) := by
    intro j
    let y := natToWord n₁ j.val
    have hyl : y.length = n₁ := natToWord_length n₁ j.val
    have hμy := hμ y hyl
    have hlo : (η : ℝ) ≤ (probWordRat n₂ (P y) : ℝ) := by exact_mod_cast hμy.1
    have hhi : (probWordRat n₂ (P y) : ℝ) + (η : ℝ) ≤ 1 := by exact_mod_cast hμy.2
    have hprod := unif_product_hasAllSubsetProdBound m (2 ^ n₂) hNpos (fun a => P y (natToWord n₂ a.val))
    dsimp only at hprod
    have hμ_eq : (∑ a : Fin (2 ^ n₂), boolInd (P y (natToWord n₂ a.val))) / ((2 ^ n₂ : Nat) : ℝ) =
        (probWordRat n₂ (P y) : ℝ) := by
      rw [probWordRat_cast_real]; push_cast; rfl
    rw [hμ_eq] at hprod
    exact ik10_hoeffding_two_sided D (fun i ω' => P y (natToWord n₂ (ω' i).val))
      (le_of_lt hηR) hlo hhi hprod.1 hprod.2
  have hunion : probEvent D (fun ω => ∃ j : Fin (2 ^ n₁), bad j ω) ≤
      (2 ^ n₁ : ℝ) * (2 * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ))) := by
    calc probEvent D (fun ω => ∃ j : Fin (2 ^ n₁), bad j ω)
        ≤ ∑ j : Fin (2 ^ n₁), probEvent D (bad j) := probEvent_exists_fin_le D (2 ^ n₁) bad
      _ ≤ ∑ _j : Fin (2 ^ n₁), 2 * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ)) :=
          Finset.sum_le_sum fun j _ => hsingle_bad j
      _ = (2 ^ n₁ : ℝ) * (2 * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
  have hexp_lt : (2 ^ n₁ : ℝ) * (2 * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ))) < 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (n₁ + 1) ≤ Real.exp ((n₁ : ℝ) + 1) := by
      calc (2 : ℝ) ^ (n₁ + 1) ≤ (Real.exp 1) ^ (n₁ + 1) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (((n₁ + 1 : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 (n₁ + 1)).symm
        _ = Real.exp ((n₁ : ℝ) + 1) := by push_cast; ring_nf
    have hmul_eq : (2 ^ n₁ : ℝ) * (2 * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ))) =
        (2 : ℝ) ^ (n₁ + 1) * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ)) := by
      rw [pow_succ]; ring
    rw [hmul_eq]
    have hprod_le : (2 : ℝ) ^ (n₁ + 1) * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ)) ≤
        Real.exp ((n₁ : ℝ) + 1) * Real.exp (-2 * (η : ℝ) ^ 2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hprod_le
    have hneg : ((n₁ : ℝ) + 1) + (-2 * (η : ℝ) ^ 2 * (m : ℝ)) < 0 := by linarith
    have hexp_neg : Real.exp (((n₁ : ℝ) + 1) + (-2 * (η : ℝ) ^ 2 * (m : ℝ))) < 1 := by
      simpa using Real.exp_lt_exp.mpr hneg
    exact lt_of_le_of_lt hprod_le hexp_neg
  have hprob_lt : probEvent D (fun ω => ∃ j : Fin (2 ^ n₁), bad j ω) < 1 :=
    lt_of_le_of_lt hunion hexp_lt
  have hgood_pos : 0 < probEvent D (fun ω => ¬ ∃ j : Fin (2 ^ n₁), bad j ω) := by
    rw [probEvent_not]
    linarith
  have hex_good : ∃ ω : Ω, ∀ j : Fin (2 ^ n₁), ¬ bad j ω := by
    by_contra hnone
    push Not at hnone
    have h0 : probEvent D (fun ω => ¬ ∃ j : Fin (2 ^ n₁), bad j ω) = 0 := by
      unfold probEvent
      apply Finset.sum_eq_zero
      intro ω _
      obtain ⟨j, hj⟩ := hnone ω
      have hn : ¬ (¬ ∃ j : Fin (2 ^ n₁), bad j ω) := not_not.mpr ⟨j, hj⟩
      simp [hn]
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  refine ⟨(List.finRange m).map (fun i => natToWord n₂ (ω i).val), ?_, ?_, ?_, ?_⟩
  · simp [hm_pos]
  · simp [m]
  · intro z hz
    simp only [List.mem_map, List.mem_finRange] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact natToWord_length n₂ _
  · intro y hy
    let j : Fin (2 ^ n₁) := ⟨wordToNat y, hy ▸ wordToNat_lt_two_pow y⟩
    have hj_word : natToWord n₁ j.val = y := by
      dsimp only [j]
      rw [← hy, natToWord_wordToNat]
    have hnotbad := hω j
    dsimp only [bad] at hnotbad
    rw [hj_word] at hnotbad
    have hltR : |(hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℝ) -
        (probWordRat n₂ (P y) : ℝ) * (m : ℝ)| < (η : ℝ) * (m : ℝ) := lt_of_not_ge hnotbad
    have hhit_eq : ((hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℚ) : ℝ) =
        (hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℝ) := by norm_cast
    have hsum_fin : ∀ (M : Nat) (g : Fin M → Bool),
        ((List.finRange M).map (fun i => boolToRat (g i))).sum =
          ((Finset.univ.filter fun i : Fin M => g i = true).card : ℚ) := by
      intro M
      induction M with
      | zero => intro g; simp
      | succ M ih =>
          intro g
          rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
          simp only [Function.comp_def]
          have ih' := ih (fun i => g i.succ)
          have hcard_succ : (Finset.univ.filter fun i : Fin (M + 1) => g i = true).card =
              (if g 0 = true then 1 else 0) +
                (Finset.univ.filter fun i : Fin M => g i.succ = true).card := by
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          rw [ih', hcard_succ]
          cases g 0 <;> simp [boolToRat]
    have hsum_eq : (((List.finRange m).map (fun i => natToWord n₂ (ω i).val)).map
        fun z => boolToRat (P y z)).sum =
        (hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℚ) := by
      have hmap : (((List.finRange m).map (fun i => natToWord n₂ (ω i).val)).map
          fun z => boolToRat (P y z)) =
          (List.finRange m).map (fun i => boolToRat (P y (natToWord n₂ (ω i).val))) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, hsum_fin m (fun i => P y (natToWord n₂ (ω i).val))]
      rfl
    have hlen_m : ((List.finRange m).map (fun i => natToWord n₂ (ω i).val)).length = m := by
      simp
    rw [hlen_m, hsum_eq]
    have hltR_div : |(hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℝ) / (m : ℝ) -
        (probWordRat n₂ (P y) : ℝ)| ≤ (η : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hdiff : (hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℝ) / (m : ℝ) -
          (probWordRat n₂ (P y) : ℝ) =
          (((hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℝ) -
            (probWordRat n₂ (P y) : ℝ) * (m : ℝ)) / (m : ℝ)) := by
        field_simp [ne_of_gt hmR]
      rw [hdiff, abs_div, abs_of_pos hmR, div_le_iff₀ hmR]
      exact le_of_lt hltR
    have hcast : ((|((hitCount (fun i ω' => P y (natToWord n₂ (ω' i).val)) ω : ℚ) / (m : ℚ)) -
        probWordRat n₂ (P y)| : ℚ) : ℝ) ≤ (η : ℝ) := by
      rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact hltR_div
    exact Rat.cast_le.mp hcast

/-- `k`-fold XOR (`f^{⊕k}`) on bitstrings of length `k * n`. -/
def fXor (f : Word → Bool) : Nat → Nat → Word → Bool
  | 0, _, _ => false
  | k + 1, n, x => xor (f (x.take n)) (fXor f k n (x.drop n))

/-- Base `k = 1`: `fXor f 1 n x = f x` on every word `x` of length `n`. -/
theorem fXor_one (f : Word → Bool) (n : Nat) (x : Word) (hx : x.length = n) :
    fXor f 1 n x = f x := by
  simp only [fXor, Bool.xor_false]
  rw [← hx, List.take_length]

/-- Recursive split: `fXor f (k + 1) n (y ++ z) = xor (f y) (fXor f k n z)` for `|y| = n`. -/
theorem fXor_succ_append (f : Word → Bool) (k n : Nat) (y z : Word) (hy : y.length = n) :
    fXor f (k + 1) n (y ++ z) = xor (f y) (fXor f k n z) := by
  simp only [fXor]
  rw [← hy, List.take_left, List.drop_left]

private theorem natToWord_split (n₁ : Nat) :
    ∀ (n₂ i j : Nat), j < 2 ^ n₂ →
      natToWord (n₁ + n₂) (i * 2 ^ n₂ + j) = natToWord n₁ i ++ natToWord n₂ j
  | 0, i, j, hj => by
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hj0
      simp [natToWord]
  | n₂ + 1, i, j, hj => by
      have hdiv_lt : j / 2 < 2 ^ n₂ := by
        rw [Nat.pow_succ] at hj
        omega
      have hmul : i * 2 ^ (n₂ + 1) = (i * 2 ^ n₂) * 2 := by rw [Nat.pow_succ]; ring
      have hdiv : (i * 2 ^ (n₂ + 1) + j) / 2 = i * 2 ^ n₂ + j / 2 := by
        rw [hmul]
        omega
      have hmod : (i * 2 ^ (n₂ + 1) + j) % 2 = j % 2 := by
        rw [hmul]
        omega
      rw [← Nat.add_assoc, natToWord, natToWord, hdiv, hmod,
        natToWord_split n₁ n₂ i (j / 2) hdiv_lt, List.append_assoc]

private theorem list_sum_range_mul (g : Nat → ℚ) :
    ∀ (A B : Nat),
      ((List.range (A * B)).map g).sum =
        ((List.range A).map fun i => ((List.range B).map fun j => g (i * B + j)).sum).sum
  | 0, B => by simp
  | A + 1, B => by
      have hmul : (A + 1) * B = A * B + B := by ring
      rw [hmul, List.range_add, List.map_append, List.sum_append, list_sum_range_mul g A B,
        List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      simp [List.map_map, Function.comp_def]

/-- Product-space expectation splitting `E_{y,z}[Q(y ++ z)] = E_y[E_z[Q(y ++ z)]]`. -/
theorem avgWordRat_split (n₁ n₂ : Nat) (Q : Word → ℚ) :
    avgWordRat (n₁ + n₂) Q = avgWordRat n₁ (fun y => avgWordRat n₂ (fun z => Q (y ++ z))) := by
  unfold avgWordRat
  rw [Nat.pow_add, list_sum_range_mul]
  have hinner : ∀ i : Nat,
      ((List.range (2 ^ n₂)).map fun j => Q (natToWord (n₁ + n₂) (i * 2 ^ n₂ + j))).sum =
        ((List.range (2 ^ n₂)).map fun j => Q (natToWord n₁ i ++ natToWord n₂ j)).sum := by
    intro i
    congr 1
    apply List.map_congr_left
    intro j hj
    exact congrArg Q (natToWord_split n₁ n₂ i j (List.mem_range.mp hj))
  have hmap_eq : ((List.range (2 ^ n₁)).map fun i =>
      ((List.range (2 ^ n₂)).map fun j => Q (natToWord (n₁ + n₂) (i * 2 ^ n₂ + j))).sum) =
      ((List.range (2 ^ n₁)).map fun i =>
        ((List.range (2 ^ n₂)).map fun j => Q (natToWord n₁ i ++ natToWord n₂ j)).sum) := by
    apply List.map_congr_left
    intro i _
    exact hinner i
  rw [hmap_eq]
  have hdiv : ∀ (xs : List Nat),
      ((xs.map fun i =>
        ((List.range (2 ^ n₂)).map fun j => Q (natToWord n₁ i ++ natToWord n₂ j)).sum / (2 ^ n₂ : ℚ)).sum) =
        ((xs.map fun i =>
          ((List.range (2 ^ n₂)).map fun j => Q (natToWord n₁ i ++ natToWord n₂ j)).sum).sum) /
          (2 ^ n₂ : ℚ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
  rw [hdiv]
  have h1 : (0 : ℚ) < (2 ^ n₁ : ℚ) := by positivity
  have h2 : (0 : ℚ) < (2 ^ n₂ : ℚ) := by positivity
  field_simp [ne_of_gt h1, ne_of_gt h2]
  rw [pow_add]
  ring

private theorem xor_pred_equiv (a b c : Bool) :
    xor a b = ((a == xor c b) == c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- **CLW20 Lemma 3.8 Two-Case XOR Step (`clw20_lemma3_8_xor_step`):**
Given `0 < δ < 1 / 2`, `1 ≤ k`, and a `𝒯.base`-circuit `C` on `n + k * n` variables
`(1 / 2 + epsK δ (k + 1))`-approximating `f^{⊕(k + 1)}`, either:
- **(Case 1 — Prefix Reduction):** there exists a `𝒯.base`-circuit `C'` on `k * n` variables of
  size `≤ C.size + 𝒯.negPad` that `(1 / 2 + epsK δ k)`-approximates `f^{⊕k}`, OR
- **(Case 2 — Linear-Sum Reconstruction):** there exists a `[0, 1]Sum ◦ 𝒞` circuit `H` on `n`
  variables of `l1Dist H f ≤ 2 * δ / (2 + δ) < δ`, `‖H‖_1 ≤ 1 / rCLW δ (epsK δ (k + 1))`, and
  `H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) / (2 * (etaStep δ (epsK δ (k + 1)) : ℝ) ^ 2)) + 1) *`
  `(𝒯.base.size C + 𝒯.negPad) + 𝒯.constPad`. -/
theorem clw20_lemma3_8_xor_step (𝒯 : TypicalCircuitClass) {δ : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {k n : Nat} (hk : 1 ≤ k) (f : Word → Bool)
    (C : 𝒯.base.Circ) (hCvar : 𝒯.base.varCount C = n + k * n)
    (hCacc : 1 / 2 + epsK δ (k + 1) ≤
      probWordRat (n + k * n) (fun x => 𝒯.base.eval C x == fXor f (k + 1) n x)) :
    (∃ C' : 𝒯.base.Circ,
      𝒯.base.varCount C' = k * n ∧
      𝒯.base.size C' ≤ 𝒯.base.size C + 𝒯.negPad ∧
      1 / 2 + epsK δ k ≤ probWordRat (k * n) (fun z => 𝒯.base.eval C' z == fXor f k n z)) ∨
    (∃ H : LinearSumCircuit 𝒯.base,
      H.varCount = n ∧
      H.WellFormed ∧
      H.IsUnitBounded ∧
      l1Dist H f ≤ 2 * δ / (2 + δ) ∧
      l1Dist H f < δ ∧
      H.l1Norm ≤ 1 / rCLW δ (epsK δ (k + 1)) ∧
      H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
          (2 * (etaStep δ (epsK δ (k + 1)) : ℝ) ^ 2)) + 1) *
        (𝒯.base.size C + 𝒯.negPad) + 𝒯.constPad) := by
  have hδlt1 : δ < 1 := by linarith
  let ε := epsK δ (k + 1)
  have hεpos : 0 < ε := epsK_pos hδlt1 (k + 1)
  have h1δ : (1 - δ) ≠ 0 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hε_prev : ε / (1 - δ) = epsK δ k := by
    dsimp only [ε]
    unfold epsK
    rw [pow_succ]
    field_simp [h1δ]
  let T : Word → ℚ := fun y =>
    probWordRat (k * n) (fun z => 𝒯.base.eval C (y ++ z) == fXor f (k + 1) n (y ++ z))
  have hTavg : 1 / 2 + ε ≤ avgWordRat n T := by
    have hsp := avgWordRat_split n (k * n) (fun x => boolToRat (𝒯.base.eval C x == fXor f (k + 1) n x))
    exact le_trans hCacc (le_of_eq hsp)
  by_cases hcase1 : ∃ y : Word, y.length = n ∧ epsK δ k < |T y - 1 / 2|
  · left
    obtain ⟨y, hy, hbig⟩ := hcase1
    have hpre_var : 𝒯.base.varCount (𝒯.restrictPrefix C y) = k * n := by
      rw [𝒯.restrictPrefix_var C y (by omega), hCvar]; omega
    have hpre_sz : 𝒯.base.size (𝒯.restrictPrefix C y) ≤ 𝒯.base.size C :=
      𝒯.restrictPrefix_size C y
    by_cases hhi : 1 / 2 + epsK δ k < T y
    · let C' := if f y then 𝒯.neg (𝒯.restrictPrefix C y) else 𝒯.restrictPrefix C y
      have hC'var : 𝒯.base.varCount C' = k * n := by
        dsimp only [C']; cases f y <;> simp [𝒯.neg_var, hpre_var]
      have hC'sz : 𝒯.base.size C' ≤ 𝒯.base.size C + 𝒯.negPad := by
        dsimp only [C']
        cases f y
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; exact le_trans (𝒯.neg_size _) (by omega)
      have hprob_eq : probWordRat (k * n) (fun z => 𝒯.base.eval C' z == fXor f k n z) = T y := by
        apply avgWordRat_congr
        intro z hz
        have hev : 𝒯.base.eval (𝒯.restrictPrefix C y) z = 𝒯.base.eval C (y ++ z) :=
          𝒯.restrictPrefix_eval C y z (by omega)
        have hf : fXor f (k + 1) n (y ++ z) = xor (f y) (fXor f k n z) :=
          fXor_succ_append f k n y z hy
        dsimp only [C']
        cases hfy : f y
        · simp [hev, hf, hfy]
        · have hneg := 𝒯.neg_eval (𝒯.restrictPrefix C y) z (by omega)
          simp only [↓reduceIte, hneg, hev, hf, hfy]
          cases 𝒯.base.eval C (y ++ z) <;> cases fXor f k n z <;> decide
      refine ⟨C', hC'var, hC'sz, ?_⟩
      rw [hprob_eq]
      exact le_of_lt hhi
    · have hlo : T y < 1 / 2 - epsK δ k := by
        rcases lt_or_ge (T y - 1 / 2) 0 with hneg | hnn
        · rw [abs_of_neg hneg] at hbig; linarith
        · rw [abs_of_nonneg hnn] at hbig; exfalso; linarith
      let C' := if f y then 𝒯.restrictPrefix C y else 𝒯.neg (𝒯.restrictPrefix C y)
      have hC'var : 𝒯.base.varCount C' = k * n := by
        dsimp only [C']; cases f y <;> simp [𝒯.neg_var, hpre_var]
      have hC'sz : 𝒯.base.size C' ≤ 𝒯.base.size C + 𝒯.negPad := by
        dsimp only [C']
        cases f y
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_trans (𝒯.neg_size _) (by omega)
        · simp only [↓reduceIte]; omega
      have hprob_eq : probWordRat (k * n) (fun z => 𝒯.base.eval C' z == fXor f k n z) = 1 - T y := by
        have hcomp : probWordRat (k * n) (fun z => 𝒯.base.eval C' z == fXor f k n z) =
            avgWordRat (k * n) (fun z => 1 - boolToRat (𝒯.base.eval C (y ++ z) == fXor f (k + 1) n (y ++ z))) := by
          apply avgWordRat_congr
          intro z hz
          have hev : 𝒯.base.eval (𝒯.restrictPrefix C y) z = 𝒯.base.eval C (y ++ z) :=
            𝒯.restrictPrefix_eval C y z (by omega)
          have hf : fXor f (k + 1) n (y ++ z) = xor (f y) (fXor f k n z) :=
            fXor_succ_append f k n y z hy
          dsimp only [C']
          cases hfy : f y
          · have hneg := 𝒯.neg_eval (𝒯.restrictPrefix C y) z (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte, hneg, hev, hf, hfy]
            cases 𝒯.base.eval C (y ++ z) <;> cases fXor f k n z <;> simp [boolToRat]
          · simp only [↓reduceIte, hev, hf, hfy]
            cases 𝒯.base.eval C (y ++ z) <;> cases fXor f k n z <;> simp [boolToRat]
        rw [hcomp, avgWordRat_sub, avgWordRat_const]
        rfl
      refine ⟨C', hC'var, hC'sz, ?_⟩
      rw [hprob_eq]
      linarith
  · right
    have hTbd : ∀ y : Word, y.length = n → |T y - 1 / 2| ≤ epsK δ k := by
      intro y hy
      by_contra hlt
      exact hcase1 ⟨y, hy, lt_of_not_ge hlt⟩
    let P : Word → Word → Bool := fun y z => xor (𝒯.base.eval C (y ++ z)) (fXor f k n z)
    let IA : Word → ℚ := fun y => probWordRat (k * n) (P y)
    have hIA_eq : ∀ y : Word, y.length = n →
        IA y = if f y then T y else 1 - T y := by
      intro y hy
      dsimp only [IA, T]
      by_cases hfy : f y = true
      · simp only [hfy, ↓reduceIte]
        apply avgWordRat_congr
        intro z _
        have hxor := xor_pred_equiv (𝒯.base.eval C (y ++ z)) (fXor f k n z) (f y)
        dsimp only
        rw [fXor_succ_append f k n y z hy]
        dsimp only [P]
        rw [hxor, hfy]
        simp only [beq_true]
      · have hfyf : f y = false := Bool.eq_false_iff.mpr hfy
        simp only [hfyf, Bool.false_eq_true, ↓reduceIte]
        have h1 : avgWordRat (k * n) (fun z => boolToRat (P y z)) =
            avgWordRat (k * n) (fun z => 1 - boolToRat (𝒯.base.eval C (y ++ z) == fXor f (k + 1) n (y ++ z))) := by
          apply avgWordRat_congr
          intro z _
          have hxor := xor_pred_equiv (𝒯.base.eval C (y ++ z)) (fXor f k n z) (f y)
          rw [fXor_succ_append f k n y z hy]
          dsimp only [P]
          rw [hxor, hfyf]
          cases 𝒯.base.eval C (y ++ z) == xor false (fXor f k n z) <;> simp [boolToRat]
        rw [show probWordRat (k * n) (P y) = avgWordRat (k * n) (fun z => boolToRat (P y z)) from rfl,
          h1, avgWordRat_sub, avgWordRat_const]
        rfl
    have hIA_bias : ∀ y : Word, y.length = n → |IA y - 1 / 2| ≤ epsK δ k := by
      intro y hy
      rw [hIA_eq y hy]
      cases f y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : 1 - T y - 1 / 2 = -(T y - 1 / 2) := by ring
        rw [heq, abs_neg]
        exact hTbd y hy
      · simp only [↓reduceIte]
        exact hTbd y hy
    let η := etaStep δ ε
    have hηpos : 0 < η := by
      dsimp only [η, etaStep]
      positivity
    have hr_eq : rCLW δ ε = epsK δ k + η := by
      rw [rCLW_eq_bias_add_eta, hε_prev]
    have hr_lt_half : rCLW δ ε < 1 / 2 := by
      have hk1 : (1 - δ) ^ k ≤ 1 - δ := by
        have hnn : 0 ≤ 1 - δ := by linarith
        have hle1 : 1 - δ ≤ 1 := by linarith
        calc (1 - δ) ^ k = (1 - δ) ^ (k - 1 + 1) := by congr 1; omega
          _ = (1 - δ) ^ (k - 1) * (1 - δ) := pow_succ _ _
          _ ≤ 1 * (1 - δ) := mul_le_mul_of_nonneg_right (pow_le_one₀ hnn hle1) hnn
          _ = 1 - δ := one_mul _
      have heps_bd : epsK δ k ≤ (1 / 2) * (1 - δ) := by
        unfold epsK; linarith
      have hr_bd : rCLW δ ε = (2 + δ) / 2 * epsK δ k := by
        dsimp only [ε]; unfold rCLW epsK
        rw [pow_succ]; field_simp [h1δ]
      rw [hr_bd]
      have h2δ_pos : 0 < (2 + δ) / 2 := by linarith
      have hmul : (2 + δ) / 2 * epsK δ k ≤ (2 + δ) / 2 * ((1 / 2) * (1 - δ)) :=
        mul_le_mul_of_nonneg_left heps_bd (le_of_lt h2δ_pos)
      have hquad : (2 + δ) / 2 * ((1 / 2) * (1 - δ)) < 1 / 2 := by nlinarith
      exact lt_of_le_of_lt hmul hquad
    have hμ : ∀ y : Word, y.length = n → η ≤ IA y ∧ IA y + η ≤ 1 := by
      intro y hy
      rcases abs_le.mp (hIA_bias y hy) with ⟨hlo, hhi⟩
      constructor <;> linarith [hr_eq, hr_lt_half]
    obtain ⟨zs, hzs_pos, hzs_len, hzs_mem, hzs_app⟩ :=
      chernoff_uniform_xor_sample_exists n (k * n) P hηpos hμ
    let D : Word → ℚ := fun y => (zs.map fun z => boolToRat (P y z)).sum / (zs.length : ℚ)
    have hD_bias : ∀ y : Word, y.length = n → |D y - 1 / 2| ≤ rCLW δ ε := by
      intro y hy
      have h1 := hzs_app y hy
      have h2 := hIA_bias y hy
      rw [hr_eq]
      have htri : |D y - 1 / 2| ≤ |D y - IA y| + |IA y - 1 / 2| := by
        have : D y - 1 / 2 = (D y - IA y) + (IA y - 1 / 2) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
    have hIA_corr : 2 * ε ≤ corrRat n IA f := by
      have heq_corr : corrRat n IA f = avgWordRat n (fun y => 2 * T y - 1) := by
        apply avgWordRat_congr
        intro y hy
        rw [hIA_eq y hy]
        cases hfy : f y
        · simp [boolToSign]; ring
        · simp [boolToSign]
      rw [heq_corr, avgWordRat_sub, avgWordRat_const_mul, avgWordRat_const]
      linarith
    have hD_corr : 2 * ε - 2 * η ≤ corrRat n D f := by
      have hdiff : corrRat n IA f - corrRat n D f ≤ 2 * η := by
        unfold corrRat
        rw [← avgWordRat_sub]
        have hmono : avgWordRat n (fun y => (2 * IA y - 1) * boolToSign (f y) -
            (2 * D y - 1) * boolToSign (f y)) ≤ avgWordRat n (fun _ => 2 * η) := by
          apply avgWordRat_mono
          intro y hy
          have hdi := hzs_app y hy
          cases hfy : f y
          · simp only [boolToSign, Bool.false_eq_true, ↓reduceIte]
            rcases abs_le.mp hdi with ⟨hlo, hhi⟩
            linarith
          · simp only [boolToSign, ↓reduceIte]
            rcases abs_le.mp hdi with ⟨hlo, hhi⟩
            linarith
        rw [avgWordRat_const] at hmono
        exact hmono
      linarith
    have hresc := clw20_f2_rescaling_correct n hδ0 hδlt1 hεpos D f hD_bias hD_corr
    dsimp only at hresc
    rcases hresc with ⟨hunit, _, hl1_bd, hl1_lt⟩
    let r := rCLW δ ε
    have hr_pos : 0 < r := rCLW_pos hδ0 hδlt1 hεpos
    let termFn : Word → ℚ × 𝒯.base.Circ := fun z =>
      (1 / (2 * (zs.length : ℚ) * r),
        if fXor f k n z then 𝒯.neg (𝒯.restrictSuffix C z) else 𝒯.restrictSuffix C z)
    let H : LinearSumCircuit 𝒯.base := {
      varCount := n
      terms := (1 / 2 - 1 / (4 * r), 𝒯.constOne n) :: zs.map termFn
    }
    have hH_wf : H.WellFormed := by
      intro p hp
      simp only [H, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨z, hz, rfl⟩
      · exact 𝒯.constOne_var n
      · have hzl := hzs_mem z hz
        have hlen_z : z.length ≤ 𝒯.base.varCount C := by rw [hCvar, hzl]; exact Nat.le_add_left _ _
        dsimp only [termFn]
        cases fXor f k n z
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [𝒯.restrictSuffix_var C z hlen_z, hCvar, hzl, Nat.add_sub_cancel]
        · simp only [↓reduceIte, 𝒯.neg_var]
          rw [𝒯.restrictSuffix_var C z hlen_z, hCvar, hzl, Nat.add_sub_cancel]
    have hH_eval : ∀ y : Word, y.length = n → H.eval y = rescaleUnit r (D y) := by
      intro y hy
      dsimp only [H, LinearSumCircuit.eval]
      simp only [List.map_cons, List.sum_cons, 𝒯.constOne_eval n y hy, boolToRat, ↓reduceIte, mul_one]
      have hmap_sum : ∀ (ws : List Word), (∀ z ∈ ws, z.length = k * n) →
          ((ws.map fun z => (termFn z).1 * boolToRat (𝒯.base.eval (termFn z).2 y)).sum) =
            (1 / (2 * (zs.length : ℚ) * r)) * (ws.map fun z => boolToRat (P y z)).sum := by
        intro ws hws
        induction ws with
        | nil => simp
        | cons z zs' ih =>
            have hzl := hws z (by simp)
            have ih' := ih (fun w hw => hws w (by simp [hw]))
            have hev_suf : 𝒯.base.eval (𝒯.restrictSuffix C z) y = 𝒯.base.eval C (y ++ z) :=
              𝒯.restrictSuffix_eval C y z (by rw [hCvar, hy, hzl])
            have hlen_z : z.length ≤ 𝒯.base.varCount C := by rw [hCvar, hzl]; exact Nat.le_add_left _ _
            have hterm_eq : boolToRat (𝒯.base.eval (termFn z).2 y) = boolToRat (P y z) := by
              dsimp only [termFn, P]
              cases hfx : fXor f k n z
              · simp only [Bool.false_eq_true, ↓reduceIte, hev_suf, Bool.xor_false]
              · have hneg := 𝒯.neg_eval (𝒯.restrictSuffix C z) y (by
                  rw [𝒯.restrictSuffix_var C z hlen_z, hCvar, hzl, Nat.add_sub_cancel]; exact hy)
                simp only [↓reduceIte, hneg, hev_suf, Bool.xor_true]
            simp only [List.map_cons, List.sum_cons, ih', hterm_eq]
            dsimp only [termFn]
            ring
      have hlist_eq : ((zs.map termFn).map fun p => p.1 * if 𝒯.base.eval p.2 y = true then (1 : ℚ) else 0) =
          (zs.map fun z => (termFn z).1 * boolToRat (𝒯.base.eval (termFn z).2 y)) := by
        simp [List.map_map, Function.comp_def, boolToRat]
      rw [hlist_eq, hmap_sum zs hzs_mem]
      unfold rescaleUnit D
      have hzsQ : (zs.length : ℚ) ≠ 0 := by positivity
      have hrQ : r ≠ 0 := ne_of_gt hr_pos
      field_simp [hzsQ, hrQ]
      ring
    have hH_unit : H.IsUnitBounded := by
      intro y hy
      rw [hH_eval y hy]
      exact hunit y hy
    have hH_l1Dist_eq : l1Dist H f = avgWordRat n (fun y => |rescaleUnit r (D y) - boolToRat (f y)|) := by
      unfold l1Dist
      exact avgWordRat_congr (fun y hy => by rw [hH_eval y hy])
    have hH_l1Norm : H.l1Norm ≤ 1 / r := by
      dsimp only [H, LinearSumCircuit.l1Norm]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have hconst_abs : |1 / 2 - 1 / (4 * r)| = 1 / (4 * r) - 1 / 2 := by
        have hgt : 1 / 2 < 1 / (4 * r) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith [hr_lt_half]
        have hneg : 1 / 2 - 1 / (4 * r) ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        ring
      have hzs_sum : (zs.map fun z => |(termFn z).1|).sum = 1 / (2 * r) := by
        have hterm_abs : ∀ z, |(termFn z).1| = 1 / (2 * (zs.length : ℚ) * r) := fun z => by
          dsimp only [termFn]
          exact abs_of_nonneg (by positivity)
        have hmap_const : ∀ ws : List Word,
            (ws.map fun z => |(termFn z).1|).sum =
              (ws.length : ℚ) * (1 / (2 * (zs.length : ℚ) * r)) := by
          intro ws
          induction ws with
          | nil => simp
          | cons head ws' ih =>
              rw [List.map_cons, List.sum_cons, hterm_abs head, ih, List.length_cons,
                Nat.cast_add, Nat.cast_one]
              ring
        rw [hmap_const zs]
        have hzsQ : (zs.length : ℚ) ≠ 0 := by positivity
        have hrQ : r ≠ 0 := ne_of_gt hr_pos
        field_simp [hzsQ, hrQ]
      rw [hconst_abs, hzs_sum]
      have hsum_le : 1 / (4 * r) - 1 / 2 + 1 / (2 * r) = 3 / (4 * r) - 1 / 2 := by
        field_simp [ne_of_gt hr_pos]; ring
      rw [hsum_le]
      have h34 : 3 / (4 * r) ≤ 1 / r := by
        rw [div_le_div_iff₀ (by positivity) hr_pos]
        linarith
      linarith
    have hH_sz : H.circSize ≤ zs.length * (𝒯.base.size C + 𝒯.negPad) + 𝒯.constPad := by
      dsimp only [H, LinearSumCircuit.circSize]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      have h1 := 𝒯.constOne_size n
      have hsum_zs : ∀ ws : List Word,
          (ws.map fun z => 𝒯.base.size (termFn z).2).sum ≤
            ws.length * (𝒯.base.size C + 𝒯.negPad) := by
        intro ws
        induction ws with
        | nil => simp
        | cons z ws' ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hz_sz : 𝒯.base.size (termFn z).2 ≤ 𝒯.base.size C + 𝒯.negPad := by
              dsimp only [termFn]
              cases fXor f k n z
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact le_trans (𝒯.restrictSuffix_size C z) (Nat.le_add_right _ _)
              · simp only [↓reduceIte]
                exact le_trans (𝒯.neg_size _) (Nat.add_le_add_right (𝒯.restrictSuffix_size C z) _)
            have hmul : (ws'.length + 1) * (𝒯.base.size C + 𝒯.negPad) =
                (𝒯.base.size C + 𝒯.negPad) + ws'.length * (𝒯.base.size C + 𝒯.negPad) := by ring
            omega
      have hzs_b := hsum_zs zs
      omega
    have hH_sz_ceil := Nat.le_trans hH_sz (Nat.add_le_add_right (Nat.mul_le_mul_right _ hzs_len) _)
    refine ⟨H, rfl, hH_wf, hH_unit, ?_, ?_, hH_l1Norm, hH_sz_ceil⟩
    · rw [hH_l1Dist_eq]; exact hl1_bd
    · rw [hH_l1Dist_eq]; exact hl1_lt

private theorem epsK_antitone {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {j k : Nat} (hjk : j ≤ k) :
    epsK δ k ≤ epsK δ j := by
  unfold epsK
  have h1 : 0 ≤ 1 - δ := by linarith
  have h2 : 1 - δ ≤ 1 := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1 h2 hjk) (by norm_num)

/-- **CLW20 Theorem 1.14 (`[0,1]Sum ◦ 𝒞` Approximate Linear-Sum XOR Lemma):**
For every `0 < δ < 1 / 2`, `1 ≤ k`, `n : Nat`, Boolean function `f : Word → Bool`, and
`𝒯.base`-circuit `C` on `k * n` variables that `(1 / 2 + epsK δ k)`-approximates `f^{⊕k}`,
there exists a `[0, 1]Sum ◦ 𝒞` circuit `H` on `n` variables satisfying:
- `H.WellFormed` and `H.IsUnitBounded` (`∀ y, |y| = n → 0 ≤ H.eval y ≤ 1`),
- `l1Dist H f < δ`,
- `H.l1Norm ≤ 1 / rCLW δ (epsK δ k)`, and
- `H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) / (2 * (etaStep δ (epsK δ k) : ℝ) ^ 2)) + 1) *`
  `(𝒯.base.size C + k * 𝒯.negPad) + 𝒯.constPad`. -/
theorem clw20_thm1_14_approx_lin_sum_xor_lemma (𝒯 : TypicalCircuitClass) {δ : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ (k : Nat), 1 ≤ k → ∀ (n : Nat) (f : Word → Bool) (C : 𝒯.base.Circ),
      𝒯.base.varCount C = k * n →
      1 / 2 + epsK δ k ≤ probWordRat (k * n) (fun x => 𝒯.base.eval C x == fXor f k n x) →
      ∃ H : LinearSumCircuit 𝒯.base,
        H.varCount = n ∧
        H.WellFormed ∧
        H.IsUnitBounded ∧
        l1Dist H f < δ ∧
        H.l1Norm ≤ 1 / rCLW δ (epsK δ k) ∧
        H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
            (2 * (etaStep δ (epsK δ k) : ℝ) ^ 2)) + 1) *
          (𝒯.base.size C + k * 𝒯.negPad) + 𝒯.constPad
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, n, f, C, hCvar, hCacc => by
      let H : LinearSumCircuit 𝒯.base := { varCount := n, terms := [(1, C)] }
      have h1n : 1 * n = n := Nat.one_mul n
      have hH_wf : H.WellFormed := fun p hp => by
        simp only [H, List.mem_singleton] at hp; subst hp; rw [hCvar, h1n]
      have hH_unit : H.IsUnitBounded := fun x _ => by
        dsimp only [H, LinearSumCircuit.eval]
        simp only [List.map_singleton, List.sum_singleton, one_mul]
        cases 𝒯.base.eval C x <;> norm_num [boolToRat]
      have hH_l1Dist : l1Dist H f < δ := by
        have hcomp : l1Dist H f =
            1 - probWordRat n (fun x => 𝒯.base.eval C x == f x) := by
          unfold l1Dist probWordRat
          rw [← avgWordRat_const n 1, ← avgWordRat_sub]
          apply avgWordRat_congr
          intro x hx
          dsimp only [H, LinearSumCircuit.eval]
          simp only [List.map_singleton, List.sum_singleton, one_mul]
          cases 𝒯.base.eval C x <;> cases f x <;> norm_num [boolToRat]
        have hacc' : 1 / 2 + epsK δ 1 ≤ probWordRat n (fun x => 𝒯.base.eval C x == f x) := by
          rw [h1n] at hCacc
          have hcon : probWordRat n (fun x => 𝒯.base.eval C x == fXor f 1 n x) =
              probWordRat n (fun x => 𝒯.base.eval C x == f x) := by
            apply avgWordRat_congr
            intro x hx
            dsimp only
            rw [fXor_one f n x hx]
          rwa [← hcon]
        rw [hcomp]
        have heps1 : epsK δ 1 = 1 / 2 - δ / 2 := by unfold epsK; ring
        linarith
      have hH_l1Norm : H.l1Norm ≤ 1 / rCLW δ (epsK δ 1) := by
        dsimp only [H, LinearSumCircuit.l1Norm]
        simp only [List.map_singleton, List.sum_singleton, abs_one]
        have hr_le : rCLW δ (epsK δ 1) ≤ 1 := by
          unfold rCLW epsK
          have h1δ_ne : (1 - δ) ≠ 0 := by linarith
          have heq : (2 + δ) * (1 / 2 * (1 - δ) ^ 1) / (2 * (1 - δ)) = (2 + δ) / 4 := by
            rw [pow_one]
            field_simp [h1δ_ne]
            ring
          linarith
        have hr_pos : 0 < rCLW δ (epsK δ 1) :=
          rCLW_pos hδ0 (by linarith) (epsK_pos (by linarith) 1)
        exact (le_div_iff₀ hr_pos).mpr (by linarith)
      have hH_sz : H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
          (2 * (etaStep δ (epsK δ 1) : ℝ) ^ 2)) + 1) *
          (𝒯.base.size C + 1 * 𝒯.negPad) + 𝒯.constPad := by
        dsimp only [H, LinearSumCircuit.circSize]
        simp only [List.map_singleton, List.sum_singleton]
        have hpos : 1 ≤ Nat.ceil (((n : ℝ) + 2) / (2 * (etaStep δ (epsK δ 1) : ℝ) ^ 2)) + 1 :=
          Nat.le_add_left 1 _
        have hstep1 : 𝒯.base.size C ≤ 1 * (𝒯.base.size C + 1 * 𝒯.negPad) := by omega
        have hstep2 : 1 * (𝒯.base.size C + 1 * 𝒯.negPad) ≤
            (Nat.ceil (((n : ℝ) + 2) / (2 * (etaStep δ (epsK δ 1) : ℝ) ^ 2)) + 1) *
              (𝒯.base.size C + 1 * 𝒯.negPad) := Nat.mul_le_mul_right _ hpos
        exact Nat.le_trans (Nat.le_trans hstep1 hstep2) (Nat.le_add_right _ _)
      exact ⟨H, rfl, hH_wf, hH_unit, hH_l1Dist, hH_l1Norm, hH_sz⟩
  | k + 2, _, n, f, C, hCvar, hCacc => by
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hvar' : 𝒯.base.varCount C = n + (k + 1) * n := by
        rw [hCvar]; ring
      have hacc' : 1 / 2 + epsK δ ((k + 1) + 1) ≤
          probWordRat (n + (k + 1) * n) (fun x => 𝒯.base.eval C x == fXor f ((k + 1) + 1) n x) := by
        have hdim : n + (k + 1) * n = (k + 2) * n := by ring
        rw [hdim]
        exact hCacc
      rcases clw20_lemma3_8_xor_step 𝒯 hδ0 hδ1 hk1 f C hvar' hacc' with
        ⟨C', hC'var, hC'sz, hC'acc⟩ |
        ⟨H, hHvar, hHwf, hHunit, _, hHl1, hHnorm, hHsz⟩
      · obtain ⟨H, hHvar, hHwf, hHunit, hHl1, hHnorm, hHsz⟩ :=
          clw20_thm1_14_approx_lin_sum_xor_lemma 𝒯 hδ0 hδ1 (k + 1) hk1 n f C' hC'var hC'acc
        have hδlt1 : δ < 1 := by linarith
        have heps_le : epsK δ (k + 2) ≤ epsK δ (k + 1) :=
          epsK_antitone (le_of_lt hδ0) (le_of_lt hδlt1) (Nat.le_succ _)
        have hnorm_le : 1 / rCLW δ (epsK δ (k + 1)) ≤ 1 / rCLW δ (epsK δ (k + 2)) := by
          have hr1 : 0 < rCLW δ (epsK δ (k + 1)) := rCLW_pos hδ0 hδlt1 (epsK_pos hδlt1 _)
          have hr2 : 0 < rCLW δ (epsK δ (k + 2)) := rCLW_pos hδ0 hδlt1 (epsK_pos hδlt1 _)
          have hr_le : rCLW δ (epsK δ (k + 2)) ≤ rCLW δ (epsK δ (k + 1)) := by
            unfold rCLW
            apply div_le_div_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left heps_le (by linarith)
            · linarith
          exact one_div_le_one_div_of_le hr2 hr_le
        have hη_le : (etaStep δ (epsK δ (k + 2)) : ℝ) ≤ (etaStep δ (epsK δ (k + 1)) : ℝ) := by
          exact_mod_cast (by
            unfold etaStep
            apply div_le_div_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left heps_le (le_of_lt hδ0)
            · linarith : etaStep δ (epsK δ (k + 2)) ≤ etaStep δ (epsK δ (k + 1)))
        have hη_pos2 : 0 < (etaStep δ (epsK δ (k + 2)) : ℝ) := by
          exact_mod_cast (by unfold etaStep; have := epsK_pos hδlt1 (k + 2); positivity :
            0 < etaStep δ (epsK δ (k + 2)))
        have hceil_le : Nat.ceil (((n : ℝ) + 2) / (2 * (etaStep δ (epsK δ (k + 1)) : ℝ) ^ 2)) ≤
            Nat.ceil (((n : ℝ) + 2) / (2 * (etaStep δ (epsK δ (k + 2)) : ℝ) ^ 2)) := by
          apply Nat.ceil_mono
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hη_pos2) hη_le 2) (by norm_num)
        have hsz_inner : 𝒯.base.size C' + (k + 1) * 𝒯.negPad ≤
            𝒯.base.size C + (k + 2) * 𝒯.negPad := by
          have : (k + 2) * 𝒯.negPad = 𝒯.negPad + (k + 1) * 𝒯.negPad := by ring
          omega
        have hsz_le : H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
            (2 * (etaStep δ (epsK δ (k + 2)) : ℝ) ^ 2)) + 1) *
            (𝒯.base.size C + (k + 2) * 𝒯.negPad) + 𝒯.constPad := by
          calc H.circSize
              ≤ (Nat.ceil (((n : ℝ) + 2) /
                  (2 * (etaStep δ (epsK δ (k + 1)) : ℝ) ^ 2)) + 1) *
                  (𝒯.base.size C' + (k + 1) * 𝒯.negPad) + 𝒯.constPad := hHsz
            _ ≤ (Nat.ceil (((n : ℝ) + 2) /
                  (2 * (etaStep δ (epsK δ (k + 2)) : ℝ) ^ 2)) + 1) *
                  (𝒯.base.size C + (k + 2) * 𝒯.negPad) + 𝒯.constPad := by
                exact Nat.add_le_add_right
                  (Nat.mul_le_mul (Nat.add_le_add_right hceil_le 1) hsz_inner) _
        exact ⟨H, hHvar, hHwf, hHunit, hHl1, le_trans hHnorm hnorm_le, hsz_le⟩
      · have hsz_inner : 𝒯.base.size C + 𝒯.negPad ≤ 𝒯.base.size C + (k + 2) * 𝒯.negPad := by
          have : 1 * 𝒯.negPad ≤ (k + 2) * 𝒯.negPad := Nat.mul_le_mul_right _ (by omega)
          omega
        have hsz_le : H.circSize ≤ (Nat.ceil (((n : ℝ) + 2) /
            (2 * (etaStep δ (epsK δ (k + 2)) : ℝ) ^ 2)) + 1) *
            (𝒯.base.size C + (k + 2) * 𝒯.negPad) + 𝒯.constPad := by
          exact le_trans hHsz (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsz_inner) _)
        exact ⟨H, hHvar, hHwf, hHunit, hHl1, hHnorm, hsz_le⟩

end UniformSamplingAndXORLemma

end PNP.ApproxLinearSumXORLemmaCore

