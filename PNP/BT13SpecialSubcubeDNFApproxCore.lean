/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore

/-!
# Universal `O_ε(2^n / log n)` DNF Approximation via Special Subcubes (`TR13-051` §3)

This module formalizes Section 3 (`Theorem 1`) of Eric Blais and Li-Yang Tan, *"Approximating
Boolean functions with depth-2 circuits"*, *ECCC* TR13-051
(`https://eccc.weizmann.ac.il/report/2013/051/`), *CCC '13*
(`https://doi.org/10.1109/ccc.2013.17`), and *SIAM J. Comput.* 44(5), 2015
(`https://doi.org/10.1137/14097402x`), together with the repaired parameter regime and Chernoff
bound (`[BT13-E1]`):

1. **Approximation, Unateness, and Skewed Constants (`Section 1`):**
   - `EpsApprox ε f g` (`disagreeProb f g ≤ ε`), `parityBool n`, `IsUnateInDir`, `IsUnate`,
     `isUnate_not`, and `constant_false_approx` / `constant_true_approx`.
2. **Special Subcubes of Dimension `d` (`Section 2`):**
   - `SpecialSubcube n d`, `SpecialSubcube.term` (exact width `n - d`), exact enumeration
     `Fintype.card (SpecialSubcube n d) = (n / d) * 2 ^ (n - d)`, and pairwise unique-point
     intersection (`specialSubcube_inter_unique`) for the `⌊n / d⌋` special subcubes containing a
     fixed input `x`.
3. **Finite Product Measure, Disjoint-Block Factorization, and Repaired Chernoff (`Section 3`):**
   - `bernoulliProdWeight` on `ι → Bool`, disjoint-coordinate expectation factorization
     (`sum_bernoulliProdWeight_ite_conj`), finite Markov inequalities, and the repaired
     `ε² · 2^n / 6` multiplicative Chernoff tail bound (`chernoff_bernoulli_double_mean_le`).
4. **Repaired `Theorem 1` (`[BT13-E1]`, `Section 4`):**
   - Fixes the three defects in the published proof:
     1. Replaces `q = ε / 2` with `q = min (ε / 2) ((2 d ln(4/ε) / n)^{1 / 2^d})` (`bt13Q`),
        eliminating the integer-floor overshoot (`125/8 > 2 ln 16` at `n = 1000, ε = 1/4, d = 1`);
     2. Corrects the Chernoff exponent denominator `ε² 2^n / 3` to `ε² 2^n / 6`;
     3. Adds the large-`n` guard `1 ≤ bt13D n ε` (since `ε ≥ 10 / n` alone gives `d = 0` at
        `n = 100, ε = 1/4`), proving the parametric theorem (`thm_1_universal_dnf_size_of_params`),
        the guarded `d`-formula theorem (`thm_1_universal_dnf_size_repaired`), and the existential
        `N₀(ε)` theorem (`thm_1_universal_dnf_size_exists_N0`).
-/

set_option autoImplicit false

namespace PNP.BT13SpecialSubcubeDNFApproxCore

open scoped BigOperators
open Finset
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore

/-! ## Section 1: `ε`-Approximation, Parity, Unateness, and Skewed Constants -/

section Prelims

/-- `g` `ε`-approximates `f` on `Fin n → Bool` iff `Pr_x[f x ≠ g x] ≤ ε`. -/
def EpsApprox {n : ℕ} (ε : ℝ) (f g : (Fin n → Bool) → Bool) : Prop :=
  disagreeProb f g ≤ ε

/-- Parity Boolean function `PAR_n(x) = ⨁_{i < n} x_i`. -/
def parityBool (n : ℕ) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- Evaluating `parityBool` on a flipped bit `flipBit x i` always flips the output. -/
theorem parityBool_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parityBool n (flipBit x i) = !(parityBool n x) := by
  have hfold : ∀ (l : List (Fin n)) (init : Bool),
      l.Nodup →
      l.foldl (fun acc j => xor acc (flipBit x i j)) init =
        if i ∈ l then !(l.foldl (fun acc j => xor acc (x j)) init)
        else l.foldl (fun acc j => xor acc (x j)) init := by
    intro l init hnd
    induction l generalizing init with
    | nil => simp
    | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hia : i = a
        · subst hia
          have hni : i ∉ l := hnd.1
          have hstep : xor init (flipBit x i i) = !(xor init (x i)) := by
            rw [flipBit_self]
            cases init <;> cases x i <;> rfl
          have heq : l.foldl (fun acc j => xor acc (flipBit x i j)) (!(xor init (x i))) =
              l.foldl (fun acc j => xor acc (x j)) (!(xor init (x i))) := by
            rw [ih _ hnd.2, ite_eq_right hni]
          have hnot_comm : ∀ (l' : List (Fin n)) (b : Bool),
              l'.foldl (fun acc j => xor acc (x j)) (!b) =
                !(l'.foldl (fun acc j => xor acc (x j)) b) := by
            intro l'
            induction l' with
            | nil => intro b; rfl
            | cons c l'' ih'' =>
                intro b
                simp only [List.foldl_cons]
                rw [show xor (!b) (x c) = !(xor b (x c)) by cases b <;> cases x c <;> rfl]
                exact ih'' _
          rw [ite_eq_left (Or.inl rfl), hstep, heq, hnot_comm]
        · have hstep : xor init (flipBit x i a) = xor init (x a) := by
            rw [flipBit_ne x (Ne.symm hia)]
          rw [hstep, ih _ hnd.2]
          simp [hia]
  simpa [parityBool] using hfold (List.finRange n) false (List.nodup_finRange n)

/-- Every point has full sensitivity `n` under `parityBool n`. -/
theorem pointSens_parityBool {n : ℕ} (x : Fin n → Bool) :
    pointSens (parityBool n) x = n := by
  unfold pointSens
  have hfilt : Finset.univ.filter (fun i : Fin n =>
      parityBool n (flipBit x i) ≠ parityBool n x) = Finset.univ := by
    ext i
    simp [parityBool_flipBit]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Total influence (average sensitivity) of `parityBool n` equals `n`. -/
theorem avgSens_parityBool (n : ℕ) : avgSens (parityBool n) = (n : ℝ) := by
  unfold avgSens
  simp_rw [pointSens_parityBool]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← mul_assoc, show (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 by rw [inv_pow, inv_mul_cancel₀ hpow],
    one_mul]

/-- Every non-zero `n` makes `parityBool n` balanced: `|f⁻¹(b)| = 2^(n - 1)`. -/
theorem card_parityBool_eq {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = b)).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = b)).card =
      (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = !b)).card := by
    refine Finset.card_bij (fun x _ => flipBit x i₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [parityBool_flipBit, hx]
    · intro x₁ _ x₂ _ h
      have := congrArg (fun y => flipBit y i₀) h
      simpa using this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨flipBit y i₀, ?_, flipBit_invol y i₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [parityBool_flipBit, hy, Bool.not_not]
  have hpart :
      (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = b)).card +
        (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = !b)).card = 2 ^ n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = b))
        (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = !b)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      rw [hx1.2] at hx2
      cases b <;> cases hx2.2
    have hunion :
        Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = b) ∪
          Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = !b) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases h : parityBool n x <;> cases b <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hbij] at hpart
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.add_sub_cancel, pow_succ']
  omega

/-- `acceptProb (parityBool n) = 1 / 2` whenever `1 ≤ n`. -/
theorem acceptProb_parityBool {n : ℕ} (hn : 1 ≤ n) :
    acceptProb (parityBool n) = 1 / 2 := by
  unfold acceptProb
  rw [card_parityBool_eq hn true, Nat.cast_pow, Nat.cast_ofNat]
  cases n with
  | zero => omega
  | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [inv_pow, pow_succ, mul_inv]
      field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]

/-- `f` is monotone (if `dir = true`) or anti-monotone (if `dir = false`) in coordinate `i`. -/
def IsUnateInDir {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (dir : Bool) : Prop :=
  ∀ x : Fin n → Bool,
    if dir then (f (Function.update x i false) = true → f (Function.update x i true) = true)
    else (f (Function.update x i true) = true → f (Function.update x i false) = true)

/-- A Boolean function `f` is unate iff in every coordinate `i`, it is either monotone or
anti-monotone. -/
def IsUnate {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, ∃ dir : Bool, IsUnateInDir f i dir

/-- Negation preserves unateness (reversing every coordinate direction). -/
theorem isUnate_not {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f) :
    IsUnate (fun x => !(f x)) := by
  intro i
  obtain ⟨dir, hdir⟩ := hf i
  refine ⟨!dir, fun x => ?_⟩
  have h := hdir x
  cases dir
  · simp only [Bool.not_false, ↓reduceIte] at h ⊢
    intro hfx
    by_contra htx
    have htf : f (Function.update x i true) = true := by
      cases hv : f (Function.update x i true) <;> simp_all
    have h1 := h htf
    rw [h1] at hfx
    cases hfx
  · simp only [Bool.not_true, ↓reduceIte] at h ⊢
    intro htx
    by_contra hfx
    have htf : f (Function.update x i false) = true := by
      cases hv : f (Function.update x i false) <;> simp_all
    have h1 := h htf
    rw [h1] at htx
    cases htx

/-- A DNF `F` whose literals on every variable `i` share a single polarity `pol i` computes a
unate Boolean function. -/
theorem isUnate_of_uniform_polarity_dnf {n : ℕ} (F : DNF n) (pol : Fin n → Bool)
    (hpol : ∀ T ∈ F, ∀ l ∈ T, l.pos = pol l.var) : IsUnate F.eval := by
  intro i
  refine ⟨pol i, fun x => ?_⟩
  have hterm : ∀ T ∈ F,
      (if pol i then Term.eval (Function.update x i false) T = true →
          Term.eval (Function.update x i true) T = true
       else Term.eval (Function.update x i true) T = true →
          Term.eval (Function.update x i false) T = true) := by
    intro T hT
    have step : ∀ (b₁ b₂ : Bool), (pol i = b₂) →
        Term.eval (Function.update x i b₁) T = true →
        Term.eval (Function.update x i b₂) T = true := by
      intro b₁ b₂ hpb h1
      unfold Term.eval at h1 ⊢
      rw [List.all_eq_true] at h1 ⊢
      intro l hl
      have hl1 := h1 l hl
      by_cases hvar : l.var = i
      · have hpos : l.pos = b₂ := by rw [hpol T hT l hl, hvar, hpb]
        cases l with
        | mk v p =>
            simp only at hvar hpos
            subst hvar hpos
            cases p <;> simp [Lit.eval]
      · have hupd : Function.update x i b₂ l.var = Function.update x i b₁ l.var := by
          simp [Function.update_of_ne hvar]
        cases l with
        | mk v p =>
            simp only [Lit.eval] at hl1 ⊢
            rw [hupd]
            exact hl1
    cases hp : pol i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact step true false hp
    · simp only [↓reduceIte]
      exact step false true hp
  cases hp : pol i <;> simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
  · intro htrue
    unfold DNF.eval at htrue ⊢
    obtain ⟨T, hT, hTe⟩ := List.any_eq_true.mp htrue
    have hT' := hterm T hT
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hT'
    exact List.any_eq_true.mpr ⟨T, hT, hT' hTe⟩
  · intro hfalse
    unfold DNF.eval at hfalse ⊢
    obtain ⟨T, hT, hTe⟩ := List.any_eq_true.mp hfalse
    have hT' := hterm T hT
    simp only [hp, ↓reduceIte] at hT'
    exact List.any_eq_true.mpr ⟨T, hT, hT' hTe⟩

/-- `1 - acceptProb f` equals the uniform probability that `f x = false`. -/
theorem one_sub_acceptProb_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    1 - acceptProb f =
      (2 : ℝ)⁻¹ ^ n * ((Finset.univ.filter (fun x : Fin n → Bool => f x = false)).card : ℝ) := by
  unfold acceptProb
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Fin n → Bool => f x = true))
      (Finset.univ.filter (fun x : Fin n → Bool => f x = false)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    rw [hx1.2] at hx2
    cases hx2.2
  have hunion :
      Finset.univ.filter (fun x : Fin n → Bool => f x = true) ∪
        Finset.univ.filter (fun x : Fin n → Bool => f x = false) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f x <;> simp
  have hsum : (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card +
      (Finset.univ.filter (fun x : Fin n → Bool => f x = false)).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hreal : ((Finset.univ.filter (fun x : Fin n → Bool => f x = false)).card : ℝ) =
      (2 : ℝ) ^ n - ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ) := by
    have hr : ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ) +
        ((Finset.univ.filter (fun x : Fin n → Bool => f x = false)).card : ℝ) =
        (2 : ℝ) ^ n := by exact_mod_cast hsum
    linarith
  rw [hreal, mul_sub, inv_pow, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), ← inv_pow]

/-- If `acceptProb f ≤ ε`, then the empty DNF `[]` (`size 0`, `width 0`) `ε`-approximates `f`. -/
theorem constant_false_approx {n : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hf : acceptProb f ≤ ε) :
    EpsApprox ε f (DNF.eval ([] : DNF n)) ∧ DNF.hasWidth ([] : DNF n) 0 ∧
      ([] : DNF n).length = 0 := by
  refine ⟨?_, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  unfold EpsApprox disagreeProb
  have hcongr : Finset.univ.filter (fun x : Fin n → Bool => f x ≠ DNF.eval [] x) =
      Finset.univ.filter (fun x : Fin n → Bool => f x = true) := by
    ext x
    simp [DNF.eval]
  rw [hcongr]
  exact hf

/-- If `1 - acceptProb f ≤ ε`, then the tautology DNF `[[]]` (`size 1`, `width 0`)
`ε`-approximates `f`. -/
theorem constant_true_approx {n : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hf : 1 - acceptProb f ≤ ε) :
    EpsApprox ε f (DNF.eval ([[]] : DNF n)) ∧
      DNF.hasWidth ([[]] : DNF n) 0 ∧ ([[]] : DNF n).length = 1 := by
  refine ⟨?_, ?_, rfl⟩
  · unfold EpsApprox disagreeProb
    have hfilt : Finset.univ.filter (fun x : Fin n → Bool => f x ≠ DNF.eval [[]] x) =
        Finset.univ.filter (fun x : Fin n → Bool => f x = false) := by
      ext x
      simp [DNF.eval, Term.eval]
    rw [hfilt, ← one_sub_acceptProb_eq f]
    exact hf
  · intro T hT
    simp only [List.mem_singleton] at hT
    subst hT
    simp

/-- Disagreement probability splits cleanly across `f⁻¹(false)` and `f⁻¹(true)`. -/
theorem disagreeProb_split {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    disagreeProb f g =
      (2 : ℝ)⁻¹ ^ n *
        ((Finset.univ.filter (fun x : Fin n → Bool => f x = false ∧ g x = true)).card : ℝ) +
      (2 : ℝ)⁻¹ ^ n *
        ((Finset.univ.filter (fun x : Fin n → Bool => f x = true ∧ g x = false)).card : ℝ) := by
  unfold disagreeProb
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Fin n → Bool => f x = false ∧ g x = true))
      (Finset.univ.filter (fun x : Fin n → Bool => f x = true ∧ g x = false)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2.1] at h2
    cases h2.2.1
  have hunion :
      Finset.univ.filter (fun x : Fin n → Bool => f x = false ∧ g x = true) ∪
        Finset.univ.filter (fun x : Fin n → Bool => f x = true ∧ g x = false) =
      Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f x <;> cases g x <;> simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add, mul_add]

end Prelims

/-! ## Section 2: Special Subcubes of Dimension `d` -/

section SpecialSubcubes

/-- Indicator for whether coordinate `i : Fin n` lies in the `k`-th special block
`{k * d, …, k * d + d - 1}`. -/
def isInSpecialBlock {n : ℕ} (d k : ℕ) (i : Fin n) : Bool :=
  decide (k * d ≤ i.1 ∧ i.1 < k * d + d)

/-- The `k`-th special block as a `Finset (Fin n)`. -/
def specialBlock {n : ℕ} (d k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => isInSpecialBlock d k i = true)

/-- Distinct special blocks `k₁ ≠ k₂` are disjoint. -/
theorem specialBlock_disjoint {n : ℕ} (d : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (specialBlock (n := n) d k₁) (specialBlock (n := n) d k₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [specialBlock, isInSpecialBlock, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq] at h1 h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : k₁ * d + d ≤ k₂ * d := by
      calc k₁ * d + d = (k₁ + 1) * d := by ring
        _ ≤ k₂ * d := Nat.mul_le_mul_right d hlt
    omega
  · have hstep : k₂ * d + d ≤ k₁ * d := by
      calc k₂ * d + d = (k₂ + 1) * d := by ring
        _ ≤ k₁ * d := Nat.mul_le_mul_right d hgt
    omega

/-- When `k < n / d`, the `k`-th special block has exact cardinality `d`. -/
theorem specialBlock_card {n d k : ℕ} (hk : k < n / d) :
    (specialBlock (n := n) d k).card = d := by
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    simp at hk
  have hkd : k * d + d ≤ n := by
    calc k * d + d = (k + 1) * d := by ring
      _ ≤ (n / d) * d := Nat.mul_le_mul_right d hk
      _ ≤ n := Nat.div_mul_le_self n d
  have himg : specialBlock (n := n) d k =
      (Finset.univ : Finset (Fin d)).image
        (fun j => ⟨k * d + j.1, by omega⟩) := by
    ext i
    simp only [specialBlock, isInSpecialBlock, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨i.1 - k * d, by omega⟩, Fin.ext (by simp; omega)⟩
    · rintro ⟨j, hj⟩
      have hij : i.1 = k * d + j.1 := (congrArg Fin.val hj).symm
      omega
  rw [himg, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; simp at this; omega)), Finset.card_univ, Fintype.card_fin]

/-- A special subcube of dimension `d` over `Fin n`: fixes all coordinates outside the
`k`-th special block (`k : Fin (n / d)`). -/
abbrev SpecialSubcube (n d : ℕ) :=
  (k : Fin (n / d)) × ({i : Fin n // isInSpecialBlock d k.1 i = false} → Bool)

/-- Convert a `SpecialSubcube n d` into a DNF `Term n` by listing literals outside block `k`. -/
def SpecialSubcube.term {n d : ℕ} (C : SpecialSubcube n d) : Term n :=
  ((List.finRange n).filter (fun i => !isInSpecialBlock d C.1.1 i)).map
    (fun i => if h : isInSpecialBlock d C.1.1 i = false then ⟨i, C.2 ⟨i, h⟩⟩ else ⟨i, false⟩)

/-- Exact evaluation characterization of `C.term`: `x` satisfies `C.term` iff `x` agrees with
`C.2` on all coordinates outside block `C.1`. -/
theorem SpecialSubcube.eval_iff {n d : ℕ} (C : SpecialSubcube n d) (x : Fin n → Bool) :
    C.term.eval x = true ↔ ∀ i (hi : isInSpecialBlock d C.1.1 i = false), x i = C.2 ⟨i, hi⟩ := by
  unfold SpecialSubcube.term Term.eval
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have himem : i ∈ (List.finRange n).filter (fun j => !isInSpecialBlock d C.1.1 j) := by
      simp [List.mem_filter, hi]
    have hlit := h _ (List.mem_map.mpr ⟨i, himem, rfl⟩)
    have hsub : (if h : isInSpecialBlock d C.1.1 i = false then Lit.mk i (C.2 ⟨i, h⟩) else
        Lit.mk i false) = ⟨i, C.2 ⟨i, hi⟩⟩ := by
      simp [hi]
    rw [hsub] at hlit
    cases hpol : C.2 ⟨i, hi⟩ <;> simp only [Lit.eval, hpol, ↓reduceIte, Bool.false_eq_true] at hlit
    · cases hx : x i <;> simp_all
    · exact hlit
  · intro h l hl
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hl
    simp only [List.mem_filter, List.mem_finRange, Bool.not_eq_true', true_and] at hi_mem
    have hsub : (if h : isInSpecialBlock d C.1.1 i = false then Lit.mk i (C.2 ⟨i, h⟩) else
        Lit.mk i false) = ⟨i, C.2 ⟨i, hi_mem⟩⟩ := by
      simp [hi_mem]
    rw [hsub]
    have hx := h i hi_mem
    cases hpol : C.2 ⟨i, hi_mem⟩ <;> simp [Lit.eval, hx, hpol]

/-- A special subcube term has literal length `n - d`. -/
theorem SpecialSubcube.term_length {n d : ℕ} (C : SpecialSubcube n d) :
    C.term.length = n - d := by
  unfold SpecialSubcube.term
  rw [List.length_map]
  have hfilt : (((List.finRange n).filter (fun i => !isInSpecialBlock d C.1.1 i)).toFinset) =
      Finset.univ \ specialBlock d C.1.1 := by
    ext i
    simp [specialBlock]
  have hnd : ((List.finRange n).filter (fun i => !isInSpecialBlock d C.1.1 i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, hfilt, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    specialBlock_card C.1.isLt]

/-- A special subcube term contains at most `n - d` distinct variables. -/
theorem SpecialSubcube.term_vars_card {n d : ℕ} (C : SpecialSubcube n d) :
    C.term.vars.card ≤ n - d :=
  (Term.card_vars_le_length C.term).trans (le_of_eq C.term_length)

/-- Every special subcube contains exactly `2 ^ d` Boolean inputs (`d ≤ n`). -/
theorem SpecialSubcube.card_mem {n d : ℕ} (hd : d ≤ n) (C : SpecialSubcube n d) :
    (Finset.univ.filter (fun x : Fin n → Bool => C.term.eval x = true)).card = 2 ^ d := by
  let S : Finset (Fin n) := Finset.univ \ specialBlock d C.1.1
  let target : Fin n → Bool := fun i =>
    if h : isInSpecialBlock d C.1.1 i = false then C.2 ⟨i, h⟩ else false
  have hiff : ∀ x : Fin n → Bool, C.term.eval x = true ↔ ∀ i ∈ S, x i = target i := by
    intro x
    rw [C.eval_iff]
    constructor
    · intro hx i hi
      have hnot : isInSpecialBlock d C.1.1 i = false := by
        simp only [S, specialBlock, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
          true_and, Bool.not_eq_true] at hi
        exact hi
      simp [target, hnot, hx i hnot]
    · intro hx i hi
      have hiS : i ∈ S := by simp [S, specialBlock, hi]
      have hxi := hx i hiS
      simpa [target, hi] using hxi
  have hcardS : S.card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, specialBlock_card C.1.isLt]
  rw [card_filter_eq_pow_of_agree S target _ hiff, hcardS, Nat.sub_sub_self hd]

/-- Total number of special subcubes is `(n / d) * 2 ^ (n - d)`. -/
theorem card_specialSubcube (n d : ℕ) :
    Fintype.card (SpecialSubcube n d) = (n / d) * 2 ^ (n - d) := by
  rw [Fintype.card_sigma]
  have hterm : ∀ k : Fin (n / d),
      Fintype.card ({i : Fin n // isInSpecialBlock d k.1 i = false} → Bool) = 2 ^ (n - d) := by
    intro k
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin n => isInSpecialBlock d k.1 i = false) =
        Finset.univ \ specialBlock d k.1 := by
      ext i
      simp [specialBlock]
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, specialBlock_card k.isLt]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The unique special subcube in block `k` containing `x`. -/
def specialSubcubeAt {n d : ℕ} (x : Fin n → Bool) (k : Fin (n / d)) : SpecialSubcube n d :=
  ⟨k, fun ⟨i, _⟩ => x i⟩

/-- `x` belongs to `specialSubcubeAt x k` for every block `k`, and no other special subcube in
block `k` contains `x`. -/
theorem specialSubcubeAt_iff {n d : ℕ} (x : Fin n → Bool) (C : SpecialSubcube n d) :
    C.term.eval x = true ↔ C = specialSubcubeAt x C.1 := by
  constructor
  · intro hx
    rw [C.eval_iff] at hx
    rcases C with ⟨k, assign⟩
    dsimp only [specialSubcubeAt]
    congr 1
    funext ⟨i, hi⟩
    exact (hx i hi).symm
  · intro hC
    rw [hC, SpecialSubcube.eval_iff]
    intro _ _
    rfl

/-- Any two distinct special subcubes containing `x` intersect solely at `{x}`. -/
theorem specialSubcube_inter_unique {n d : ℕ} {x y : Fin n → Bool}
    {k₁ k₂ : Fin (n / d)} (hne : k₁ ≠ k₂)
    (h1 : (specialSubcubeAt x k₁).term.eval y = true)
    (h2 : (specialSubcubeAt x k₂).term.eval y = true) : y = x := by
  rw [SpecialSubcube.eval_iff] at h1 h2
  funext i
  by_cases hi1 : isInSpecialBlock d k₁.1 i = false
  · exact h1 i hi1
  · have hi1t : isInSpecialBlock d k₁.1 i = true := Bool.eq_true_of_not_eq_false hi1
    have hdisj := specialBlock_disjoint (n := n) d (Fin.val_ne_of_ne hne)
    rw [Finset.disjoint_left] at hdisj
    have hi1m : i ∈ specialBlock (n := n) d k₁.1 := by simp [specialBlock, hi1t]
    have hi2m : i ∉ specialBlock (n := n) d k₂.1 := hdisj hi1m
    have hi2f : isInSpecialBlock d k₂.1 i = false := by
      simp only [specialBlock, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true] at hi2m
      exact hi2m
    exact h2 i hi2f

end SpecialSubcubes

/-! ## Section 3: Finite Product Measure, Disjoint Factorization, and Repaired Chernoff -/

section ProductMeasureAndChernoff

/-- Product Bernoulli weight `∏_i (if σ i then p i else 1 - p i)` over `σ : ι → Bool`. -/
noncomputable def bernoulliProdWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∏ i : ι, if σ i then p i else 1 - p i

/-- `bernoulliProdWeight p σ ≥ 0` when `0 ≤ p i ≤ 1` for all `i`. -/
theorem bernoulliProdWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (σ : ι → Bool) : 0 ≤ bernoulliProdWeight p σ := by
  unfold bernoulliProdWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases σ i <;> simp [(hp i).1, sub_nonneg.mpr (hp i).2]

/-- Total weight `∑ σ, bernoulliProdWeight p σ = 1`. -/
theorem sum_bernoulliProdWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ σ : ι → Bool, bernoulliProdWeight p σ = 1 := by
  unfold bernoulliProdWeight
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then p i else 1 - p i)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- A predicate `E` depends only on coordinates in `S` if agreeing on `S` preserves `E`. -/
def DependsOnlyOn {ι : Type*} (S : Finset ι) (E : (ι → Bool) → Bool) : Prop :=
  ∀ σ τ : ι → Bool, (∀ i ∈ S, σ i = τ i) → E σ = E τ

/-- **Two-Block Product Expectation Factorization:** if `E₁` depends only on `A` and `E₂` depends
only on `B` with `Disjoint A B`, then `𝔼[1[E₁ ∧ E₂]] = 𝔼[1[E₁]] · 𝔼[1[E₂]]`. -/
theorem sum_bernoulliProdWeight_and_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A B : Finset ι) (hAB : Disjoint A B)
    (E₁ E₂ : (ι → Bool) → Bool) (hE₁ : DependsOnlyOn A E₁) (hE₂ : DependsOnlyOn B E₂) :
    (∑ σ : ι → Bool, if E₁ σ = true ∧ E₂ σ = true then bernoulliProdWeight p σ else 0) =
      (∑ σ : ι → Bool, if E₁ σ = true then bernoulliProdWeight p σ else 0) *
        (∑ σ : ι → Bool, if E₂ σ = true then bernoulliProdWeight p σ else 0) := by
  classical
  let Ac : Finset ι := Finset.univ \ A
  let split : (ι → Bool) ≃ ((i : A) → Bool) × ((j : Ac) → Bool) :=
    { toFun := fun σ => (fun i => σ i.1, fun j => σ j.1)
      invFun := fun pr i =>
        if hi : i ∈ A then pr.1 ⟨i, hi⟩
        else pr.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      left_inv := fun σ => by
        funext i
        by_cases hi : i ∈ A <;> simp [hi]
      right_inv := fun pr => by
        rcases pr with ⟨f, g⟩
        ext ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ A := (Finset.mem_sdiff.mp hi).2
          simp [hni] }
  let wA : ((i : A) → Bool) → ℝ := fun f =>
    ∏ i : A, if f i then p i.1 else 1 - p i.1
  let wAc : ((j : Ac) → Bool) → ℝ := fun g =>
    ∏ j : Ac, if g j then p j.1 else 1 - p j.1
  have hwA_sum : ∑ f : (i : A) → Bool, wA f = 1 := by
    unfold wA
    rw [← Fintype.prod_sum (fun (i : A) (b : Bool) => if b then p i.1 else 1 - p i.1)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    simp
  have hwAc_sum : ∑ g : (j : Ac) → Bool, wAc g = 1 := by
    unfold wAc
    rw [← Fintype.prod_sum (fun (j : Ac) (b : Bool) => if b then p j.1 else 1 - p j.1)]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.sum_bool]
    simp
  have hw_split : ∀ pr : ((i : A) → Bool) × ((j : Ac) → Bool),
      bernoulliProdWeight p (split.symm pr) = wA pr.1 * wAc pr.2 := by
    intro ⟨f, g⟩
    unfold bernoulliProdWeight wA wAc
    have hdisjU : Disjoint A Ac :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hunionU : A ∪ Ac = Finset.univ := by
      ext i
      simp only [Ac, Finset.mem_union, Finset.mem_univ, Finset.mem_sdiff, true_and, iff_true]
      exact em (i ∈ A)
    rw [← hunionU, Finset.prod_union hdisjU]
    congr 1
    · rw [← Finset.prod_coe_sort A]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp [split, hi]
    · rw [← Finset.prod_coe_sort Ac]
      refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
      have hnj : j ∉ A := (Finset.mem_sdiff.mp hj).2
      simp [split, hnj]
  let e1 : ((i : A) → Bool) → Bool := fun f => E₁ (split.symm (f, fun _ => false))
  let e2 : ((j : Ac) → Bool) → Bool := fun g => E₂ (split.symm (fun _ => false, g))
  have he1_eq : ∀ pr : ((i : A) → Bool) × ((j : Ac) → Bool),
      E₁ (split.symm pr) = e1 pr.1 := by
    intro ⟨f, g⟩
    apply hE₁
    intro i hi
    simp [split, hi]
  have he2_eq : ∀ pr : ((i : A) → Bool) × ((j : Ac) → Bool),
      E₂ (split.symm pr) = e2 pr.2 := by
    intro ⟨f, g⟩
    apply hE₂
    intro i hiB
    have hni : i ∉ A := Finset.disjoint_right.mp hAB hiB
    simp [split, hni]
  have hrewrite : ∀ (F : (ι → Bool) → ℝ),
      (∑ σ : ι → Bool, F σ) = ∑ pr : ((i : A) → Bool) × ((j : Ac) → Bool), F (split.symm pr) :=
    fun F => (Fintype.sum_equiv split.symm _ F (fun _ => rfl)).symm
  rw [hrewrite, hrewrite, hrewrite]
  have lhs_eq :
      (∑ pr : ((i : A) → Bool) × ((j : Ac) → Bool),
          if E₁ (split.symm pr) = true ∧ E₂ (split.symm pr) = true
          then bernoulliProdWeight p (split.symm pr) else 0) =
        (∑ f : (i : A) → Bool, if e1 f = true then wA f else 0) *
          (∑ g : (j : Ac) → Bool, if e2 g = true then wAc g else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    rw [he1_eq (f, g), he2_eq (f, g), hw_split (f, g)]
    by_cases h1 : e1 f = true <;> by_cases h2 : e2 g = true <;> simp [h1, h2]
  have rhs1_eq :
      (∑ pr : ((i : A) → Bool) × ((j : Ac) → Bool),
          if E₁ (split.symm pr) = true then bernoulliProdWeight p (split.symm pr) else 0) =
        ∑ f : (i : A) → Bool, if e1 f = true then wA f else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [he1_eq, hw_split]
    by_cases h1 : e1 f = true
    · simp only [h1, ↓reduceIte, ← Finset.mul_sum, hwAc_sum, mul_one]
    · simp [h1]
  have rhs2_eq :
      (∑ pr : ((i : A) → Bool) × ((j : Ac) → Bool),
          if E₂ (split.symm pr) = true then bernoulliProdWeight p (split.symm pr) else 0) =
        ∑ g : (j : Ac) → Bool, if e2 g = true then wAc g else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [he2_eq, hw_split]
    by_cases h2 : e2 g = true
    · simp only [h2, ↓reduceIte, ← Finset.sum_mul, hwA_sum, one_mul]
    · simp [h2]
  rw [lhs_eq, rhs1_eq, rhs2_eq]

/-- **Indexed Product Expectation Factorization:** for pairwise disjoint coordinate blocks
`S r`, the expectation of `∀ r, E r σ = true` factors as the product of the individual
expectations. -/
theorem sum_bernoulliProdWeight_ite_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) :
    ∀ (k : ℕ) (S : Fin k → Finset ι) (E : Fin k → (ι → Bool) → Bool),
      (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂)) →
      (∀ r : Fin k, DependsOnlyOn (S r) (E r)) →
      (∑ σ : ι → Bool,
          if ∀ r : Fin k, E r σ = true then bernoulliProdWeight p σ else 0) =
        ∏ r : Fin k, ∑ σ : ι → Bool,
          if E r σ = true then bernoulliProdWeight p σ else 0 := by
  intro k
  induction k with
  | zero =>
      intro S E _ _
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [← sum_bernoulliProdWeight_eq_one p]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs with h
      · rfl
      · exact False.elim (h fun r => Fin.elim0 r)
  | succ k ih =>
      intro S E hdisj hdep
      let A : Finset ι := S (Fin.last k)
      let B : Finset ι := Finset.univ.biUnion (fun r : Fin k => S r.castSucc)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_biUnion_right]
        intro r _
        exact hdisj (Fin.last k) r.castSucc (Fin.ne_of_gt r.isLt)
      let E₁ : (ι → Bool) → Bool := E (Fin.last k)
      let E₂ : (ι → Bool) → Bool := fun σ => decide (∀ r : Fin k, E r.castSucc σ = true)
      have hE₁ : DependsOnlyOn A E₁ := hdep (Fin.last k)
      have hE₂ : DependsOnlyOn B E₂ := by
        intro σ τ hst
        dsimp only [E₂]
        rw [decide_eq_decide]
        refine forall_congr' fun r => ?_
        have hr : E r.castSucc σ = E r.castSucc τ :=
          hdep r.castSucc σ τ (fun i hi => hst i (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hi⟩))
        rw [hr]
      have hiff : ∀ σ : ι → Bool,
          (∀ r : Fin (k + 1), E r σ = true) ↔ (E₁ σ = true ∧ E₂ σ = true) := by
        intro σ
        constructor
        · intro h
          exact ⟨h (Fin.last k), decide_eq_true (fun r => h r.castSucc)⟩
        · rintro ⟨h1, h2⟩ r
          by_cases hr : r.1 < k
          · exact of_decide_eq_true h2 ⟨r.1, hr⟩
          · have hrl : r = Fin.last k := by
              rw [Fin.ext_iff, Fin.val_last]
              have hlt := r.isLt
              omega
            exact hrl ▸ h1
      have hsplit : (∑ σ : ι → Bool,
          if ∀ r : Fin (k + 1), E r σ = true then bernoulliProdWeight p σ else 0) =
          ∑ σ : ι → Bool, if E₁ σ = true ∧ E₂ σ = true then bernoulliProdWeight p σ else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 ((hiff σ).mp h1))
        · exact False.elim (h1 ((hiff σ).mpr h2))
        · rfl
      rw [hsplit, sum_bernoulliProdWeight_and_of_disjoint p A B hAB E₁ E₂ hE₁ hE₂]
      have ih_res := ih (fun r => S r.castSucc) (fun r => E r.castSucc)
        (fun r₁ r₂ hne => hdisj r₁.castSucc r₂.castSucc (fun h => hne (Fin.castSucc_inj.mp h)))
        (fun r => hdep r.castSucc)
      have hE₂_sum : (∑ σ : ι → Bool, if E₂ σ = true then bernoulliProdWeight p σ else 0) =
          ∑ σ : ι → Bool,
            if ∀ r : Fin k, E r.castSucc σ = true then bernoulliProdWeight p σ else 0 := by
        refine Finset.sum_congr rfl fun σ _ => by simp [E₂]
      rw [hE₂_sum, ih_res, Fin.prod_univ_castSucc, mul_comm]

/-- Exact expectation of `∏ i, f i (σ i)` under `bernoulliProdWeight p`. -/
theorem sum_bernoulliProdWeight_prod_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (f : ι → Bool → ℝ) :
    (∑ σ : ι → Bool, bernoulliProdWeight p σ * ∏ i : ι, f i (σ i)) =
      ∏ i : ι, (p i * f i true + (1 - p i) * f i false) := by
  have hrew : ∀ σ : ι → Bool,
      bernoulliProdWeight p σ * ∏ i : ι, f i (σ i) =
        ∏ i : ι, (if σ i then p i else 1 - p i) * f i (σ i) := by
    intro σ
    unfold bernoulliProdWeight
    rw [← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun i b => (if b then p i else 1 - p i) * f i b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- Exact expectation of `P σ` under `bernoulliProdWeight p` whenever `P σ ↔ ∀ i ∈ S, σ i = true`. -/
theorem sum_bernoulliProdWeight_all_mem_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (S : Finset ι) (P : (ι → Bool) → Prop) [DecidablePred P]
    (hiff : ∀ σ, P σ ↔ ∀ i ∈ S, σ i = true) :
    (∑ σ : ι → Bool, if P σ then bernoulliProdWeight p σ else 0) =
      ∏ i ∈ S, p i := by
  let f : ι → Bool → ℝ := fun i b => if i ∈ S then (if b then 1 else 0) else 1
  have hrew : ∀ σ : ι → Bool,
      (if P σ then bernoulliProdWeight p σ else 0) =
        bernoulliProdWeight p σ * ∏ i : ι, f i (σ i) := by
    intro σ
    have hprod : (∏ i : ι, f i (σ i)) = if ∀ i ∈ S, σ i = true then 1 else 0 := by
      have hsub : (∏ i : ι, f i (σ i)) = ∏ i ∈ S, (if σ i = true then (1 : ℝ) else 0) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
        have h1 : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S), f i (σ i)) =
            ∏ i ∈ S, (if σ i = true then (1 : ℝ) else 0) := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.prod_congr rfl fun i hi => by simp [f, hi]
        have h2 : (∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), f i (σ i)) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hni : i ∉ S := (Finset.mem_filter.mp hi).2
          simp [f, hni]
        rw [h1, h2, mul_one]
      rw [hsub]
      split_ifs with hall
      · exact Finset.prod_eq_one fun i hi => by simp [hall i hi]
      · push Not at hall
        obtain ⟨i, hi, hni⟩ := hall
        exact Finset.prod_eq_zero hi (by simp [hni])
    rw [hprod]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 ((hiff σ).mp h1))
    · exact False.elim (h1 ((hiff σ).mpr h2))
    · ring
  simp_rw [hrew]
  rw [sum_bernoulliProdWeight_prod_factor,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S), (p i * f i true + (1 - p i) * f i false)) =
      ∏ i ∈ S, p i := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun i hi => by simp [f, hi]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ S), (p i * f i true + (1 - p i) * f i false)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hni : i ∉ S := (Finset.mem_filter.mp hi).2
    simp [f, hni]
  rw [h1, h2, mul_one]

/-- Exact expectation of `∀ i ∈ S, σ i = true` under `bernoulliProdWeight p`. -/
theorem sum_bernoulliProdWeight_all_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (S : Finset ι) :
    (∑ σ : ι → Bool, if ∀ i ∈ S, σ i = true then bernoulliProdWeight p σ else 0) =
      ∏ i ∈ S, p i :=
  sum_bernoulliProdWeight_all_mem_iff p S (fun σ => ∀ i ∈ S, σ i = true) (fun _ => Iff.rfl)

/-- Finite Markov inequality: `t · Pr[X ≥ t] ≤ 𝔼[X]` for nonnegative `w` and `X`. -/
theorem markov_finite_le {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    (∑ ω : Ω, if t ≤ X ω then w ω else 0) ≤ (∑ ω : Ω, w ω * X ω) / t := by
  have hmul : t * (∑ ω : Ω, if t ≤ X ω then w ω else 0) ≤ ∑ ω : Ω, w ω * X ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (hw ω)
    · rw [mul_zero]; exact mul_nonneg (hw ω) (hX ω)
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- Strict finite Markov inequality: if `𝔼[X] < p * t`, then `Pr[X ≥ t] < p`. -/
theorem markov_finite_lt {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hX : ∀ ω, 0 ≤ X ω) {t p : ℝ} (ht : 0 < t)
    (hexp : ∑ ω : Ω, w ω * X ω < p * t) :
    (∑ ω : Ω, if t ≤ X ω then w ω else 0) < p := by
  have hle := markov_finite_le w X hw hX ht
  have hlt : (∑ ω : Ω, w ω * X ω) / t < p := (div_lt_iff₀ ht).mpr hexp
  exact lt_of_le_of_lt hle hlt

/-- **Repaired Multiplicative Chernoff Bound (`/6` exponent for `δ = 1`):**
For independent Bernoulli(`q_i`) variables with `0 ≤ q_i ≤ ε / 2` and `0 ≤ ε ≤ 1`,
`Pr[∑_{i : ι} σ i ≥ ε · |ι|] ≤ exp(- ε · |ι| / 6)`. -/
theorem chernoff_bernoulli_double_mean_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ ε / 2) :
    (∑ σ : ι → Bool,
        if ε * (Fintype.card ι : ℝ) ≤ ((Finset.univ.filter (fun i => σ i = true)).card : ℝ)
        then bernoulliProdWeight q σ else 0) ≤
      Real.exp (-ε * (Fintype.card ι : ℝ) / 6) := by
  let N : ℝ := Fintype.card ι
  let cnt : (ι → Bool) → ℕ := fun σ => (Finset.univ.filter (fun i => σ i = true)).card
  have hq_unit : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => ⟨(hq i).1, (hq i).2.trans (by linarith)⟩
  have h2pow_eq : ∀ σ : ι → Bool,
      (2 : ℝ) ^ (cnt σ) = ∏ i : ι, if σ i then (2 : ℝ) else 1 := by
    intro σ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i = true)]
    have h1 : (∏ _i ∈ Finset.univ.filter (fun i => σ i = true), (2 : ℝ)) = (2 : ℝ) ^ cnt σ := by
      rw [Finset.prod_const]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i => σ i = true), if σ i then (2 : ℝ) else 1) =
        ∏ _i ∈ Finset.univ.filter (fun i => σ i = true), (2 : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_filter.mp hi).2]
    have h3 : (∏ i ∈ Finset.univ.filter (fun i => ¬ σ i = true), if σ i then (2 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hni : σ i = false := Bool.eq_false_of_not_eq_true (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [h2, h1, h3, mul_one]
  have hpt : ∀ σ : ι → Bool,
      (if ε * N ≤ (cnt σ : ℝ) then bernoulliProdWeight q σ else 0) ≤
        Real.exp (-ε * N * Real.log 2) *
          (bernoulliProdWeight q σ * ∏ i : ι, if σ i then (2 : ℝ) else 1) := by
    intro σ
    rw [← h2pow_eq σ]
    have hw : 0 ≤ bernoulliProdWeight q σ := bernoulliProdWeight_nonneg hq_unit σ
    have h2exp : (2 : ℝ) ^ (cnt σ) = Real.exp ((cnt σ : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    split_ifs with h
    · have hexp_ge : 1 ≤ Real.exp (-ε * N * Real.log 2) * (2 : ℝ) ^ (cnt σ) := by
        rw [h2exp, ← Real.exp_add]
        apply Real.one_le_exp
        have hdiff : 0 ≤ ((cnt σ : ℝ) - ε * N) * Real.log 2 :=
          mul_nonneg (sub_nonneg.mpr h) (Real.log_pos (by norm_num)).le
        linarith
      calc bernoulliProdWeight q σ
          = (1 : ℝ) * bernoulliProdWeight q σ := (one_mul _).symm
        _ ≤ (Real.exp (-ε * N * Real.log 2) * (2 : ℝ) ^ (cnt σ)) * bernoulliProdWeight q σ :=
            mul_le_mul_of_nonneg_right hexp_ge hw
        _ = Real.exp (-ε * N * Real.log 2) * (bernoulliProdWeight q σ * (2 : ℝ) ^ (cnt σ)) := by
            ring
    · positivity
  have hsum_le :
      (∑ σ : ι → Bool,
          if ε * N ≤ (cnt σ : ℝ) then bernoulliProdWeight q σ else 0) ≤
        ∑ σ : ι → Bool,
          Real.exp (-ε * N * Real.log 2) *
            (bernoulliProdWeight q σ * ∏ i : ι, if σ i then (2 : ℝ) else 1) :=
    Finset.sum_le_sum (fun σ _ => hpt σ)
  rw [← Finset.mul_sum,
    sum_bernoulliProdWeight_prod_factor q (fun (_ : ι) (b : Bool) => if b then (2 : ℝ) else 1)]
    at hsum_le
  simp only [↓reduceIte, Bool.false_eq_true] at hsum_le
  have hprod_le : (∏ i : ι, (q i * 2 + (1 - q i) * 1)) ≤ Real.exp (ε * N / 2) := by
    have hterm : ∀ i : ι, q i * 2 + (1 - q i) * 1 ≤ Real.exp (ε / 2) := by
      intro i
      have h1 := Real.add_one_le_exp (ε / 2)
      linarith [(hq i).2]
    have hle := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => by linarith [(hq i).1]) (fun i _ => hterm i)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hle
    exact hle.trans (le_of_eq (by dsimp only [N]; ring_nf))
  have hfin : Real.exp (-ε * N * Real.log 2) * Real.exp (ε * N / 2) ≤
      Real.exp (-ε * N / 6) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hN : 0 ≤ ε * N := mul_nonneg hε0 (Nat.cast_nonneg _)
    nlinarith
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans hfin)

/-- Product-Bernoulli expectation over `Sum α β → Bool` for an event depending only on `α`
equals the marginal expectation over `α → Bool`. -/
theorem sum_bernoulliProdWeight_sum_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (p₁ : α → ℝ) (p₂ : β → ℝ) (P : (α → Bool) → Prop) [DecidablePred P] :
    (∑ ω : Sum α β → Bool,
        if P (fun a => ω (Sum.inl a))
        then bernoulliProdWeight (Sum.elim p₁ p₂) ω else 0) =
      ∑ σ : α → Bool, if P σ then bernoulliProdWeight p₁ σ else 0 := by
  let e : (Sum α β → Bool) ≃ (α → Bool) × (β → Bool) :=
    Equiv.sumArrowEquivProdArrow α β Bool
  have hLHS :
      (∑ ω : Sum α β → Bool,
          if P (fun a => ω (Sum.inl a))
          then bernoulliProdWeight (Sum.elim p₁ p₂) ω else 0) =
        ∑ pr : (α → Bool) × (β → Bool),
          if P pr.1 then bernoulliProdWeight p₁ pr.1 * bernoulliProdWeight p₂ pr.2 else 0 := by
    refine Fintype.sum_equiv e _ _ (fun ω => ?_)
    have hw : bernoulliProdWeight (Sum.elim p₁ p₂) ω =
        bernoulliProdWeight p₁ (e ω).1 * bernoulliProdWeight p₂ (e ω).2 := by
      unfold bernoulliProdWeight
      rw [Fintype.prod_sum_type]
      rfl
    rw [hw]
    rfl
  rw [hLHS, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · simp only [← Finset.mul_sum, sum_bernoulliProdWeight_eq_one, mul_one]
  · simp

end ProductMeasureAndChernoff

/-! ## Section 4: Repaired `Theorem 1` (`[BT13-E1]`) -/

section RepairedTheorem1

/-- Repaired subcube inclusion probability parameter
`q = min (ε / 2) ((2 d ln(4/ε) / n) ^ (1 / 2^d))` eliminating the integer-floor overshoot
in Blais–Tan `Theorem 1`. -/
noncomputable def bt13Q (n d : ℕ) (ε : ℝ) : ℝ :=
  min (ε / 2) ((2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ)) ^ (((2 ^ d : ℕ) : ℝ)⁻¹))

/-- Real-valued dimension formula `d_real(n, ε) = log₂(log_{2/ε}(n / (ln(4/ε) log_{2/ε}(n))))`
from `TR13-051` Theorem 1. -/
noncomputable def bt13DReal (n : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 (Real.logb (2 / ε) ((n : ℝ) / (Real.log (4 / ε) * Real.logb (2 / ε) (n : ℝ))))

/-- Integer special-subcube dimension `d(n, ε) = ⌊d_real(n, ε)⌋`. -/
noncomputable def bt13D (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (bt13DReal n ε)

/-- For `0 < ε ≤ 1 / 2`, `1 < Real.log (4 / ε)`, so `4 * Real.log (4 / ε) * 2 ^ k ≥ 4`. -/
theorem one_lt_log_four_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 < Real.log (4 / ε) := by
  have h8 : (8 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hexp : Real.exp 1 < 4 / ε := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private theorem union_bound_3_sums {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (P₁ P₂ P₃ : Ω → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (h1 : (∑ ω, if P₁ ω then w ω else 0) < 1 / 4)
    (h2 : (∑ ω, if P₂ ω then w ω else 0) < 1 / 4)
    (h3 : (∑ ω, if P₃ ω then w ω else 0) ≤ 1 / 2) :
    ∃ ω, ¬ P₁ ω ∧ ¬ P₂ ω ∧ ¬ P₃ ω := by
  by_contra hnone
  push Not at hnone
  have hpt : ∀ ω, w ω ≤
      (if P₁ ω then w ω else 0) + (if P₂ ω then w ω else 0) + (if P₃ ω then w ω else 0) := by
    intro ω
    have hc := hnone ω
    by_cases hp1 : P₁ ω <;> by_cases hp2 : P₂ ω <;> by_cases hp3 : P₃ ω
    all_goals simp only [hp1, hp2, hp3, ↓reduceIte, add_zero, zero_add]
    · linarith [hw ω]
    · linarith [hw ω]
    · linarith [hw ω]
    · linarith [hw ω]
    · linarith [hw ω]
    · linarith [hw ω]
    · linarith [hw ω]
    · exact False.elim (hp3 (hc hp1 hp2))
  have hsum_le : ∑ ω, w ω ≤
      (∑ ω, if P₁ ω then w ω else 0) + (∑ ω, if P₂ ω then w ω else 0) +
        (∑ ω, if P₃ ω then w ω else 0) := by
    refine (Finset.sum_le_sum fun ω _ => hpt ω).trans_eq ?_
    simp only [Finset.sum_add_distrib]
  linarith

/-- **Parametric Universal `O_ε(2^n / log n)` DNF Size Bound (Repaired `Theorem 1`):**
For any `0 < ε ≤ 1 / 2`, integer `1 ≤ d` with `2 * d ≤ n`, floor-non-undershoot condition
`ln(4/ε) < (ε / 2)^{2^d} · ⌊n / d⌋`, and repaired Chernoff tail `exp(-ε² · 2^n / 6) < 1 / 4`,
every `f : (Fin n → Bool) → Bool` is `ε`-approximated by a DNF of width at most `n - d` and size
at most `4 * ln(4 / ε) * 2^{n - d}`. -/
theorem thm_1_universal_dnf_size_of_params {n d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hd1 : 1 ≤ d) (hd2n : 2 * d ≤ n)
    (hLarge : Real.log (4 / ε) < (ε / 2) ^ (2 ^ d) * ((n / d : ℕ) : ℝ))
    (hChern : Real.exp (-ε ^ 2 * (2 : ℝ) ^ n / 6) < 1 / 4)
    (f : (Fin n → Bool) → Bool) :
    ∃ F : DNF n, F.hasWidth (n - d) ∧
      (F.length : ℝ) ≤ 4 * Real.log (4 / ε) * (2 : ℝ) ^ (n - d) ∧
      EpsApprox ε f F.eval := by
  have hlog_gt1 : 1 < Real.log (4 / ε) := one_lt_log_four_div hε0 hε1
  have h4size : (1 : ℝ) ≤ 4 * Real.log (4 / ε) * (2 : ℝ) ^ (n - d) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (n - d) := one_le_pow₀ (by norm_num)
    nlinarith
  by_cases hskew1 : acceptProb f ≤ ε
  · obtain ⟨ha, hw, hl⟩ := constant_false_approx hskew1
    refine ⟨[], fun T hT => (hw T hT).trans (Nat.zero_le _), ?_, ha⟩
    rw [hl, Nat.cast_zero]
    linarith
  · by_cases hskew0 : 1 - acceptProb f ≤ ε
    · obtain ⟨ha, hw, hl⟩ := constant_true_approx hskew0
      refine ⟨[[]], fun T hT => (hw T hT).trans (Nat.zero_le _), ?_, ha⟩
      rw [hl, Nat.cast_one]
      exact h4size
    · push Not at hskew1 hskew0
      have hdn : d ≤ n := by omega
      have hn_pos : 0 < n := by omega
      let Z := {x : Fin n → Bool // f x = false}
      let O := {x : Fin n → Bool // f x = true}
      have hZ_card : ε * (2 : ℝ) ^ n < (Fintype.card Z : ℝ) := by
        rw [one_sub_acceptProb_eq] at hskew0
        have heq : (Fintype.card Z : ℝ) =
            (Finset.univ.filter (fun x : Fin n → Bool => f x = false)).card := by
          rw [Fintype.card_subtype]
        rw [heq]
        have hmul := mul_lt_mul_of_pos_left hskew0 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
        rwa [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0),
          one_mul, mul_comm] at hmul
      have hO_card : ε * (2 : ℝ) ^ n < (Fintype.card O : ℝ) := by
        unfold acceptProb at hskew1
        have heq : (Fintype.card O : ℝ) =
            (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card := by
          rw [Fintype.card_subtype]
        rw [heq]
        have hmul := mul_lt_mul_of_pos_left hskew1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
        rwa [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0),
          one_mul, mul_comm] at hmul
      have hZ_pos : 0 < Fintype.card Z := by
        have : (0 : ℝ) < (Fintype.card Z : ℝ) := lt_trans (by positivity) hZ_card
        exact Nat.cast_pos.mp this
      have hO_pos : 0 < Fintype.card O := by
        have : (0 : ℝ) < (Fintype.card O : ℝ) := lt_trans (by positivity) hO_card
        exact Nat.cast_pos.mp this
      have : Nonempty O := Fintype.card_pos_iff.mp hO_pos
      let q : ℝ := bt13Q n d ε
      have hbase_pos : 0 < 2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ) := by positivity
      have hpow2d_pos : 0 < (2 ^ d : ℕ) := Nat.pow_pos (by norm_num)
      have hq_pos : 0 < q := lt_min (by linarith) (Real.rpow_pos_of_pos hbase_pos _)
      have hq_le_eps : q ≤ ε / 2 := min_le_left _ _
      have hq_le_one : q ≤ 1 := hq_le_eps.trans (by linarith)
      let p₁ : Z → ℝ := fun _ => q
      let p₂ : SpecialSubcube n d → ℝ :=
        fun C => q ^ (Finset.univ.filter (fun x : O => C.term.eval x.1 = true)).card
      let p : Sum Z (SpecialSubcube n d) → ℝ := Sum.elim p₁ p₂
      have hp_bounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
        intro i
        cases i with
        | inl _ => exact ⟨hq_pos.le, hq_le_one⟩
        | inr C => exact ⟨pow_nonneg hq_pos.le _, pow_le_one₀ hq_pos.le hq_le_one⟩
      let included : (Sum Z (SpecialSubcube n d) → Bool) → SpecialSubcube n d → Bool :=
        fun ω C => decide ((∀ z : Z, C.term.eval z.1 = true → ω (Sum.inl z) = true) ∧
          ω (Sum.inr C) = true)
      let hDNF : (Sum Z (SpecialSubcube n d) → Bool) → DNF n :=
        fun ω => ((Finset.univ : Finset (SpecialSubcube n d)).filter
          (fun C => included ω C = true)).toList.map SpecialSubcube.term
      have hDNF_eval_true_iff : ∀ ω (x : Fin n → Bool),
          (hDNF ω).eval x = true ↔
            ∃ C : SpecialSubcube n d, included ω C = true ∧ C.term.eval x = true := by
        intro ω x
        unfold DNF.eval hDNF
        rw [List.any_eq_true]
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨T, ⟨C, hC, rfl⟩, hTe⟩
          exact ⟨C, hC, hTe⟩
        · rintro ⟨C, hC, hCe⟩
          exact ⟨C.term, ⟨C, hC, rfl⟩, hCe⟩
      have hw_sum_one : ∑ ω : Sum Z (SpecialSubcube n d) → Bool, bernoulliProdWeight p ω = 1 :=
        sum_bernoulliProdWeight_eq_one p
      have hw_nonneg : ∀ ω, 0 ≤ bernoulliProdWeight p ω :=
        bernoulliProdWeight_nonneg hp_bounds
      have hq_pow : q ^ (2 ^ d) ≤ 2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ) := by
        have hle : q ≤ (2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ)) ^ (((2 ^ d : ℕ) : ℝ)⁻¹) :=
          min_le_right _ _
        calc q ^ (2 ^ d) ≤
              ((2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ)) ^ (((2 ^ d : ℕ) : ℝ)⁻¹)) ^ (2 ^ d) :=
            pow_le_pow_left₀ hq_pos.le hle _
          _ = 2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpow2d_pos.ne'), Real.rpow_one]
      have hC_inc_prob : ∀ C : SpecialSubcube n d,
          (∑ ω, if included ω C = true then bernoulliProdWeight p ω else 0) = q ^ (2 ^ d) := by
        intro C
        let ZC := Finset.univ.filter (fun z : Z => C.term.eval z.1 = true)
        let OC := Finset.univ.filter (fun x : O => C.term.eval x.1 = true)
        let SC : Finset (Sum Z (SpecialSubcube n d)) := insert (Sum.inr C) (ZC.image Sum.inl)
        have hmem_iff : ∀ ω, included ω C = true ↔ ∀ i ∈ SC, ω i = true := by
          intro ω
          simp only [included, decide_eq_true_eq, SC, Finset.mem_insert, Finset.mem_image,
            ZC, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hz, hc⟩ i (rfl | ⟨z, hzm, rfl⟩)
            · exact hc
            · exact hz z hzm
          · intro hall
            exact ⟨fun z hz => hall (Sum.inl z) (Or.inr ⟨z, hz, rfl⟩),
              hall (Sum.inr C) (Or.inl rfl)⟩
        rw [sum_bernoulliProdWeight_all_mem_iff p SC (fun ω => included ω C = true) hmem_iff]
        have hnin : Sum.inr C ∉ ZC.image Sum.inl := by
          simp only [Finset.mem_image]
          rintro ⟨_, _, hc⟩
          cases hc
        rw [Finset.prod_insert hnin,
          Finset.prod_image (fun a _ b _ hab => Sum.inl.inj hab)]
        have hprodZ : (∏ z ∈ ZC, p (Sum.inl z)) = q ^ ZC.card := by simp [p, p₁]
        have hcard_split : ZC.card + OC.card = 2 ^ d := by
          let allC := Finset.univ.filter (fun x : Fin n → Bool => C.term.eval x = true)
          have hZ_bij : ZC.card = (allC.filter (fun x => f x = false)).card := by
            refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
            · intro z hz
              simp only [ZC, allC, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact ⟨hz, z.2⟩
            · intro a _ b _ hab
              exact Subtype.ext hab
            · intro x hx
              simp only [allC, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨⟨x, hx.2⟩, by simp [ZC, hx.1], rfl⟩
          have hO_bij : OC.card = (allC.filter (fun x => f x = true)).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              simp only [OC, allC, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨hx, x.2⟩
            · intro a _ b _ hab
              exact Subtype.ext hab
            · intro x hx
              simp only [allC, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨⟨x, hx.2⟩, by simp [OC, hx.1], rfl⟩
          rw [hZ_bij, hO_bij]
          have hdisj : Disjoint (allC.filter (fun x => f x = false))
              (allC.filter (fun x => f x = true)) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_filter] at h1 h2
            rw [h1.2] at h2
            cases h2.2
          have hunion : allC.filter (fun x => f x = false) ∪ allC.filter (fun x => f x = true) =
              allC := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro hx
              rcases Bool.dichotomy (f x) with hf | hf
              · exact Or.inl ⟨hx, hf⟩
              · exact Or.inr ⟨hx, hf⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
          exact C.card_mem hdn
        rw [hprodZ, show p (Sum.inr C) = q ^ OC.card from rfl, ← pow_add,
          add_comm OC.card ZC.card, hcard_split]
      -- Bound (3): DNF size probability via Markov.
      let S_bound : ℝ := 4 * Real.log (4 / ε) * (2 : ℝ) ^ (n - d)
      have hS_pos : 0 < S_bound := by positivity
      have hexp_size : (∑ ω, bernoulliProdWeight p ω * ((hDNF ω).length : ℝ)) ≤
          2 * Real.log (4 / ε) * (2 : ℝ) ^ (n - d) := by
        have hlen_eq : ∀ ω, ((hDNF ω).length : ℝ) =
            ∑ C : SpecialSubcube n d, if included ω C = true then (1 : ℝ) else 0 := by
          intro ω
          have hlen : (hDNF ω).length =
              ((Finset.univ : Finset (SpecialSubcube n d)).filter
                (fun C => included ω C = true)).card := by
            simp [hDNF]
          rw [hlen, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun C _ => by split_ifs <;> simp
        simp_rw [hlen_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsum_eq : (∑ C : SpecialSubcube n d,
            ∑ ω, bernoulliProdWeight p ω * (if included ω C = true then (1 : ℝ) else 0)) =
            ((n / d : ℕ) : ℝ) * (2 : ℝ) ^ (n - d) * q ^ (2 ^ d) := by
          have hterm : ∀ C : SpecialSubcube n d,
              (∑ ω, bernoulliProdWeight p ω * (if included ω C = true then (1 : ℝ) else 0)) =
                q ^ (2 ^ d) := by
            intro C
            rw [← hC_inc_prob C]
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_specialSubcube, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hsum_eq]
        have hm_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]
          exact_mod_cast Nat.div_mul_le_self n d
        calc ((n / d : ℕ) : ℝ) * (2 : ℝ) ^ (n - d) * q ^ (2 ^ d)
            ≤ ((n : ℝ) / (d : ℝ)) * (2 : ℝ) ^ (n - d) *
                (2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hm_le (by positivity))
                hq_pow (by positivity) (by positivity)
          _ = 2 * Real.log (4 / ε) * (2 : ℝ) ^ (n - d) := by
              have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
              field_simp [hdne, hnne]
      have hbad_size :
          (∑ ω, if S_bound ≤ ((hDNF ω).length : ℝ) then bernoulliProdWeight p ω else 0) ≤
            1 / 2 := by
        have hm := markov_finite_le (bernoulliProdWeight p) (fun ω => ((hDNF ω).length : ℝ))
          hw_nonneg (fun _ => Nat.cast_nonneg _) hS_pos
        refine hm.trans ?_
        rw [div_le_iff₀ hS_pos]
        calc ∑ ω, bernoulliProdWeight p ω * ((hDNF ω).length : ℝ)
            ≤ 2 * Real.log (4 / ε) * (2 : ℝ) ^ (n - d) := hexp_size
          _ = (1 / 2) * S_bound := by dsimp only [S_bound]; ring
      -- Bound (1): zero-input error probability via Chernoff.
      have hbad_zero :
          (∑ ω, if ε * (Fintype.card Z : ℝ) ≤
              ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ)
              then bernoulliProdWeight p ω else 0) < 1 / 4 := by
        have hdom : ∀ ω,
            (Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card ≤
              (Finset.univ.filter (fun z : Z => ω (Sum.inl z) = true)).card := by
          intro ω
          refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          obtain ⟨C, hC, hCz⟩ := (hDNF_eval_true_iff ω z.1).mp hz
          simp only [included, decide_eq_true_eq] at hC
          exact hC.1 z hCz
        have hsum_le :
            (∑ ω, if ε * (Fintype.card Z : ℝ) ≤
                ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ)
                then bernoulliProdWeight p ω else 0) ≤
              (∑ ω, if ε * (Fintype.card Z : ℝ) ≤
                ((Finset.univ.filter (fun z : Z => ω (Sum.inl z) = true)).card : ℝ)
                then bernoulliProdWeight p ω else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have hcast : ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ) ≤
              ((Finset.univ.filter (fun z : Z => ω (Sum.inl z) = true)).card : ℝ) := by
            exact_mod_cast hdom ω
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact False.elim (h2 (h1.trans hcast))
          · exact hw_nonneg ω
          · exact le_rfl
        have hred :
            (∑ ω, if ε * (Fintype.card Z : ℝ) ≤
                ((Finset.univ.filter (fun z : Z => ω (Sum.inl z) = true)).card : ℝ)
                then bernoulliProdWeight p ω else 0) =
              (∑ σ : Z → Bool, if ε * (Fintype.card Z : ℝ) ≤
                ((Finset.univ.filter (fun z : Z => σ z = true)).card : ℝ)
                then bernoulliProdWeight p₁ σ else 0) :=
          sum_bernoulliProdWeight_sum_inl p₁ p₂ (fun σ => ε * (Fintype.card Z : ℝ) ≤
            ((Finset.univ.filter (fun z : Z => σ z = true)).card : ℝ))
        have hch := chernoff_bernoulli_double_mean_le (fun _ : Z => q) hε0.le
          (hε1.trans (by norm_num)) (fun _ => ⟨hq_pos.le, hq_le_eps⟩)
        have hexp_lt : Real.exp (-ε * (Fintype.card Z : ℝ) / 6) < 1 / 4 := by
          have hexp_le : -ε * (Fintype.card Z : ℝ) / 6 ≤ -ε ^ 2 * (2 : ℝ) ^ n / 6 := by
            have hmul : ε * (ε * (2 : ℝ) ^ n) ≤ ε * (Fintype.card Z : ℝ) :=
              mul_le_mul_of_nonneg_left hZ_card.le hε0.le
            nlinarith
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr hexp_le) hChern
        exact lt_of_le_of_lt (hsum_le.trans (hred ▸ hch)) hexp_lt
      -- Bound (2): one-input error probability via disjoint-block independence and Markov.
      have hbad_one :
          (∑ ω, if ε * (Fintype.card O : ℝ) ≤
              ((Finset.univ.filter (fun x : O => (hDNF ω).eval x.1 = false)).card : ℝ)
              then bernoulliProdWeight p ω else 0) < 1 / 4 := by
        have hpoint_lt : ∀ x : O,
            (∑ ω, if (hDNF ω).eval x.1 = false then bernoulliProdWeight p ω else 0) < ε / 4 := by
          intro x
          let m : ℕ := n / d
          have hm2 : 2 ≤ m := Nat.le_div_iff_mul_le hd1 |>.mpr hd2n
          let Cr : Fin m → SpecialSubcube n d := fun r => specialSubcubeAt x.1 r
          let Sr : Fin m → Finset (Sum Z (SpecialSubcube n d)) := fun r =>
            insert (Sum.inr (Cr r))
              ((Finset.univ.filter (fun z : Z => (Cr r).term.eval z.1 = true)).image Sum.inl)
          let Er : Fin m → (Sum Z (SpecialSubcube n d) → Bool) → Bool :=
            fun r ω => !(included ω (Cr r))
          have hSr_disj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → Disjoint (Sr r₁) (Sr r₂) := by
            intro r₁ r₂ hne
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Sr, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and] at hi1 hi2
            rcases hi1 with rfl | ⟨z₁, hz1, rfl⟩
            · rcases hi2 with heq | ⟨z₂, _, hc⟩
              · have h1 := congrArg Sigma.fst (Sum.inr.inj heq)
                exact hne h1
              · cases hc
            · rcases hi2 with hc | ⟨z₂, hz2, heq⟩
              · cases hc
              · have hzeq : z₁ = z₂ := Sum.inl.inj heq.symm
                subst hzeq
                have hx := specialSubcube_inter_unique hne hz1 hz2
                have hf1 : f z₁.1 = false := z₁.2
                have hf2 : f x.1 = true := x.2
                rw [hx, hf2] at hf1
                cases hf1
          have hEr_dep : ∀ r : Fin m, DependsOnlyOn (Sr r) (Er r) := by
            intro r ω τ hst
            dsimp only [Er, included]
            have hc1 : ω (Sum.inr (Cr r)) = τ (Sum.inr (Cr r)) :=
              hst _ (Finset.mem_insert_self _ _)
            have hc2 : ∀ z : Z, (Cr r).term.eval z.1 = true →
                ω (Sum.inl z) = τ (Sum.inl z) := fun z hz =>
              hst _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩))
            have heq_all :
                (∀ z : Z, (Cr r).term.eval z.1 = true → ω (Sum.inl z) = true) ↔
                  (∀ z : Z, (Cr r).term.eval z.1 = true → τ (Sum.inl z) = true) :=
              ⟨fun h z hz => by rw [← hc2 z hz]; exact h z hz,
               fun h z hz => by rw [hc2 z hz]; exact h z hz⟩
            congr 1
            simp [hc1, heq_all]
          have hsub_conj : ∀ ω, (hDNF ω).eval x.1 = false → ∀ r : Fin m, Er r ω = true := by
            intro ω hf r
            dsimp only [Er]
            rw [Bool.not_eq_true']
            by_contra hinc
            have hinc' : included ω (Cr r) = true := Bool.eq_true_of_not_eq_false hinc
            have hx_in : (Cr r).term.eval x.1 = true :=
              (specialSubcubeAt_iff x.1 (Cr r)).mpr rfl
            have htrue := (hDNF_eval_true_iff ω x.1).mpr ⟨Cr r, hinc', hx_in⟩
            rw [htrue] at hf
            cases hf
          have hle_conj :
              (∑ ω, if (hDNF ω).eval x.1 = false then bernoulliProdWeight p ω else 0) ≤
                ∑ ω, if ∀ r : Fin m, Er r ω = true then bernoulliProdWeight p ω else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact False.elim (h2 (hsub_conj ω h1))
            · exact hw_nonneg ω
            · exact le_rfl
          have hfact := sum_bernoulliProdWeight_ite_conj p m Sr Er hSr_disj hEr_dep
          have hEr_val : ∀ r : Fin m,
              (∑ ω, if Er r ω = true then bernoulliProdWeight p ω else 0) = 1 - q ^ (2 ^ d) := by
            intro r
            have hsplit : (∑ ω, if Er r ω = true then bernoulliProdWeight p ω else 0) +
                (∑ ω, if included ω (Cr r) = true then bernoulliProdWeight p ω else 0) = 1 := by
              rw [← Finset.sum_add_distrib, ← hw_sum_one]
              refine Finset.sum_congr rfl fun ω _ => ?_
              dsimp only [Er]
              by_cases h : included ω (Cr r) = true <;> simp [h]
            rw [hC_inc_prob (Cr r)] at hsplit
            linarith
          rw [hfact] at hle_conj
          simp_rw [hEr_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle_conj
          have hone_sub : (1 - q ^ (2 ^ d)) ^ m ≤ Real.exp (-(q ^ (2 ^ d)) * (m : ℝ)) := by
            have h1 : 1 - q ^ (2 ^ d) ≤ Real.exp (-(q ^ (2 ^ d))) := by
              linarith [Real.add_one_le_exp (-(q ^ (2 ^ d)))]
            have h0 : 0 ≤ 1 - q ^ (2 ^ d) := sub_nonneg.mpr (pow_le_one₀ hq_pos.le hq_le_one)
            calc (1 - q ^ (2 ^ d)) ^ m ≤ (Real.exp (-(q ^ (2 ^ d)))) ^ m :=
                  pow_le_pow_left₀ h0 h1 m
              _ = Real.exp (-(q ^ (2 ^ d)) * (m : ℝ)) := by
                  rw [← Real.exp_nat_mul]; ring_nf
          have hmin_gt : Real.log (4 / ε) < q ^ (2 ^ d) * (m : ℝ) := by
            by_cases hbranch : q = ε / 2
            · rw [hbranch]
              exact hLarge
            · have hq_eq : q = (2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ)) ^ (((2 ^ d : ℕ) : ℝ)⁻¹) := by
                rcases min_cases (ε / 2)
                    ((2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ)) ^ (((2 ^ d : ℕ) : ℝ)⁻¹)) with
                  ⟨hq1, _⟩ | ⟨hq2, _⟩
                · exact False.elim (hbranch hq1)
                · exact hq2
              have hqpow_eq : q ^ (2 ^ d) = 2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ) := by
                rw [hq_eq, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
                  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpow2d_pos.ne'), Real.rpow_one]
              rw [hqpow_eq]
              have hn_lt_nat : n < (m + 1) * d := by
                have hmod := Nat.mod_lt n hd1
                have hdiv := Nat.div_add_mod n d
                dsimp only [m]
                nlinarith
              have hn_lt : (n : ℝ) < ((m + 1 : ℕ) : ℝ) * (d : ℝ) := by
                exact_mod_cast hn_lt_nat
              have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
              have hm_ratio : (1 : ℝ) < 2 * (d : ℝ) * (m : ℝ) / (n : ℝ) := by
                rw [one_lt_div (Nat.cast_pos.mpr hn_pos)]
                have h2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
                  push_cast
                  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
                  linarith
                calc (n : ℝ) < ((m + 1 : ℕ) : ℝ) * (d : ℝ) := hn_lt
                  _ ≤ (2 * (m : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right h2m (Nat.cast_nonneg _)
                  _ = 2 * (d : ℝ) * (m : ℝ) := by ring
              have hlog_pos : 0 < Real.log (4 / ε) := lt_trans zero_lt_one hlog_gt1
              calc Real.log (4 / ε) = Real.log (4 / ε) * 1 := (mul_one _).symm
                _ < Real.log (4 / ε) * (2 * (d : ℝ) * (m : ℝ) / (n : ℝ)) :=
                    mul_lt_mul_of_pos_left hm_ratio hlog_pos
                _ = 2 * (d : ℝ) * Real.log (4 / ε) / (n : ℝ) * (m : ℝ) := by ring
          have hexp_lt : Real.exp (-(q ^ (2 ^ d)) * (m : ℝ)) < ε / 4 := by
            have harg : -(q ^ (2 ^ d)) * (m : ℝ) < -Real.log (4 / ε) := by linarith
            calc Real.exp (-(q ^ (2 ^ d)) * (m : ℝ))
                < Real.exp (-Real.log (4 / ε)) := Real.exp_lt_exp.mpr harg
              _ = ε / 4 := by
                  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          exact lt_of_le_of_lt (hle_conj.trans hone_sub) hexp_lt
        let err1 : (Sum Z (SpecialSubcube n d) → Bool) → ℝ := fun ω =>
          ((Finset.univ.filter (fun x : O => (hDNF ω).eval x.1 = false)).card : ℝ)
        have hexp_err1 : ∑ ω, bernoulliProdWeight p ω * err1 ω <
            (1 / 4) * (ε * (Fintype.card O : ℝ)) := by
          have herr1_eq : ∀ ω, err1 ω =
              ∑ x : O, if (hDNF ω).eval x.1 = false then (1 : ℝ) else 0 := by
            intro ω
            dsimp only [err1]
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          simp_rw [herr1_eq, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm_lt : ∀ x : O,
              (∑ ω, bernoulliProdWeight p ω * (if (hDNF ω).eval x.1 = false then (1 : ℝ) else 0)) <
                ε / 4 := by
            intro x
            have heq_sum :
                (∑ ω, bernoulliProdWeight p ω * (if (hDNF ω).eval x.1 = false then (1 : ℝ) else 0)) =
                  ∑ ω, if (hDNF ω).eval x.1 = false then bernoulliProdWeight p ω else 0 := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              split_ifs <;> ring
            rw [heq_sum]
            exact hpoint_lt x
          have hsum_lt : (∑ x : O,
              ∑ ω, bernoulliProdWeight p ω * (if (hDNF ω).eval x.1 = false then (1 : ℝ) else 0)) <
              ∑ _x : O, (ε / 4) :=
            Finset.sum_lt_sum (fun x _ => (hterm_lt x).le)
              ⟨Classical.arbitrary O, Finset.mem_univ _, hterm_lt _⟩
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
          linarith
        exact markov_finite_lt (bernoulliProdWeight p) err1 hw_nonneg (fun _ => Nat.cast_nonneg _)
          (by positivity) hexp_err1
      -- Combine the three events via the finite union bound.
      have hgood_exists := union_bound_3_sums (bernoulliProdWeight p) hw_nonneg hw_sum_one
        (fun ω => ε * (Fintype.card Z : ℝ) ≤
          ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ))
        (fun ω => ε * (Fintype.card O : ℝ) ≤
          ((Finset.univ.filter (fun x : O => (hDNF ω).eval x.1 = false)).card : ℝ))
        (fun ω => S_bound ≤ ((hDNF ω).length : ℝ))
        hbad_zero hbad_one hbad_size
      obtain ⟨ω, hz_not, ho_not, hsize_not⟩ := hgood_exists
      have hz_lt : ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ) <
          ε * (Fintype.card Z : ℝ) := not_le.mp hz_not
      have ho_lt : ((Finset.univ.filter (fun x : O => (hDNF ω).eval x.1 = false)).card : ℝ) <
          ε * (Fintype.card O : ℝ) := not_le.mp ho_not
      have hsize_lt : ((hDNF ω).length : ℝ) < S_bound := not_le.mp hsize_not
      refine ⟨hDNF ω, ?_, hsize_lt.le, ?_⟩
      · intro T hT
        unfold hDNF at hT
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at hT
        obtain ⟨C, _, rfl⟩ := hT
        exact le_of_eq C.term_length
      · unfold EpsApprox
        rw [disagreeProb_split]
        have hc0 : ((Finset.univ.filter (fun x : Fin n → Bool =>
            f x = false ∧ (hDNF ω).eval x = true)).card : ℝ) =
            ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ) := by
          congr 1
          refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.2
          · intro a _ b _ hab
            exact congrArg Subtype.val hab
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact ⟨z.1, by simp [z.2, hz], rfl⟩
        have hc1 : ((Finset.univ.filter (fun x : Fin n → Bool =>
            f x = true ∧ (hDNF ω).eval x = false)).card : ℝ) =
            ((Finset.univ.filter (fun x : O => (hDNF ω).eval x.1 = false)).card : ℝ) := by
          congr 1
          refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.2
          · intro a _ b _ hab
            exact congrArg Subtype.val hab
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact ⟨x.1, by simp [x.2, hx], rfl⟩
        have hcard_ZO : (Fintype.card Z : ℝ) + (Fintype.card O : ℝ) = (2 : ℝ) ^ n := by
          have hdisj : Disjoint
              (Finset.univ.filter (fun x : Fin n → Bool => f x = false))
              (Finset.univ.filter (fun x : Fin n → Bool => f x = true)) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_filter] at h1 h2
            rw [h1.2] at h2
            cases h2.2
          have hunion :
              Finset.univ.filter (fun x : Fin n → Bool => f x = false) ∪
                Finset.univ.filter (fun x : Fin n → Bool => f x = true) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases f x <;> simp
          have hnat : Fintype.card Z + Fintype.card O = 2 ^ n := by
            simp only [Z, O, Fintype.card_subtype]
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact_mod_cast hnat
        rw [hc0, hc1]
        have hlt : (2 : ℝ)⁻¹ ^ n *
            ((Finset.univ.filter (fun z : Z => (hDNF ω).eval z.1 = true)).card : ℝ) +
            (2 : ℝ)⁻¹ ^ n *
            ((Finset.univ.filter (fun x : O => (hDNF ω).eval x.1 = false)).card : ℝ) <
            (2 : ℝ)⁻¹ ^ n * (ε * (Fintype.card Z : ℝ)) +
            (2 : ℝ)⁻¹ ^ n * (ε * (Fintype.card O : ℝ)) :=
          add_lt_add (mul_lt_mul_of_pos_left hz_lt (by positivity))
            (mul_lt_mul_of_pos_left ho_lt (by positivity))
        have hrhs : (2 : ℝ)⁻¹ ^ n * (ε * (Fintype.card Z : ℝ)) +
            (2 : ℝ)⁻¹ ^ n * (ε * (Fintype.card O : ℝ)) = ε := by
          calc (2 : ℝ)⁻¹ ^ n * (ε * (Fintype.card Z : ℝ)) +
              (2 : ℝ)⁻¹ ^ n * (ε * (Fintype.card O : ℝ))
              = (2 : ℝ)⁻¹ ^ n * (ε * ((Fintype.card Z : ℝ) + (Fintype.card O : ℝ))) := by ring
            _ = (2 : ℝ)⁻¹ ^ n * (ε * (2 : ℝ) ^ n) := by rw [hcard_ZO]
            _ = ε * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) := by ring
            _ = ε := by rw [inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
        exact (hlt.trans_eq hrhs).le

private theorem two_mul_le_two_pow_of_one_le {d : ℕ} (hd : 1 ≤ d) : 2 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · norm_num
      · have ih' := ih hk
        rw [pow_succ']
        omega

private theorem log_lt_self_real {x : ℝ} (hx : 0 < x) : Real.log x < x := by
  have h := Real.log_le_sub_one_of_pos hx
  linarith

private theorem ten_div_sq_two_pow_gt {n : ℕ} (hn : 20 ≤ n) :
    (1 : ℝ) < (10 / (n : ℝ)) ^ 2 * (2 : ℝ) ^ n / (6 * Real.log 4) := by
  have h1 : Real.log 4 < 3 / 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    have hlt := Real.log_two_lt_d9
    norm_num at hlt ⊢
    linarith
  have h2n : ∀ m : ℕ, 20 ≤ m → 1000 * m ^ 2 ≤ 100 * 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        calc 1000 * (k + 1) ^ 2 ≤ 2 * (1000 * k ^ 2) := by linarith
          _ ≤ 2 * (100 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 100 * 2 ^ (k + 1) := by rw [pow_succ']; ring
  have hpow : (10 * (n : ℝ)) ^ 2 < 100 * (2 : ℝ) ^ n := by
    have hle : (1000 : ℝ) * (n : ℝ) ^ 2 ≤ 100 * (2 : ℝ) ^ n := by
      exact_mod_cast h2n n hn
    nlinarith [show (0 : ℝ) < (n : ℝ) from by positivity]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [one_lt_div (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
  have h6 : 6 * Real.log 4 * (n : ℝ) ^ 2 < 9 * (n : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hn_pos)
  have h9 : 9 * (n : ℝ) ^ 2 < 100 * (2 : ℝ) ^ n := by
    have hle : (1000 : ℝ) * (n : ℝ) ^ 2 ≤ 100 * (2 : ℝ) ^ n := by exact_mod_cast h2n n hn
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 from sq_nonneg _]
  have hmul : 6 * Real.log 4 < (10 / (n : ℝ)) ^ 2 * (2 : ℝ) ^ n := by
    rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hn_pos)]
    linarith
  exact hmul

/-- Large-`n` guard predicate for Blais–Tan `Theorem 1`: ensures
`log_{2/ε}(n / (ln(4/ε) · log_{2/ε}(n))) ≥ 2`, so `bt13D n ε ≥ 1` (`[BT13-E1]`). -/
noncomputable def bt13LargeNGuard (n : ℕ) (ε : ℝ) : Prop :=
  (2 : ℝ) ≤ Real.logb (2 / ε) ((n : ℝ) / (Real.log (4 / ε) * Real.logb (2 / ε) (n : ℝ)))

/-- The large-`n` guard implies `1 ≤ bt13D n ε`. -/
theorem bt13D_pos_of_guard {n : ℕ} {ε : ℝ} (h : bt13LargeNGuard n ε) : 1 ≤ bt13D n ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ((1 : ℕ) : ℝ) ≤ bt13DReal n ε := by
    unfold bt13DReal
    rw [Nat.cast_one, Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log zero_lt_two h
  exact Nat.le_floor h1

/-- **Repaired `Theorem 1` under the Large-`n` Guard (`bt13LargeNGuard`, `[BT13-E1]`):**
Whenever `0 < ε ≤ 1 / 2`, `10 / n ≤ ε`, and `bt13LargeNGuard n ε` (hence `1 ≤ bt13D n ε`), every
`f : (Fin n → Bool) → Bool` is `ε`-approximated by a DNF of width `≤ n - bt13D n ε` and size
`≤ 4 * ln(4 / ε) * 2 ^ (n - bt13D n ε)`. -/
theorem thm_1_universal_dnf_size_repaired {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (h10 : 10 / (n : ℝ) ≤ ε)
    (hGuard : bt13LargeNGuard n ε) (f : (Fin n → Bool) → Bool) :
    ∃ F : DNF n, F.hasWidth (n - bt13D n ε) ∧
      (F.length : ℝ) ≤ 4 * Real.log (4 / ε) * (2 : ℝ) ^ (n - bt13D n ε) ∧
      EpsApprox ε f F.eval := by
  have hd_guard : 1 ≤ bt13D n ε := bt13D_pos_of_guard hGuard
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz
    simp [bt13D, bt13DReal] at hd_guard
  have hn20 : 20 ≤ n := by
    have hn_r : (10 : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mp h10
    have hn_r2 : (20 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hn_r2
  let d := bt13D n ε
  let B : ℝ := 2 / ε
  let L : ℝ := Real.log (4 / ε)
  let u : ℝ := Real.logb B (n : ℝ)
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp only [B]
    rw [le_div_iff₀ hε0]
    linarith
  have hB_gt1 : 1 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
  have hlogB_gt1 : 1 < Real.log B := by
    have h4 : Real.exp 1 < B := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hB4
    simpa using Real.log_lt_log (Real.exp_pos 1) h4
  have hBn : B < (n : ℝ) := by
    have hn_r : (10 : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mp h10
    have hB_le : B ≤ (n : ℝ) / 5 := by
      dsimp only [B]
      rw [div_le_div_iff₀ hε0 (by norm_num)]
      linarith
    have hn5 : (n : ℝ) / 5 < (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      linarith
    exact lt_of_le_of_lt hB_le hn5
  have hu_gt1 : 1 < u := by
    dsimp only [u, Real.logb]
    rw [one_lt_div hlogB_pos]
    exact Real.log_lt_log (by linarith) hBn
  have hu_lt_n : u < (n : ℝ) := by
    dsimp only [u, Real.logb]
    calc Real.log (n : ℝ) / Real.log B < Real.log (n : ℝ) / 1 :=
          div_lt_div_of_pos_left (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
            zero_lt_one hlogB_gt1
      _ = Real.log (n : ℝ) := div_one _
      _ < (n : ℝ) := log_lt_self_real (Nat.cast_pos.mpr hn_pos)
  have hL_gt1 : 1 < L := one_lt_log_four_div hε0 hε1
  have hLu_gt1 : 1 < L * u := one_lt_mul_of_lt_of_le hL_gt1 hu_gt1.le
  have h_inner_pos : 0 < (n : ℝ) / (L * u) := by positivity
  have hlogB_in_ge2 : (2 : ℝ) ≤ Real.logb B ((n : ℝ) / (L * u)) := hGuard
  have hlogB_in_pos : 0 < Real.logb B ((n : ℝ) / (L * u)) := by linarith
  have hd_le_real : (d : ℝ) ≤ bt13DReal n ε := Nat.floor_le (by
    unfold bt13DReal
    exact Real.logb_nonneg one_lt_two (by linarith))
  have h2d_le_logB : ((2 ^ d : ℕ) : ℝ) ≤ Real.logb B ((n : ℝ) / (L * u)) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp : Real.logb 2 ((2 ^ d : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb B ((n : ℝ) / (L * u))) := by
      have h1 : Real.logb 2 ((2 ^ d : ℕ) : ℝ) = (d : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb, Real.log_pow, mul_div_assoc,
          div_self hlog2_pos.ne', mul_one]
      rw [h1]
      exact hd_le_real
    rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right hlog2_pos] at hexp
    exact (Real.log_le_log_iff (by positivity) hlogB_in_pos).mp hexp
  have hBpow_le : B ^ (2 ^ d) ≤ (n : ℝ) / (L * u) := by
    have h1 : ((2 ^ d : ℕ) : ℝ) * Real.log B ≤ Real.log ((n : ℝ) / (L * u)) :=
      (le_div_iff₀ hlogB_pos).mp h2d_le_logB
    have hexp := Real.exp_le_exp.mpr h1
    rw [← Real.log_pow, Real.exp_log (by positivity), Real.exp_log h_inner_pos] at hexp
    exact hexp
  have h2d_lt_u : ((2 ^ d : ℕ) : ℝ) < u := by
    have hdiv_lt : (n : ℝ) / (L * u) < (n : ℝ) := div_lt_self (by positivity) hLu_gt1
    have hlog_lt : Real.logb B ((n : ℝ) / (L * u)) < u := by
      dsimp only [u, Real.logb]
      exact div_lt_div_of_pos_right (Real.log_lt_log h_inner_pos hdiv_lt) hlogB_pos
    exact lt_of_le_of_lt h2d_le_logB hlog_lt
  have h2d_le_n : 2 * d ≤ n := by
    have h1 : 2 * d ≤ 2 ^ d := two_mul_le_two_pow_of_one_le hd_guard
    have h2 : (2 * (d : ℝ)) < (n : ℝ) := by
      have h1r : (2 * (d : ℝ)) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    exact_mod_cast h2.le
  have hLarge : Real.log (4 / ε) < (ε / 2) ^ (2 ^ d) * ((n / d : ℕ) : ℝ) := by
    have heps_pow : L * u / (n : ℝ) ≤ (ε / 2) ^ (2 ^ d) := by
      have hB_inv : (B ^ (2 ^ d))⁻¹ = (ε / 2) ^ (2 ^ d) := by
        dsimp only [B]
        rw [← inv_pow, inv_div]
      rw [← hB_inv]
      have hpos_rhs : 0 < (n : ℝ) / (L * u) := h_inner_pos
      have hinv := (inv_le_inv₀ hpos_rhs (pow_pos (by linarith) (2 ^ d))).mpr hBpow_le
      rwa [inv_div] at hinv
    have hn_div_gt : (n : ℝ) / u < ((n / d : ℕ) : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_guard
      have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
      have h_nat_lt_n : n < (n / d + 1) * d := by
        have hm := Nat.mod_lt n hd_guard
        have hdm := Nat.div_add_mod n d
        nlinarith
      have h_nat_lt : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
        exact_mod_cast h_nat_lt_n
      have h_sub : (n : ℝ) / (d : ℝ) - 1 < ((n / d : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hd_pos).mpr h_nat_lt
        linarith
      have h_2d_lt_u : 2 * (d : ℝ) < u := by
        have h1r : (2 * (d : ℝ)) ≤ ((2 ^ d : ℕ) : ℝ) := by
          exact_mod_cast two_mul_le_two_pow_of_one_le hd_guard
        linarith
      have h_div_cmp : 2 * ((n : ℝ) / u) < (n : ℝ) / (d : ℝ) := by
        rw [mul_div_assoc', div_lt_div_iff₀ hu_pos hd_pos]
        nlinarith [show (0 : ℝ) < (n : ℝ) from by positivity]
      have h_one_lt : (1 : ℝ) < (n : ℝ) / u := (one_lt_div hu_pos).mpr hu_lt_n
      linarith
    calc Real.log (4 / ε) = (L * u / (n : ℝ)) * ((n : ℝ) / u) := by
          have hu_ne : u ≠ 0 := (lt_trans zero_lt_one hu_gt1).ne'
          have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
          dsimp only [L]
          field_simp [hu_ne, hn_ne]
      _ < (ε / 2) ^ (2 ^ d) * ((n / d : ℕ) : ℝ) := by
          have hlu_pos : 0 < L * u / (n : ℝ) := by positivity
          have hm_pos : 0 < ((n / d : ℕ) : ℝ) := by
            have : 1 ≤ n / d := Nat.div_pos (by omega) hd_guard
            exact Nat.cast_pos.mpr this
          exact mul_lt_mul' heps_pow hn_div_gt (by positivity) (lt_of_lt_of_le hlu_pos heps_pow)
  have hChern : Real.exp (-ε ^ 2 * (2 : ℝ) ^ n / 6) < 1 / 4 := by
    have hgt := ten_div_sq_two_pow_gt hn20
    have h6 : 6 * Real.log 4 < (10 / (n : ℝ)) ^ 2 * (2 : ℝ) ^ n :=
      (one_lt_div (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).mp hgt
    have heps2 : (10 / (n : ℝ)) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) h10 2
    have h6e : 6 * Real.log 4 < ε ^ 2 * (2 : ℝ) ^ n := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc 6 * Real.log 4 < (10 / (n : ℝ)) ^ 2 * (2 : ℝ) ^ n := h6
        _ ≤ ε ^ 2 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right heps2 h2n_pos.le
    have harg : -ε ^ 2 * (2 : ℝ) ^ n / 6 < -Real.log 4 := by linarith
    calc Real.exp (-ε ^ 2 * (2 : ℝ) ^ n / 6)
        < Real.exp (-Real.log 4) := Real.exp_lt_exp.mpr harg
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  exact thm_1_universal_dnf_size_of_params hε0 hε1 hd_guard h2d_le_n hLarge hChern f

/-- **Existential Large-`n` `Theorem 1` (`[BT13-E1]`):**
For every `0 < ε ≤ 1 / 2`, there exists a threshold `N₀` such that for all `n ≥ N₀` and every
`f : (Fin n → Bool) → Bool`, `1 ≤ bt13D n ε` and `f` is `ε`-approximated by a DNF of width
`≤ n - bt13D n ε` and size `≤ 4 * ln(4 / ε) * 2 ^ (n - bt13D n ε)`. -/
theorem thm_1_universal_dnf_size_exists_N0 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 ≤ bt13D n ε ∧
      ∀ f : (Fin n → Bool) → Bool,
        ∃ F : DNF n, F.hasWidth (n - bt13D n ε) ∧
          (F.length : ℝ) ≤ 4 * Real.log (4 / ε) * (2 : ℝ) ^ (n - bt13D n ε) ∧
          EpsApprox ε f F.eval := by
  let B : ℝ := 2 / ε
  let L : ℝ := Real.log (4 / ε)
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp only [B]
    rw [le_div_iff₀ hε0]
    linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hL_pos : 0 < L := lt_trans zero_lt_one (one_lt_log_four_div hε0 hε1)
  let M : ℕ := Nat.ceil (10 / ε) + 1
  let K : ℕ := Nat.ceil (2 * B ^ 2 * L / Real.log B) + 1
  refine ⟨M + K ^ 2 + 2, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have h10 : 10 / (n : ℝ) ≤ ε := by
    have hM : 10 / ε ≤ (n : ℝ) := by
      have h1 : 10 / ε ≤ (Nat.ceil (10 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (10 / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (10 / ε) ≤ n)
      exact h1.trans h2
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    rw [div_le_iff₀ hε0] at hM
    linarith
  have hGuard : bt13LargeNGuard n ε := by
    unfold bt13LargeNGuard
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_r
    have hlog_sqrt : Real.log (n : ℝ) < 2 * Real.sqrt (n : ℝ) := by
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_r.le
      have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]
        ring
      have h2 : Real.log (Real.sqrt (n : ℝ)) < Real.sqrt (n : ℝ) := log_lt_self_real hsqrt_pos
      linarith
    have hu_pos : 0 < Real.logb B (n : ℝ) := by
      rw [Real.logb]
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlogB_pos
    have hu_bound : Real.logb B (n : ℝ) < 2 * Real.sqrt (n : ℝ) / Real.log B := by
      rw [Real.logb]
      exact div_lt_div_of_pos_right hlog_sqrt hlogB_pos
    have hK_le : 2 * B ^ 2 * L / Real.log B ≤ Real.sqrt (n : ℝ) := by
      have h1 : 2 * B ^ 2 * L / Real.log B ≤ (K : ℝ) := by
        have hc := Nat.le_ceil (2 * B ^ 2 * L / Real.log B)
        have : (Nat.ceil (2 * B ^ 2 * L / Real.log B) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (2 * B ^ 2 * L / Real.log B) ≤ K)
        exact hc.trans this
      have h2 : (K : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt' (by positivity)]
        exact_mod_cast (by omega : K ^ 2 ≤ n)
      exact h1.trans h2
    have hB2_le : B ^ 2 ≤ (n : ℝ) / (L * Real.logb B (n : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hL_pos hu_pos)]
      have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_r.le
      calc B ^ 2 * (L * Real.logb B (n : ℝ))
          ≤ B ^ 2 * (L * (2 * Real.sqrt (n : ℝ) / Real.log B)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_bound.le hL_pos.le) (sq_nonneg _)
        _ = (2 * B ^ 2 * L / Real.log B) * Real.sqrt (n : ℝ) := by ring
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hK_le hsqrt_pos.le
        _ = (n : ℝ) := hsqrt_sq
    have hlog_ge : (2 : ℝ) * Real.log B ≤ Real.log ((n : ℝ) / (L * Real.logb B (n : ℝ))) := by
      have h1 : Real.log (B ^ 2) ≤ Real.log ((n : ℝ) / (L * Real.logb B (n : ℝ))) :=
        Real.log_le_log (pow_pos (by linarith) 2) hB2_le
      rwa [Real.log_pow] at h1
    change (2 : ℝ) ≤ Real.logb B ((n : ℝ) / (L * Real.logb B (n : ℝ)))
    rw [Real.logb, le_div_iff₀ hlogB_pos]
    exact hlog_ge
  exact ⟨bt13D_pos_of_guard hGuard, thm_1_universal_dnf_size_repaired hε0 hε1 h10 hGuard⟩

/-- **Falsification & Repair Sanity Witness (`[BT13-E1]`):**
At `n = 1000, ε = 1/4, d = 1`, the published `q = ε / 2 = 1/8` overshoots `2 ln 16 < 111 / 20`
(`1000 * (1/8)^2 = 125/8 > 111/20`), while the repaired `bt13Q 1000 1 (1/4)` satisfies
`1000 * (bt13Q 1000 1 (1/4))^2 ≤ 2 ln 16`. -/
theorem thm_1_n1000_eps_quarter_repair :
    ((1000 / 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) / 2) ^ (2 ^ 1) = 125 / 8 ∧
    2 * Real.log (4 / (1 / 4 : ℝ)) < 111 / 20 ∧
    ((1000 / 1 : ℕ) : ℝ) * (bt13Q 1000 1 (1 / 4)) ^ (2 ^ 1) ≤ 2 * Real.log (4 / (1 / 4 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have h16 : (4 / (1 / 4 : ℝ)) = 2 ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    have hlt := Real.log_two_lt_d9
    norm_num at hlt ⊢
    linarith
  · have hbase_pos : 0 < 2 * ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 4 : ℝ)) / ((1000 : ℕ) : ℝ) := by
      have : 0 < Real.log (4 / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
      positivity
    have hq_pos : 0 < bt13Q 1000 1 (1 / 4) :=
      lt_min (by norm_num) (Real.rpow_pos_of_pos hbase_pos (((2 ^ 1 : ℕ) : ℝ)⁻¹))
    have hle : bt13Q 1000 1 (1 / 4) ≤
        (2 * ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 4 : ℝ)) / ((1000 : ℕ) : ℝ)) ^ (((2 ^ 1 : ℕ) : ℝ)⁻¹) :=
      min_le_right _ _
    have hpow : (bt13Q 1000 1 (1 / 4)) ^ (2 ^ 1) ≤
        2 * ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 4 : ℝ)) / ((1000 : ℕ) : ℝ) := by
      calc (bt13Q 1000 1 (1 / 4)) ^ (2 ^ 1)
          ≤ ((2 * ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 4 : ℝ)) /
              ((1000 : ℕ) : ℝ)) ^ (((2 ^ 1 : ℕ) : ℝ)⁻¹)) ^ (2 ^ 1) :=
            pow_le_pow_left₀ hq_pos.le hle _
        _ = 2 * ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 4 : ℝ)) / ((1000 : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
              inv_mul_cancel₀ (by norm_num), Real.rpow_one]
    calc ((1000 / 1 : ℕ) : ℝ) * (bt13Q 1000 1 (1 / 4)) ^ (2 ^ 1)
        ≤ 1000 * (2 * ((1 : ℕ) : ℝ) * Real.log (4 / (1 / 4 : ℝ)) / ((1000 : ℕ) : ℝ)) := by
          norm_num at hpow ⊢; linarith
      _ = 2 * Real.log (4 / (1 / 4 : ℝ)) := by norm_num; ring

end RepairedTheorem1

end PNP.BT13SpecialSubcubeDNFApproxCore
