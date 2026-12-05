/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook78HoareSoundnessAndWPCore
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook (1978) Sharpness, Undecidability Without Oracle, and Verified Concrete Derivations

This module completes the core mathematical results of Stephen A. Cook, *"Soundness and
Completeness of an Axiom System for Program Verification"* (*SIAM Journal on Computing*
7(1):70–90, February 1978, `doi:10.1137/0207005`) and Wand (1978) by proving both sharpness
obstructions and constructing concrete kernel-verified Hoare derivations:

1. **Flagship Theorem 3A — Failure of Completeness Without Expressiveness (Wand 1978 / Cook 1978):**
   - Defines the quantifier-free arithmetic assertion language `ℒ_QF := Set.range bAssn` and
     proves `qf_isAssertionLang : IsAssertionLang ℒ_QF` and `qf_subset_fo : ℒ_QF ⊆ ℒ_FO`.
   - Proves via self-contained univariate integer polynomial leading-term dominance that every
     `AExpr` evaluated on `rayState n` is eventually polynomial and every `BExpr` is eventually
     constant (`bEval_rayState_eventually_const`).
   - Exhibits the concrete parity-halving program `parityProg` (`y := 0; while 2 ≤ x do x := x - 2`)
     with `parityPre, parityPost ∈ ℒ_QF` satisfying `ValidTriple parityPre parityProg parityPost`
     and `HoareProvable ℒ_FO parityPre parityProg parityPost`, yet
     `¬ HoareProvable ℒ_QF parityPre parityProg parityPost`
     (`cook78_incompleteness_without_expressiveness`) and `¬ IsExpressive ℒ_QF`
     (`qf_not_expressive`).
2. **Flagship Theorem 3B — Turing Completeness of `While`, Undecidability, and No Effective
   Complete Hoare Logic Without Oracle `Th(ℕ)`:**
   - Compiles every `Nat.Partrec.Code` into a concrete `While` program
     `compileCode c inVar outVar base` and proves exact simulation (`compileCode_spec`),
     yielding `validTriple_compileCode_false_iff`:
     `ValidTriple (initInputAssn n) (compileCode c 0 1 2) falseAssn ↔ ¬ (c.eval n).Dom`.
   - Proves by direct diagonalization that true partial-correctness triples are neither
     semidecidable (`cook78_nonhalting_not_partrec_dom`) nor decidable
     (`cook78_validTriple_undecidable`), and that no computable proof-checker can be sound and
     complete for partial correctness without an oracle like `Th(ℕ)`
     (`cook78_no_effective_complete_hoare`).
3. **Kernel-Verified Concrete Hoare Derivations:**
   - Explicit `HoareProvable` and `HoareTotalProvable` derivations for multiplication by repeated
     addition (`mulByAddProg`), Euclidean division (`divModProg`), and Euclidean GCD (`gcdProg`,
     proving first-order definability of `Nat.gcd` in `ℒ_FO`), paired with kernel-evaluated
     `evalFuel` witnesses verified by `rfl`.
-/

namespace PNP.Cook78RelativeCompletenessTheorem

open PNP.Cook78WhileSemanticsCore
open PNP.Cook78HoareSoundnessAndWPCore

/-! ## Section 1: Quantifier-Free Arithmetic `ℒ_QF` and Polynomial Eventual Constancy -/

/-- The quantifier-free arithmetic assertion language `ℒ_QF` consisting of all Boolean-expression
assertions `bAssn b`. -/
def ℒ_QF : Set Assertion := Set.range bAssn

/-- `ℒ_QF` is a full assertion language (`IsAssertionLang ℒ_QF`), closed under all Boolean
connectives, all guards `bAssn`, and all assignment substitutions `substAssn`. -/
theorem qf_isAssertionLang : IsAssertionLang ℒ_QF where
  mem_true := ⟨.tt, by funext s; simp [bAssn, trueAssn]⟩
  mem_false := ⟨.ff, by funext s; simp [bAssn, falseAssn]⟩
  mem_bAssn := fun b => ⟨b, rfl⟩
  mem_not := fun ⟨b, hb⟩ => ⟨.not b, by
    subst hb; funext s; simp [bAssn, notAssn]⟩
  mem_and := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ => ⟨.and b₁ b₂, by
    subst h₁; subst h₂; funext s; simp [bAssn, andAssn]⟩
  mem_or := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ => ⟨.or b₁ b₂, by
    subst h₁; subst h₂; funext s; simp [bAssn, orAssn]⟩
  mem_subst := fun ⟨b, hb⟩ x a => ⟨bSubst x a b, by
    subst hb; funext s; simp [bAssn, substAssn, bEval_bSubst]⟩

/-- Quantifier-free arithmetic is a sublanguage of first-order arithmetic `ℒ_FO`. -/
theorem qf_subset_fo : ℒ_QF ⊆ ℒ_FO := by
  rintro P ⟨b, rfl⟩
  exact fo_mem_bAssn b

/-- Univariate integer polynomial represented as a coefficient list `[a₀, a₁, ..., a_d]`
representing `a₀ + a₁ x + ... + a_d x^d`. -/
abbrev IntPoly : Type := List ℤ

/-- Horner evaluation of an integer polynomial `p` at `x : ℤ`. -/
def evalPoly : IntPoly → ℤ → ℤ
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Pointwise addition of integer polynomials. -/
def polyAdd : IntPoly → IntPoly → IntPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Negation of an integer polynomial. -/
def polyNeg (p : IntPoly) : IntPoly := p.map (- ·)

/-- Subtraction of integer polynomials. -/
def polySub (p q : IntPoly) : IntPoly := polyAdd p (polyNeg q)

/-- Multiplication of integer polynomials. -/
def polyMul : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | a :: p, q => polyAdd (q.map (a * ·)) (0 :: polyMul p q)

/-- Strip trailing zero coefficients from an integer polynomial. -/
def trimPoly : IntPoly → IntPoly
  | [] => []
  | a :: p =>
    match trimPoly p with
    | [] => if a = 0 then [] else [a]
    | q => a :: q

/-- Evaluation of `polyAdd`. -/
theorem evalPoly_add (p q : IntPoly) (x : ℤ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b q =>
      simp only [polyAdd, evalPoly, ih q]
      ring

/-- Evaluation of `polyNeg`. -/
theorem evalPoly_neg (p : IntPoly) (x : ℤ) :
    evalPoly (polyNeg p) x = - evalPoly p x := by
  unfold polyNeg
  induction p with
  | nil => simp [evalPoly]
  | cons a p ih =>
    simp only [List.map_cons, evalPoly, ih]
    ring

/-- Evaluation of `polySub`. -/
theorem evalPoly_sub (p q : IntPoly) (x : ℤ) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  rw [polySub, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

/-- Evaluation of scalar-scaled polynomial `q.map (a * ·)`. -/
private theorem evalPoly_scale (a : ℤ) (q : IntPoly) (x : ℤ) :
    evalPoly (q.map (a * ·)) x = a * evalPoly q x := by
  induction q with
  | nil => simp [evalPoly]
  | cons b q ih =>
    simp only [List.map_cons, evalPoly, ih]
    ring

/-- Evaluation of `polyMul`. -/
theorem evalPoly_mul (p q : IntPoly) (x : ℤ) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a p ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih]
    ring

/-- `trimPoly` preserves polynomial evaluation identically. -/
theorem evalPoly_trim (p : IntPoly) (x : ℤ) :
    evalPoly (trimPoly p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trimPoly]
    cases h : trimPoly p with
    | nil =>
      have hp0 : evalPoly p x = 0 := by rw [← ih, h]; rfl
      by_cases ha : a = 0
      · simp [ha, evalPoly, hp0]
      · simp [ha, evalPoly, hp0]
    | cons b q =>
      show a + x * evalPoly (b :: q) x = a + x * evalPoly p x
      rw [← ih, h]

/-- Leading-term dominance for `trimPoly p`: every integer polynomial `p` is eventually
identically zero, eventually strictly positive, or eventually strictly negative on `ℕ`. -/
theorem poly_eventually_sign (p : IntPoly) :
    (∀ n : ℕ, evalPoly p (n : ℤ) = 0) ∨
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < evalPoly p (n : ℤ)) ∨
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → evalPoly p (n : ℤ) < 0) := by
  suffices h : ∀ q : IntPoly,
      (q = [] → ∀ n : ℕ, evalPoly q (n : ℤ) = 0) ∧
      (∀ q', trimPoly q = q' →
        (q' = [] ∨
          (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < evalPoly q' (n : ℤ)) ∨
          (∃ N : ℕ, ∀ n : ℕ, N ≤ n → evalPoly q' (n : ℤ) < 0))) by
    rcases (h p).2 (trimPoly p) rfl with hnil | hpos | hneg
    · left
      intro n
      rw [← evalPoly_trim p (n : ℤ), hnil]
      rfl
    · right; left
      obtain ⟨N, hN⟩ := hpos
      exact ⟨N, fun n hn => by rw [← evalPoly_trim p (n : ℤ)]; exact hN n hn⟩
    · right; right
      obtain ⟨N, hN⟩ := hneg
      exact ⟨N, fun n hn => by rw [← evalPoly_trim p (n : ℤ)]; exact hN n hn⟩
  intro q
  refine ⟨fun hq n => by rw [hq]; rfl, ?_⟩
  induction q with
  | nil => intro q' hq'; left; exact hq'.symm
  | cons a rest ih =>
    intro q' hq'
    simp only [trimPoly] at hq'
    cases htr : trimPoly rest with
    | nil =>
      rw [htr] at hq'
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte] at hq'
        left; exact hq'.symm
      · simp only [ha, ↓reduceIte] at hq'
        subst hq'
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · right; right; exact ⟨0, fun n _ => by simp [evalPoly, hlt]⟩
        · right; left; exact ⟨0, fun n _ => by simp [evalPoly, hgt]⟩
    | cons b bs =>
      rw [htr] at hq'
      subst hq'
      rcases ih (b :: bs) htr with hnil | ⟨N, hPos⟩ | ⟨N, hNeg⟩
      · cases hnil
      · right; left
        refine ⟨max N (a.natAbs + 1), fun n hn => ?_⟩
        have h1 : 0 < evalPoly (b :: bs) (n : ℤ) := hPos n (le_trans (le_max_left _ _) hn)
        have h2 : (a.natAbs + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
        have hnInt : (a.natAbs : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast h2
        have haBound : - (a.natAbs : ℤ) ≤ a := by omega
        have hmul : (n : ℤ) * 1 ≤ (n : ℤ) * evalPoly (b :: bs) (n : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
        show 0 < a + (n : ℤ) * evalPoly (b :: bs) (n : ℤ)
        linarith
      · right; right
        refine ⟨max N (a.natAbs + 1), fun n hn => ?_⟩
        have h1 : evalPoly (b :: bs) (n : ℤ) < 0 := hNeg n (le_trans (le_max_left _ _) hn)
        have h2 : (a.natAbs + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
        have hnInt : (a.natAbs : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast h2
        have haBound : a ≤ (a.natAbs : ℤ) := by omega
        have hmul : (n : ℤ) * evalPoly (b :: bs) (n : ℤ) ≤ (n : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg n)
        show a + (n : ℤ) * evalPoly (b :: bs) (n : ℤ) < 0
        linarith

/-- One-parameter ray of stores `rayState n` setting variable `0` to `n` and all others to `0`. -/
def rayState (n : ℕ) : State :=
  fun v => if v = 0 then n else 0

/-- Every `AExpr` evaluated along `rayState n` is eventually equal to an integer polynomial. -/
theorem aEval_rayState_eventually_poly (a : AExpr) :
    ∃ (N : ℕ) (p : IntPoly), ∀ n : ℕ, N ≤ n → (aEval a (rayState n) : ℤ) = evalPoly p (n : ℤ) := by
  induction a with
  | const c =>
    exact ⟨0, [(c : ℤ)], fun n _ => by simp [evalPoly]⟩
  | var x =>
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, [0, 1], fun n _ => by simp [rayState, evalPoly]⟩
    · exact ⟨0, [], fun n _ => by simp [rayState, hx, evalPoly]⟩
  | add a₁ a₂ ih₁ ih₂ =>
    obtain ⟨N₁, p₁, h₁⟩ := ih₁
    obtain ⟨N₂, p₂, h₂⟩ := ih₂
    refine ⟨max N₁ N₂, polyAdd p₁ p₂, fun n hn => ?_⟩
    simp only [aEval, Nat.cast_add, evalPoly_add]
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]
  | mul a₁ a₂ ih₁ ih₂ =>
    obtain ⟨N₁, p₁, h₁⟩ := ih₁
    obtain ⟨N₂, p₂, h₂⟩ := ih₂
    refine ⟨max N₁ N₂, polyMul p₁ p₂, fun n hn => ?_⟩
    simp only [aEval, Nat.cast_mul, evalPoly_mul]
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]
  | sub a₁ a₂ ih₁ ih₂ =>
    obtain ⟨N₁, p₁, h₁⟩ := ih₁
    obtain ⟨N₂, p₂, h₂⟩ := ih₂
    let d := polySub p₁ p₂
    rcases poly_eventually_sign d with hZero | ⟨N₃, hPos⟩ | ⟨N₃, hNeg⟩
    · refine ⟨max N₁ N₂, [], fun n hn => ?_⟩
      have e1 := h₁ n (le_trans (le_max_left _ _) hn)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn)
      have hd : evalPoly p₁ (n : ℤ) - evalPoly p₂ (n : ℤ) = 0 := by
        simpa [d, evalPoly_sub] using hZero n
      have hle : aEval a₁ (rayState n) ≤ aEval a₂ (rayState n) := by omega
      simp [aEval, evalPoly, Nat.sub_eq_zero_of_le hle]
    · refine ⟨max (max N₁ N₂) N₃, d, fun n hn => ?_⟩
      have hn12 : max N₁ N₂ ≤ n := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hgt : 0 < evalPoly p₁ (n : ℤ) - evalPoly p₂ (n : ℤ) := by
        simpa [d, evalPoly_sub] using hPos n (le_trans (le_max_right _ _) hn)
      have hle : aEval a₂ (rayState n) ≤ aEval a₁ (rayState n) := by omega
      simp only [aEval, Nat.cast_sub hle, d, evalPoly_sub, e1, e2]
    · refine ⟨max (max N₁ N₂) N₃, [], fun n hn => ?_⟩
      have hn12 : max N₁ N₂ ≤ n := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hlt : evalPoly p₁ (n : ℤ) - evalPoly p₂ (n : ℤ) < 0 := by
        simpa [d, evalPoly_sub] using hNeg n (le_trans (le_max_right _ _) hn)
      have hle : aEval a₁ (rayState n) ≤ aEval a₂ (rayState n) := by omega
      simp [aEval, evalPoly, Nat.sub_eq_zero_of_le hle]

/-- Every quantifier-free Boolean expression `b : BExpr` evaluated along `rayState n` is
eventually constant. -/
theorem bEval_rayState_eventually_const (b : BExpr) :
    ∃ (N : ℕ) (val : Bool), ∀ n : ℕ, N ≤ n → bEval b (rayState n) = val := by
  induction b with
  | tt => exact ⟨0, true, fun _ _ => rfl⟩
  | ff => exact ⟨0, false, fun _ _ => rfl⟩
  | eq a₁ a₂ =>
    obtain ⟨N₁, p₁, h₁⟩ := aEval_rayState_eventually_poly a₁
    obtain ⟨N₂, p₂, h₂⟩ := aEval_rayState_eventually_poly a₂
    rcases poly_eventually_sign (polySub p₁ p₂) with hZero | ⟨N₃, hPos⟩ | ⟨N₃, hNeg⟩
    · refine ⟨max N₁ N₂, true, fun n hn => ?_⟩
      have e1 := h₁ n (le_trans (le_max_left _ _) hn)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn)
      have hd := hZero n; rw [evalPoly_sub] at hd
      simp [bEval]; omega
    · refine ⟨max (max N₁ N₂) N₃, false, fun n hn => ?_⟩
      have hn12 := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hd := hPos n (le_trans (le_max_right _ _) hn); rw [evalPoly_sub] at hd
      simp [bEval]; omega
    · refine ⟨max (max N₁ N₂) N₃, false, fun n hn => ?_⟩
      have hn12 := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hd := hNeg n (le_trans (le_max_right _ _) hn); rw [evalPoly_sub] at hd
      simp [bEval]; omega
  | le a₁ a₂ =>
    obtain ⟨N₁, p₁, h₁⟩ := aEval_rayState_eventually_poly a₁
    obtain ⟨N₂, p₂, h₂⟩ := aEval_rayState_eventually_poly a₂
    rcases poly_eventually_sign (polySub p₂ p₁) with hZero | ⟨N₃, hPos⟩ | ⟨N₃, hNeg⟩
    · refine ⟨max N₁ N₂, true, fun n hn => ?_⟩
      have e1 := h₁ n (le_trans (le_max_left _ _) hn)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn)
      have hd := hZero n; rw [evalPoly_sub] at hd
      simp [bEval]; omega
    · refine ⟨max (max N₁ N₂) N₃, true, fun n hn => ?_⟩
      have hn12 := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hd := hPos n (le_trans (le_max_right _ _) hn); rw [evalPoly_sub] at hd
      simp [bEval]; omega
    · refine ⟨max (max N₁ N₂) N₃, false, fun n hn => ?_⟩
      have hn12 := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hd := hNeg n (le_trans (le_max_right _ _) hn); rw [evalPoly_sub] at hd
      simp [bEval]; omega
  | lt a₁ a₂ =>
    obtain ⟨N₁, p₁, h₁⟩ := aEval_rayState_eventually_poly a₁
    obtain ⟨N₂, p₂, h₂⟩ := aEval_rayState_eventually_poly a₂
    rcases poly_eventually_sign (polySub p₂ p₁) with hZero | ⟨N₃, hPos⟩ | ⟨N₃, hNeg⟩
    · refine ⟨max N₁ N₂, false, fun n hn => ?_⟩
      have e1 := h₁ n (le_trans (le_max_left _ _) hn)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn)
      have hd := hZero n; rw [evalPoly_sub] at hd
      simp [bEval]; omega
    · refine ⟨max (max N₁ N₂) N₃, true, fun n hn => ?_⟩
      have hn12 := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hd := hPos n (le_trans (le_max_right _ _) hn); rw [evalPoly_sub] at hd
      simp [bEval]; omega
    · refine ⟨max (max N₁ N₂) N₃, false, fun n hn => ?_⟩
      have hn12 := le_trans (le_max_left _ _) hn
      have e1 := h₁ n (le_trans (le_max_left _ _) hn12)
      have e2 := h₂ n (le_trans (le_max_right _ _) hn12)
      have hd := hNeg n (le_trans (le_max_right _ _) hn); rw [evalPoly_sub] at hd
      simp [bEval]; omega
  | not b ih =>
    obtain ⟨N, val, h⟩ := ih
    exact ⟨N, !val, fun n hn => by simp [bEval, h n hn]⟩
  | and b₁ b₂ ih₁ ih₂ =>
    obtain ⟨N₁, v₁, h₁⟩ := ih₁
    obtain ⟨N₂, v₂, h₂⟩ := ih₂
    exact ⟨max N₁ N₂, v₁ && v₂, fun n hn => by
      simp [bEval, h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]⟩
  | or b₁ b₂ ih₁ ih₂ =>
    obtain ⟨N₁, v₁, h₁⟩ := ih₁
    obtain ⟨N₂, v₂, h₂⟩ := ih₂
    exact ⟨max N₁ N₂, v₁ || v₂, fun n hn => by
      simp [bEval, h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]⟩

/-! ## Section 2: Flagship Theorem 3A — Failure of Completeness Without Expressiveness -/

/-- Parity loop `while (2 ≤ x₀) do x₀ := x₀ - 2`. -/
def parityLoop : Stmt :=
  .whileLoop (.le (.const 2) (.var 0)) (.assign 0 (.sub (.var 0) (.const 2)))

/-- Concrete two-statement program `x₁ := 0; while (2 ≤ x₀) do x₀ := x₀ - 2` separating
`ℒ_QF` from `ℒ_FO`. -/
def parityProg : Stmt :=
  .seq (.assign 1 (.const 0)) parityLoop

/-- Quantifier-free precondition `x₀ = 2 * x₁` (witnesses evenness of `x₀` via `x₁`). -/
def parityPre : Assertion :=
  bAssn (.eq (.var 0) (.mul (.const 2) (.var 1)))

/-- Quantifier-free postcondition `x₀ = 0`. -/
def parityPost : Assertion :=
  bAssn (.eq (.var 0) (.const 0))

/-- Exact operational behavior of `parityLoop`: reduces `x₀` to `x₀ % 2`. -/
theorem parityLoop_bigStep_mod2 (s : State) :
    BigStep parityLoop s (s.update 0 (s 0 % 2)) := by
  have hgen : ∀ n s, s 0 = n → BigStep parityLoop s (s.update 0 (n % 2)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs
      by_cases hle : 2 ≤ n
      · have hb : bEval (.le (.const 2) (.var 0)) s = true := by simp [bEval, hs, hle]
        have hBody : BigStep (.assign 0 (.sub (.var 0) (.const 2))) s (s.update 0 (n - 2)) := by
          have := BigStep.assign 0 (.sub (.var 0) (.const 2)) s
          simp only [aEval, hs] at this
          exact this
        have hRest := ih (n - 2) (by omega) (s.update 0 (n - 2)) (by simp)
        rw [State.update_overwrite] at hRest
        have hmod : (n - 2) % 2 = n % 2 := by omega
        rw [hmod] at hRest
        exact .whileTrue hb hBody hRest
      · have hb : bEval (.le (.const 2) (.var 0)) s = false := by simp [bEval, hs, hle]
        have hmod : n % 2 = n := Nat.mod_eq_of_lt (by omega)
        rw [hmod, ← hs, State.update_same]
        exact .whileFalse hb
  exact hgen (s 0) s rfl

/-- The Hoare triple `{x₀ = 2 * x₁} parityProg {x₀ = 0}` is semantically valid. -/
theorem parityProg_valid : ValidTriple parityPre parityProg parityPost := by
  intro s t hP hStep
  have hs0 : s 0 = 2 * s 1 := of_decide_eq_true hP
  cases hStep with
  | seq h1 h2 =>
    cases h1
    have hDet := bigStep_deterministic h2 (parityLoop_bigStep_mod2 (s.update 1 0))
    subst hDet
    simp only [parityPost, bAssn, bEval, aEval, State.update_eq, decide_eq_true_eq]
    have hne : (0 : ℕ) ≠ 1 := by decide
    rw [State.update_ne s hne 0, hs0]
    omega

/-- In expressive first-order arithmetic `ℒ_FO`, `{parityPre} parityProg {parityPost}` is
provable by Cook's Relative Completeness Theorem. -/
theorem parityProg_provable_fo : HoareProvable ℒ_FO parityPre parityProg parityPost :=
  (cook78_fo_arithmetic_complete (fo_mem_bAssn _) (fo_mem_bAssn _)).mpr parityProg_valid

/-- **Flagship Theorem 3A (Incompleteness Without Expressiveness, Cook 1978 / Wand 1978):**
Even though `ℒ_QF` is a full `IsAssertionLang` containing both `parityPre` and `parityPost` and
`ValidTriple parityPre parityProg parityPost` holds, the triple is **not** derivable in
`HoareProvable ℒ_QF`. -/
theorem cook78_incompleteness_without_expressiveness :
    ¬ HoareProvable ℒ_QF parityPre parityProg parityPost := by
  intro hDer
  obtain ⟨R, hRmem, hDer₁, hDer₂⟩ := hoareProvable_seq_inv hDer
  obtain ⟨b, rfl⟩ := hRmem
  have hVal₁ : ValidTriple parityPre (.assign 1 (.const 0)) (bAssn b) :=
    cook78_hoare_sound hDer₁
  have hVal₂ : ValidTriple (bAssn b) parityLoop parityPost :=
    cook78_hoare_sound hDer₂
  have hEven : ∀ k : ℕ, bEval b (rayState (2 * k)) = true := by
    intro k
    let sInit : State := (rayState (2 * k)).update 1 k
    have hPre : parityPre sInit := by
      simp [parityPre, bAssn, bEval, sInit, rayState]
    have hUpd : sInit.update 1 0 = rayState (2 * k) := by
      funext v
      by_cases hv1 : v = 1
      · subst hv1; simp [sInit, rayState]
      · simp [sInit, State.update_ne, hv1]
    have hStep : BigStep (.assign 1 (.const 0)) sInit (rayState (2 * k)) := by
      have := BigStep.assign 1 (.const 0) sInit
      simp only [aEval, hUpd] at this
      exact this
    exact hVal₁ sInit (rayState (2 * k)) hPre hStep
  have hOdd : ∀ k : ℕ, bEval b (rayState (2 * k + 1)) = false := by
    intro k
    by_contra hne
    have hT : bAssn b (rayState (2 * k + 1)) := by
      cases hb : bEval b (rayState (2 * k + 1))
      · exact absurd hb hne
      · exact hb
    have hPost := hVal₂ _ _ hT (parityLoop_bigStep_mod2 (rayState (2 * k + 1)))
    simp only [parityPost, bAssn, bEval, aEval, State.update_eq, rayState, ↓reduceIte,
      decide_eq_true_eq] at hPost
    omega
  obtain ⟨N, val, hConst⟩ := bEval_rayState_eventually_const b
  have h1 : bEval b (rayState (2 * N)) = val := hConst (2 * N) (by omega)
  have h2 : bEval b (rayState (2 * N + 1)) = val := hConst (2 * N + 1) (by omega)
  rw [hEven N] at h1
  rw [hOdd N] at h2
  rw [← h1] at h2
  cases h2

/-- Corollary: Quantifier-free arithmetic `ℒ_QF` fails Cook's expressiveness condition. -/
theorem qf_not_expressive : ¬ IsExpressive ℒ_QF := fun hExp =>
  cook78_incompleteness_without_expressiveness
    (cook78_relative_completeness qf_isAssertionLang hExp ⟨_, rfl⟩ ⟨_, rfl⟩ parityProg_valid)

/-! ## Section 3: Turing Completeness of `While` (`Nat.Partrec.Code` Compilation) -/

/-- `While` gadget computing `Nat.pair (s aVar) (s bVar)` into `outVar`. -/
def pairProg (aVar bVar outVar : Var) : Stmt :=
  .ifElse (.lt (.var aVar) (.var bVar))
    (.assign outVar (.add (.mul (.var bVar) (.var bVar)) (.var aVar)))
    (.assign outVar (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)))

/-- Exact big-step specification of `pairProg`. -/
theorem pairProg_bigStep (aVar bVar outVar : ℕ) (s : State) :
    BigStep (pairProg aVar bVar outVar) s (s.update outVar (Nat.pair (s aVar) (s bVar))) := by
  unfold pairProg Nat.pair
  by_cases hlt : s aVar < s bVar
  · have hb : bEval (.lt (.var aVar) (.var bVar)) s = true := by simp [bEval, hlt]
    simp only [hlt, ↓reduceIte]
    exact BigStep.ifTrue hb (BigStep.assign outVar _ s)
  · have hb : bEval (.lt (.var aVar) (.var bVar)) s = false := by simp [bEval, hlt]
    simp only [hlt, ↓reduceIte]
    exact BigStep.ifFalse hb (BigStep.assign outVar _ s)

/-- `While` gadget computing `Nat.sqrt (s nVar)` into `sVar` (requires `sVar ≠ nVar`). -/
def sqrtProg (nVar sVar : ℕ) : Stmt :=
  .seq (.assign sVar (.const 0))
    (.whileLoop
      (.le (.mul (.add (.var sVar) (.const 1)) (.add (.var sVar) (.const 1))) (.var nVar))
      (.assign sVar (.add (.var sVar) (.const 1))))

/-- Exact big-step specification of `sqrtProg`. -/
theorem sqrtProg_bigStep {nVar sVar : ℕ} (hne : sVar ≠ nVar) (s : State) :
    BigStep (sqrtProg nVar sVar) s (s.update sVar (Nat.sqrt (s nVar))) := by
  let b : BExpr :=
    .le (.mul (.add (.var sVar) (.const 1)) (.add (.var sVar) (.const 1))) (.var nVar)
  let body : Stmt := .assign sVar (.add (.var sVar) (.const 1))
  have hLoop : ∀ d cur (st : State),
      st nVar = s nVar → st sVar = cur → cur + d = Nat.sqrt (s nVar) →
      BigStep (.whileLoop b body) st (st.update sVar (Nat.sqrt (s nVar))) := by
    intro d
    induction d with
    | zero =>
      intro cur st hn hc hsum
      have hcur : cur = Nat.sqrt (s nVar) := by omega
      have hgt : s nVar < (cur + 1) * (cur + 1) := by
        rw [hcur]; exact Nat.lt_succ_sqrt (s nVar)
      have hb : bEval b st = false := by
        simp only [b, bEval, aEval, hn, hc, decide_eq_false_iff_not]
        omega
      rw [← hcur, ← hc, State.update_same]
      exact .whileFalse hb
    | succ d ih =>
      intro cur st hn hc hsum
      have hle : (cur + 1) * (cur + 1) ≤ s nVar := by
        have h1 : cur + 1 ≤ Nat.sqrt (s nVar) := by omega
        exact le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le (s nVar))
      have hb : bEval b st = true := by
        simp only [b, bEval, aEval, hn, hc, decide_eq_true_eq]
        exact hle
      have hStep : BigStep body st (st.update sVar (cur + 1)) := by
        have := BigStep.assign sVar (.add (.var sVar) (.const 1)) st
        simp only [aEval, hc] at this
        exact this
      have hRest := ih (cur + 1) (st.update sVar (cur + 1))
        (by rw [State.update_ne _ hne.symm, hn]) (by simp) (by omega)
      rw [State.update_overwrite] at hRest
      exact .whileTrue hb hStep hRest
  have h1 : BigStep (.assign sVar (.const 0)) s (s.update sVar 0) := .assign sVar (.const 0) s
  have h2 := hLoop (Nat.sqrt (s nVar)) 0 (s.update sVar 0)
    (by rw [State.update_ne _ hne.symm]) (by simp) (Nat.zero_add _)
  rw [State.update_overwrite] at h2
  exact .seq h1 h2

/-- `While` gadget unpairing `s nVar` into `(lVar, rVar)` using scratch registers `tmpS, tmpR`. -/
def unpairProg (nVar lVar rVar tmpS tmpR : ℕ) : Stmt :=
  .seq (sqrtProg nVar tmpS)
    (.seq (.assign tmpR (.sub (.var nVar) (.mul (.var tmpS) (.var tmpS))))
      (.ifElse (.lt (.var tmpR) (.var tmpS))
        (.seq (.assign lVar (.var tmpR)) (.assign rVar (.var tmpS)))
        (.seq (.assign lVar (.var tmpS)) (.assign rVar (.sub (.var tmpR) (.var tmpS))))))

/-- Exact big-step specification of `unpairProg` when its output and scratch registers are
pairwise distinct and distinct from `nVar`. -/
theorem unpairProg_bigStep {nVar lVar rVar tmpS tmpR : ℕ}
    (hSn : tmpS ≠ nVar) (_hRn : tmpR ≠ nVar) (hRS : tmpR ≠ tmpS)
    (hlS : lVar ≠ tmpS) (hlR : lVar ≠ tmpR) (hlr : lVar ≠ rVar) (s : State) :
    ∃ t, BigStep (unpairProg nVar lVar rVar tmpS tmpR) s t ∧
      t lVar = (s nVar).unpair.1 ∧ t rVar = (s nVar).unpair.2 := by
  let q := Nat.sqrt (s nVar)
  let r := s nVar - q * q
  let s1 := s.update tmpS q
  let s2 := s1.update tmpR r
  have h1 : BigStep (sqrtProg nVar tmpS) s s1 := sqrtProg_bigStep hSn s
  have h2 : BigStep (.assign tmpR (.sub (.var nVar) (.mul (.var tmpS) (.var tmpS)))) s1 s2 := by
    have := BigStep.assign tmpR (.sub (.var nVar) (.mul (.var tmpS) (.var tmpS))) s1
    have hn1 : s1 nVar = s nVar := State.update_ne s hSn.symm q
    have hS1 : s1 tmpS = q := State.update_eq s tmpS q
    simp only [aEval, hn1, hS1] at this
    exact this
  have hS2 : s2 tmpS = q := by dsimp only [s2, s1]; rw [State.update_ne _ hRS.symm, State.update_eq]
  have hR2 : s2 tmpR = r := State.update_eq s1 tmpR r
  by_cases hlt : r < q
  · have hb : bEval (.lt (.var tmpR) (.var tmpS)) s2 = true := by
      simp [bEval, hR2, hS2, hlt]
    let s3 := s2.update lVar r
    let s4 := s3.update rVar q
    have h3 : BigStep (.assign lVar (.var tmpR)) s2 s3 := by
      have := BigStep.assign lVar (.var tmpR) s2
      simp only [aEval, hR2] at this; exact this
    have h4 : BigStep (.assign rVar (.var tmpS)) s3 s4 := by
      have hS3 : s3 tmpS = q := by dsimp only [s3]; rw [State.update_ne _ hlS.symm, hS2]
      have := BigStep.assign rVar (.var tmpS) s3
      simp only [aEval, hS3] at this; exact this
    refine ⟨s4, .seq h1 (.seq h2 (.ifTrue hb (.seq h3 h4))), ?_, ?_⟩
    · simp only [s4, s3, State.update_ne _ hlr, State.update_eq, Nat.unpair, q, r, hlt, ↓reduceIte]
    · simp only [s4, State.update_eq, Nat.unpair, q, r, hlt, ↓reduceIte]
  · have hb : bEval (.lt (.var tmpR) (.var tmpS)) s2 = false := by
      simp [bEval, hR2, hS2, hlt]
    let s3 := s2.update lVar q
    let s4 := s3.update rVar (r - q)
    have h3 : BigStep (.assign lVar (.var tmpS)) s2 s3 := by
      have := BigStep.assign lVar (.var tmpS) s2
      simp only [aEval, hS2] at this; exact this
    have h4 : BigStep (.assign rVar (.sub (.var tmpR) (.var tmpS))) s3 s4 := by
      have hS3 : s3 tmpS = q := by dsimp only [s3]; rw [State.update_ne _ hlS.symm, hS2]
      have hR3 : s3 tmpR = r := by dsimp only [s3]; rw [State.update_ne _ hlR.symm, hR2]
      have := BigStep.assign rVar (.sub (.var tmpR) (.var tmpS)) s3
      simp only [aEval, hS3, hR3] at this; exact this
    refine ⟨s4, .seq h1 (.seq h2 (.ifFalse hb (.seq h3 h4))), ?_, ?_⟩
    · simp only [s4, s3, State.update_ne _ hlr, State.update_eq, Nat.unpair, q, r, hlt, ↓reduceIte]
    · simp only [s4, State.update_eq, Nat.unpair, q, r, hlt, ↓reduceIte]

/-- Compiler translating any partial recursive code `c : Nat.Partrec.Code` into a `While`
statement taking input in `inVar`, writing output to `outVar`, and allocating all scratch
registers at indices `≥ base`. -/
def compileCode : Nat.Partrec.Code → ℕ → ℕ → ℕ → Stmt
  | .zero, _, outVar, _ => .assign outVar (.const 0)
  | .succ, inVar, outVar, _ => .assign outVar (.add (.var inVar) (.const 1))
  | .left, inVar, outVar, base => unpairProg inVar outVar base (base + 1) (base + 2)
  | .right, inVar, outVar, base => unpairProg inVar base outVar (base + 1) (base + 2)
  | .pair cf cg, inVar, outVar, base =>
    .seq (compileCode cf inVar base (base + 2))
      (.seq (compileCode cg inVar (base + 1) (base + 2))
        (pairProg base (base + 1) outVar))
  | .comp cf cg, inVar, outVar, base =>
    .seq (compileCode cg inVar base (base + 1))
      (compileCode cf base outVar (base + 1))
  | .prec cf cg, inVar, outVar, base =>
    let vA := base
    let vN := base + 1
    let vY := base + 2
    let vAcc := base + 3
    let vArg := base + 4
    let vTmp1 := base + 5
    let vTmp2 := base + 6
    let sub := base + 7
    .seq (unpairProg inVar vA vN vTmp1 vTmp2)
      (.seq (compileCode cf vA vAcc sub)
        (.seq (.assign vY (.const 0))
          (.seq
            (.whileLoop (.lt (.var vY) (.var vN))
              (.seq (pairProg vY vAcc vTmp1)
                (.seq (pairProg vA vTmp1 vArg)
                  (.seq (compileCode cg vArg vAcc sub)
                    (.assign vY (.add (.var vY) (.const 1)))))))
            (.assign outVar (.var vAcc)))))
  | .rfind' cf, inVar, outVar, base =>
    let vA := base
    let vM := base + 1
    let vDone := base + 2
    let vArg := base + 3
    let vRes := base + 4
    let vTmp1 := base + 5
    let vTmp2 := base + 6
    let sub := base + 7
    .seq (unpairProg inVar vA vM vTmp1 vTmp2)
      (.seq (.assign vDone (.const 0))
        (.seq
          (.whileLoop (.eq (.var vDone) (.const 0))
            (.seq (pairProg vA vM vArg)
              (.seq (compileCode cf vArg vRes sub)
                (.ifElse (.eq (.var vRes) (.const 0))
                  (.assign vDone (.const 1))
                  (.assign vM (.add (.var vM) (.const 1)))))))
          (.assign outVar (.var vM))))

/-- Frame invariant of `compileCode`: every variable written by `compileCode c inVar outVar base`
is either `outVar` or at least `base`. -/
theorem compileCode_assignedVars (c : Nat.Partrec.Code) (inVar outVar base : ℕ) :
    ∀ v : ℕ, v ∈ assignedVars (compileCode c inVar outVar base) → v = outVar ∨ base ≤ v := by
  induction c generalizing inVar outVar base with
  | zero =>
    intro v hv; simp only [compileCode, assignedVars, Finset.mem_singleton] at hv; exact Or.inl hv
  | succ =>
    intro v hv; simp only [compileCode, assignedVars, Finset.mem_singleton] at hv; exact Or.inl hv
  | left =>
    intro v hv
    simp only [compileCode, unpairProg, sqrtProg, assignedVars, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with h | h | ((h | h) | (h | h)) <;> omega
  | right =>
    intro v hv
    simp only [compileCode, unpairProg, sqrtProg, assignedVars, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with h | h | ((h | h) | (h | h)) <;> omega
  | pair cf cg ihf ihg =>
    intro v hv
    simp only [compileCode, pairProg, assignedVars, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with hf | hg | (ho | ho)
    · rcases ihf inVar base (base + 2) v hf with rfl | hge <;> omega
    · rcases ihg inVar (base + 1) (base + 2) v hg with rfl | hge <;> omega
    · exact Or.inl ho
    · exact Or.inl ho
  | comp cf cg ihf ihg =>
    intro v hv
    simp only [compileCode, assignedVars, Finset.mem_union] at hv
    rcases hv with hg | hf
    · rcases ihg inVar base (base + 1) v hg with rfl | hge <;> omega
    · rcases ihf base outVar (base + 1) v hf with rfl | hge
      · exact Or.inl rfl
      · exact Or.inr (by omega)
  | prec cf cg ihf ihg =>
    intro v hv
    simp only [compileCode, unpairProg, sqrtProg, pairProg, assignedVars, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with (h | h | ((h | h) | (h | h))) | hf | h | (((h | h) | (h | h) | hg | h) | ho)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ihf base (base + 3) (base + 7) v hf with rfl | hge <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ihg (base + 4) (base + 3) (base + 7) v hg with rfl | hge <;> omega
    · omega
    · exact Or.inl ho
  | rfind' cf ihf =>
    intro v hv
    simp only [compileCode, unpairProg, sqrtProg, pairProg, assignedVars, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with (h | h | ((h | h) | (h | h))) | h | (((h | h) | hf | (h | h)) | ho)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ihf (base + 3) (base + 4) (base + 7) v hf with rfl | hge <;> omega
    · omega
    · omega
    · exact Or.inl ho

/-- Frame corollary: `compileCode c inVar outVar base` preserves every register `v < base`
distinct from `outVar`. -/
theorem compileCode_frame {c : Nat.Partrec.Code} {inVar outVar base : ℕ} {s t : State}
    (hStep : BigStep (compileCode c inVar outVar base) s t)
    {v : ℕ} (hv1 : v ≠ outVar) (hv2 : v < base) : t v = s v :=
  bigStep_frame hStep v (fun hmem => by
    rcases compileCode_assignedVars c inVar outVar base v hmem with h | h <;> omega)

/-- Recursive evaluation helper matching `Nat.Partrec.Code.prec cf cg`. -/
private def precEval (cf cg : Nat.Partrec.Code) (a : ℕ) : ℕ → Part ℕ
  | 0 => cf.eval a
  | k + 1 => (precEval cf cg a k).bind (fun acc => cg.eval (Nat.pair a (Nat.pair k acc)))

/-- Exact agreement between `precEval cf cg a n` and `(Nat.Partrec.Code.prec cf cg).eval (Nat.pair a n)`. -/
private theorem eval_prec_eq_precEval (cf cg : Nat.Partrec.Code) (a n : ℕ) :
    (Nat.Partrec.Code.prec cf cg).eval (Nat.pair a n) = precEval cf cg a n := by
  induction n with
  | zero => exact Nat.Partrec.Code.eval_prec_zero cf cg a
  | succ k ih =>
    rw [Nat.Partrec.Code.eval_prec_succ, Part.bind_eq_bind, ih]
    rfl

/-- `Nat`-typed wrapper for `State.update_ne` so `omega` sees `ℕ` inequalities directly. -/
private theorem state_upd_ne (s : State) {x y : ℕ} (h : y ≠ x) (v : ℕ) :
    (s.update x v) y = s y :=
  State.update_ne s h v

/-- **Turing Completeness of `While` (`compileCode_spec`):**
For every `Nat.Partrec.Code` `c` and registers `inVar, outVar < base`, `compileCode c inVar outVar base`
terminates from `s` with output `t outVar = y` if and only if `y ∈ c.eval (s inVar)`. -/
theorem compileCode_spec (c : Nat.Partrec.Code) :
    ∀ (inVar outVar base : ℕ), inVar < base → outVar < base → ∀ (s : State),
      (∀ t, BigStep (compileCode c inVar outVar base) s t → t outVar ∈ c.eval (s inVar)) ∧
      (∀ y, y ∈ c.eval (s inVar) → ∃ t, BigStep (compileCode c inVar outVar base) s t ∧ t outVar = y) := by
  induction c with
  | zero =>
    intro inVar outVar base _ _ s
    refine ⟨fun t h => by
              cases h
              show s.update outVar (aEval (.const 0) s) outVar ∈ Part.some 0
              simp only [aEval, State.update_eq]
              exact Part.mem_some 0,
            fun y hy => by
              change y ∈ Part.some 0 at hy
              have h0 : y = 0 := Part.mem_some_iff.mp hy
              exact ⟨s.update outVar 0, .assign outVar (.const 0) s, by simp [h0]⟩⟩
  | succ =>
    intro inVar outVar base _ _ s
    refine ⟨fun t h => by
              cases h
              show s.update outVar (aEval (.add (.var inVar) (.const 1)) s) outVar ∈
                Part.some (s inVar + 1)
              simp only [aEval, State.update_eq]
              exact Part.mem_some _,
            fun y hy => by
              change y ∈ Part.some (s inVar + 1) at hy
              have h1 : y = s inVar + 1 := Part.mem_some_iff.mp hy
              exact ⟨s.update outVar (s inVar + 1), .assign outVar (.add (.var inVar) (.const 1)) s,
                by simp [h1]⟩⟩
  | left =>
    intro inVar outVar base hin hout s
    obtain ⟨t₀, ht₀, hL, _⟩ := unpairProg_bigStep (nVar := inVar) (lVar := outVar)
      (rVar := base) (tmpS := base + 1) (tmpR := base + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s
    refine ⟨fun t h => by
      have heq := bigStep_deterministic h ht₀; subst heq
      rw [hL]; exact Part.mem_some _,
      fun y hy => by
        change y ∈ Part.some (s inVar).unpair.1 at hy
        have hEq : y = (s inVar).unpair.1 := Part.mem_some_iff.mp hy
        exact ⟨t₀, ht₀, hL.trans hEq.symm⟩⟩
  | right =>
    intro inVar outVar base hin hout s
    obtain ⟨t₀, ht₀, _, hR⟩ := unpairProg_bigStep (nVar := inVar) (lVar := base)
      (rVar := outVar) (tmpS := base + 1) (tmpR := base + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s
    refine ⟨fun t h => by
      have heq := bigStep_deterministic h ht₀; subst heq
      rw [hR]; exact Part.mem_some _,
      fun y hy => by
        change y ∈ Part.some (s inVar).unpair.2 at hy
        have hEq : y = (s inVar).unpair.2 := Part.mem_some_iff.mp hy
        exact ⟨t₀, ht₀, hR.trans hEq.symm⟩⟩
  | pair cf cg ihf ihg =>
    intro inVar outVar base hin hout s
    constructor
    · intro t hStep
      cases hStep with
      | seq h1 h23 =>
        cases h23 with
        | seq h2 h3 =>
          rename_i m1 m2
          have h1Mem := (ihf inVar base (base + 2) (by omega) (by omega) s).1 m1 h1
          have hm1In : m1 inVar = s inVar := compileCode_frame h1 (by omega) (by omega)
          have h2Mem := (ihg inVar (base + 1) (base + 2) (by omega) (by omega) m1).1 m2 h2
          rw [hm1In] at h2Mem
          have hm2Base : m2 base = m1 base := compileCode_frame h2 (by omega) (by omega)
          have hDet := bigStep_deterministic h3 (pairProg_bigStep base (base + 1) outVar m2)
          subst hDet
          simp only [State.update_eq, hm2Base, Nat.Partrec.Code.eval, Seq.seq, Functor.map,
            Part.mem_bind_iff, Part.mem_map_iff]
          exact ⟨Nat.pair (m1 base), ⟨m1 base, h1Mem, rfl⟩, m2 (base + 1), h2Mem, rfl⟩
    · intro y hy
      simp only [Nat.Partrec.Code.eval, Seq.seq, Functor.map, Part.mem_bind_iff,
        Part.mem_map_iff] at hy
      obtain ⟨_, ⟨vf, hvf, rfl⟩, vg, hvg, rfl⟩ := hy
      obtain ⟨m1, hm1, hm1v⟩ := (ihf inVar base (base + 2) (by omega) (by omega) s).2 vf hvf
      have hm1In : m1 inVar = s inVar := compileCode_frame hm1 (by omega) (by omega)
      obtain ⟨m2, hm2, hm2v⟩ := (ihg inVar (base + 1) (base + 2) (by omega) (by omega) m1).2 vg (hm1In.symm ▸ hvg)
      have hm2Base : m2 base = vf := (compileCode_frame hm2 (by omega) (by omega)).trans hm1v
      refine ⟨m2.update outVar (Nat.pair (m2 base) (m2 (base + 1))),
        .seq hm1 (.seq hm2 (pairProg_bigStep base (base + 1) outVar m2)), ?_⟩
      simp [hm2Base, hm2v]
  | comp cf cg ihf ihg =>
    intro inVar outVar base hin hout s
    constructor
    · intro t hStep
      cases hStep with
      | seq h1 h2 =>
        rename_i m
        have hgMem := (ihg inVar base (base + 1) (by omega) (by omega) s).1 m h1
        have hfMem := (ihf base outVar (base + 1) (by omega) (by omega) m).1 t h2
        change t outVar ∈ (cg.eval (s inVar)).bind cf.eval
        exact Part.mem_bind_iff.mpr ⟨m base, hgMem, hfMem⟩
    · intro y hy
      change y ∈ (cg.eval (s inVar)).bind cf.eval at hy
      obtain ⟨vg, hvg, hvf⟩ := Part.mem_bind_iff.mp hy
      obtain ⟨m, hm, hmv⟩ := (ihg inVar base (base + 1) (by omega) (by omega) s).2 vg hvg
      obtain ⟨t, ht, htv⟩ := (ihf base outVar (base + 1) (by omega) (by omega) m).2 y (hmv.symm ▸ hvf)
      exact ⟨t, .seq hm ht, htv⟩
  | prec cf cg ihf ihg =>
    intro inVar outVar base hin hout s
    let loopBody : Stmt :=
      .seq (pairProg (base + 2) (base + 3) (base + 5))
        (.seq (pairProg base (base + 5) (base + 4))
          (.seq (compileCode cg (base + 4) (base + 3) (base + 7))
            (.assign (base + 2) (.add (.var (base + 2)) (.const 1)))))
    -- Forward simulation of the `prec` loop
    have hLoopSound : ∀ d st t,
        BigStep (.whileLoop (.lt (.var (base + 2)) (.var (base + 1))) loopBody) st t →
        st (base + 2) + d = st (base + 1) →
        st (base + 3) ∈ precEval cf cg (st base) (st (base + 2)) →
        t (base + 3) ∈ precEval cf cg (st base) (st (base + 1)) := by
      intro d
      induction d with
      | zero =>
        intro st t hW hSum hAcc
        have hEqYN : st (base + 2) = st (base + 1) := by omega
        have hb : bEval (.lt (.var (base + 2)) (.var (base + 1))) st = false := by simp [bEval, hEqYN]
        cases hW with
        | whileFalse _ => exact hEqYN ▸ hAcc
        | whileTrue hb' _ _ => rw [hb] at hb'; cases hb'
      | succ d ih =>
        intro st t hW hSum hAcc
        have hLt : st (base + 2) < st (base + 1) := by omega
        have hb : bEval (.lt (.var (base + 2)) (.var (base + 1))) st = true := by simp [bEval, hLt]
        cases hW with
        | whileFalse hb' => rw [hb] at hb'; cases hb'
        | whileTrue _ hBody hRest =>
          dsimp only [loopBody] at hBody
          cases hBody with
          | @seq _ _ _ m1 _ hP1 h234 =>
            cases h234 with
            | @seq _ _ _ m2 _ hP2 h34 =>
              cases h34 with
              | @seq _ _ _ m3 _ hCg hInc =>
                have hm1 := bigStep_deterministic hP1 (pairProg_bigStep (base + 2) (base + 3) (base + 5) st)
                subst hm1
                have hm2 := bigStep_deterministic hP2 (pairProg_bigStep base (base + 5) (base + 4) _)
                subst hm2
                have hCgMem := (ihg (base + 4) (base + 3) (base + 7) (by omega) (by omega) _).1 m3 hCg
                have hArgEq :
                    ((st.update (base + 5) (Nat.pair (st (base + 2)) (st (base + 3)))).update (base + 4)
                      (Nat.pair ((st.update (base + 5) (Nat.pair (st (base + 2)) (st (base + 3)))) base)
                        ((st.update (base + 5) (Nat.pair (st (base + 2)) (st (base + 3)))) (base + 5)))) (base + 4) =
                    Nat.pair (st base) (Nat.pair (st (base + 2)) (st (base + 3))) := by
                  simp [State.update_eq]
                rw [hArgEq] at hCgMem
                have hm3A : m3 base = st base :=
                  (compileCode_frame hCg (by omega) (by omega)).trans
                    (by rw [state_upd_ne _ (by omega), state_upd_ne _ (by omega)])
                have hm3N : m3 (base + 1) = st (base + 1) :=
                  (compileCode_frame hCg (by omega) (by omega)).trans
                    (by rw [state_upd_ne _ (by omega), state_upd_ne _ (by omega)])
                have hm3Y : m3 (base + 2) = st (base + 2) :=
                  (compileCode_frame hCg (by omega) (by omega)).trans
                    (by rw [state_upd_ne _ (by omega), state_upd_ne _ (by omega)])
                cases hInc
                have hm4A : (m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) base = st base := by
                  rw [state_upd_ne _ (by omega), hm3A]
                have hm4N :
                    (m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) (base + 1) =
                    st (base + 1) := by
                  rw [state_upd_ne _ (by omega), hm3N]
                have hm4Y :
                    (m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) (base + 2) =
                    st (base + 2) + 1 := by
                  simp [aEval, hm3Y]
                have hm4Acc :
                    (m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) (base + 3) =
                    m3 (base + 3) := by
                  rw [state_upd_ne _ (by omega)]
                have hNextAcc : (m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) (base + 3) ∈
                    precEval cf cg
                      ((m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) base)
                      ((m3.update (base + 2) (aEval (.add (.var (base + 2)) (.const 1)) m3)) (base + 2)) := by
                  rw [hm4Acc, hm4A, hm4Y]
                  exact Part.mem_bind_iff.mpr ⟨st (base + 3), hAcc, hCgMem⟩
                have hFin := ih _ t hRest (by omega) hNextAcc
                rwa [hm4A, hm4N] at hFin
    -- Backward simulation of the `prec` loop
    have hLoopComplete : ∀ d st y,
        st (base + 2) + d = st (base + 1) →
        st (base + 3) ∈ precEval cf cg (st base) (st (base + 2)) →
        y ∈ precEval cf cg (st base) (st (base + 1)) →
        ∃ t, BigStep (.whileLoop (.lt (.var (base + 2)) (.var (base + 1))) loopBody) st t ∧
          t (base + 3) = y := by
      intro d
      induction d with
      | zero =>
        intro st y hSum hAcc hy
        have hEqYN : st (base + 2) = st (base + 1) := by omega
        have hb : bEval (.lt (.var (base + 2)) (.var (base + 1))) st = false := by simp [bEval, hEqYN]
        exact ⟨st, .whileFalse hb, Part.mem_unique (hEqYN ▸ hAcc) hy⟩
      | succ d ih =>
        intro st y hSum hAcc hy
        have hDomStep : ∀ k, (precEval cf cg (st base) (st (base + 2) + 1 + k)).Dom →
            (precEval cf cg (st base) (st (base + 2) + 1)).Dom := by
          intro k
          induction k with
          | zero => exact fun h => h
          | succ k ihk =>
            intro h
            exact ihk (Part.bind_dom.mp h).1
        have hDomY1 : (precEval cf cg (st base) (st (base + 2) + 1)).Dom := by
          have hyDom : (precEval cf cg (st base) (st (base + 2) + 1 + d)).Dom := by
            have hEqN : st (base + 2) + 1 + d = st (base + 1) := by omega
            rw [hEqN]; exact Part.dom_iff_mem.mpr ⟨y, hy⟩
          exact hDomStep d hyDom
        obtain ⟨accNext, hAccNext⟩ := Part.dom_iff_mem.mp hDomY1
        obtain ⟨acc0, hAcc0, hCgNext⟩ := Part.mem_bind_iff.mp hAccNext
        have hAccEq : acc0 = st (base + 3) := Part.mem_unique hAcc0 hAcc
        subst hAccEq
        have hLt : st (base + 2) < st (base + 1) := by omega
        have hb : bEval (.lt (.var (base + 2)) (.var (base + 1))) st = true := by simp [bEval, hLt]
        let m1 := st.update (base + 5) (Nat.pair (st (base + 2)) (st (base + 3)))
        let m2 := m1.update (base + 4) (Nat.pair (m1 base) (m1 (base + 5)))
        have hP1 : BigStep (pairProg (base + 2) (base + 3) (base + 5)) st m1 :=
          pairProg_bigStep (base + 2) (base + 3) (base + 5) st
        have hP2 : BigStep (pairProg base (base + 5) (base + 4)) m1 m2 :=
          pairProg_bigStep base (base + 5) (base + 4) m1
        have hm2Arg : m2 (base + 4) = Nat.pair (st base) (Nat.pair (st (base + 2)) (st (base + 3))) := by
          dsimp only [m2, m1]
          rw [State.update_eq, state_upd_ne _ (by omega : base ≠ base + 5), State.update_eq]
        obtain ⟨m3, hCg, hm3Acc⟩ :=
          (ihg (base + 4) (base + 3) (base + 7) (by omega) (by omega) m2).2 accNext (hm2Arg.symm ▸ hCgNext)
        have hm3A : m3 base = st base :=
          (compileCode_frame hCg (by omega) (by omega)).trans
            (by dsimp only [m2, m1]; rw [state_upd_ne _ (by omega), state_upd_ne _ (by omega)])
        have hm3N : m3 (base + 1) = st (base + 1) :=
          (compileCode_frame hCg (by omega) (by omega)).trans
            (by dsimp only [m2, m1]; rw [state_upd_ne _ (by omega), state_upd_ne _ (by omega)])
        have hm3Y : m3 (base + 2) = st (base + 2) :=
          (compileCode_frame hCg (by omega) (by omega)).trans
            (by dsimp only [m2, m1]; rw [state_upd_ne _ (by omega), state_upd_ne _ (by omega)])
        let m4 := m3.update (base + 2) (m3 (base + 2) + 1)
        have hInc : BigStep (.assign (base + 2) (.add (.var (base + 2)) (.const 1))) m3 m4 :=
          .assign (base + 2) (.add (.var (base + 2)) (.const 1)) m3
        have hm4A : m4 base = st base := by dsimp only [m4]; rw [state_upd_ne _ (by omega), hm3A]
        have hm4N : m4 (base + 1) = st (base + 1) := by dsimp only [m4]; rw [state_upd_ne _ (by omega), hm3N]
        have hm4Y : m4 (base + 2) = st (base + 2) + 1 := by dsimp only [m4]; rw [State.update_eq, hm3Y]
        have hm4Acc : m4 (base + 3) = accNext := by dsimp only [m4]; rw [state_upd_ne _ (by omega), hm3Acc]
        obtain ⟨t, hRest, htAcc⟩ := ih m4 y (by omega) (by rw [hm4Acc, hm4A, hm4Y]; exact hAccNext)
          (by rw [hm4A, hm4N]; exact hy)
        exact ⟨t, .whileTrue hb (.seq hP1 (.seq hP2 (.seq hCg hInc))) hRest, htAcc⟩
    obtain ⟨sU, hUnpair, hsUA, hsUN⟩ := unpairProg_bigStep (nVar := inVar) (lVar := base)
      (rVar := base + 1) (tmpS := base + 5) (tmpR := base + 6)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s
    have hPairUnpair : Nat.pair (s inVar).unpair.1 (s inVar).unpair.2 = s inVar := Nat.pair_unpair _
    constructor
    · intro t hStep
      cases hStep with
      | seq hU h2345 =>
        rename_i mU
        have heqU : mU = sU := bigStep_deterministic hU hUnpair
        subst heqU
        cases h2345 with
        | seq hCf h345 =>
          cases h345 with
          | seq hY0 h45 =>
            cases h45 with
            | seq hW hOut =>
              rename_i m1 m2 m3
              have hCfMem := (ihf base (base + 3) (base + 7) (by omega) (by omega) mU).1 m1 hCf
              have hm1A : m1 base = (s inVar).unpair.1 :=
                (compileCode_frame hCf (by omega) (by omega)).trans hsUA
              have hm1N : m1 (base + 1) = (s inVar).unpair.2 :=
                (compileCode_frame hCf (by omega) (by omega)).trans hsUN
              cases hY0
              have hm2A : (m1.update (base + 2) 0) base = (s inVar).unpair.1 := by
                rw [state_upd_ne _ (by omega), hm1A]
              have hm2N : (m1.update (base + 2) 0) (base + 1) = (s inVar).unpair.2 := by
                rw [state_upd_ne _ (by omega), hm1N]
              have hm2Acc : (m1.update (base + 2) 0) (base + 3) = m1 (base + 3) :=
                state_upd_ne _ (by omega) _
              have hm2Y : (m1.update (base + 2) 0) (base + 2) = 0 := State.update_eq _ _ _
              have hBaseAcc : (m1.update (base + 2) 0) (base + 3) ∈
                  precEval cf cg ((m1.update (base + 2) 0) base) ((m1.update (base + 2) 0) (base + 2)) := by
                rw [hm2Acc, hm2A, hm2Y, ← hsUA]
                exact hCfMem
              have hFin := hLoopSound (s inVar).unpair.2 (m1.update (base + 2) 0) m3 hW
                (by rw [hm2Y, hm2N]; exact Nat.zero_add _) hBaseAcc
              rw [hm2A, hm2N] at hFin
              cases hOut
              rw [← hPairUnpair, eval_prec_eq_precEval]
              simpa [aEval] using hFin
    · intro y hy
      rw [← hPairUnpair, eval_prec_eq_precEval] at hy
      have hDom0 : ∀ k, (precEval cf cg (s inVar).unpair.1 k).Dom → (cf.eval (s inVar).unpair.1).Dom := by
        intro k
        induction k with
        | zero => exact fun h => h
        | succ k ihk => exact fun h => ihk (Part.bind_dom.mp h).1
      obtain ⟨acc0, hAcc0⟩ := Part.dom_iff_mem.mp (hDom0 _ (Part.dom_iff_mem.mpr ⟨y, hy⟩))
      obtain ⟨m1, hCf, hm1Acc⟩ :=
        (ihf base (base + 3) (base + 7) (by omega) (by omega) sU).2 acc0 (hsUA.symm ▸ hAcc0)
      have hm1A : m1 base = (s inVar).unpair.1 :=
        (compileCode_frame hCf (by omega) (by omega)).trans hsUA
      have hm1N : m1 (base + 1) = (s inVar).unpair.2 :=
        (compileCode_frame hCf (by omega) (by omega)).trans hsUN
      let m2 := m1.update (base + 2) 0
      have hY0 : BigStep (.assign (base + 2) (.const 0)) m1 m2 := .assign (base + 2) (.const 0) m1
      have hm2A : m2 base = (s inVar).unpair.1 := by dsimp only [m2]; rw [state_upd_ne _ (by omega), hm1A]
      have hm2N : m2 (base + 1) = (s inVar).unpair.2 := by dsimp only [m2]; rw [state_upd_ne _ (by omega), hm1N]
      have hm2Acc : m2 (base + 3) = acc0 := by dsimp only [m2]; rw [state_upd_ne _ (by omega), hm1Acc]
      have hm2Y : m2 (base + 2) = 0 := State.update_eq _ _ _
      obtain ⟨m3, hW, hm3Acc⟩ := hLoopComplete (s inVar).unpair.2 m2 y
        (by rw [hm2Y, hm2N]; exact Nat.zero_add _)
        (by rw [hm2Acc, hm2A, hm2Y]; exact hAcc0)
        (by rw [hm2A, hm2N]; exact hy)
      refine ⟨m3.update outVar (m3 (base + 3)),
        .seq hUnpair (.seq hCf (.seq hY0 (.seq hW (.assign outVar (.var (base + 3)) m3)))),
        by simp [hm3Acc]⟩
  | rfind' cf ihf =>
    intro inVar outVar base hin hout s
    let loopBody : Stmt :=
      .seq (pairProg base (base + 1) (base + 3))
        (.seq (compileCode cf (base + 3) (base + 4) (base + 7))
          (.ifElse (.eq (.var (base + 4)) (.const 0))
            (.assign (base + 2) (.const 1))
            (.assign (base + 1) (.add (.var (base + 1)) (.const 1)))))
    obtain ⟨sU, hUnpair, hsUA, hsUM⟩ := unpairProg_bigStep (nVar := inVar) (lVar := base)
      (rVar := base + 1) (tmpS := base + 5) (tmpR := base + 6)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s
    let a := (s inVar).unpair.1
    let m0 := (s inVar).unpair.2
    have hRfindMem : ∀ y,
        y ∈ (Nat.Partrec.Code.rfind' cf).eval (s inVar) ↔
          m0 ≤ y ∧
          0 ∈ cf.eval (Nat.pair a y) ∧
          ∀ k, m0 ≤ k → k < y → ∃ r, r ≠ 0 ∧ r ∈ cf.eval (Nat.pair a k) := by
      intro y
      change y ∈ Part.map (· + m0)
        (Nat.rfind fun n => Part.map (fun m => decide (m = 0)) (cf.eval (Nat.pair a (n + m0)))) ↔ _
      rw [Part.mem_map_iff]
      constructor
      · rintro ⟨d, hd, hdy⟩
        obtain ⟨hTrue, hFalse⟩ := Nat.mem_rfind.mp hd
        rw [Part.mem_map_iff] at hTrue
        obtain ⟨r0, hr0, hr0Eq⟩ := hTrue
        have hr0Z : r0 = 0 := of_decide_eq_true hr0Eq
        refine ⟨by omega, ?_, ?_⟩
        · rw [← hdy, ← hr0Z]; exact hr0
        · intro k hmk hlt
          have hF := hFalse (by omega : k - m0 < d)
          rw [Part.mem_map_iff] at hF
          obtain ⟨rk, hrk, hrkF⟩ := hF
          have hne : rk ≠ 0 := of_decide_eq_false hrkF
          have hkEq : k - m0 + m0 = k := by omega
          exact ⟨rk, hne, hkEq ▸ hrk⟩
      · rintro ⟨hle, h0, hPrev⟩
        refine ⟨y - m0, ?_, Nat.sub_add_cancel hle⟩
        refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
        · rw [Part.mem_map_iff]
          exact ⟨0, by rw [Nat.sub_add_cancel hle]; exact h0, rfl⟩
        · intro j hj
          rw [Part.mem_map_iff]
          obtain ⟨rj, hne, hrj⟩ := hPrev (j + m0) (by omega) (by omega)
          exact ⟨rj, hrj, decide_eq_false hne⟩
    constructor
    · intro t hStep
      cases hStep with
      | seq hU h234 =>
        rename_i mU
        have heqU : mU = sU := bigStep_deterministic hU hUnpair
        subst heqU
        cases h234 with
        | seq hD0 h34 =>
          cases hD0
          cases h34 with
          | seq hW hOut =>
            rename_i mEnd
            obtain ⟨iters, hIter⟩ := bigStep_while_iff_exists_iter.mp hW
            have hIterSpec : ∀ iters st tEnd,
                WhileIter (.eq (.var (base + 2)) (.const 0)) loopBody iters st tEnd →
                st (base + 2) = 0 →
                st (base + 1) ≤ tEnd (base + 1) ∧
                0 ∈ cf.eval (Nat.pair (st base) (tEnd (base + 1))) ∧
                ∀ k, st (base + 1) ≤ k → k < tEnd (base + 1) →
                  ∃ r, r ≠ 0 ∧ r ∈ cf.eval (Nat.pair (st base) k) := by
              intro iters
              induction iters with
              | zero =>
                intro st tEnd hI hD
                cases hI with
                | zero hb => simp [bEval, hD] at hb
              | succ iters ih =>
                intro st tEnd hI hD
                cases hI with
                | succ _ hBody hRest =>
                  dsimp only [loopBody] at hBody
                  cases hBody with
                  | @seq _ _ _ m1 _ hP h23 =>
                    cases h23 with
                    | @seq _ _ _ m2 _ hCf hIf =>
                      have hm1 := bigStep_deterministic hP (pairProg_bigStep base (base + 1) (base + 3) st)
                      subst hm1
                      have hArgVal : (st.update (base + 3) (Nat.pair (st base) (st (base + 1)))) (base + 3) =
                          Nat.pair (st base) (st (base + 1)) := State.update_eq _ _ _
                      have hCfMem := (ihf (base + 3) (base + 4) (base + 7) (by omega) (by omega) _).1 m2 hCf
                      rw [hArgVal] at hCfMem
                      have hm2A : m2 base = st base :=
                        (compileCode_frame hCf (by omega) (by omega)).trans (state_upd_ne _ (by omega) _)
                      have hm2M : m2 (base + 1) = st (base + 1) :=
                        (compileCode_frame hCf (by omega) (by omega)).trans (state_upd_ne _ (by omega) _)
                      have hm2D : m2 (base + 2) = 0 :=
                        (compileCode_frame hCf (by omega) (by omega)).trans
                          ((state_upd_ne _ (by omega) _).trans hD)
                      cases hIf with
                      | ifTrue hbZ hSet1 =>
                        have hRes0 : m2 (base + 4) = 0 := of_decide_eq_true hbZ
                        cases hSet1
                        cases hRest with
                        | zero _ =>
                          have hneMD : base + 1 ≠ base + 2 := by omega
                          refine ⟨by rw [state_upd_ne _ hneMD, hm2M], ?_, fun k h1 h2 => by
                            rw [state_upd_ne _ hneMD, hm2M] at h2; omega⟩
                          rw [state_upd_ne _ hneMD, hm2M]
                          exact hRes0 ▸ hCfMem
                        | succ hb' _ _ => simp [bEval] at hb'
                      | ifFalse hbNZ hInc =>
                        have hResNZ : m2 (base + 4) ≠ 0 := of_decide_eq_false hbNZ
                        cases hInc
                        have hm3A :
                            (m2.update (base + 1) (aEval (.add (.var (base + 1)) (.const 1)) m2)) base =
                            st base := by
                          rw [state_upd_ne _ (by omega), hm2A]
                        have hm3M :
                            (m2.update (base + 1) (aEval (.add (.var (base + 1)) (.const 1)) m2)) (base + 1) =
                            st (base + 1) + 1 := by
                          simp [aEval, hm2M]
                        have hm3D :
                            (m2.update (base + 1) (aEval (.add (.var (base + 1)) (.const 1)) m2)) (base + 2) =
                            0 := by
                          rw [state_upd_ne _ (by omega), hm2D]
                        obtain ⟨hle, h0, hPrev⟩ := ih _ tEnd hRest hm3D
                        rw [hm3M] at hle hPrev
                        rw [hm3A] at h0 hPrev
                        refine ⟨by omega, h0, fun k hmk hlt => ?_⟩
                        by_cases hkeq : k = st (base + 1)
                        · subst hkeq; exact ⟨m2 (base + 4), hResNZ, hCfMem⟩
                        · exact hPrev k (by omega) hlt
            have hSpec := hIterSpec iters (mU.update (base + 2) 0) mEnd hIter (by simp)
            have hsUA' : (mU.update (base + 2) 0) base = a := by rw [state_upd_ne _ (by omega), hsUA]
            have hsUM' : (mU.update (base + 2) 0) (base + 1) = m0 := by rw [state_upd_ne _ (by omega), hsUM]
            rw [hsUA', hsUM'] at hSpec
            cases hOut
            rw [hRfindMem]
            simpa [aEval] using hSpec
    · intro y hy
      rw [hRfindMem] at hy
      obtain ⟨hle, h0, hPrev⟩ := hy
      have hLoopRun : ∀ d st,
          st base = a → st (base + 2) = 0 → st (base + 1) + d = y →
          (∀ k, st (base + 1) ≤ k → k < y → ∃ r, r ≠ 0 ∧ r ∈ cf.eval (Nat.pair a k)) →
          ∃ tEnd, BigStep (.whileLoop (.eq (.var (base + 2)) (.const 0)) loopBody) st tEnd ∧
            tEnd (base + 1) = y := by
        intro d
        induction d with
        | zero =>
          intro st hA hD hSum _
          have hMy : st (base + 1) = y := by omega
          have hb : bEval (.eq (.var (base + 2)) (.const 0)) st = true := by simp [bEval, hD]
          let m1 := st.update (base + 3) (Nat.pair (st base) (st (base + 1)))
          have hP : BigStep (pairProg base (base + 1) (base + 3)) st m1 :=
            pairProg_bigStep base (base + 1) (base + 3) st
          have hm1Arg : m1 (base + 3) = Nat.pair a y := by dsimp only [m1]; rw [State.update_eq, hA, hMy]
          obtain ⟨m2, hCf, hm2Res⟩ :=
            (ihf (base + 3) (base + 4) (base + 7) (by omega) (by omega) m1).2 0 (hm1Arg.symm ▸ h0)
          have hm2M : m2 (base + 1) = y :=
            (compileCode_frame hCf (by omega) (by omega)).trans
              (by dsimp only [m1]; rw [state_upd_ne _ (by omega), hMy])
          have hbZ : bEval (.eq (.var (base + 4)) (.const 0)) m2 = true := by simp [bEval, hm2Res]
          let m3 := m2.update (base + 2) 1
          have hSet1 : BigStep (.assign (base + 2) (.const 1)) m2 m3 := .assign (base + 2) (.const 1) m2
          have hbDone : bEval (.eq (.var (base + 2)) (.const 0)) m3 = false := by simp [bEval, m3]
          refine ⟨m3, .whileTrue hb (.seq hP (.seq hCf (.ifTrue hbZ hSet1))) (.whileFalse hbDone), ?_⟩
          dsimp only [m3]; rw [state_upd_ne _ (by omega), hm2M]
        | succ d ih =>
          intro st hA hD hSum hPr
          obtain ⟨r, hrNZ, hrMem⟩ := hPr (st (base + 1)) (le_refl _) (by omega)
          have hb : bEval (.eq (.var (base + 2)) (.const 0)) st = true := by simp [bEval, hD]
          let m1 := st.update (base + 3) (Nat.pair (st base) (st (base + 1)))
          have hP : BigStep (pairProg base (base + 1) (base + 3)) st m1 :=
            pairProg_bigStep base (base + 1) (base + 3) st
          have hm1Arg : m1 (base + 3) = Nat.pair a (st (base + 1)) := by dsimp only [m1]; rw [State.update_eq, hA]
          obtain ⟨m2, hCf, hm2Res⟩ :=
            (ihf (base + 3) (base + 4) (base + 7) (by omega) (by omega) m1).2 r (hm1Arg.symm ▸ hrMem)
          have hm2A : m2 base = a :=
            (compileCode_frame hCf (by omega) (by omega)).trans
              (by dsimp only [m1]; rw [state_upd_ne _ (by omega), hA])
          have hm2M : m2 (base + 1) = st (base + 1) :=
            (compileCode_frame hCf (by omega) (by omega)).trans
              (by dsimp only [m1]; rw [state_upd_ne _ (by omega)])
          have hm2D : m2 (base + 2) = 0 :=
            (compileCode_frame hCf (by omega) (by omega)).trans
              (by dsimp only [m1]; rw [state_upd_ne _ (by omega), hD])
          have hbNZ : bEval (.eq (.var (base + 4)) (.const 0)) m2 = false := by
            simp [bEval, hm2Res, hrNZ]
          let m3 := m2.update (base + 1) (m2 (base + 1) + 1)
          have hInc : BigStep (.assign (base + 1) (.add (.var (base + 1)) (.const 1))) m2 m3 :=
            .assign (base + 1) (.add (.var (base + 1)) (.const 1)) m2
          have hm3A : m3 base = a := by dsimp only [m3]; rw [state_upd_ne _ (by omega), hm2A]
          have hm3D : m3 (base + 2) = 0 := by dsimp only [m3]; rw [state_upd_ne _ (by omega), hm2D]
          have hm3M : m3 (base + 1) = st (base + 1) + 1 := by dsimp only [m3]; rw [State.update_eq, hm2M]
          obtain ⟨tEnd, hRest, htM⟩ := ih m3 hm3A hm3D (by omega)
            (fun k hk1 hk2 => hPr k (by omega) hk2)
          exact ⟨tEnd, .whileTrue hb (.seq hP (.seq hCf (.ifFalse hbNZ hInc))) hRest, htM⟩
      let sD := sU.update (base + 2) 0
      have hD0 : BigStep (.assign (base + 2) (.const 0)) sU sD := .assign (base + 2) (.const 0) sU
      have hsDA : sD base = a := by dsimp only [sD]; rw [state_upd_ne _ (by omega), hsUA]
      have hsDM : sD (base + 1) = m0 := by dsimp only [sD]; rw [state_upd_ne _ (by omega), hsUM]
      obtain ⟨tEnd, hW, htM⟩ := hLoopRun (y - m0) sD hsDA (by dsimp only [sD]; exact State.update_eq _ _ _)
        (by omega) (fun k hk1 hk2 => hPrev k (by omega) hk2)
      refine ⟨tEnd.update outVar (tEnd (base + 1)),
        .seq hUnpair (.seq hD0 (.seq hW (.assign outVar (.var (base + 1)) tEnd))),
        by simp [htM]⟩

/-! ## Section 4: Flagship Theorem 3B — Undecidability & Incompleteness Without Oracle -/

/-- Quantifier-free input-fixing precondition `x₀ = n`. -/
def initInputAssn (n : ℕ) : Assertion :=
  bAssn (.eq (.var 0) (.const n))

/-- Exact reduction from non-halting of `Nat.Partrec.Code` to partial-correctness validity
with postcondition `falseAssn`:
`ValidTriple (x₀ = n) (compileCode c 0 1 2) ⊥ ↔ ¬ (c.eval n).Dom`. -/
theorem validTriple_compileCode_false_iff (c : Nat.Partrec.Code) (n : ℕ) :
    ValidTriple (initInputAssn n) (compileCode c 0 1 2) falseAssn ↔ ¬ (c.eval n).Dom := by
  constructor
  · intro hVal hDom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hDom
    let s₀ : State := rayState n
    have hPre : initInputAssn n s₀ := by simp [initInputAssn, bAssn, bEval, s₀, rayState]
    have hs0 : s₀ 0 = n := by simp [s₀, rayState]
    obtain ⟨t, hStep, _⟩ := (compileCode_spec c 0 1 2 (by omega) (by omega) s₀).2 y (hs0.symm ▸ hy)
    exact hVal s₀ t hPre hStep
  · intro hNotDom s t hPre hStep
    have hs0 : s 0 = n := of_decide_eq_true hPre
    have hMem := (compileCode_spec c 0 1 2 (by omega) (by omega) s).1 t hStep
    rw [hs0] at hMem
    exact hNotDom (Part.dom_iff_mem.mpr ⟨t 1, hMem⟩)

/-- Decode a natural number `k` to a `Nat.Partrec.Code` (defaulting to `.zero`). -/
def decodeCode (k : ℕ) : Nat.Partrec.Code :=
  (Encodable.decode₂ Nat.Partrec.Code k).getD .zero

/-- Diagonal non-halting Hoare-triple validity predicate:
`diagValidTriple k ↔ ValidTriple (x₀ = k) (compileCode (decodeCode k) 0 1 2) ⊥`. -/
def diagValidTriple (k : ℕ) : Prop :=
  ValidTriple (initInputAssn k) (compileCode (decodeCode k) 0 1 2) falseAssn

/-- **Non-RE-ness of True Partial-Correctness Hoare Triples:**
No partial recursive function `g : ℕ →. ℕ` has domain equal to `{k | diagValidTriple k}`. -/
theorem cook78_nonhalting_not_partrec_dom :
    ¬ ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ ∀ k : ℕ, (g k).Dom ↔ diagValidTriple k := by
  rintro ⟨g, hg, hDom⟩
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp hg
  let k : ℕ := Encodable.encode e
  have hDec : decodeCode k = e := by
    simp [decodeCode, k, Encodable.decode₂_encode]
  have h1 : (e.eval k).Dom ↔ diagValidTriple k := by
    rw [he]; exact hDom k
  have h2 : diagValidTriple k ↔ ¬ (e.eval k).Dom := by
    unfold diagValidTriple
    rw [hDec, validTriple_compileCode_false_iff]
  have hContra : (e.eval k).Dom ↔ ¬ (e.eval k).Dom := h1.trans h2
  tauto

/-- **Undecidability of True Hoare Triples:**
The diagonal partial-correctness validity predicate `diagValidTriple` is undecidable
(not `ComputablePred`). -/
theorem cook78_validTriple_undecidable : ¬ ComputablePred diagValidTriple := by
  intro hComp
  obtain ⟨dec, hCompDec⟩ := hComp
  let g : ℕ →. ℕ := fun k =>
    Nat.rfind (fun _ => Part.some (@decide (diagValidTriple k) (dec k)))
  have hg : Nat.Partrec g := by
    rw [← Partrec.nat_iff]
    refine Partrec.rfind ?_
    have hComp2 : Computable (fun p : ℕ × ℕ => @decide (diagValidTriple p.1) (dec p.1)) :=
      hCompDec.comp Computable.fst
    exact hComp2.partrec
  apply cook78_nonhalting_not_partrec_dom
  refine ⟨g, hg, fun k => ?_⟩
  dsimp only [g]
  constructor
  · intro hDom
    obtain ⟨_, hTrue, _⟩ := Nat.rfind_dom.mp hDom
    exact of_decide_eq_true (Part.mem_some_iff.mp hTrue).symm
  · intro h
    exact Nat.rfind_dom.mpr
      ⟨0, Part.mem_some_iff.mpr (@decide_eq_true _ (dec k) h).symm, fun _ => Part.some_dom _⟩

/-- **Flagship Theorem 3B (Gödel Incompleteness of Effective Hoare Logic, Cook 1978):**
No effective proof system (given by any computable proof-checking relation `ProofCheck d k`)
can be both sound and complete for partial-correctness Hoare triples over `While` — even when
restricted to quantifier-free preconditions `initInputAssn k ∈ ℒ_QF` and postcondition `⊥`. -/
theorem cook78_no_effective_complete_hoare
    (ProofCheck : ℕ → ℕ → Prop)
    (hComp : ComputablePred (fun p : ℕ × ℕ => ProofCheck p.1 p.2)) :
    ¬ (∀ k : ℕ, (∃ d : ℕ, ProofCheck d k) ↔ diagValidTriple k) := by
  intro hSoundComplete
  obtain ⟨dec, hCompDec⟩ := hComp
  let g : ℕ →. ℕ := fun k =>
    Nat.rfind (fun d => Part.some (@decide (ProofCheck d k) (dec (d, k))))
  have hg : Nat.Partrec g := by
    rw [← Partrec.nat_iff]
    refine Partrec.rfind ?_
    have hSwap : Computable (fun p : ℕ × ℕ => @decide (ProofCheck p.2 p.1) (dec (p.2, p.1))) :=
      hCompDec.comp (Computable.snd.pair Computable.fst)
    exact hSwap.partrec
  apply cook78_nonhalting_not_partrec_dom
  refine ⟨g, hg, fun k => ?_⟩
  rw [← hSoundComplete k]
  dsimp only [g]
  constructor
  · intro hDom
    obtain ⟨d, hTrue, _⟩ := Nat.rfind_dom.mp hDom
    exact ⟨d, @of_decide_eq_true _ (dec (d, k)) (Part.mem_some_iff.mp hTrue).symm⟩
  · rintro ⟨d, hd⟩
    exact Nat.rfind_dom.mpr
      ⟨d, Part.mem_some_iff.mpr (@decide_eq_true _ (dec (d, k)) hd).symm, fun _ => Part.some_dom _⟩

/-! ## Section 5: Kernel-Verified Concrete Hoare Derivations (Mul, DivMod, GCD) -/

private theorem bAssn_eq_iff (a₁ a₂ : AExpr) (s : State) :
    bAssn (.eq a₁ a₂) s ↔ aEval a₁ s = aEval a₂ s :=
  ⟨of_decide_eq_true, decide_eq_true⟩

private theorem bAssn_le_iff (a₁ a₂ : AExpr) (s : State) :
    bAssn (.le a₁ a₂) s ↔ aEval a₁ s ≤ aEval a₂ s :=
  ⟨of_decide_eq_true, decide_eq_true⟩

private theorem bAssn_lt_iff (a₁ a₂ : AExpr) (s : State) :
    bAssn (.lt a₁ a₂) s ↔ aEval a₁ s < aEval a₂ s :=
  ⟨of_decide_eq_true, decide_eq_true⟩

private theorem bAssn_and_iff (b₁ b₂ : BExpr) (s : State) :
    bAssn (.and b₁ b₂) s ↔ bAssn b₁ s ∧ bAssn b₂ s := by
  simp [bAssn, bEval]

private theorem bAssn_not_iff (b : BExpr) (s : State) :
    bAssn (.not b) s ↔ ¬ bAssn b s := by
  simp [bAssn, bEval]

/-- Repeated-addition multiplication program:
`x₂ := 0; x₃ := 0; while (x₂ < x₁) do (x₃ := x₃ + x₀; x₂ := x₂ + 1)`
computes `x₃ = x₀ * x₁`. -/
def mulByAddProg : Stmt :=
  .seq (.assign 2 (.const 0))
    (.seq (.assign 3 (.const 0))
      (.whileLoop (.lt (.var 2) (.var 1))
        (.seq (.assign 3 (.add (.var 3) (.var 0)))
          (.assign 2 (.add (.var 2) (.const 1))))))

/-- Quantifier-free loop invariant `x₃ = x₂ * x₀ ∧ x₂ ≤ x₁` for `mulByAddProg`. -/
def mulByAddInv : Assertion :=
  bAssn (.and (.eq (.var 3) (.mul (.var 2) (.var 0))) (.le (.var 2) (.var 1)))

/-- Quantifier-free postcondition `x₃ = x₀ * x₁` for `mulByAddProg`. -/
def mulByAddPost : Assertion :=
  bAssn (.eq (.var 3) (.mul (.var 0) (.var 1)))

/-- Explicit partial-correctness Hoare derivation of `mulByAddProg` inside `ℒ_QF`. -/
theorem mulByAdd_hoare_provable :
    HoareProvable ℒ_QF trueAssn mulByAddProg mulByAddPost := by
  have hT : trueAssn ∈ ℒ_QF := qf_isAssertionLang.mem_true
  have hI : mulByAddInv ∈ ℒ_QF := ⟨_, rfl⟩
  have hPost : mulByAddPost ∈ ℒ_QF := ⟨_, rfl⟩
  have hInb : andAssn mulByAddInv (notAssn (bAssn (.lt (.var 2) (.var 1)))) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_and hI (qf_isAssertionLang.mem_not ⟨_, rfl⟩)
  have hSub2 : substAssn mulByAddInv 2 (.add (.var 2) (.const 1)) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_subst hI 2 _
  have hSub32 :
      substAssn (substAssn mulByAddInv 2 (.add (.var 2) (.const 1))) 3 (.add (.var 3) (.var 0)) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_subst hSub2 3 _
  have hBody : HoareProvable ℒ_QF
      (andAssn mulByAddInv (bAssn (.lt (.var 2) (.var 1))))
      (.seq (.assign 3 (.add (.var 3) (.var 0))) (.assign 2 (.add (.var 2) (.const 1))))
      mulByAddInv := by
    refine .conseq (qf_isAssertionLang.mem_and hI ⟨_, rfl⟩) hI ?_
      (.seq (.assign 3 _ hSub2 hSub32) (.assign 2 _ hI hSub2)) (fun _ h => h)
    intro s ⟨hInv, hLt⟩
    simp only [mulByAddInv, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval] at hInv hLt
    simp only [substAssn, mulByAddInv, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, aEval,
      State.update_eq,
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (3 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (2 : ℕ) ≠ 3)]
    exact ⟨by nlinarith, by omega⟩
  have hLoop : HoareProvable ℒ_QF mulByAddInv
      (.whileLoop (.lt (.var 2) (.var 1))
        (.seq (.assign 3 (.add (.var 3) (.var 0))) (.assign 2 (.add (.var 2) (.const 1)))))
      mulByAddPost := by
    refine .conseq hI hPost (fun _ h => h) (.whileLoop hI hBody hInb) ?_
    intro s ⟨hInv, hNotLt⟩
    simp only [mulByAddInv, notAssn, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval] at hInv hNotLt
    simp only [mulByAddPost, bAssn_eq_iff, aEval]
    have hEq : s 2 = s 1 := by omega
    rw [hInv.1, hEq, Nat.mul_comm]
  have hSubInit3 : substAssn mulByAddInv 3 (.const 0) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_subst hI 3 (.const 0)
  have hSubInit23 : substAssn (substAssn mulByAddInv 3 (.const 0)) 2 (.const 0) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_subst hSubInit3 2 (.const 0)
  refine .conseq hT hPost ?_
    (.seq (.assign 2 (.const 0) hSubInit3 hSubInit23)
      (.seq (.assign 3 (.const 0) hI hSubInit3) hLoop)) (fun _ h => h)
  intro s _
  simp only [substAssn, mulByAddInv, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, aEval,
    State.update_eq,
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (2 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 2)]
  exact ⟨by ring, Nat.zero_le _⟩

/-- Total-correctness Hoare derivation of `mulByAddProg` inside `ℒ_QF` with variant `x₁ - x₂`. -/
theorem mulByAdd_hoare_total_provable :
    HoareTotalProvable ℒ_QF trueAssn mulByAddProg mulByAddPost := by
  let V : State → ℕ := fun s => s 1 - s 2
  have hT : trueAssn ∈ ℒ_QF := qf_isAssertionLang.mem_true
  have hI : mulByAddInv ∈ ℒ_QF := ⟨_, rfl⟩
  have hPost : mulByAddPost ∈ ℒ_QF := ⟨_, rfl⟩
  have hInb : andAssn mulByAddInv (notAssn (bAssn (.lt (.var 2) (.var 1)))) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_and hI (qf_isAssertionLang.mem_not ⟨_, rfl⟩)
  have hPreV : ∀ n : ℕ, (fun s => mulByAddInv s ∧ bEval (.lt (.var 2) (.var 1)) s = true ∧ V s = n) ∈ ℒ_QF := by
    intro n
    refine ⟨.and (.and (.eq (.var 3) (.mul (.var 2) (.var 0))) (.le (.var 2) (.var 1)))
      (.and (.lt (.var 2) (.var 1)) (.eq (.sub (.var 1) (.var 2)) (.const n))), ?_⟩
    funext s; apply propext
    change bAssn _ s ↔ mulByAddInv s ∧ bAssn (.lt (.var 2) (.var 1)) s ∧ V s = n
    simp only [mulByAddInv, V, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval]
  have hPostV : ∀ n : ℕ, (fun s => mulByAddInv s ∧ V s < n) ∈ ℒ_QF := by
    intro n
    refine ⟨.and (.and (.eq (.var 3) (.mul (.var 2) (.var 0))) (.le (.var 2) (.var 1)))
      (.lt (.sub (.var 1) (.var 2)) (.const n)), ?_⟩
    funext s; apply propext
    simp only [mulByAddInv, V, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval]
  have hBody : ∀ n : ℕ,
      HoareTotalProvable ℒ_QF
        (fun s => mulByAddInv s ∧ bEval (.lt (.var 2) (.var 1)) s = true ∧ V s = n)
        (.seq (.assign 3 (.add (.var 3) (.var 0))) (.assign 2 (.add (.var 2) (.const 1))))
        (fun s => mulByAddInv s ∧ V s < n) := by
    intro n
    have hSub2 := qf_isAssertionLang.mem_subst (hPostV n) 2 (.add (.var 2) (.const 1))
    have hSub32 := qf_isAssertionLang.mem_subst hSub2 3 (.add (.var 3) (.var 0))
    refine .conseq (hPreV n) (hPostV n) ?_
      (.seq (.assign 3 _ hSub2 hSub32) (.assign 2 _ (hPostV n) hSub2)) (fun _ h => h)
    intro s ⟨hInv, hLt, hVn⟩
    have hLt' : s 2 < s 1 := of_decide_eq_true hLt
    simp only [mulByAddInv, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, aEval] at hInv
    simp only [substAssn, mulByAddInv, V, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, aEval,
      State.update_eq,
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (3 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (2 : ℕ) ≠ 3)]
    exact ⟨⟨by nlinarith, by omega⟩, by dsimp only [V] at hVn; omega⟩
  have hLoop : HoareTotalProvable ℒ_QF mulByAddInv
      (.whileLoop (.lt (.var 2) (.var 1))
        (.seq (.assign 3 (.add (.var 3) (.var 0))) (.assign 2 (.add (.var 2) (.const 1)))))
      mulByAddPost := by
    refine .conseq hI hPost (fun _ h => h)
      (.whileTotal V hI hPreV hPostV hBody hInb) ?_
    intro s ⟨hInv, hNotLt⟩
    simp only [mulByAddInv, notAssn, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval] at hInv hNotLt
    simp only [mulByAddPost, bAssn_eq_iff, aEval]
    have hEq : s 2 = s 1 := by omega
    rw [hInv.1, hEq, Nat.mul_comm]
  have hSubInit3 := qf_isAssertionLang.mem_subst hI 3 (.const 0)
  have hSubInit23 := qf_isAssertionLang.mem_subst hSubInit3 2 (.const 0)
  refine .conseq hT hPost ?_
    (.seq (.assign 2 (.const 0) hSubInit3 hSubInit23)
      (.seq (.assign 3 (.const 0) hI hSubInit3) hLoop)) (fun _ h => h)
  intro s _
  simp only [substAssn, mulByAddInv, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, aEval,
    State.update_eq,
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (2 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 2)]
  exact ⟨by ring, Nat.zero_le _⟩

/-- Kernel-verified concrete execution of `mulByAddProg` on `(a=7, b=6)` yielding `42`. -/
theorem mulByAdd_eval_7_6 :
    ((evalFuel 20 mulByAddProg (mkState [(0, 7), (1, 6)])).map (· 3)) = some 42 := rfl

/-- Euclidean division program:
`x₂ := 0; x₃ := x₀; while (x₁ ≤ x₃) do (x₃ := x₃ - x₁; x₂ := x₂ + 1)`
computes quotient `x₂` and remainder `x₃` satisfying `x₂ * x₁ + x₃ = x₀ ∧ x₃ < x₁`. -/
def divModProg : Stmt :=
  .seq (.assign 2 (.const 0))
    (.seq (.assign 3 (.var 0))
      (.whileLoop (.le (.var 1) (.var 3))
        (.seq (.assign 3 (.sub (.var 3) (.var 1)))
          (.assign 2 (.add (.var 2) (.const 1))))))

/-- Precondition `0 < x₁` for Euclidean division. -/
def divModPre : Assertion := bAssn (.lt (.const 0) (.var 1))

/-- Loop invariant `x₂ * x₁ + x₃ = x₀ ∧ 0 < x₁` for `divModProg`. -/
def divModInv : Assertion :=
  bAssn (.and (.eq (.add (.mul (.var 2) (.var 1)) (.var 3)) (.var 0)) (.lt (.const 0) (.var 1)))

/-- Postcondition `x₂ * x₁ + x₃ = x₀ ∧ x₃ < x₁` for `divModProg`. -/
def divModPost : Assertion :=
  bAssn (.and (.eq (.add (.mul (.var 2) (.var 1)) (.var 3)) (.var 0)) (.lt (.var 3) (.var 1)))

/-- Explicit partial-correctness Hoare derivation of `divModProg` inside `ℒ_QF`. -/
theorem divMod_hoare_provable :
    HoareProvable ℒ_QF divModPre divModProg divModPost := by
  have hPre : divModPre ∈ ℒ_QF := ⟨_, rfl⟩
  have hI : divModInv ∈ ℒ_QF := ⟨_, rfl⟩
  have hPost : divModPost ∈ ℒ_QF := ⟨_, rfl⟩
  have hInb : andAssn divModInv (notAssn (bAssn (.le (.var 1) (.var 3)))) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_and hI (qf_isAssertionLang.mem_not ⟨_, rfl⟩)
  have hSub2 := qf_isAssertionLang.mem_subst hI 2 (.add (.var 2) (.const 1))
  have hSub32 := qf_isAssertionLang.mem_subst hSub2 3 (.sub (.var 3) (.var 1))
  have hBody : HoareProvable ℒ_QF
      (andAssn divModInv (bAssn (.le (.var 1) (.var 3))))
      (.seq (.assign 3 (.sub (.var 3) (.var 1))) (.assign 2 (.add (.var 2) (.const 1))))
      divModInv := by
    refine .conseq (qf_isAssertionLang.mem_and hI ⟨_, rfl⟩) hI ?_
      (.seq (.assign 3 _ hSub2 hSub32) (.assign 2 _ hI hSub2)) (fun _ h => h)
    intro s ⟨hInv, hLe⟩
    simp only [divModInv, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval] at hInv hLe
    simp only [substAssn, divModInv, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval,
      State.update_eq,
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (3 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (2 : ℕ) ≠ 3)]
    have hEq : (s 2 + 1) * s 1 + (s 3 - s 1) = s 2 * s 1 + s 3 := by
      have : s 1 + (s 3 - s 1) = s 3 := Nat.add_sub_cancel' hLe
      nlinarith
    exact ⟨hEq.trans hInv.1, hInv.2⟩
  have hLoop : HoareProvable ℒ_QF divModInv
      (.whileLoop (.le (.var 1) (.var 3))
        (.seq (.assign 3 (.sub (.var 3) (.var 1))) (.assign 2 (.add (.var 2) (.const 1)))))
      divModPost := by
    refine .conseq hI hPost (fun _ h => h) (.whileLoop hI hBody hInb) ?_
    intro s ⟨hInv, hNotLe⟩
    simp only [divModInv, notAssn, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval] at hInv hNotLe
    simp only [divModPost, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval]
    exact ⟨hInv.1, by omega⟩
  have hSubInit3 := qf_isAssertionLang.mem_subst hI 3 (.var 0)
  have hSubInit23 := qf_isAssertionLang.mem_subst hSubInit3 2 (.const 0)
  refine .conseq hPre hPost ?_
    (.seq (.assign 2 (.const 0) hSubInit3 hSubInit23)
      (.seq (.assign 3 (.var 0) hI hSubInit3) hLoop)) (fun _ h => h)
  intro s hP
  simp only [divModPre, bAssn_lt_iff, aEval] at hP
  simp only [substAssn, divModInv, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval,
    State.update_eq,
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (2 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 2)]
  exact ⟨by ring, hP⟩

/-- Total-correctness Hoare derivation of `divModProg` inside `ℒ_QF` with variant `x₃`. -/
theorem divMod_hoare_total_provable :
    HoareTotalProvable ℒ_QF divModPre divModProg divModPost := by
  let V : State → ℕ := fun s => s 3
  have hPre : divModPre ∈ ℒ_QF := ⟨_, rfl⟩
  have hI : divModInv ∈ ℒ_QF := ⟨_, rfl⟩
  have hPost : divModPost ∈ ℒ_QF := ⟨_, rfl⟩
  have hInb : andAssn divModInv (notAssn (bAssn (.le (.var 1) (.var 3)))) ∈ ℒ_QF :=
    qf_isAssertionLang.mem_and hI (qf_isAssertionLang.mem_not ⟨_, rfl⟩)
  have hPreV : ∀ n : ℕ, (fun s => divModInv s ∧ bEval (.le (.var 1) (.var 3)) s = true ∧ V s = n) ∈ ℒ_QF := by
    intro n
    refine ⟨.and (.and (.eq (.add (.mul (.var 2) (.var 1)) (.var 3)) (.var 0)) (.lt (.const 0) (.var 1)))
      (.and (.le (.var 1) (.var 3)) (.eq (.var 3) (.const n))), ?_⟩
    funext s; apply propext
    change bAssn _ s ↔ divModInv s ∧ bAssn (.le (.var 1) (.var 3)) s ∧ V s = n
    simp only [divModInv, V, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval]
  have hPostV : ∀ n : ℕ, (fun s => divModInv s ∧ V s < n) ∈ ℒ_QF := by
    intro n
    refine ⟨.and (.and (.eq (.add (.mul (.var 2) (.var 1)) (.var 3)) (.var 0)) (.lt (.const 0) (.var 1)))
      (.lt (.var 3) (.const n)), ?_⟩
    funext s; apply propext
    simp only [divModInv, V, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval]
  have hBody : ∀ n : ℕ,
      HoareTotalProvable ℒ_QF
        (fun s => divModInv s ∧ bEval (.le (.var 1) (.var 3)) s = true ∧ V s = n)
        (.seq (.assign 3 (.sub (.var 3) (.var 1))) (.assign 2 (.add (.var 2) (.const 1))))
        (fun s => divModInv s ∧ V s < n) := by
    intro n
    have hSub2 := qf_isAssertionLang.mem_subst (hPostV n) 2 (.add (.var 2) (.const 1))
    have hSub32 := qf_isAssertionLang.mem_subst hSub2 3 (.sub (.var 3) (.var 1))
    refine .conseq (hPreV n) (hPostV n) ?_
      (.seq (.assign 3 _ hSub2 hSub32) (.assign 2 _ (hPostV n) hSub2)) (fun _ h => h)
    intro s ⟨hInv, hLe, hVn⟩
    have hLe' : s 1 ≤ s 3 := of_decide_eq_true hLe
    simp only [divModInv, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval] at hInv
    simp only [substAssn, divModInv, V, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval,
      State.update_eq,
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (3 : ℕ) ≠ 2),
      state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
      state_upd_ne _ (by omega : (2 : ℕ) ≠ 3)]
    have hEq : (s 2 + 1) * s 1 + (s 3 - s 1) = s 2 * s 1 + s 3 := by
      have : s 1 + (s 3 - s 1) = s 3 := Nat.add_sub_cancel' hLe'
      nlinarith
    exact ⟨⟨hEq.trans hInv.1, hInv.2⟩, by dsimp only [V] at hVn; omega⟩
  have hLoop : HoareTotalProvable ℒ_QF divModInv
      (.whileLoop (.le (.var 1) (.var 3))
        (.seq (.assign 3 (.sub (.var 3) (.var 1))) (.assign 2 (.add (.var 2) (.const 1)))))
      divModPost := by
    refine .conseq hI hPost (fun _ h => h)
      (.whileTotal V hI hPreV hPostV hBody hInb) ?_
    intro s ⟨hInv, hNotLe⟩
    simp only [divModInv, notAssn, bAssn_and_iff, bAssn_eq_iff, bAssn_le_iff, bAssn_lt_iff, aEval] at hInv hNotLe
    simp only [divModPost, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval]
    exact ⟨hInv.1, by omega⟩
  have hSubInit3 := qf_isAssertionLang.mem_subst hI 3 (.var 0)
  have hSubInit23 := qf_isAssertionLang.mem_subst hSubInit3 2 (.const 0)
  refine .conseq hPre hPost ?_
    (.seq (.assign 2 (.const 0) hSubInit3 hSubInit23)
      (.seq (.assign 3 (.var 0) hI hSubInit3) hLoop)) (fun _ h => h)
  intro s hP
  simp only [divModPre, bAssn_lt_iff, aEval] at hP
  simp only [substAssn, divModInv, bAssn_and_iff, bAssn_eq_iff, bAssn_lt_iff, aEval,
    State.update_eq,
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (2 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 2)]
  exact ⟨by ring, hP⟩

/-- Kernel-verified concrete execution of `divModProg` on `(17, 5)` yielding `(q=3, r=2)`. -/
theorem divMod_eval_17_5 :
    ((evalFuel 20 divModProg (mkState [(0, 17), (1, 5)])).map (fun s => (s 2, s 3))) =
      some (3, 2) := rfl

/-- Divisibility `s d ∣ s x` is first-order definable in `ℒ_FO`. -/
theorem fo_mem_dvd (d x : Var) : (fun s => s d ∣ s x) ∈ ℒ_FO := by
  let k : ℕ := freshBase ({d, x} : Finset Var)
  have hkd : k ≠ d := ne_of_freshBase_le (by simp : d ∈ ({d, x} : Finset Var)) (Nat.le_refl k)
  have hkx : k ≠ x := ne_of_freshBase_le (by simp : x ∈ ({d, x} : Finset Var)) (Nat.le_refl k)
  have hEq : (fun s => s d ∣ s x) =
      existsVar k (fun s => (FOTerm.var x).eval s = (FOTerm.mul (.var d) (.var k)).eval s) := by
    funext s
    apply propext
    simp [existsVar, FOTerm.eval, State.update_eq, State.update_ne _ hkd.symm,
      State.update_ne _ hkx.symm, dvd_iff_exists_eq_mul_right]
  rw [hEq]
  exact fo_mem_existsVar k (fo_mem_term_eq (.var x) (.mul (.var d) (.var k)))

/-- The greatest-common-divisor relation `Nat.gcd (s x) (s y) = s d` is first-order definable
in `ℒ_FO`. -/
theorem fo_mem_gcd_eq_var (x y d : Var) : (fun s => Nat.gcd (s x) (s y) = s d) ∈ ℒ_FO := by
  let e : ℕ := freshBase ({x, y, d} : Finset Var)
  have hex : e ≠ x := ne_of_freshBase_le (by simp : x ∈ ({x, y, d} : Finset Var)) (Nat.le_refl e)
  have hey : e ≠ y := ne_of_freshBase_le (by simp : y ∈ ({x, y, d} : Finset Var)) (Nat.le_refl e)
  have hed : e ≠ d := ne_of_freshBase_le (by simp : d ∈ ({x, y, d} : Finset Var)) (Nat.le_refl e)
  have hEq : (fun s => Nat.gcd (s x) (s y) = s d) =
      andAssn
        (andAssn (fun s => s d ∣ s x) (fun s => s d ∣ s y))
        (forallVar e (impAssn (andAssn (fun s => s e ∣ s x) (fun s => s e ∣ s y))
          (fun s => s e ∣ s d))) := by
    funext s
    apply propext
    simp only [andAssn, forallVar, impAssn, State.update_eq,
      State.update_ne _ hex.symm, State.update_ne _ hey.symm, State.update_ne _ hed.symm]
    constructor
    · intro h; rw [← h]
      exact ⟨⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩,
             fun _ ⟨h1, h2⟩ => Nat.dvd_gcd h1 h2⟩
    · rintro ⟨⟨h1, h2⟩, hMax⟩
      exact Nat.dvd_antisymm
        (hMax (Nat.gcd (s x) (s y)) ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)
        (Nat.dvd_gcd h1 h2)
  rw [hEq]
  exact fo_mem_and
    (fo_mem_and (fo_mem_dvd d x) (fo_mem_dvd d y))
    (fo_mem_forallVar e (fo_mem_imp (fo_mem_and (fo_mem_dvd e x) (fo_mem_dvd e y))
      (fo_mem_dvd e d)))

/-- Equality of two GCDs `Nat.gcd (s x) (s y) = Nat.gcd (s a) (s b)` belongs to `ℒ_FO`. -/
theorem fo_mem_gcd_eq_gcd (x y a b : Var) :
    (fun s => Nat.gcd (s x) (s y) = Nat.gcd (s a) (s b)) ∈ ℒ_FO := by
  let d : ℕ := freshBase ({x, y, a, b} : Finset Var)
  have hdx : d ≠ x := ne_of_freshBase_le (by simp : x ∈ ({x, y, a, b} : Finset Var)) (Nat.le_refl d)
  have hdy : d ≠ y := ne_of_freshBase_le (by simp : y ∈ ({x, y, a, b} : Finset Var)) (Nat.le_refl d)
  have hda : d ≠ a := ne_of_freshBase_le (by simp : a ∈ ({x, y, a, b} : Finset Var)) (Nat.le_refl d)
  have hdb : d ≠ b := ne_of_freshBase_le (by simp : b ∈ ({x, y, a, b} : Finset Var)) (Nat.le_refl d)
  have hEq : (fun s => Nat.gcd (s x) (s y) = Nat.gcd (s a) (s b)) =
      existsVar d (andAssn (fun s => Nat.gcd (s x) (s y) = s d)
        (fun s => Nat.gcd (s a) (s b) = s d)) := by
    funext s
    apply propext
    simp only [existsVar, andAssn, State.update_eq, State.update_ne _ hdx.symm,
      State.update_ne _ hdy.symm, State.update_ne _ hda.symm, State.update_ne _ hdb.symm]
    exact ⟨fun h => ⟨Nat.gcd (s a) (s b), h, rfl⟩, fun ⟨v, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hEq]
  exact fo_mem_existsVar d (fo_mem_and (fo_mem_gcd_eq_var x y d) (fo_mem_gcd_eq_var a b d))

/-- Euclidean subtraction-based GCD program:
`x₂ := x₀; x₃ := x₁; while ¬(x₂ = x₃) do (if x₃ < x₂ then x₂ := x₂ - x₃ else x₃ := x₃ - x₂)`
computes `x₂ = Nat.gcd x₀ x₁` for positive `x₀, x₁`. -/
def gcdProg : Stmt :=
  .seq (.assign 2 (.var 0))
    (.seq (.assign 3 (.var 1))
      (.whileLoop (.not (.eq (.var 2) (.var 3)))
        (.ifElse (.lt (.var 3) (.var 2))
          (.assign 2 (.sub (.var 2) (.var 3)))
          (.assign 3 (.sub (.var 3) (.var 2))))))

/-- Precondition `0 < x₀ ∧ 0 < x₁` for Euclidean GCD. -/
def gcdPre : Assertion :=
  bAssn (.and (.lt (.const 0) (.var 0)) (.lt (.const 0) (.var 1)))

/-- First-order loop invariant `0 < x₂ ∧ 0 < x₃ ∧ Nat.gcd x₂ x₃ = Nat.gcd x₀ x₁` for `gcdProg`. -/
def gcdInv : Assertion :=
  andAssn (bAssn (.and (.lt (.const 0) (.var 2)) (.lt (.const 0) (.var 3))))
    (fun s => Nat.gcd (s 2) (s 3) = Nat.gcd (s 0) (s 1))

/-- First-order postcondition `x₂ = Nat.gcd x₀ x₁` for `gcdProg`. -/
def gcdPost : Assertion :=
  fun s => Nat.gcd (s 0) (s 1) = s 2

/-- Subtraction step preserves `Nat.gcd` when `y ≤ x`. -/
private theorem gcd_sub_left {x y : ℕ} (h : y ≤ x) : Nat.gcd (x - y) y = Nat.gcd x y := by
  have h1 : x = (x - y) + y := (Nat.sub_add_cancel h).symm
  conv_rhs => rw [h1]
  exact (Nat.gcd_add_self_left y (x - y)).symm

/-- Subtraction step preserves `Nat.gcd` when `x ≤ y`. -/
private theorem gcd_sub_right {x y : ℕ} (h : x ≤ y) : Nat.gcd x (y - x) = Nat.gcd x y := by
  rw [Nat.gcd_comm, gcd_sub_left h, Nat.gcd_comm]

/-- Explicit partial-correctness Hoare derivation of `gcdProg` inside `ℒ_FO`. -/
theorem gcd_hoare_provable : HoareProvable ℒ_FO gcdPre gcdProg gcdPost := by
  have hPre : gcdPre ∈ ℒ_FO := fo_mem_bAssn _
  have hI : gcdInv ∈ ℒ_FO := fo_mem_and (fo_mem_bAssn _) (fo_mem_gcd_eq_gcd 2 3 0 1)
  have hPost : gcdPost ∈ ℒ_FO := fo_mem_gcd_eq_var 0 1 2
  have hGuard : bAssn (.not (.eq (.var 2) (.var 3))) ∈ ℒ_FO := fo_mem_bAssn _
  have hInb : andAssn gcdInv (notAssn (bAssn (.not (.eq (.var 2) (.var 3))))) ∈ ℒ_FO :=
    fo_mem_and hI (fo_mem_not hGuard)
  have hBody : HoareProvable ℒ_FO
      (andAssn gcdInv (bAssn (.not (.eq (.var 2) (.var 3)))))
      (.ifElse (.lt (.var 3) (.var 2))
        (.assign 2 (.sub (.var 2) (.var 3)))
        (.assign 3 (.sub (.var 3) (.var 2))))
      gcdInv := by
    have hP := fo_mem_and hI hGuard
    have hSub2 := fo_mem_substAssn hI 2 (.sub (.var 2) (.var 3))
    have hSub3 := fo_mem_substAssn hI 3 (.sub (.var 3) (.var 2))
    refine .ifElse hP ?_ ?_
    · refine .conseq (fo_mem_and hP (fo_mem_bAssn _)) hI ?_ (.assign 2 _ hI hSub2) (fun _ h => h)
      intro s ⟨⟨⟨hPos, hGcd⟩, _⟩, hLt⟩
      simp only [bAssn_and_iff, bAssn_lt_iff, aEval] at hPos hLt
      simp only [substAssn, gcdInv, andAssn, bAssn_and_iff, bAssn_lt_iff, aEval,
        State.update_eq,
        state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
        state_upd_ne _ (by omega : (1 : ℕ) ≠ 2),
        state_upd_ne _ (by omega : (3 : ℕ) ≠ 2)]
      exact ⟨⟨by omega, hPos.2⟩, (gcd_sub_left (le_of_lt hLt)).trans hGcd⟩
    · refine .conseq (fo_mem_and hP (fo_mem_not (fo_mem_bAssn _))) hI ?_
        (.assign 3 _ hI hSub3) (fun _ h => h)
      intro s ⟨⟨⟨hPos, hGcd⟩, hNe⟩, hNotLt⟩
      simp only [notAssn, bAssn_and_iff, bAssn_not_iff, bAssn_eq_iff, bAssn_lt_iff, aEval] at hPos hNe hNotLt
      simp only [substAssn, gcdInv, andAssn, bAssn_and_iff, bAssn_lt_iff, aEval,
        State.update_eq,
        state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
        state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
        state_upd_ne _ (by omega : (2 : ℕ) ≠ 3)]
      exact ⟨⟨hPos.1, by omega⟩, (gcd_sub_right (by omega)).trans hGcd⟩
  have hLoop : HoareProvable ℒ_FO gcdInv
      (.whileLoop (.not (.eq (.var 2) (.var 3)))
        (.ifElse (.lt (.var 3) (.var 2))
          (.assign 2 (.sub (.var 2) (.var 3)))
          (.assign 3 (.sub (.var 3) (.var 2)))))
      gcdPost := by
    refine .conseq hI hPost (fun _ h => h) (.whileLoop hI hBody hInb) ?_
    intro s ⟨⟨_, hGcd⟩, hNotNe⟩
    simp only [notAssn, bAssn_not_iff, bAssn_eq_iff, aEval, not_not] at hNotNe
    simp only [gcdPost]
    rw [← hGcd, hNotNe, Nat.gcd_self]
  have hSubInit3 := fo_mem_substAssn hI 3 (.var 1)
  have hSubInit23 := fo_mem_substAssn hSubInit3 2 (.var 0)
  refine .conseq hPre hPost ?_
    (.seq (.assign 2 (.var 0) hSubInit3 hSubInit23)
      (.seq (.assign 3 (.var 1) hI hSubInit3) hLoop)) (fun _ h => h)
  intro s hP
  simp only [gcdPre, bAssn_and_iff, bAssn_lt_iff, aEval] at hP
  simp only [substAssn, gcdInv, andAssn, bAssn_and_iff, bAssn_lt_iff, aEval,
    State.update_eq,
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (2 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 2)]
  exact ⟨hP, trivial⟩

/-- Explicit total-correctness Hoare derivation of `gcdProg` inside `ℒ_FO` with variant `x₂ + x₃`. -/
theorem gcd_hoare_total_provable : HoareTotalProvable ℒ_FO gcdPre gcdProg gcdPost := by
  let V : State → ℕ := fun s => s 2 + s 3
  have hPre : gcdPre ∈ ℒ_FO := fo_mem_bAssn _
  have hI : gcdInv ∈ ℒ_FO := fo_mem_and (fo_mem_bAssn _) (fo_mem_gcd_eq_gcd 2 3 0 1)
  have hPost : gcdPost ∈ ℒ_FO := fo_mem_gcd_eq_var 0 1 2
  have hGuard : bAssn (.not (.eq (.var 2) (.var 3))) ∈ ℒ_FO := fo_mem_bAssn _
  have hInb : andAssn gcdInv (notAssn (bAssn (.not (.eq (.var 2) (.var 3))))) ∈ ℒ_FO :=
    fo_mem_and hI (fo_mem_not hGuard)
  have hPreV : ∀ n : ℕ,
      (fun s => gcdInv s ∧ bEval (.not (.eq (.var 2) (.var 3))) s = true ∧ V s = n) ∈ ℒ_FO := by
    intro n
    have hEq : (fun s => gcdInv s ∧ bEval (.not (.eq (.var 2) (.var 3))) s = true ∧ V s = n) =
        andAssn gcdInv (andAssn (bAssn (.not (.eq (.var 2) (.var 3))))
          (bAssn (.eq (.add (.var 2) (.var 3)) (.const n)))) := by
      funext s; apply propext
      change gcdInv s ∧ bAssn (.not (.eq (.var 2) (.var 3))) s ∧ V s = n ↔ _
      simp only [andAssn, bAssn_eq_iff, aEval, V]
    rw [hEq]
    exact fo_mem_and hI (fo_mem_and hGuard (fo_mem_bAssn _))
  have hPostV : ∀ n : ℕ, (fun s => gcdInv s ∧ V s < n) ∈ ℒ_FO := by
    intro n
    have hEq : (fun s => gcdInv s ∧ V s < n) =
        andAssn gcdInv (bAssn (.lt (.add (.var 2) (.var 3)) (.const n))) := by
      funext s; apply propext
      simp only [andAssn, bAssn_lt_iff, aEval, V]
    rw [hEq]
    exact fo_mem_and hI (fo_mem_bAssn _)
  have hBody : ∀ n : ℕ,
      HoareTotalProvable ℒ_FO
        (fun s => gcdInv s ∧ bEval (.not (.eq (.var 2) (.var 3))) s = true ∧ V s = n)
        (.ifElse (.lt (.var 3) (.var 2))
          (.assign 2 (.sub (.var 2) (.var 3)))
          (.assign 3 (.sub (.var 3) (.var 2))))
        (fun s => gcdInv s ∧ V s < n) := by
    intro n
    have hSub2 := fo_mem_substAssn (hPostV n) 2 (.sub (.var 2) (.var 3))
    have hSub3 := fo_mem_substAssn (hPostV n) 3 (.sub (.var 3) (.var 2))
    refine .ifElse (hPreV n) ?_ ?_
    · refine .conseq (fo_mem_and (hPreV n) (fo_mem_bAssn _)) (hPostV n) ?_
        (.assign 2 _ (hPostV n) hSub2) (fun _ h => h)
      intro s ⟨⟨⟨hPos, hGcd⟩, _, hVn⟩, hLt⟩
      simp only [bAssn_and_iff, bAssn_lt_iff, aEval] at hPos hLt
      simp only [substAssn, gcdInv, V, andAssn, bAssn_and_iff, bAssn_lt_iff, aEval,
        State.update_eq,
        state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
        state_upd_ne _ (by omega : (1 : ℕ) ≠ 2),
        state_upd_ne _ (by omega : (3 : ℕ) ≠ 2)]
      exact ⟨⟨⟨by omega, hPos.2⟩, (gcd_sub_left (le_of_lt hLt)).trans hGcd⟩,
             by dsimp only [V] at hVn; omega⟩
    · refine .conseq (fo_mem_and (hPreV n) (fo_mem_not (fo_mem_bAssn _))) (hPostV n) ?_
        (.assign 3 _ (hPostV n) hSub3) (fun _ h => h)
      intro s ⟨⟨⟨hPos, hGcd⟩, hNe, hVn⟩, hNotLt⟩
      have hNe' : s 2 ≠ s 3 := by
        change bAssn (.not (.eq (.var 2) (.var 3))) s at hNe
        simp only [bAssn_not_iff, bAssn_eq_iff, aEval] at hNe
        exact hNe
      simp only [notAssn, bAssn_and_iff, bAssn_lt_iff, aEval] at hPos hNotLt
      simp only [substAssn, gcdInv, V, andAssn, bAssn_and_iff, bAssn_lt_iff, aEval,
        State.update_eq,
        state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
        state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
        state_upd_ne _ (by omega : (2 : ℕ) ≠ 3)]
      exact ⟨⟨⟨hPos.1, by omega⟩, (gcd_sub_right (by omega)).trans hGcd⟩,
             by dsimp only [V] at hVn; omega⟩
  have hLoop : HoareTotalProvable ℒ_FO gcdInv
      (.whileLoop (.not (.eq (.var 2) (.var 3)))
        (.ifElse (.lt (.var 3) (.var 2))
          (.assign 2 (.sub (.var 2) (.var 3)))
          (.assign 3 (.sub (.var 3) (.var 2)))))
      gcdPost := by
    refine .conseq hI hPost (fun _ h => h)
      (.whileTotal V hI hPreV hPostV hBody hInb) ?_
    intro s ⟨⟨_, hGcd⟩, hNotNe⟩
    simp only [notAssn, bAssn_not_iff, bAssn_eq_iff, aEval, not_not] at hNotNe
    simp only [gcdPost]
    rw [← hGcd, hNotNe, Nat.gcd_self]
  have hSubInit3 := fo_mem_substAssn hI 3 (.var 1)
  have hSubInit23 := fo_mem_substAssn hSubInit3 2 (.var 0)
  refine .conseq hPre hPost ?_
    (.seq (.assign 2 (.var 0) hSubInit3 hSubInit23)
      (.seq (.assign 3 (.var 1) hI hSubInit3) hLoop)) (fun _ h => h)
  intro s hP
  simp only [gcdPre, bAssn_and_iff, bAssn_lt_iff, aEval] at hP
  simp only [substAssn, gcdInv, andAssn, bAssn_and_iff, bAssn_lt_iff, aEval,
    State.update_eq,
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (2 : ℕ) ≠ 3),
    state_upd_ne _ (by omega : (0 : ℕ) ≠ 2),
    state_upd_ne _ (by omega : (1 : ℕ) ≠ 2)]
  exact ⟨hP, trivial⟩

/-- Kernel-verified concrete execution of `gcdProg` on `(48, 18)` yielding `6`. -/
theorem gcd_eval_48_18 :
    ((evalFuel 20 gcdProg (mkState [(0, 48), (1, 18)])).map (· 2)) = some 6 := rfl

end PNP.Cook78RelativeCompletenessTheorem
