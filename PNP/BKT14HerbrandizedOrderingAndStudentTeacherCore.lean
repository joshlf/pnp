/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedT12PLSWitnessing
import PNP.ProbabilisticBoundedArithmeticAPX1
import PNP.RelativizedAPC2Core

/-!
# Herbrandized Ordering Principle (`HOP`), Positive Provability, & Generalized Student–Teacher Game

This module formalizes Section 2 of Samuel R. Buss, Leszek Aleksander Kołodziejczyk, and Neil Thapen,
*Fragments of Approximate Counting*, *Journal of Symbolic Logic* 79(2), 496–525 (2014),
`doi:10.1017/jsl.2013.37`, together with the shared clocked partial-structure and prefix-locality
infrastructure powering the relativized bounded-arithmetic separations in downstream modules.

## Main Components

1. **Multi-Oracle Tag-4 Encoding & Clocked `HOP` Formula (`IsRelSigma1b`):**
   - Encodes a binary ordering relation `≼`, unary predecessor function `h`, and up to two Skolem
     functions `r₁, r₂` into a single unary oracle `α : Nat → Nat` via disjoint mod-4 keys
     (`leqQueryKey`, `predQueryKey`, `skolem1QueryKey`, `skolem2QueryKey`).
   - Formalizes `IsPartialOrderOn`, `IsTotalOrderOn`, `HasMinimalOn`, `IsHOPViolation`, and the
     bounded `Σ̂ᵇ₁` witness relation `IsHOPWitness`, together with the syntactic `RelBussForm 1`
     formula `hopForm` (`hopForm_isRelSigma1b`, `relSat_hopForm_iff`).
2. **Positive Provability (`Proposition 2`, `Theorem 3`, `Proposition 4`, `Proposition 5`):**
   - **Relativized `T²₂(α)` Calculus (`RelT22Proof`):** Extends `RelBussForm` with `Σ₂ᵇ(α)`-cut and
     linear `Σ₂ᵇ(α)`-induction, proves universal soundness (`relT22_sound`), and constructs explicit
     syntactic derivations of both the Ordering Principle (`bkt14_prop2_relT22_proves_op`) and
     `HOP` (`bkt14_prop4_relT22_proves_hop`).
   - **Approximate Counting `APC₂` Proof of `OP` and `HOP` (`Theorem 3`, `Proposition 4`):**
     Constructs greedy halving tournament dominating sets (`bkt14_thm3_tournament_dominating_set`),
     directed-order minimization (`bkt14_thm3_directed_op_via_tournament`), and Jeřábek's `ε = 1/10`
     approximate-minimal lower-set reduction (`bkt14_thm3_approx_minimal_lower_set`) directly from
     `ProbabilisticBoundedArithmeticAPX1.DWPHPCoveringPrinciple` and `SurjUpper`, yielding
     `bkt14_thm3_apc2_op_via_dwphp` and `bkt14_prop4_apc2_hop_via_dwphp`.
   - **Pigeonhole Proof (`Proposition 5`):** Constructs the clocked `RelPV1Func` injection
     `hopPhpShiftFn` (`[c] ↪ [c - 1]`) from any `HOP` counterexample (`bkt14_prop5_pv1_php_implies_hop`)
     and certifies why the immediate-predecessor condition is required
     (`bkt14_prop5_non_immediate_pred_negctrl`).
3. **Generalized `k`-Round Student–Teacher Game (`Theorem 6` & `Corollary 7`):**
   - Formalizes alternating prenex formulas `∃ x₁ ∀ y₁ … ∃ xₙ ∀ yₙ φ(z, x̄, ȳ)`, blackboard states,
     and `k`-round term strategies over arbitrary universal theories `T`, proving
     `bkt14_thm6_generalized_student_teacher` via the Herbrand–Henkin term-model compactness argument
     and `bkt14_cor7_pv1_student_teacher` for clocked `RelPV1Func` strategies (bridged to live
     `pv1Alpha_kpt_witnessing`).
4. **Linear-Chain Partial Structures (`HOPPartialStruct`) & `RelPV1Func` Prefix Locality:**
   - Represents partial `(≼, h)` structures on `[c]` as duplicate-free chains `chain : List Nat`,
     proving total extension, tentative-element move-to-bottom (`hopPartialStruct_move_to_bottom`),
     substructure restriction (`hopPartialStruct_restrict`), witness exclusion
     (`hopPartialStruct_no_witness`), and deterministic query-prefix locality for every clocked
     `RelPV1Func` (`relPV1_prefix_locality`).

## Scope Note

`Proposition 2` and `Proposition 4` for `T²₂(α)` are proved as explicit syntactic sequent derivations
in `RelT22Proof`. `Theorem 3` (`APC₂ ⊢ OP`) is proved constructively at the semantic approximate-counting
level over `DWPHPCoveringPrinciple` and `SurjUpper` (Jeřábek's `APC₂` approximate-counting core),
without claiming an unformalized syntactic `RelAPC2Proof` internalization of Jeřábek (2009) Theorem 3.17.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore

open PNP.PV1BoundedArithmetic hiding consEnv_succ
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing
open PNP.ProbabilisticBoundedArithmeticAPX1

/-! ## Section 1: Multi-Oracle Tag-4 Encoding & Clocked `HOP` Formula -/

/-- Mod-4 tagged oracle key for a binary relation query `x ≼ y`. -/
def leqQueryKey (x y : Nat) : Nat := 4 * pairNat x y

/-- Mod-4 tagged oracle key for a unary immediate-predecessor query `h(x)`. -/
def predQueryKey (x : Nat) : Nat := 4 * x + 1

/-- Mod-4 tagged oracle key for the first Skolem oracle `r₁(a)` (or `r(a, b)` for `WRAM`). -/
def skolem1QueryKey (a : Nat) : Nat := 4 * a + 2

/-- Mod-4 tagged oracle key for the second Skolem oracle `r₂(a)`. -/
def skolem2QueryKey (a : Nat) : Nat := 4 * a + 3

/-- Distinctness of `leqQueryKey` and `predQueryKey`. -/
theorem leqQueryKey_ne_predQueryKey (x y u : Nat) : leqQueryKey x y ≠ predQueryKey u := by
  unfold leqQueryKey predQueryKey; omega

/-- Distinctness of `leqQueryKey` and `skolem1QueryKey`. -/
theorem leqQueryKey_ne_skolem1QueryKey (x y a : Nat) : leqQueryKey x y ≠ skolem1QueryKey a := by
  unfold leqQueryKey skolem1QueryKey; omega

/-- Distinctness of `leqQueryKey` and `skolem2QueryKey`. -/
theorem leqQueryKey_ne_skolem2QueryKey (x y a : Nat) : leqQueryKey x y ≠ skolem2QueryKey a := by
  unfold leqQueryKey skolem2QueryKey; omega

/-- Distinctness of `predQueryKey` and `skolem1QueryKey`. -/
theorem predQueryKey_ne_skolem1QueryKey (x a : Nat) : predQueryKey x ≠ skolem1QueryKey a := by
  unfold predQueryKey skolem1QueryKey; omega

/-- Distinctness of `predQueryKey` and `skolem2QueryKey`. -/
theorem predQueryKey_ne_skolem2QueryKey (x a : Nat) : predQueryKey x ≠ skolem2QueryKey a := by
  unfold predQueryKey skolem2QueryKey; omega

/-- Distinctness of `skolem1QueryKey` and `skolem2QueryKey`. -/
theorem skolem1QueryKey_ne_skolem2QueryKey (a b : Nat) : skolem1QueryKey a ≠ skolem2QueryKey b := by
  unfold skolem1QueryKey skolem2QueryKey; omega

/-- Injectivity of `leqQueryKey`. -/
theorem leqQueryKey_inj {x₁ y₁ x₂ y₂ : Nat} (h : leqQueryKey x₁ y₁ = leqQueryKey x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  unfold leqQueryKey at h
  have hp : pairNat x₁ y₁ = pairNat x₂ y₂ := by omega
  have h1 := congrArg fstNat hp
  have h2 := congrArg sndNat hp
  simp only [fstNat_pairNat, sndNat_pairNat] at h1 h2
  exact ⟨h1, h2⟩

/-- Injectivity of `predQueryKey`. -/
theorem predQueryKey_inj {x₁ x₂ : Nat} (h : predQueryKey x₁ = predQueryKey x₂) : x₁ = x₂ := by
  unfold predQueryKey at h; omega

/-- Injectivity of `skolem1QueryKey`. -/
theorem skolem1QueryKey_inj {a₁ a₂ : Nat} (h : skolem1QueryKey a₁ = skolem1QueryKey a₂) :
    a₁ = a₂ := by
  unfold skolem1QueryKey at h; omega

/-- Injectivity of `skolem2QueryKey`. -/
theorem skolem2QueryKey_inj {a₁ a₂ : Nat} (h : skolem2QueryKey a₁ = skolem2QueryKey a₂) :
    a₁ = a₂ := by
  unfold skolem2QueryKey at h; omega

/-- Two-oracle structure `(≼, h)` for the Herbrandized Ordering Principle. -/
structure TwoOracle where
  -- Binary comparison relation `leq x y = true` representing `x ≼ y`.
  leq : Nat → Nat → Bool
  -- Unary predecessor function `pred x` representing `h(x)`.
  pred : Nat → Nat

/-- Four-oracle structure `(≼, h, r₁, r₂)` extending `TwoOracle` with Skolem functions. -/
structure FourOracle extends TwoOracle where
  -- First Skolem function `r₁(a)` (or Ramsey witness `r(a, b)`).
  sk1 : Nat → Nat
  -- Second Skolem function `r₂(a)`.
  sk2 : Nat → Nat

/-- Encode a `TwoOracle` `(≼, h)` as a single unary `Oracle = Nat → Nat`. -/
def encodeTwoOracle (O : TwoOracle) : Oracle := fun q =>
  match q % 4 with
  | 0 => if O.leq (fstNat (q / 4)) (sndNat (q / 4)) then 1 else 0
  | 1 => O.pred (q / 4)
  | _ => 0

/-- Encode a `FourOracle` `(≼, h, r₁, r₂)` as a single unary `Oracle = Nat → Nat`. -/
def encodeFourOracle (O : FourOracle) : Oracle := fun q =>
  match q % 4 with
  | 0 => if O.leq (fstNat (q / 4)) (sndNat (q / 4)) then 1 else 0
  | 1 => O.pred (q / 4)
  | 2 => O.sk1 (q / 4)
  | _ => O.sk2 (q / 4)

/-- Decoding `encodeTwoOracle` on `leqQueryKey x y`. -/
@[simp] theorem encodeTwoOracle_leq (O : TwoOracle) (x y : Nat) :
    encodeTwoOracle O (leqQueryKey x y) = if O.leq x y then 1 else 0 := by
  have hm : (4 * pairNat x y) % 4 = 0 := by omega
  have hd : (4 * pairNat x y) / 4 = pairNat x y := by omega
  simp only [encodeTwoOracle, leqQueryKey, hm, hd, fstNat_pairNat, sndNat_pairNat]

/-- Decoding `encodeTwoOracle` on `predQueryKey x`. -/
@[simp] theorem encodeTwoOracle_pred (O : TwoOracle) (x : Nat) :
    encodeTwoOracle O (predQueryKey x) = O.pred x := by
  have hm : (4 * x + 1) % 4 = 1 := by omega
  have hd : (4 * x + 1) / 4 = x := by omega
  simp only [encodeTwoOracle, predQueryKey, hm, hd]

/-- Decoding `encodeFourOracle` on `leqQueryKey x y`. -/
@[simp] theorem encodeFourOracle_leq (O : FourOracle) (x y : Nat) :
    encodeFourOracle O (leqQueryKey x y) = if O.leq x y then 1 else 0 := by
  have hm : (4 * pairNat x y) % 4 = 0 := by omega
  have hd : (4 * pairNat x y) / 4 = pairNat x y := by omega
  simp only [encodeFourOracle, leqQueryKey, hm, hd, fstNat_pairNat, sndNat_pairNat]

/-- Decoding `encodeFourOracle` on `predQueryKey x`. -/
@[simp] theorem encodeFourOracle_pred (O : FourOracle) (x : Nat) :
    encodeFourOracle O (predQueryKey x) = O.pred x := by
  have hm : (4 * x + 1) % 4 = 1 := by omega
  have hd : (4 * x + 1) / 4 = x := by omega
  simp only [encodeFourOracle, predQueryKey, hm, hd]

/-- Decoding `encodeFourOracle` on `skolem1QueryKey a`. -/
@[simp] theorem encodeFourOracle_sk1 (O : FourOracle) (a : Nat) :
    encodeFourOracle O (skolem1QueryKey a) = O.sk1 a := by
  have hm : (4 * a + 2) % 4 = 2 := by omega
  have hd : (4 * a + 2) / 4 = a := by omega
  simp only [encodeFourOracle, skolem1QueryKey, hm, hd]

/-- Decoding `encodeFourOracle` on `skolem2QueryKey a`. -/
@[simp] theorem encodeFourOracle_sk2 (O : FourOracle) (a : Nat) :
    encodeFourOracle O (skolem2QueryKey a) = O.sk2 a := by
  have hm : (4 * a + 3) % 4 = 3 := by omega
  have hd : (4 * a + 3) / 4 = a := by omega
  simp only [encodeFourOracle, skolem2QueryKey, hm, hd]

/-- Pure `RelPV1Func` computing `4 * f xs`. -/
def relMul4Fn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  .comp .s0 (fun _ => .comp .s0 (fun _ => f))

/-- Pure `RelPV1Func` computing `4 * f xs + 1`. -/
def relMul4Add1Fn {k : Nat} (f : RelPV1Func k) : RelPV1Func k :=
  .comp .s1 (fun _ => .comp .s0 (fun _ => f))

/-- Evaluation of `relMul4Fn`. -/
@[simp] theorem evalRelPV1_relMul4Fn (α : Oracle) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    evalRelPV1 α (relMul4Fn f) xs = 4 * evalRelPV1 α f xs := by
  simp only [relMul4Fn, evalRelPV1_comp, evalRelPV1_s0]; omega

/-- Evaluation of `relMul4Add1Fn`. -/
@[simp] theorem evalRelPV1_relMul4Add1Fn (α : Oracle) {k : Nat} (f : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relMul4Add1Fn f) xs = 4 * evalRelPV1 α f xs + 1 := by
  simp only [relMul4Add1Fn, evalRelPV1_comp, evalRelPV1_s1, evalRelPV1_s0]; omega

/-- Clocked `RelPV1Func` querying `x ≼ y` via `leqQueryKey` with output capped at `1`. -/
def relLeqQueryFn {k : Nat} (x y : RelPV1Func k) : RelPV1Func k :=
  .comp .oracle (relVec2 (relOneFn k) (relMul4Fn (relPairFn x y)))

/-- Clocked `RelPV1Func` querying `h(x)` via `predQueryKey` with output capped at `c`. -/
def relPredQueryFn {k : Nat} (c x : RelPV1Func k) : RelPV1Func k :=
  .comp .oracle (relVec2 c (relMul4Add1Fn x))

/-- Evaluation of `relLeqQueryFn`. -/
@[simp] theorem evalRelPV1_relLeqQueryFn (α : Oracle) {k : Nat} (x y : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relLeqQueryFn x y) xs =
      Nat.min (α (leqQueryKey (evalRelPV1 α x xs) (evalRelPV1 α y xs))) 1 := by
  simp only [relLeqQueryFn, evalRelPV1_comp, evalRelPV1_oracle, relVec2, vec2_zero, vec2_one,
    evalRelPV1_relOneFn, evalRelPV1_relMul4Fn, evalRelPV1_relPairFn, leqQueryKey]

/-- Evaluation of `relPredQueryFn`. -/
@[simp] theorem evalRelPV1_relPredQueryFn (α : Oracle) {k : Nat} (c x : RelPV1Func k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (relPredQueryFn c x) xs =
      Nat.min (α (predQueryKey (evalRelPV1 α x xs))) (evalRelPV1 α c xs) := by
  simp only [relPredQueryFn, evalRelPV1_comp, evalRelPV1_oracle, relVec2, vec2_zero, vec2_one,
    evalRelPV1_relMul4Add1Fn, predQueryKey]

/-- Syntactic `RelPV1Term` querying `x ≼ y` (returns `1` iff `α (leqQueryKey x y) ≥ 1`). -/
def relLeqTerm {ctx : Nat} (x y : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm relOneTerm (.app .s0 (fun _ => .app .s0 (fun _ => relPairTerm x y)))

/-- Syntactic `RelPV1Term` querying `h(x)` bounded by `c`. -/
def relPredTermQ {ctx : Nat} (c x : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm c (.app .s1 (fun _ => .app .s0 (fun _ => x)))

/-- Evaluation of `relLeqTerm`. -/
@[simp] theorem evalRelTerm_relLeqTerm (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (x y : RelPV1Term ctx) :
    evalRelTerm α ρ (relLeqTerm x y) =
      Nat.min (α (leqQueryKey (evalRelTerm α ρ x) (evalRelTerm α ρ y))) 1 := by
  simp only [relLeqTerm, relOracleTerm, relOneTerm, relZeroTerm, evalRelTerm,
    evalRelPV1_oracle, evalRelPV1_s0, evalRelPV1_s1, evalRelPV1_zero, relVec2, vec2_zero,
    vec2_one, evalRelTerm_pair, leqQueryKey]
  have h4 : 2 * (2 * pairNat (evalRelTerm α ρ x) (evalRelTerm α ρ y)) =
      4 * pairNat (evalRelTerm α ρ x) (evalRelTerm α ρ y) := by omega
  rw [h4]

/-- Evaluation of `relPredTermQ`. -/
@[simp] theorem evalRelTerm_relPredTermQ (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (c x : RelPV1Term ctx) :
    evalRelTerm α ρ (relPredTermQ c x) =
      Nat.min (α (predQueryKey (evalRelTerm α ρ x))) (evalRelTerm α ρ c) := by
  simp only [relPredTermQ, relOracleTerm, evalRelTerm, evalRelPV1_oracle,
    evalRelPV1_s0, evalRelPV1_s1, relVec2, vec2_zero, vec2_one, predQueryKey]
  have h4 : 2 * (2 * evalRelTerm α ρ x) + 1 = 4 * evalRelTerm α ρ x + 1 := by omega
  rw [h4]

/-- Partial ordering predicate for a binary relation `leq` on `[c]`. -/
def IsPartialOrderOn (c : Nat) (leq : Nat → Nat → Bool) : Prop :=
  (∀ x < c, leq x x = true) ∧
  (∀ x < c, ∀ y < c, leq x y = true → leq y x = true → x = y) ∧
  (∀ x < c, ∀ y < c, ∀ z < c, leq x y = true → leq y z = true → leq x z = true)

/-- Total ordering predicate for a binary relation `leq` on `[c]`. -/
def IsTotalOrderOn (c : Nat) (leq : Nat → Nat → Bool) : Prop :=
  IsPartialOrderOn c leq ∧ (∀ x < c, ∀ y < c, leq x y = true ∨ leq y x = true)

/-- Existence of a `≼`-minimal element in `[c]`. -/
def HasMinimalOn (c : Nat) (leq : Nat → Nat → Bool) : Prop :=
  ∃ m < c, ∀ x < c, ¬(leq x m = true ∧ x ≠ m)

/-- Strict relation `x ≺ y` induced by `leq`. -/
def strictRel (leq : Nat → Nat → Bool) (x y : Nat) : Prop :=
  leq x y = true ∧ x ≠ y

/-- Counterexample predicate to `HOP` on `[c]` (BKT '14 §2.2 conditions 1–3). -/
def IsHOPViolation (c : Nat) (leq : Nat → Nat → Bool) (h : Nat → Nat) : Prop :=
  IsTotalOrderOn c leq ∧
  (∀ x < c, h x < c ∧ strictRel leq (h x) x) ∧
  (∀ x < c, ∀ y < c, ¬(strictRel leq (h x) y ∧ strictRel leq y x))

/-- Explicit `Σ̂ᵇ₁` witness checker `IsHOPWitness c leq h z` asserting that `z` encodes a concrete
tuple `(x, y, w)` falsifying one of the `HOP` conditions (1–3) on `[c]`. -/
def IsHOPWitness (c : Nat) (leq : Nat → Nat → Bool) (h : Nat → Nat) (z : Nat) : Prop :=
  let x := fstNat z
  let y := fstNat (sndNat z)
  let w := sndNat (sndNat z)
  (x < c ∧ leq x x = false) ∨
  (x < c ∧ y < c ∧ leq x y = true ∧ leq y x = true ∧ x ≠ y) ∨
  (x < c ∧ y < c ∧ w < c ∧ leq x y = true ∧ leq y w = true ∧ leq x w = false) ∨
  (x < c ∧ y < c ∧ leq x y = false ∧ leq y x = false) ∨
  (x < c ∧ (c ≤ h x ∨ leq (h x) x = false ∨ h x = x)) ∨
  (x < c ∧ y < c ∧ leq (h x) y = true ∧ h x ≠ y ∧ leq y x = true ∧ y ≠ x)

/-- Upper bound `pairNat c (pairNat c c)` on canonical `HOP` witnesses `z`. -/
def hopWitnessBound (c : Nat) : Nat := pairNat c (pairNat c c)

private theorem pairNat_mono_le {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    pairNat a₁ b₁ ≤ pairNat a₂ b₂ := by
  unfold pairNat
  dsimp only
  have hmax : max a₁ b₁ ≤ max a₂ b₂ := max_le_max ha hb
  have hL : bitLen (max a₁ b₁) ≤ bitLen (max a₂ b₂) := bitLen_mono hmax
  have hpow : 2 ^ bitLen (max a₁ b₁) ≤ 2 ^ bitLen (max a₂ b₂) := Nat.pow_le_pow_right (by decide) hL
  have hmul : (2 ^ bitLen (max a₁ b₁) + a₁) * 2 ^ bitLen (max a₁ b₁) ≤
      (2 ^ bitLen (max a₂ b₂) + a₂) * 2 ^ bitLen (max a₂ b₂) :=
    Nat.mul_le_mul (Nat.add_le_add hpow ha) hpow
  omega

/-- Exact equivalence between existence of a bounded `HOP` witness and failure of `IsHOPViolation`. -/
theorem exists_hopWitness_iff_not_violation (c : Nat) (leq : Nat → Nat → Bool) (h : Nat → Nat) :
    (∃ z ≤ hopWitnessBound c, IsHOPWitness c leq h z) ↔ ¬ IsHOPViolation c leq h := by
  constructor
  · rintro ⟨z, _, hw⟩ ⟨⟨⟨hrefl, hanti, htrans⟩, htot⟩, hpred, himm⟩
    rcases hw with ⟨hx, hnr⟩ | ⟨hx, hy, hxy, hyx, hne⟩ | ⟨hx, hy, hw', hxy, hyw, hnxw⟩ |
      ⟨hx, hy, hnx, hny⟩ | ⟨hx, hfail⟩ | ⟨hx, hy, h1, h2, h3, h4⟩
    · rw [hrefl _ hx] at hnr; cases hnr
    · exact hne (hanti _ hx _ hy hxy hyx)
    · rw [htrans _ hx _ hy _ hw' hxy hyw] at hnxw; cases hnxw
    · rcases htot _ hx _ hy with h1 | h2
      · rw [h1] at hnx; cases hnx
      · rw [h2] at hny; cases hny
    · obtain ⟨hlt, hle, hne⟩ := hpred _ hx
      rcases hfail with hge | hnf | heq
      · omega
      · rw [hle] at hnf; cases hnf
      · exact hne heq
    · exact himm _ hx _ hy ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · intro hnot
    by_contra hno
    apply hnot
    have hfail : ∀ x y w, x < c → y < c → w < c →
        ¬ IsHOPWitness c leq h (pairNat x (pairNat y w)) := fun x y w hx hy hw hwit =>
      hno ⟨pairNat x (pairNat y w),
        pairNat_mono_le (Nat.le_of_lt hx) (pairNat_mono_le (Nat.le_of_lt hy) (Nat.le_of_lt hw)),
        hwit⟩
    have hfail2 : ∀ x y, x < c → y < c →
        ¬ IsHOPWitness c leq h (pairNat x (pairNat y 0)) := fun x y hx hy =>
      hfail x y 0 hx hy (by omega)
    have hfail1 : ∀ x, x < c → ¬ IsHOPWitness c leq h (pairNat x (pairNat 0 0)) := fun x hx =>
      hfail x 0 0 hx (by omega) (by omega)
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro x hx
      cases hb : leq x x with
      | true => rfl
      | false =>
          exfalso; apply hfail1 x hx
          left; simp only [fstNat_pairNat]; exact ⟨hx, hb⟩
    · intro x hx y hy hxy hyx
      by_contra hne
      apply hfail2 x y hx hy
      right; left; simp only [fstNat_pairNat, sndNat_pairNat]; exact ⟨hx, hy, hxy, hyx, hne⟩
    · intro x hx y hy w hw hxy hyw
      cases hxw : leq x w with
      | true => rfl
      | false =>
          exfalso; apply hfail x y w hx hy hw
          right; right; left; simp only [fstNat_pairNat, sndNat_pairNat]
          exact ⟨hx, hy, hw, hxy, hyw, hxw⟩
    · intro x hx y hy
      cases hxy : leq x y with
      | true => exact Or.inl rfl
      | false =>
          cases hyx : leq y x with
          | true => exact Or.inr rfl
          | false =>
              exfalso; apply hfail2 x y hx hy
              right; right; right; left; simp only [fstNat_pairNat, sndNat_pairNat]
              exact ⟨hx, hy, hxy, hyx⟩
    · intro x hx
      have hsub := hfail1 x hx
      have h1 : ¬ (c ≤ h x) := fun hge => hsub (by
        right; right; right; right; left; simp only [fstNat_pairNat]; exact ⟨hx, Or.inl hge⟩)
      have h2 : leq (h x) x = true := by
        cases hb : leq (h x) x with
        | true => rfl
        | false =>
            exfalso; apply hsub
            right; right; right; right; left; simp only [fstNat_pairNat]
            exact ⟨hx, Or.inr (Or.inl hb)⟩
      have h3 : h x ≠ x := fun heq => hsub (by
        right; right; right; right; left; simp only [fstNat_pairNat]
        exact ⟨hx, Or.inr (Or.inr heq)⟩)
      exact ⟨by omega, h2, h3⟩
    · intro x hx y hy ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      apply hfail2 x y hx hy
      right; right; right; right; right; simp only [fstNat_pairNat, sndNat_pairNat]
      exact ⟨hx, hy, h1, h2, h3, h4⟩

/-- Syntactic `RelBussForm` asserting `a < b` (encoded as `a + 1 ≤ b`). -/
def relLtForm {ctx : Nat} (a b : RelPV1Term ctx) : RelBussForm ctx :=
  .le (relSuccTerm a) b

/-- Syntactic `RelBussForm` asserting `x ≼ y` under the tag-4 encoded oracle. -/
def relLeqOrderForm {ctx : Nat} (x y : RelPV1Term ctx) : RelBussForm ctx :=
  .eq (relLeqTerm x y) relOneTerm

/-- Syntactic `RelBussForm` asserting `x ≺ y` (`x ≼ y ∧ x ≠ y`). -/
def relStrictOrderForm {ctx : Nat} (x y : RelPV1Term ctx) : RelBussForm ctx :=
  .conj (relLeqOrderForm x y) (.neg (.eq x y))

/-- Syntactic quantifier-free body `hopBody : RelBussForm 2` (var 0 = witness `z`, var 1 = `c`)
asserting `c = 0 ∨ IsHOPWitness c ≼ h z`. -/
def hopBody : RelBussForm 2 :=
  let c : RelPV1Term 2 := .var 1
  let z : RelPV1Term 2 := .var 0
  let x := relFstTerm z
  let y := relFstTerm (relSndTerm z)
  let w := relSndTerm (relSndTerm z)
  let hx := relPredTermQ c x
  .disj (.eq c relZeroTerm)
    (.disj (.conj (relLtForm x c) (.neg (relLeqOrderForm x x)))
      (.disj (.conj (relLtForm x c) (.conj (relLtForm y c)
          (.conj (relLeqOrderForm x y) (.conj (relLeqOrderForm y x) (.neg (.eq x y))))))
        (.disj (.conj (relLtForm x c) (.conj (relLtForm y c) (.conj (relLtForm w c)
            (.conj (relLeqOrderForm x y) (.conj (relLeqOrderForm y w)
              (.neg (relLeqOrderForm x w)))))))
          (.disj (.conj (relLtForm x c) (.conj (relLtForm y c)
              (.conj (.neg (relLeqOrderForm x y)) (.neg (relLeqOrderForm y x)))))
            (.disj (.conj (relLtForm x c)
                (.disj (.le c hx) (.disj (.neg (relLeqOrderForm hx x)) (.eq hx x))))
              (.conj (relLtForm x c) (.conj (relLtForm y c)
                (.conj (relStrictOrderForm hx y) (relStrictOrderForm y x)))))))))

/-- Syntactic `RelBussForm 1` (`Σ̂ᵇ₁(α)`) formalizing the Herbrandized Ordering Principle `HOP(c)`. -/
def hopForm : RelBussForm 1 :=
  .exB (relPairTerm (.var 0) (relPairTerm (.var 0) (.var 0))) hopBody

/-- `hopBody` is quantifier-free (`IsRelOpen = true`). -/
theorem hopBody_isRelOpen : IsRelOpen hopBody = true := rfl

/-- `hopForm` is a relativized `Σ₁ᵇ(α)` formula (`IsRelSigma1b = true`). -/
theorem hopForm_isRelSigma1b : IsRelSigma1b hopForm = true := rfl

/-- Standard-model evaluation of `hopForm` relative to any `TwoOracle` `O`. -/
theorem relSat_hopForm_iff (O : TwoOracle) (c : Nat) :
    RelSat (encodeTwoOracle O) (fun _ => c) hopForm ↔
      c = 0 ∨ ¬ IsHOPViolation c O.leq O.pred := by
  have hleq : ∀ u v : Nat,
      Nat.min (encodeTwoOracle O (leqQueryKey u v)) 1 = 1 ↔ O.leq u v = true := fun u v => by
    rw [encodeTwoOracle_leq]; cases O.leq u v <;> simp
  have hpred_eq : ∀ x : Nat,
      (c ≤ Nat.min (O.pred x) c ∨ O.leq (Nat.min (O.pred x) c) x = false ∨ Nat.min (O.pred x) c = x) ↔
      (c ≤ O.pred x ∨ O.leq (O.pred x) x = false ∨ O.pred x = x) := fun x => by
    by_cases hlt : O.pred x < c
    · have hm : Nat.min (O.pred x) c = O.pred x := Nat.min_eq_left (Nat.le_of_lt hlt)
      rw [hm]
    · have hm : Nat.min (O.pred x) c = c := Nat.min_eq_right (by omega)
      rw [hm]; constructor <;> intro _ <;> exact Or.inl (by omega)
  have hbody : ∀ z : Nat,
      RelSat (encodeTwoOracle O) (consEnv z (fun _ => c)) hopBody ↔
        c = 0 ∨ IsHOPWitness c O.leq O.pred z ∨
        (fstNat z < c ∧ fstNat (sndNat z) < c ∧ c ≤ O.pred (fstNat z) ∧
          strictRel O.leq c (fstNat (sndNat z)) ∧ strictRel O.leq (fstNat (sndNat z)) (fstNat z)) := by
    intro z
    have hv1 : consEnv z (fun _ : Fin 1 => c) 1 = c := rfl
    simp only [hopBody, relLtForm, relLeqOrderForm, relStrictOrderForm, RelSat,
      evalRelTerm_relLeqTerm, evalRelTerm_relPredTermQ, encodeTwoOracle_pred,
      evalRelTerm_succ, evalRelTerm_zero, evalRelTerm_one, evalRelTerm_fst, evalRelTerm_snd,
      evalRelTerm, consEnv_zero, consEnv_succ, hv1, hleq]
    have hnot : ∀ b : Bool, (¬ b = true) ↔ b = false := fun b => by cases b <;> simp
    simp only [hnot]
    constructor
    · rintro (hc0 | h1 | h2 | h3 | h4 | h5 | h6)
      · exact Or.inl hc0
      · exact Or.inr (Or.inl (Or.inl ⟨by omega, h1.2⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by omega, by omega, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega, by omega, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h4.2.2⟩)))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, (hpred_eq _).mp h5.2⟩))))))
      · by_cases hlt : O.pred (fstNat z) < c
        · have hm : Nat.min (O.pred (fstNat z)) c = O.pred (fstNat z) :=
            Nat.min_eq_left (Nat.le_of_lt hlt)
          rw [hm] at h6
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by omega, by omega, h6.2.2.1.1, h6.2.2.1.2, h6.2.2.2.1, h6.2.2.2.2⟩))))))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega, Or.inl (by omega)⟩))))))
    · rintro (hc0 | hw | hex)
      · exact Or.inl hc0
      · rcases hw with h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inr (Or.inl ⟨by omega, h1.2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega, by omega, by omega, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h4.2.2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega, (hpred_eq _).mpr h5.2⟩)))))
        · by_cases hlt : O.pred (fstNat z) < c
          · have hm : Nat.min (O.pred (fstNat z)) c = O.pred (fstNat z) :=
              Nat.min_eq_left (Nat.le_of_lt hlt)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by omega, by omega, ⟨by rw [hm]; exact h6.2.2.1, by rw [hm]; exact h6.2.2.2.1⟩,
                ⟨h6.2.2.2.2.1, h6.2.2.2.2.2⟩⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨by omega, (hpred_eq _).mpr (Or.inl (by omega))⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, (hpred_eq _).mpr (Or.inl hex.2.2.1)⟩)))))
  simp only [hopForm, RelSat, evalRelTerm_pair, evalRelTerm]
  rw [← exists_hopWitness_iff_not_violation]
  constructor
  · rintro ⟨z, hz, hsat⟩
    rcases (hbody z).mp hsat with hc0 | hw | hex
    · exact Or.inl hc0
    · exact Or.inr ⟨z, hz, hw⟩
    · exact Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hex.1, Or.inl hex.2.2.1⟩))))⟩
  · rintro (hc0 | ⟨z, hz, hw⟩)
    · exact ⟨0, Nat.zero_le _, (hbody 0).mpr (Or.inl hc0)⟩
    · exact ⟨z, hz, (hbody z).mpr (Or.inr (Or.inl hw))⟩

/-! ## Section 2: Positive Provability (`Proposition 2`, `Theorem 3`, `Proposition 4`, `Proposition 5`) -/

/-! ### Section 2.1: Relativized `T²₂(α)` Calculus & `Proposition 2` / `Proposition 4` -/

/-- Decidable `Σ₂ᵇ(α)` membership predicate on `RelBussForm`, extending `IsRelSigma1b` and
`IsRelPi1b` under conjunction, disjunction, bounded existential, and sharply bounded quantifiers. -/
def IsRelSigma2bStrict : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, φ =>
      if IsRelSigma1b φ || IsRelPi1b φ then true
      else match φ with
        | .conj a b => IsRelSigma2bStrict a && IsRelSigma2bStrict b
        | .disj a b => IsRelSigma2bStrict a && IsRelSigma2bStrict b
        | .impl a b => IsRelPi1b a && IsRelSigma2bStrict b
        | .exB _ a => IsRelSigma2bStrict a
        | .exSharp _ a => IsRelSigma2bStrict a
        | .allSharp _ a => IsRelSigma2bStrict a
        | _ => false

/-- Gentzen sequent calculus `RelT22Proof` for relativized `T²₂(α)` with `RelBasicAx`,
classical propositional rules, bounded quantifiers, `Σ₂ᵇ(α)`-cut, and linear `Σ₂ᵇ(α)-IND`. -/
inductive RelT22Proof : (ctx : Nat) → List (RelBussForm ctx) → List (RelBussForm ctx) → Prop
  | ax {ctx} (φ : RelBussForm ctx) : RelT22Proof ctx [φ] [φ]
  | basic {ctx} (φ : RelBussForm ctx) (h : RelBasicAx ctx φ) : RelT22Proof ctx [] [φ]
  | botL {ctx} : RelT22Proof ctx [.bot] []
  | topR {ctx} : RelT22Proof ctx [] [.top]
  | weakenL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelT22Proof ctx Γ Δ → RelT22Proof ctx (φ :: Γ) Δ
  | weakenR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelT22Proof ctx Γ Δ → RelT22Proof ctx Γ (φ :: Δ)
  | exchangeL {ctx} {Γ Γ' : List (RelBussForm ctx)} (Δ : List (RelBussForm ctx))
      (hp : Γ.Perm Γ') : RelT22Proof ctx Γ Δ → RelT22Proof ctx Γ' Δ
  | exchangeR {ctx} (Γ : List (RelBussForm ctx)) {Δ Δ' : List (RelBussForm ctx)}
      (hp : Δ.Perm Δ') : RelT22Proof ctx Γ Δ → RelT22Proof ctx Γ Δ'
  | contractL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelT22Proof ctx (φ :: φ :: Γ) Δ → RelT22Proof ctx (φ :: Γ) Δ
  | contractR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelT22Proof ctx Γ (φ :: φ :: Δ) → RelT22Proof ctx Γ (φ :: Δ)
  | negL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelT22Proof ctx Γ (φ :: Δ) → RelT22Proof ctx (.neg φ :: Γ) Δ
  | negR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelT22Proof ctx (φ :: Γ) Δ → RelT22Proof ctx Γ (.neg φ :: Δ)
  | conjL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelT22Proof ctx (φ :: ψ :: Γ) Δ → RelT22Proof ctx (.conj φ ψ :: Γ) Δ
  | conjR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelT22Proof ctx Γ (φ :: Δ) → RelT22Proof ctx Γ (ψ :: Δ) →
      RelT22Proof ctx Γ (.conj φ ψ :: Δ)
  | disjL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelT22Proof ctx (φ :: Γ) Δ → RelT22Proof ctx (ψ :: Γ) Δ →
      RelT22Proof ctx (.disj φ ψ :: Γ) Δ
  | disjR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelT22Proof ctx Γ (φ :: ψ :: Δ) → RelT22Proof ctx Γ (.disj φ ψ :: Δ)
  | implL {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelT22Proof ctx Γ (φ :: Δ) → RelT22Proof ctx (ψ :: Γ) Δ →
      RelT22Proof ctx (.impl φ ψ :: Γ) Δ
  | implR {ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelT22Proof ctx (φ :: Γ) (ψ :: Δ) → RelT22Proof ctx Γ (.impl φ ψ :: Δ)
  | eqSubst {ctx} (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelT22Proof ctx [.eq t₁ t₂, φ.subst (relSubstOne t₁)] [φ.subst (relSubstOne t₂)]
  | cut {ctx} (Γ Δ : List (RelBussForm ctx)) (χ : RelBussForm ctx)
      (hok : IsRelSigma2bStrict χ = true) :
      RelT22Proof ctx Γ (χ :: Δ) → RelT22Proof ctx (χ :: Γ) Δ → RelT22Proof ctx Γ Δ
  | ind {ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm (ctx + 1))
      (hok : IsRelSigma2bStrict φ = true) (t : RelPV1Term ctx) :
      RelT22Proof ctx Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelT22Proof (ctx + 1) (φ :: Γ.map weakenRelForm)
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map weakenRelForm) →
      RelT22Proof ctx Γ (φ.subst (relSubstOne t) :: Δ)
  | exBL {ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelT22Proof (ctx + 1)
        ((.le (.var 0) (weakenRelTerm t)) :: φ :: Γ.map weakenRelForm) (Δ.map weakenRelForm) →
      RelT22Proof ctx (.exB t φ :: Γ) Δ
  | exBR {ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelT22Proof ctx Γ (.le u t :: Δ) → RelT22Proof ctx Γ (φ.subst (relSubstOne u) :: Δ) →
      RelT22Proof ctx Γ (.exB t φ :: Δ)
  | allBL {ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelT22Proof ctx Γ (.le u t :: Δ) → RelT22Proof ctx (φ.subst (relSubstOne u) :: Γ) Δ →
      RelT22Proof ctx (.allB t φ :: Γ) Δ
  | allBR {ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
      RelT22Proof (ctx + 1)
        ((.le (.var 0) (weakenRelTerm t)) :: Γ.map weakenRelForm) (φ :: Δ.map weakenRelForm) →
      RelT22Proof ctx Γ (.allB t φ :: Δ)

/-- Standard-model soundness of `RelT22Proof` uniformly across all oracles `α : Oracle`. -/
theorem relT22_sound (α : Oracle) :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelT22Proof ctx Γ Δ →
      ∀ (ρ : Fin ctx → Nat),
        (∀ φ ∈ Γ, RelSat α ρ φ) → ∃ ψ ∈ Δ, RelSat α ρ ψ
  | _, _, _, .ax φ, ρ, hΓ => ⟨φ, List.mem_cons_self, hΓ φ List.mem_cons_self⟩
  | _, _, _, .basic φ h, ρ, _ =>
      ⟨φ, List.mem_cons_self,
        (relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b h)).mp (relBasicAx_sound α ρ h)⟩
  | _, _, _, .botL, ρ, hΓ => False.elim (hΓ .bot List.mem_cons_self)
  | _, _, _, .topR, _, _ => ⟨.top, List.mem_cons_self, trivial⟩
  | _, _, _, .weakenL _ _ _ d, ρ, hΓ =>
      relT22_sound α d ρ (fun ψ hm => hΓ ψ (List.mem_cons_of_mem _ hm))
  | _, _, _, .weakenR _ _ _ d, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d ρ hΓ
      exact ⟨ψ, List.mem_cons_of_mem _ hm, hs⟩
  | _, _, _, .exchangeL _ hp d, ρ, hΓ =>
      relT22_sound α d ρ (fun ψ hm => hΓ ψ (hp.subset hm))
  | _, _, _, .exchangeR _ hp d, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d ρ hΓ
      exact ⟨ψ, hp.subset hm, hs⟩
  | _, _, _, .contractL _ _ φ d, ρ, hΓ =>
      relT22_sound α d ρ fun ψ hm => by
        rcases List.mem_cons.mp hm with heq | hm'
        · rw [heq]; exact hΓ φ List.mem_cons_self
        · exact hΓ ψ hm'
  | _, _, _, .contractR _ _ φ d, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d ρ hΓ
      rcases List.mem_cons.mp hm with heq | hm'
      · rw [heq] at hs; exact ⟨φ, List.mem_cons_self, hs⟩
      · exact ⟨ψ, hm', hs⟩
  | _, _, _, .negL _ _ φ d, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d ρ (fun χ h => hΓ χ (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp hm with heq | hm'
      · rw [heq] at hs; exact False.elim ((hΓ (.neg φ) List.mem_cons_self) hs)
      · exact ⟨ψ, hm', hs⟩
  | _, _, _, .negR _ Δ φ d, ρ, hΓ => by
      by_cases hφ : RelSat α ρ φ
      · obtain ⟨ψ, hm, hs⟩ := relT22_sound α d ρ fun χ h => by
          rcases List.mem_cons.mp h with heq | h'
          · rw [heq]; exact hφ
          · exact hΓ χ h'
        exact ⟨ψ, List.mem_cons_of_mem _ hm, hs⟩
      · exact ⟨.neg φ, List.mem_cons_self, hφ⟩
  | _, _, _, .conjL _ _ φ ψ d, ρ, hΓ =>
      relT22_sound α d ρ fun χ hm => by
        have hpair := hΓ (.conj φ ψ) List.mem_cons_self
        rcases List.mem_cons.mp hm with heq | hm1
        · rw [heq]; exact hpair.1
        · rcases List.mem_cons.mp hm1 with heq2 | hm2
          · rw [heq2]; exact hpair.2
          · exact hΓ χ (List.mem_cons_of_mem _ hm2)
  | _, _, _, .conjR _ _ φ ψ d₁ d₂, ρ, hΓ => by
      obtain ⟨χ₁, hm₁, hs₁⟩ := relT22_sound α d₁ ρ hΓ
      rcases List.mem_cons.mp hm₁ with heq1 | hm₁'
      · rw [heq1] at hs₁
        obtain ⟨χ₂, hm₂, hs₂⟩ := relT22_sound α d₂ ρ hΓ
        rcases List.mem_cons.mp hm₂ with heq2 | hm₂'
        · rw [heq2] at hs₂; exact ⟨.conj φ ψ, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨χ₂, List.mem_cons_of_mem _ hm₂', hs₂⟩
      · exact ⟨χ₁, List.mem_cons_of_mem _ hm₁', hs₁⟩
  | _, _, _, .disjL _ _ φ ψ d₁ d₂, ρ, hΓ => by
      rcases hΓ (.disj φ ψ) List.mem_cons_self with hφ | hψ
      · exact relT22_sound α d₁ ρ fun χ hm => by
          rcases List.mem_cons.mp hm with heq | hm'
          · rw [heq]; exact hφ
          · exact hΓ χ (List.mem_cons_of_mem _ hm')
      · exact relT22_sound α d₂ ρ fun χ hm => by
          rcases List.mem_cons.mp hm with heq | hm'
          · rw [heq]; exact hψ
          · exact hΓ χ (List.mem_cons_of_mem _ hm')
  | _, _, _, .disjR _ _ φ ψ d, ρ, hΓ => by
      obtain ⟨χ, hm, hs⟩ := relT22_sound α d ρ hΓ
      rcases List.mem_cons.mp hm with heq1 | hm1
      · rw [heq1] at hs; exact ⟨.disj φ ψ, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hm1 with heq2 | hm2
        · rw [heq2] at hs; exact ⟨.disj φ ψ, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨χ, List.mem_cons_of_mem _ hm2, hs⟩
  | _, _, _, .implL _ _ φ ψ d₁ d₂, ρ, hΓ => by
      obtain ⟨χ, hm, hs⟩ := relT22_sound α d₁ ρ (fun a h => hΓ a (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp hm with heq | hm'
      · rw [heq] at hs
        exact relT22_sound α d₂ ρ fun a h => by
          rcases List.mem_cons.mp h with heq2 | h'
          · rw [heq2]; exact (hΓ (.impl φ ψ) List.mem_cons_self) hs
          · exact hΓ a (List.mem_cons_of_mem _ h')
      · exact ⟨χ, hm', hs⟩
  | _, _, _, .implR _ _ φ ψ d, ρ, hΓ => by
      by_cases hφ : RelSat α ρ φ
      · obtain ⟨χ, hm, hs⟩ := relT22_sound α d ρ fun a h => by
          rcases List.mem_cons.mp h with heq | h'
          · rw [heq]; exact hφ
          · exact hΓ a h'
        rcases List.mem_cons.mp hm with heq2 | hm'
        · rw [heq2] at hs; exact ⟨.impl φ ψ, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨χ, List.mem_cons_of_mem _ hm', hs⟩
      · exact ⟨.impl φ ψ, List.mem_cons_self, fun h => False.elim (hφ h)⟩
  | _, _, _, .eqSubst t₁ t₂ φ, ρ, hΓ => by
      have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ := hΓ (.eq t₁ t₂) List.mem_cons_self
      have hsat := hΓ (φ.subst (relSubstOne t₁)) (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [relSat_substOne] at hsat
      refine ⟨φ.subst (relSubstOne t₂), List.mem_cons_self, ?_⟩
      rw [relSat_substOne, ← heq]; exact hsat
  | _, _, _, .cut _ _ χ _ d₁ d₂, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d₁ ρ hΓ
      rcases List.mem_cons.mp hm with heq | hm'
      · rw [heq] at hs
        exact relT22_sound α d₂ ρ fun a h => by
          rcases List.mem_cons.mp h with heq2 | h'
          · rw [heq2]; exact hs
          · exact hΓ a h'
      · exact ⟨ψ, hm', hs⟩
  | _, _, _, .ind _ Δ φ _ t d₀ ds, ρ, hΓ => by
      have hstep : ∀ n : Nat, RelSat α (consEnv n ρ) φ ∨ ∃ ψ ∈ Δ, RelSat α ρ ψ := by
        intro n; induction n with
        | zero =>
            obtain ⟨ψ, hm, hs⟩ := relT22_sound α d₀ ρ hΓ
            rcases List.mem_cons.mp hm with heq | hm'
            · rw [heq, relSat_substOne, evalRelTerm_zero] at hs; exact Or.inl hs
            · exact Or.inr ⟨ψ, hm', hs⟩
        | succ m ih =>
            rcases ih with hφ | hΔ
            · obtain ⟨ψ, hm, hs⟩ := relT22_sound α ds (consEnv m ρ) fun a h => by
                rcases List.mem_cons.mp h with heq | h'
                · rw [heq]; exact hφ
                · rcases List.mem_map.mp h' with ⟨g, hg, rfl⟩
                  exact (relSat_weaken α m ρ g).mpr (hΓ g hg)
              rcases List.mem_cons.mp hm with heq | hm'
              · rw [heq, relSat_substZeroInPlace] at hs
                simp only [evalRelTerm_succ, evalRelTerm, consEnv_zero] at hs
                exact Or.inl hs
              · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
                exact Or.inr ⟨δ, hδ, (relSat_weaken α m ρ δ).mp hs⟩
            · exact Or.inr hΔ
      rcases hstep (evalRelTerm α ρ t) with hφ | ⟨ψ, hψ, hs⟩
      · exact ⟨φ.subst (relSubstOne t), List.mem_cons_self, (relSat_substOne α ρ t φ).mpr hφ⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ hψ, hs⟩
  | _, _, _, .exBL _ Δ t φ d, ρ, hΓ => by
      obtain ⟨y, hy, hφ⟩ := hΓ (.exB t φ) List.mem_cons_self
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d (consEnv y ρ) fun a h => by
        rcases List.mem_cons.mp h with heq1 | h1
        · rw [heq1]; simp only [RelSat, evalRelTerm, consEnv_zero, weakenRelTerm,
            evalRelTerm_weaken]; exact hy
        · rcases List.mem_cons.mp h1 with heq2 | h2
          · rw [heq2]; exact hφ
          · rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
            exact (relSat_weaken α y ρ g).mpr (hΓ g (List.mem_cons_of_mem _ hg))
      rcases List.mem_map.mp hm with ⟨δ, hδ, rfl⟩
      exact ⟨δ, hδ, (relSat_weaken α y ρ δ).mp hs⟩
  | _, _, _, .exBR _ _ t u φ d₁ d₂, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d₁ ρ hΓ
      rcases List.mem_cons.mp hm with heq1 | hm'
      · rw [heq1] at hs
        obtain ⟨χ, hm₂, hs₂⟩ := relT22_sound α d₂ ρ hΓ
        rcases List.mem_cons.mp hm₂ with heq2 | hm₂'
        · rw [heq2, relSat_substOne] at hs₂
          exact ⟨.exB t φ, List.mem_cons_self, ⟨evalRelTerm α ρ u, hs, hs₂⟩⟩
        · exact ⟨χ, List.mem_cons_of_mem _ hm₂', hs₂⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ hm', hs⟩
  | _, _, _, .allBL _ _ t u φ d₁ d₂, ρ, hΓ => by
      obtain ⟨ψ, hm, hs⟩ := relT22_sound α d₁ ρ (fun a h => hΓ a (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp hm with heq1 | hm'
      · rw [heq1] at hs
        exact relT22_sound α d₂ ρ fun a h => by
          rcases List.mem_cons.mp h with heq2 | h'
          · rw [heq2]
            exact (relSat_substOne α ρ u φ).mpr
              ((hΓ (.allB t φ) List.mem_cons_self) (evalRelTerm α ρ u) hs)
          · exact hΓ a (List.mem_cons_of_mem _ h')
      · exact ⟨ψ, hm', hs⟩
  | _, _, _, .allBR _ Δ t φ d, ρ, hΓ => by
      by_cases hall : ∀ y ≤ evalRelTerm α ρ t, RelSat α (consEnv y ρ) φ
      · exact ⟨.allB t φ, List.mem_cons_self, hall⟩
      · have hex : ∃ y ≤ evalRelTerm α ρ t, ¬ RelSat α (consEnv y ρ) φ := by
          by_contra hno; exact hall fun y hy => by
            by_contra hnf; exact hno ⟨y, hy, hnf⟩
        obtain ⟨y, hy, hnf⟩ := hex
        obtain ⟨ψ, hm, hs⟩ := relT22_sound α d (consEnv y ρ) fun a h => by
          rcases List.mem_cons.mp h with heq1 | h'
          · rw [heq1]; simp only [RelSat, evalRelTerm, consEnv_zero, weakenRelTerm,
              evalRelTerm_weaken]; exact hy
          · rcases List.mem_map.mp h' with ⟨g, hg, rfl⟩
            exact (relSat_weaken α y ρ g).mpr (hΓ g hg)
        rcases List.mem_cons.mp hm with heq2 | hm'
        · rw [heq2] at hs; exact False.elim (hnf hs)
        · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
          exact ⟨δ, List.mem_cons_of_mem _ hδ, (relSat_weaken α y ρ δ).mp hs⟩

/-- Syntactic `Π₁ᵇ(α)` formula asserting that `m` (var 0) is `≼`-minimal on `[0, k]` (var 1). -/
def relIsMinUpToForm : RelBussForm 2 :=
  .allB (.var 1) (.neg (relStrictOrderForm (.var 0) (.var 1)))

/-- Syntactic `Σ₂ᵇ(α)` formula asserting that `[0, k]` (var 0) has a `≼`-minimal element `m ≤ k`. -/
def relHasMinUpToForm : RelBussForm 1 :=
  .exB (.var 0) relIsMinUpToForm

/-- Syntactic `Π₁ᵇ(α)` transitivity premise on `[0, c]` (`∀ x ≤ c, ∀ y ≤ c, ∀ z ≤ c, ...`). -/
def relTransOnForm : RelBussForm 1 :=
  .allB (.var 0) (.allB (.var 1) (.allB (.var 2)
    (.impl (.conj (relLeqOrderForm (.var 2) (.var 1)) (relLeqOrderForm (.var 1) (.var 0)))
      (relLeqOrderForm (.var 2) (.var 0)))))

/-- Syntactic `Π₁ᵇ(α)` antisymmetry premise on `[0, c]`. -/
def relAntisymOnForm : RelBussForm 1 :=
  .allB (.var 0) (.allB (.var 1)
    (.impl (.conj (relLeqOrderForm (.var 1) (.var 0)) (relLeqOrderForm (.var 0) (.var 1)))
      (.eq (.var 1) (.var 0))))

/-- Syntactic `Π₁ᵇ(α)` irreflexivity/order premise `∀ x ≤ c, h(x) ≤ c ∧ h(x) ≺ x` (no cond. 3). -/
def relPredStrictOnForm : RelBussForm 1 :=
  .allB (.var 0) (.conj (.le (relPredTermQ (.var 1) (.var 0)) (.var 1))
    (relStrictOrderForm (relPredTermQ (.var 1) (.var 0)) (.var 0)))

/-- `relHasMinUpToForm` is `Σ₂ᵇ(α)` (`IsRelSigma2bStrict = true`). -/
theorem relHasMinUpToForm_isRelSigma2b : IsRelSigma2bStrict relHasMinUpToForm = true := rfl

private theorem relT22_weakenL_many {ctx : Nat} (pre Γ Δ : List (RelBussForm ctx))
    (d : RelT22Proof ctx Γ Δ) : RelT22Proof ctx (pre ++ Γ) Δ := by
  induction pre with
  | nil => exact d
  | cons a pre ih => exact .weakenL _ _ a ih

private theorem relT22_weakenR_many {ctx : Nat} (Γ pre Δ : List (RelBussForm ctx))
    (d : RelT22Proof ctx Γ Δ) : RelT22Proof ctx Γ (pre ++ Δ) := by
  induction pre with
  | nil => exact d
  | cons a pre ih => exact .weakenR _ _ a ih

private theorem relT22_ax_mem {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
    (hL : φ ∈ Γ) (hR : φ ∈ Δ) : RelT22Proof ctx Γ Δ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hL
  obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hR
  have d0 : RelT22Proof ctx (φ :: (l₁ ++ l₂)) (φ :: (r₁ ++ r₂)) := by
    have d1 := relT22_weakenL_many (l₁ ++ l₂) [φ] [φ] (.ax φ)
    have d2 := RelT22Proof.exchangeL [φ] (List.perm_append_comm) d1
    have d3 := relT22_weakenR_many (φ :: (l₁ ++ l₂)) (r₁ ++ r₂) [φ] d2
    exact RelT22Proof.exchangeR (φ :: (l₁ ++ l₂)) (List.perm_append_comm) d3
  have hpL : (φ :: (l₁ ++ l₂)).Perm (l₁ ++ φ :: l₂) := List.perm_middle.symm
  have hpR : (φ :: (r₁ ++ r₂)).Perm (r₁ ++ φ :: r₂) := List.perm_middle.symm
  exact .exchangeR _ hpR (.exchangeL _ hpL d0)

private theorem relT22_basic_mem {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
    (hb : RelBasicAx ctx φ) (hR : φ ∈ Δ) : RelT22Proof ctx Γ Δ := by
  obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hR
  have d1 := relT22_weakenL_many Γ [] [φ] (.basic φ hb)
  simp only [List.append_nil] at d1
  have d2 := relT22_weakenR_many Γ (r₁ ++ r₂) [φ] d1
  have d3 := RelT22Proof.exchangeR Γ List.perm_append_comm d2
  exact .exchangeR Γ List.perm_middle.symm d3

private theorem relT22_swapL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {a b : RelBussForm ctx}
    (d : RelT22Proof ctx (b :: a :: Γ) Δ) : RelT22Proof ctx (a :: b :: Γ) Δ :=
  .exchangeL Δ (List.Perm.swap a b Γ) d

private theorem relT22_subst_eq_term {ctx : Nat} (Γ Δ : List (RelBussForm ctx))
    (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1))
    (h1 : RelBussForm.eq t₁ t₂ ∈ Γ) (h2 : φ.subst (relSubstOne t₁) ∈ Γ)
    (h3 : φ.subst (relSubstOne t₂) ∈ Δ) : RelT22Proof ctx Γ Δ := by
  have d0 : RelT22Proof ctx ([.eq t₁ t₂, φ.subst (relSubstOne t₁)] ++ Γ)
      ([φ.subst (relSubstOne t₂)] ++ Δ) :=
    relT22_weakenR_many _ _ _ (relT22_weakenL_many _ _ _ (.eqSubst t₁ t₂ φ) |> fun d =>
      .exchangeL _ List.perm_append_comm d) |> fun d => .exchangeR _ List.perm_append_comm d
  -- Contract the two duplicated left hypotheses and the right formula.
  have hL : ∀ (a : RelBussForm ctx) (L R : List (RelBussForm ctx)),
      a ∈ L → RelT22Proof ctx (a :: L) R → RelT22Proof ctx L R := fun a L R hm d => by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
    have hp1 : (a :: l₁ ++ a :: l₂).Perm (a :: a :: (l₁ ++ l₂)) :=
      List.Perm.cons a List.perm_middle
    have hp2 : (a :: (l₁ ++ l₂)).Perm (l₁ ++ a :: l₂) := List.perm_middle.symm
    exact .exchangeL R hp2 (.contractL _ R a (.exchangeL R hp1 d))
  have hR : ∀ (a : RelBussForm ctx) (L R : List (RelBussForm ctx)),
      a ∈ R → RelT22Proof ctx L (a :: R) → RelT22Proof ctx L R := fun a L R hm d => by
    obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hm
    have hp1 : (a :: r₁ ++ a :: r₂).Perm (a :: a :: (r₁ ++ r₂)) :=
      List.Perm.cons a List.perm_middle
    have hp2 : (a :: (r₁ ++ r₂)).Perm (r₁ ++ a :: r₂) := List.perm_middle.symm
    exact .exchangeR L hp2 (.contractR L _ a (.exchangeR L hp1 d))
  exact hR _ _ _ h3 (hL _ _ _ h2 (hL _ _ _ (List.mem_cons_of_mem _ h1) d0))

private theorem relT22_le_succ_cases {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (a b : RelPV1Term ctx) (hle : RelBussForm.le a (relSuccTerm b) ∈ Γ)
    (dLe : RelT22Proof ctx (.le a b :: Γ) Δ) (dEq : RelT22Proof ctx (.eq a (relSuccTerm b) :: Γ) Δ) :
    RelT22Proof ctx Γ Δ := by
  have hdisj : RelT22Proof ctx (.disj (.le a b) (.eq a (relSuccTerm b)) :: Γ) Δ :=
    .disjL Γ Δ (.le a b) (.eq a (relSuccTerm b)) dLe dEq
  have himpl : RelT22Proof ctx
      (.impl (.le a (relSuccTerm b)) (.disj (.le a b) (.eq a (relSuccTerm b))) :: Γ) Δ :=
    .implL Γ Δ _ _ (relT22_ax_mem (.le a (relSuccTerm b)) hle List.mem_cons_self) hdisj
  have hax : RelT22Proof ctx Γ
      (.impl (.le a (relSuccTerm b)) (.disj (.le a b) (.eq a (relSuccTerm b))) :: Δ) :=
    relT22_basic_mem _ (.leSuccIff a b) List.mem_cons_self
  exact .cut Γ Δ _ rfl hax himpl

private theorem relT22_le_of_le_succ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (a b : RelPV1Term ctx) (hle : RelBussForm.le a b ∈ Γ)
    (hR : RelBussForm.le a (relSuccTerm b) ∈ Δ) : RelT22Proof ctx Γ Δ := by
  have himpl : RelT22Proof ctx (.impl (.le a b) (.le a (relSuccTerm b)) :: Γ) Δ :=
    .implL Γ Δ _ _ (relT22_ax_mem _ hle List.mem_cons_self)
      (relT22_ax_mem _ List.mem_cons_self hR)
  have hax : RelT22Proof ctx Γ (.impl (.le a b) (.le a (relSuccTerm b)) :: Δ) :=
    relT22_basic_mem _ (.leOfLePredSucc a b) List.mem_cons_self
  exact .cut Γ Δ _ rfl hax himpl

private theorem relT22_le_trans {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (a b c : RelPV1Term ctx) (h1 : RelBussForm.le a b ∈ Γ) (h2 : RelBussForm.le b c ∈ Γ)
    (hR : RelBussForm.le a c ∈ Δ) : RelT22Proof ctx Γ Δ := by
  have hconj : RelT22Proof ctx Γ (.conj (.le a b) (.le b c) :: Δ) :=
    .conjR Γ Δ _ _ (relT22_ax_mem _ h1 List.mem_cons_self)
      (relT22_ax_mem _ h2 List.mem_cons_self)
  have himpl : RelT22Proof ctx (.impl (.conj (.le a b) (.le b c)) (.le a c) :: Γ) Δ :=
    .implL Γ Δ _ _ hconj (relT22_ax_mem _ List.mem_cons_self hR)
  have hax : RelT22Proof ctx Γ (.impl (.conj (.le a b) (.le b c)) (.le a c) :: Δ) :=
    relT22_basic_mem _ (.leTrans a b c) List.mem_cons_self
  exact .cut Γ Δ _ rfl hax himpl

private theorem relPV1Term_subst_rename {c₁ c₂ c₃ : Nat} (r : Fin c₁ → Fin c₂)
    (σ : Fin c₂ → RelPV1Term c₃) :
    ∀ t : RelPV1Term c₁, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]
      congr 1; funext j; exact relPV1Term_subst_rename r σ (args j)

private theorem relPV1Term_subst_var {c : Nat} :
    ∀ t : RelPV1Term c, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ args => by
      simp only [RelPV1Term.subst]
      congr 1; funext j; exact relPV1Term_subst_var (args j)

private theorem relPV1Term_weaken_substOne {c : Nat} (t u : RelPV1Term c) :
    (weakenRelTerm t).subst (relSubstOne u) = t := by
  unfold weakenRelTerm; rw [relPV1Term_subst_rename]; exact relPV1Term_subst_var t

private theorem relT22_eq_symm {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (a b : RelPV1Term ctx) (h1 : RelBussForm.eq a b ∈ Γ)
    (hR : RelBussForm.eq b a ∈ Δ) : RelT22Proof ctx Γ Δ := by
  have hsub : RelT22Proof ctx (.eq a a :: Γ) Δ :=
    relT22_subst_eq_term (.eq a a :: Γ) Δ a b (.eq (.var 0) (weakenRelTerm a))
      (List.mem_cons_of_mem _ h1)
      (by
        change RelBussForm.eq a ((weakenRelTerm a).subst (relSubstOne a)) ∈ _
        rw [relPV1Term_weaken_substOne]; exact List.mem_cons_self)
      (by
        change RelBussForm.eq b ((weakenRelTerm a).subst (relSubstOne b)) ∈ _
        rw [relPV1Term_weaken_substOne]; exact hR)
  exact .cut Γ Δ (.eq a a) rfl (relT22_basic_mem _ (.eqRefl a) List.mem_cons_self) hsub

private theorem relVec2_comp {α β : Type} (f : α → β) (a b : α) :
    (fun j : Fin 2 => f (relVec2 a b j)) = relVec2 (f a) (f b) := by
  funext j; fin_cases j <;> rfl

private theorem relZeroTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relZeroTerm (ctx := c₁)).rename r = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.rename]; congr 1; funext j; exact Fin.elim0 j

private theorem relZeroTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) :
    (relZeroTerm (ctx := c₁)).subst σ = relZeroTerm := by
  simp only [relZeroTerm, RelPV1Term.subst]; congr 1; funext j; exact Fin.elim0 j

private theorem relOneTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (relOneTerm (ctx := c₁)).rename r = relOneTerm := by
  simp only [relOneTerm, RelPV1Term.rename, relZeroTerm_rename]

private theorem relOneTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) :
    (relOneTerm (ctx := c₁)).subst σ = relOneTerm := by
  simp only [relOneTerm, RelPV1Term.subst, relZeroTerm_subst]

private theorem relPairTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relPairTerm a b).subst σ = relPairTerm (a.subst σ) (b.subst σ) := by
  simp only [relPairTerm, RelPV1Term.subst, relVec2_comp]

private theorem relOracleTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relOracleTerm a b).subst σ = relOracleTerm (a.subst σ) (b.subst σ) := by
  simp only [relOracleTerm, RelPV1Term.subst, relVec2_comp]

private theorem relPairTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relPairTerm a b).rename r = relPairTerm (a.rename r) (b.rename r) := by
  simp only [relPairTerm, RelPV1Term.rename, relVec2_comp]

private theorem relOracleTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relOracleTerm a b).rename r = relOracleTerm (a.rename r) (b.rename r) := by
  simp only [relOracleTerm, RelPV1Term.rename, relVec2_comp]

private theorem relPredTermQ_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (c x : RelPV1Term c₁) :
    (relPredTermQ c x).rename r = relPredTermQ (c.rename r) (x.rename r) := by
  simp only [relPredTermQ, relOracleTerm_rename, RelPV1Term.rename]

private theorem relPredTermQ_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (c x : RelPV1Term c₁) :
    (relPredTermQ c x).subst σ = relPredTermQ (c.subst σ) (x.subst σ) := by
  simp only [relPredTermQ, relOracleTerm_subst, RelPV1Term.subst]

private theorem relLeqOrderForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relLeqOrderForm a b).rename r = relLeqOrderForm (a.rename r) (b.rename r) := by
  simp only [relLeqOrderForm, relLeqTerm, RelBussForm.rename, relOracleTerm_rename,
    relOneTerm_rename, RelPV1Term.rename, relPairTerm_rename]

private theorem relStrictOrderForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relStrictOrderForm a b).rename r = relStrictOrderForm (a.rename r) (b.rename r) := by
  simp only [relStrictOrderForm, RelBussForm.rename, relLeqOrderForm_rename]

private theorem relLeqOrderForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relLeqOrderForm a b).subst σ = relLeqOrderForm (a.subst σ) (b.subst σ) := by
  simp only [relLeqOrderForm, relLeqTerm, RelBussForm.subst, relOracleTerm_subst,
    relOneTerm_subst, RelPV1Term.subst, relPairTerm_subst]

private theorem relStrictOrderForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (a b : RelPV1Term c₁) :
    (relStrictOrderForm a b).subst σ = relStrictOrderForm (a.subst σ) (b.subst σ) := by
  simp only [relStrictOrderForm, RelBussForm.subst, relLeqOrderForm_subst]

private theorem relSuccTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (t : RelPV1Term c₁) :
    (relSuccTerm t).rename r = relSuccTerm (t.rename r) := by
  simp only [relSuccTerm, RelPV1Term.rename, relVec2_comp, relOneTerm_rename]

private theorem relT22_succ_le_to_le {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (a b : RelPV1Term ctx) (h : RelBussForm.le (relSuccTerm a) b ∈ Γ)
    (hR : RelBussForm.le a b ∈ Δ) : RelT22Proof ctx Γ Δ := by
  exact .cut Γ Δ (.impl (.le (relSuccTerm a) b) (.conj (.le a b) (.neg (.eq a b)))) rfl
    (relT22_basic_mem _ (.succLeToLt a b) List.mem_cons_self)
    (.implL Γ Δ _ _ (relT22_ax_mem _ h List.mem_cons_self)
      (.conjL Γ Δ _ _ (relT22_ax_mem _ List.mem_cons_self hR)))

private theorem relT22_contradict_neg {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm ctx) (hφ : IsRelSigma2bStrict (.neg φ) = true)
    (hpos : φ ∈ Γ) (hneg : RelBussForm.neg φ ∈ Γ) : RelT22Proof ctx Γ Δ :=
  .cut Γ Δ (.neg φ) hφ (relT22_ax_mem _ hneg List.mem_cons_self)
    (.negL Γ Δ φ (relT22_ax_mem _ hpos List.mem_cons_self))

private theorem relT22_cut_memL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm ctx) (hφ : IsRelSigma2bStrict φ = true) (hmem : φ ∈ Γ)
    (d : RelT22Proof ctx (φ :: Γ) Δ) : RelT22Proof ctx Γ Δ :=
  .cut Γ Δ φ hφ (relT22_ax_mem φ hmem List.mem_cons_self) d

private theorem weaken3_relTransOnForm :
    weakenRelForm (weakenRelForm (weakenRelForm relTransOnForm)) =
      .allB (.var 3) (.allB (.var 4) (.allB (.var 5)
        (.impl (.conj (relLeqOrderForm (.var 2) (.var 1)) (relLeqOrderForm (.var 1) (.var 0)))
          (relLeqOrderForm (.var 2) (.var 0))))) := by
  have h12 : (1 : Fin 2) = Fin.succ 0 := rfl
  have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h23 : (2 : Fin 3) = Fin.succ 1 := rfl
  have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h24 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h34 : (3 : Fin 4) = Fin.succ 2 := rfl
  have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
  have h25 : (2 : Fin 5) = Fin.succ 1 := rfl
  have h35 : (3 : Fin 5) = Fin.succ 2 := rfl
  have h45 : (4 : Fin 5) = Fin.succ 3 := rfl
  have h16 : (1 : Fin 6) = Fin.succ 0 := rfl
  have h26 : (2 : Fin 6) = Fin.succ 1 := rfl
  have h36 : (3 : Fin 6) = Fin.succ 2 := rfl
  have h46 : (4 : Fin 6) = Fin.succ 3 := rfl
  have h56 : (5 : Fin 6) = Fin.succ 4 := rfl
  simp only [weakenRelForm, relTransOnForm, RelBussForm.rename, RelPV1Term.rename,
    relLeqOrderForm_rename, liftRen, h12, h13, h23, h14, h24, h34, h15, h25, h35, h45,
    h16, h26, h36, h46, h56, Fin.cases_zero, Fin.cases_succ]
  rfl

private theorem weaken3_relAntisymOnForm :
    weakenRelForm (weakenRelForm (weakenRelForm relAntisymOnForm)) =
      .allB (.var 3) (.allB (.var 4)
        (.impl (.conj (relLeqOrderForm (.var 1) (.var 0)) (relLeqOrderForm (.var 0) (.var 1)))
          (.eq (.var 1) (.var 0)))) := by
  have h12 : (1 : Fin 2) = Fin.succ 0 := rfl
  have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h23 : (2 : Fin 3) = Fin.succ 1 := rfl
  have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h24 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h34 : (3 : Fin 4) = Fin.succ 2 := rfl
  have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
  have h25 : (2 : Fin 5) = Fin.succ 1 := rfl
  have h35 : (3 : Fin 5) = Fin.succ 2 := rfl
  have h45 : (4 : Fin 5) = Fin.succ 3 := rfl
  simp only [weakenRelForm, relAntisymOnForm, RelBussForm.rename, RelPV1Term.rename,
    relLeqOrderForm_rename, liftRen, h12, h13, h23, h14, h24, h34, h15, h25, h35, h45,
    Fin.cases_zero, Fin.cases_succ]
  rfl

private theorem relPV1Term_weaken2_liftSubst {c : Nat} (x y : RelPV1Term c) :
    (weakenRelTerm (weakenRelTerm x)).subst (liftRelSubst (relSubstOne y)) = weakenRelTerm x := by
  unfold weakenRelTerm liftRelSubst relSubstOne
  rw [relPV1Term_subst_rename, relPV1Term_subst_rename]
  simp only [Fin.cases_succ]
  induction x with
  | var i => rfl
  | app f args ih =>
      simp only [RelPV1Term.subst, RelPV1Term.rename]
      congr 1; funext j; exact ih j

private theorem relT22_apply_trans4 {Γ Δ : List (RelBussForm 4)} (x y z : RelPV1Term 4)
    (htr : weakenRelForm (weakenRelForm (weakenRelForm relTransOnForm)) ∈ Γ)
    (hx : RelT22Proof 4 Γ (.le x (.var 3) :: Δ))
    (hy : RelT22Proof 4 Γ (.le y (.var 3) :: Δ))
    (hz : RelT22Proof 4 Γ (.le z (.var 3) :: Δ))
    (hxy : relLeqOrderForm x y ∈ Γ) (hyz : relLeqOrderForm y z ∈ Γ)
    (hR : relLeqOrderForm x z ∈ Δ) : RelT22Proof 4 Γ Δ := by
  apply relT22_cut_memL _ rfl htr
  rw [weaken3_relTransOnForm]
  apply RelT22Proof.allBL _ _ (.var 3) x _ hx
  have h1 : (RelBussForm.allB (ctx := 5) (.var 4) (.allB (.var 5)
      (.impl (.conj (relLeqOrderForm (.var 2) (.var 1)) (relLeqOrderForm (.var 1) (.var 0)))
        (relLeqOrderForm (.var 2) (.var 0))))).subst (relSubstOne x) =
      .allB (.var 3) (.allB (.var 4)
        (.impl (.conj (relLeqOrderForm (weakenRelTerm (weakenRelTerm x)) (.var 1))
          (relLeqOrderForm (.var 1) (.var 0)))
          (relLeqOrderForm (weakenRelTerm (weakenRelTerm x)) (.var 0)))) := by
    have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
    have h25 : (2 : Fin 5) = Fin.succ 1 := rfl
    have h35 : (3 : Fin 5) = Fin.succ 2 := rfl
    have h45 : (4 : Fin 5) = Fin.succ 3 := rfl
    have h16 : (1 : Fin 6) = Fin.succ 0 := rfl
    have h26 : (2 : Fin 6) = Fin.succ 1 := rfl
    have h36 : (3 : Fin 6) = Fin.succ 2 := rfl
    have h46 : (4 : Fin 6) = Fin.succ 3 := rfl
    have h56 : (5 : Fin 6) = Fin.succ 4 := rfl
    have h17 : (1 : Fin 7) = Fin.succ 0 := rfl
    have h27 : (2 : Fin 7) = Fin.succ 1 := rfl
    simp only [RelBussForm.subst, RelPV1Term.subst, relLeqOrderForm_subst, liftRelSubst,
      relSubstOne, weakenRelTerm, h15, h25, h35, h45, h16, h26, h36, h46, h56, h17, h27,
      Fin.cases_zero, Fin.cases_succ, RelPV1Term.rename]
  rw [h1]
  apply RelT22Proof.allBL _ _ (.var 3) y _ hy
  have h2 : (RelBussForm.allB (ctx := 5) (.var 4)
      (.impl (.conj (relLeqOrderForm (weakenRelTerm (weakenRelTerm x)) (.var 1))
        (relLeqOrderForm (.var 1) (.var 0)))
        (relLeqOrderForm (weakenRelTerm (weakenRelTerm x)) (.var 0)))).subst (relSubstOne y) =
      .allB (.var 3)
        (.impl (.conj (relLeqOrderForm (weakenRelTerm x) (weakenRelTerm y))
          (relLeqOrderForm (weakenRelTerm y) (.var 0)))
          (relLeqOrderForm (weakenRelTerm x) (.var 0))) := by
    have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
    have h25 : (2 : Fin 5) = Fin.succ 1 := rfl
    have h35 : (3 : Fin 5) = Fin.succ 2 := rfl
    have h45 : (4 : Fin 5) = Fin.succ 3 := rfl
    have h16 : (1 : Fin 6) = Fin.succ 0 := rfl
    simp only [RelBussForm.subst, relLeqOrderForm_subst, relPV1Term_weaken2_liftSubst]
    simp only [RelPV1Term.subst, liftRelSubst, relSubstOne, weakenRelTerm, h15, h25, h35, h45, h16,
      Fin.cases_zero, Fin.cases_succ]
  rw [h2]
  apply RelT22Proof.allBL _ _ (.var 3) z _ hz
  have h3 : (RelBussForm.impl (ctx := 5)
      (.conj (relLeqOrderForm (weakenRelTerm x) (weakenRelTerm y))
        (relLeqOrderForm (weakenRelTerm y) (.var 0)))
      (relLeqOrderForm (weakenRelTerm x) (.var 0))).subst (relSubstOne z) =
      .impl (.conj (relLeqOrderForm x y) (relLeqOrderForm y z)) (relLeqOrderForm x z) := by
    simp only [RelBussForm.subst, RelPV1Term.subst, relLeqOrderForm_subst,
      relPV1Term_weaken_substOne, relSubstOne, Fin.cases_zero]
  rw [h3]
  apply RelT22Proof.implL
  · exact .conjR _ _ _ _ (relT22_ax_mem _ hxy List.mem_cons_self)
      (relT22_ax_mem _ hyz List.mem_cons_self)
  · exact relT22_ax_mem _ List.mem_cons_self hR

private theorem relT22_apply_antisym4 {Γ Δ : List (RelBussForm 4)} (x y : RelPV1Term 4)
    (hant : weakenRelForm (weakenRelForm (weakenRelForm relAntisymOnForm)) ∈ Γ)
    (hx : RelT22Proof 4 Γ (.le x (.var 3) :: Δ))
    (hy : RelT22Proof 4 Γ (.le y (.var 3) :: Δ))
    (hxy : relLeqOrderForm x y ∈ Γ) (hyx : relLeqOrderForm y x ∈ Γ)
    (hR : RelBussForm.eq x y ∈ Δ) : RelT22Proof 4 Γ Δ := by
  apply relT22_cut_memL _ rfl hant
  rw [weaken3_relAntisymOnForm]
  apply RelT22Proof.allBL _ _ (.var 3) x _ hx
  have h1 : (RelBussForm.allB (ctx := 5) (.var 4)
      (.impl (.conj (relLeqOrderForm (.var 1) (.var 0)) (relLeqOrderForm (.var 0) (.var 1)))
        (.eq (.var 1) (.var 0)))).subst (relSubstOne x) =
      .allB (.var 3)
        (.impl (.conj (relLeqOrderForm (weakenRelTerm x) (.var 0))
          (relLeqOrderForm (.var 0) (weakenRelTerm x)))
          (.eq (weakenRelTerm x) (.var 0))) := by
    have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
    have h25 : (2 : Fin 5) = Fin.succ 1 := rfl
    have h35 : (3 : Fin 5) = Fin.succ 2 := rfl
    have h45 : (4 : Fin 5) = Fin.succ 3 := rfl
    have h16 : (1 : Fin 6) = Fin.succ 0 := rfl
    simp only [RelBussForm.subst, RelPV1Term.subst, relLeqOrderForm_subst, liftRelSubst,
      relSubstOne, weakenRelTerm, h15, h25, h35, h45, h16, Fin.cases_zero, Fin.cases_succ]
  rw [h1]
  apply RelT22Proof.allBL _ _ (.var 3) y _ hy
  have h2 : (RelBussForm.impl (ctx := 5)
      (.conj (relLeqOrderForm (weakenRelTerm x) (.var 0))
        (relLeqOrderForm (.var 0) (weakenRelTerm x)))
      (.eq (weakenRelTerm x) (.var 0))).subst (relSubstOne y) =
      .impl (.conj (relLeqOrderForm x y) (relLeqOrderForm y x)) (.eq x y) := by
    simp only [RelBussForm.subst, RelPV1Term.subst, relLeqOrderForm_subst,
      relPV1Term_weaken_substOne, relSubstOne, Fin.cases_zero]
  rw [h2]
  apply RelT22Proof.implL
  · exact .conjR _ _ _ _ (relT22_ax_mem _ hxy List.mem_cons_self)
      (relT22_ax_mem _ hyx List.mem_cons_self)
  · exact relT22_ax_mem _ List.mem_cons_self hR

private theorem relT22_apply_min4 {Γ Δ : List (RelBussForm 4)} (x : RelPV1Term 4)
    (hmin : weakenRelForm (.allB (.var 1) (.neg (relStrictOrderForm (.var 0) (.var 1)))) ∈ Γ)
    (hxk : RelBussForm.le x (.var 2) ∈ Γ)
    (hxm : relLeqOrderForm x (.var 1) ∈ Γ)
    (hne : RelBussForm.neg (.eq x (.var 1)) ∈ Γ) : RelT22Proof 4 Γ Δ := by
  apply relT22_cut_memL _ rfl hmin
  have hw : weakenRelForm (.allB (ctx := 3) (.var 1)
      (.neg (relStrictOrderForm (.var 0) (.var 1)))) =
      .allB (.var 2) (.neg (relStrictOrderForm (.var 0) (.var 2))) := by
    have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
    simp only [weakenRelForm, RelBussForm.rename, RelPV1Term.rename, relStrictOrderForm_rename,
      liftRen, h13, h14, Fin.cases_zero, Fin.cases_succ]
    rfl
  rw [hw]
  apply RelT22Proof.allBL _ _ (.var 2) x _ (relT22_ax_mem _ hxk List.mem_cons_self)
  have hs : (RelBussForm.neg (ctx := 5) (relStrictOrderForm (.var 0) (.var 2))).subst
      (relSubstOne x) = .neg (relStrictOrderForm x (.var 1)) := by
    have h25 : (2 : Fin 5) = Fin.succ 1 := rfl
    simp only [RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst, relSubstOne, h25,
      Fin.cases_zero, Fin.cases_succ]
  rw [hs]
  apply RelT22Proof.negL
  exact .conjR _ _ _ _ (relT22_ax_mem _ hxm List.mem_cons_self)
    (relT22_ax_mem _ hne List.mem_cons_self)

/-- **Proposition 2 (BKT '14, `T²₂(α) ⊢ OP`):**
Constructs an explicit syntactic `RelT22Proof` deriving `∃ m ≤ c, ∀ x ≤ c, ¬(x ≺ m)` from
transitivity and antisymmetry of `≼` on `[0, c]`, using a single linear `Σ₂ᵇ(α)`-induction on `k`. -/
theorem bkt14_prop2_relT22_proves_op :
    RelT22Proof 1 [relTransOnForm, relAntisymOnForm] [relHasMinUpToForm] := by
  -- Prove `k ≤ c, Trans(c), Antisym(c) ⊢ ∃ m ≤ k, ∀ x ≤ k, ¬(x ≺ m)` by linear `Σ₂ᵇ`-IND on `k`.
  let baseCtx : RelBussForm 2 :=
    .impl (.le (.var 0) (.var 1))
      (.exB (.var 0) (.allB (.var 1) (.neg (relStrictOrderForm (.var 0) (.var 1)))))
  have hbase_s2 : IsRelSigma2bStrict baseCtx = true := rfl
  -- Base case `k = 0`: witness `m = 0` is minimal on `[0, 0]`.
  have dBase : RelT22Proof 1 [relTransOnForm, relAntisymOnForm]
      [baseCtx.subst (relSubstOne relZeroTerm)] := by
    have h0_eq : baseCtx.subst (relSubstOne relZeroTerm) =
        .impl (.le relZeroTerm (.var 0))
          (.exB relZeroTerm
            (.allB relZeroTerm (.neg (relStrictOrderForm (.var 0) (.var 1))))) := by
      have h12 : (1 : Fin 2) = Fin.succ 0 := rfl
      have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
      have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
      simp only [baseCtx, RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst,
        liftRelSubst, relSubstOne, weakenRelTerm, h12, h13, h14, Fin.cases_zero, Fin.cases_succ,
        RelPV1Term.rename, relZeroTerm_rename]
    rw [h0_eq]
    apply RelT22Proof.implR
    apply RelT22Proof.exBR _ _ _ relZeroTerm
    · exact relT22_basic_mem _ (.leRefl relZeroTerm) List.mem_cons_self
    · have h1_eq : (RelBussForm.allB (ctx := 2) relZeroTerm
          (.neg (relStrictOrderForm (.var 0) (.var 1)))).subst (relSubstOne relZeroTerm) =
          .allB relZeroTerm (.neg (relStrictOrderForm (.var 0) relZeroTerm)) := by
        have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
        simp only [RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst,
          liftRelSubst, relSubstOne, weakenRelTerm, h13, Fin.cases_zero, Fin.cases_succ,
          RelPV1Term.rename, relZeroTerm_subst, relZeroTerm_rename]
      rw [h1_eq]
      apply RelT22Proof.allBR
      apply RelT22Proof.negR
      apply RelT22Proof.conjL
      -- From `x ≤ 0` and `0 ≤ x`, antisymmetry of `≤` yields `x = 0`, contradicting `¬(x = 0)`.
      apply relT22_swapL
      apply RelT22Proof.negL
      exact .cut _ _
        (.impl (.conj (.le (.var (0 : Fin 2)) relZeroTerm) (.le relZeroTerm (.var (0 : Fin 2))))
          (.eq (.var (0 : Fin 2)) relZeroTerm)) rfl
        (relT22_basic_mem _ (.leAntisym (.var (0 : Fin 2)) relZeroTerm) List.mem_cons_self)
        (.implL _ _ _ _
          (.conjR _ _ _ _
            (relT22_ax_mem (.le (.var (0 : Fin 2)) relZeroTerm)
              (by
                rw [← relZeroTerm_rename (r := Fin.succ)]
                exact List.mem_cons_of_mem _ List.mem_cons_self)
              List.mem_cons_self)
            (relT22_basic_mem _ (.leZero (.var (0 : Fin 2))) List.mem_cons_self))
          (relT22_ax_mem _ List.mem_cons_self List.mem_cons_self))
  -- Inductive step: `baseCtx(k) ⊢ baseCtx(k + 1)` with free variables `(k = var 0, c = var 1)`.
  have dStep : RelT22Proof 2
      (baseCtx :: ([relTransOnForm, relAntisymOnForm].map weakenRelForm))
      [baseCtx.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))] := by
    let k : RelPV1Term 2 := .var 0
    let c : RelPV1Term 2 := .var 1
    let ks : RelPV1Term 2 := relSuccTerm k
    have hgoal_eq : baseCtx.subst (relSubstZeroInPlace ks) =
        .impl (.le ks c)
          (.exB ks (.allB (weakenRelTerm ks)
            (.neg (relStrictOrderForm (.var 0) (.var 1))))) := by
      have h12 : (1 : Fin 2) = Fin.succ 0 := rfl
      have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
      have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
      simp only [baseCtx, RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst,
        liftRelSubst, relSubstZeroInPlace, weakenRelTerm, h12, h13, h14, Fin.cases_zero,
        Fin.cases_succ, RelPV1Term.rename, ks, k, c]
    rw [hgoal_eq]
    apply RelT22Proof.implR
    apply relT22_swapL
    apply RelT22Proof.implL
    · exact relT22_succ_le_to_le k c List.mem_cons_self List.mem_cons_self
    · apply RelT22Proof.exBL
      let m3 : RelPV1Term 3 := .var 0
      let k3 : RelPV1Term 3 := .var 1
      let ks3 : RelPV1Term 3 := relSuccTerm k3
      have hw_ex : weakenRelForm (.exB ks (.allB (weakenRelTerm ks)
          (.neg (relStrictOrderForm (.var 0) (.var 1))))) =
          .exB ks3 (.allB (weakenRelTerm ks3)
            (.neg (relStrictOrderForm (.var 0) (.var 1)))) := by
        have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
        have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
        have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
        simp only [weakenRelForm, weakenRelTerm, RelBussForm.rename, relStrictOrderForm_rename,
          relSuccTerm_rename, liftRen, h13, h14, h15, Fin.cases_zero, Fin.cases_succ,
          RelPV1Term.rename, ks, ks3, k, k3]
      simp only [List.map_cons, List.map_nil]
      rw [hw_ex]
      -- Case split on `ks3 ≼ m3`.
      apply RelT22Proof.cut _ _ (.disj (relLeqOrderForm ks3 m3) (.neg (relLeqOrderForm ks3 m3)))
        rfl (relT22_basic_mem _ (.eqDec (relLeqTerm ks3 m3) relOneTerm) List.mem_cons_self)
      apply RelT22Proof.disjL
      · -- Case 1: `ks3 ≼ m3`. Witness `ks3` is minimal on `[0, ks3]`.
        apply RelT22Proof.exBR _ _ ks3 ks3
        · exact relT22_basic_mem _ (.leRefl ks3) List.mem_cons_self
        · have hsub1 : (RelBussForm.allB (ctx := 4) (weakenRelTerm ks3)
              (.neg (relStrictOrderForm (.var 0) (.var 1)))).subst (relSubstOne ks3) =
              .allB ks3 (.neg (relStrictOrderForm (.var 0) (weakenRelTerm ks3))) := by
            have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
            rw [RelBussForm.subst, relPV1Term_weaken_substOne]
            simp only [RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst,
              liftRelSubst, relSubstOne, weakenRelTerm, h15, Fin.cases_zero, Fin.cases_succ]
          rw [hsub1]
          apply RelT22Proof.allBR
          let x4 : RelPV1Term 4 := .var 0
          let m4 : RelPV1Term 4 := .var 1
          let k4 : RelPV1Term 4 := .var 2
          let c4 : RelPV1Term 4 := .var 3
          let ks4 : RelPV1Term 4 := relSuccTerm k4
          have hwk3 : weakenRelTerm ks3 = ks4 := by
            simp only [weakenRelTerm, relSuccTerm_rename, ks3, ks4, k3, k4]; rfl
          have hwk3_le : weakenRelForm (relLeqOrderForm ks3 m3) = relLeqOrderForm ks4 m4 := by
            simp only [weakenRelForm, relLeqOrderForm_rename, relSuccTerm_rename, ks3, ks4,
              k3, k4, m3, m4]; rfl
          have hwk_le : weakenRelForm (weakenRelForm (.le ks c)) = .le ks4 c4 := by
            simp only [weakenRelForm, RelBussForm.rename, relSuccTerm_rename, ks, ks4, k, k4,
              c, c4]; rfl
          have hwm_le : weakenRelForm (.le (.var (0 : Fin 3)) (weakenRelTerm (.var (0 : Fin 2)))) =
              .le m4 k4 := by
            simp only [weakenRelForm, weakenRelTerm, RelBussForm.rename, RelPV1Term.rename,
              m4, k4]; rfl
          simp only [List.map_cons, List.map_nil, hwk3, hwk3_le, hwk_le, hwm_le]
          apply RelT22Proof.negR
          apply RelT22Proof.conjL
          -- Case split `x4 ≤ ks4` into `x4 ≤ k4` or `x4 = ks4`.
          apply relT22_le_succ_cases x4 k4 (by simp [x4, ks4])
          · -- Subcase `x4 ≤ k4`: derive `k4 ≤ c4`, then `x4 ≼ m4` and `¬(x4 = m4)`.
            apply RelT22Proof.cut _ _ (.le k4 c4) rfl
              (relT22_succ_le_to_le k4 c4 (by simp [ks4, k4, c4]) List.mem_cons_self)
            apply RelT22Proof.cut _ _ (relLeqOrderForm x4 m4) rfl
            · exact relT22_apply_trans4 x4 ks4 m4 (by simp)
                (relT22_le_trans x4 k4 c4 (by simp [x4, k4])
                  (by simp [k4, c4]) List.mem_cons_self)
                (relT22_ax_mem _ (by simp [ks4, c4]) List.mem_cons_self)
                (relT22_le_trans m4 k4 c4 (by simp [m4, k4])
                  (by simp [k4, c4]) List.mem_cons_self)
                (by simp [x4, ks4]) (by simp) List.mem_cons_self
            · apply RelT22Proof.cut _ _ (.neg (.eq x4 m4)) rfl
              · apply RelT22Proof.negR
                apply RelT22Proof.cut _ _ (.eq m4 x4) rfl
                  (relT22_eq_symm x4 m4 List.mem_cons_self List.mem_cons_self)
                apply RelT22Proof.cut _ _ (relLeqOrderForm ks4 x4) rfl
                · exact relT22_subst_eq_term _ _ m4 x4
                    (relLeqOrderForm (weakenRelTerm ks4) (.var 0)) List.mem_cons_self
                    (by
                      rw [relLeqOrderForm_subst, relPV1Term_weaken_substOne]
                      simp [RelPV1Term.subst, relSubstOne])
                    (by
                      rw [relLeqOrderForm_subst, relPV1Term_weaken_substOne]
                      simp [RelPV1Term.subst, relSubstOne])
                · apply RelT22Proof.cut _ _ (.eq x4 ks4) rfl
                  · exact relT22_apply_antisym4 x4 ks4 (by simp)
                      (relT22_le_trans x4 k4 c4 (by simp [x4, k4]) (by simp [k4, c4])
                        List.mem_cons_self)
                      (relT22_ax_mem _ (by simp [ks4, c4]) List.mem_cons_self)
                      (by simp [x4, ks4]) List.mem_cons_self List.mem_cons_self
                  · exact relT22_contradict_neg (.eq x4 ks4) rfl List.mem_cons_self
                      (by simp [x4, ks4])
              · exact relT22_apply_min4 x4 (by simp) (by simp [x4, k4]) (by simp [x4, m4])
                  List.mem_cons_self
          · -- Subcase `x4 = ks4`: directly contradicts `¬(x4 = ks4)` in Γ!
            exact relT22_contradict_neg (.eq x4 ks4) rfl List.mem_cons_self (by simp [x4, ks4])
      · -- Case 2: `¬(ks3 ≼ m3)`. Witness `m3` remains minimal on `[0, ks3]`.
        apply RelT22Proof.exBR _ _ ks3 m3
        · have hwk_m : weakenRelTerm k = k3 := rfl
          exact relT22_le_of_le_succ m3 k3 (by rw [← hwk_m]; simp [m3, k]) List.mem_cons_self
        · have hsub2 : (RelBussForm.allB (ctx := 4) (weakenRelTerm ks3)
              (.neg (relStrictOrderForm (.var 0) (.var 1)))).subst (relSubstOne m3) =
              .allB ks3 (.neg (relStrictOrderForm (.var 0) (weakenRelTerm m3))) := by
            have h15 : (1 : Fin 5) = Fin.succ 0 := rfl
            rw [RelBussForm.subst, relPV1Term_weaken_substOne]
            simp only [RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst,
              liftRelSubst, relSubstOne, weakenRelTerm, h15, Fin.cases_zero, Fin.cases_succ]
          rw [hsub2]
          apply RelT22Proof.allBR
          let x4 : RelPV1Term 4 := .var 0
          let m4 : RelPV1Term 4 := .var 1
          let k4 : RelPV1Term 4 := .var 2
          let ks4 : RelPV1Term 4 := relSuccTerm k4
          have hwk3 : weakenRelTerm ks3 = ks4 := by
            simp only [weakenRelTerm, relSuccTerm_rename, ks3, ks4, k3, k4]; rfl
          have hwm3 : weakenRelTerm m3 = m4 := rfl
          have hwk3_neg : weakenRelForm (.neg (relLeqOrderForm ks3 m3)) =
              .neg (relLeqOrderForm ks4 m4) := by
            simp only [weakenRelForm, RelBussForm.rename, relLeqOrderForm_rename,
              relSuccTerm_rename, ks3, ks4, k3, k4, m3, m4]; rfl
          simp only [List.map_cons, List.map_nil, hwk3, hwm3, hwk3_neg]
          apply RelT22Proof.negR
          apply RelT22Proof.conjL
          apply relT22_le_succ_cases x4 k4 (by simp [x4, ks4])
          · exact relT22_apply_min4 x4 (by simp) List.mem_cons_self (by simp [x4, m4])
              (by simp [x4, m4])
          · apply RelT22Proof.cut _ _ (relLeqOrderForm ks4 m4) rfl
            · exact relT22_subst_eq_term _ _ x4 ks4
                (relLeqOrderForm (.var 0) (weakenRelTerm m4)) List.mem_cons_self
                (by
                  rw [relLeqOrderForm_subst, relPV1Term_weaken_substOne]
                  simp [RelPV1Term.subst, relSubstOne, x4, m4])
                (by
                  rw [relLeqOrderForm_subst, relPV1Term_weaken_substOne]
                  simp [RelPV1Term.subst, relSubstOne])
            · exact relT22_contradict_neg (relLeqOrderForm ks4 m4) rfl List.mem_cons_self (by simp)
  -- Apply `Σ₂ᵇ`-induction up to `t = var 0` (`c`) and discharge `c ≤ c` via `leRefl`.
  have dInd := RelT22Proof.ind [relTransOnForm, relAntisymOnForm] [] baseCtx hbase_s2 (.var 0)
    dBase dStep
  have hconc : baseCtx.subst (relSubstOne (.var 0)) =
      .impl (.le (.var 0) (.var 0)) relHasMinUpToForm := by
    have h12 : (1 : Fin 2) = Fin.succ 0 := rfl
    have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h14 : (1 : Fin 4) = Fin.succ 0 := rfl
    simp only [baseCtx, relHasMinUpToForm, relIsMinUpToForm, RelBussForm.subst, RelPV1Term.subst,
      relStrictOrderForm_subst, liftRelSubst, relSubstOne, weakenRelTerm, h12, h13, h14,
      Fin.cases_zero, Fin.cases_succ, RelPV1Term.rename]
  rw [hconc] at dInd
  have dIndW : RelT22Proof 1 [relTransOnForm, relAntisymOnForm]
      [.impl (.le (.var 0) (.var 0)) relHasMinUpToForm, relHasMinUpToForm] :=
    .exchangeR _ (List.Perm.swap _ _ _) (.weakenR _ _ relHasMinUpToForm dInd)
  exact .cut _ _ (.impl (.le (.var 0) (.var 0)) relHasMinUpToForm) rfl dIndW
    (.implL _ _ _ _ (relT22_basic_mem _ (.leRefl (.var 0)) List.mem_cons_self)
      (relT22_ax_mem _ List.mem_cons_self List.mem_cons_self))

/-- **Proposition 4 (BKT '14, `T²₂(α) ⊢ HOP` without needing condition 3):**
From `bkt14_prop2_relT22_proves_op`, derives a syntactic `RelT22Proof` refutation of
`[relTransOnForm, relAntisymOnForm, relPredStrictOnForm]` (every `≼`-minimal element `m ≤ c`
violates `h(m) ≤ c ∧ h(m) ≺ m`). -/
theorem bkt14_prop4_relT22_proves_hop :
    RelT22Proof 1 [relTransOnForm, relAntisymOnForm, relPredStrictOnForm] [] := by
  have dOP := bkt14_prop2_relT22_proves_op
  have hperm : [relPredStrictOnForm, relTransOnForm, relAntisymOnForm].Perm
      [relTransOnForm, relAntisymOnForm, relPredStrictOnForm] := by
    refine List.Perm.trans (List.Perm.swap _ _ _) ?_
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  have dOP' : RelT22Proof 1 [relTransOnForm, relAntisymOnForm, relPredStrictOnForm]
      [relHasMinUpToForm] :=
    .exchangeL _ hperm (.weakenL _ _ relPredStrictOnForm dOP)
  have dRef : RelT22Proof 1
      [relHasMinUpToForm, relTransOnForm, relAntisymOnForm, relPredStrictOnForm] [] := by
    apply RelT22Proof.exBL
    let m : RelPV1Term 2 := .var 0
    let c : RelPV1Term 2 := .var 1
    let hm : RelPV1Term 2 := relPredTermQ c m
    let Γ2 : List (RelBussForm 2) :=
      .le m c :: relIsMinUpToForm ::
        ([relTransOnForm, relAntisymOnForm, relPredStrictOnForm].map weakenRelForm)
    have hp_mem : weakenRelForm relPredStrictOnForm ∈ Γ2 := by simp [Γ2]
    have hpred_w : weakenRelForm relPredStrictOnForm =
        .allB c (.conj (.le (relPredTermQ (.var 2) (.var 0)) (.var 2))
          (relStrictOrderForm (relPredTermQ (.var 2) (.var 0)) (.var 0))) := by
      have h12 : (1 : Fin 2) = Fin.succ 0 := rfl
      simp only [weakenRelForm, relPredStrictOnForm, RelBussForm.rename, RelPV1Term.rename,
        relPredTermQ_rename, relStrictOrderForm_rename, liftRen, h12, Fin.cases_zero, Fin.cases_succ,
        c]
      rfl
    have hp_use : RelT22Proof 2 (weakenRelForm relPredStrictOnForm :: Γ2) [] := by
      rw [hpred_w]
      apply RelT22Proof.allBL _ _ c m
      · exact relT22_ax_mem _ (by simp [Γ2]) List.mem_cons_self
      · have hsub_p : (RelBussForm.conj (ctx := 3)
            (.le (relPredTermQ (.var 2) (.var 0)) (.var 2))
            (relStrictOrderForm (relPredTermQ (.var 2) (.var 0)) (.var 0))).subst
              (relSubstOne m) =
            .conj (.le hm c) (relStrictOrderForm hm m) := by
          have h23 : (2 : Fin 3) = Fin.succ 1 := rfl
          simp only [RelBussForm.subst, RelPV1Term.subst, relPredTermQ_subst,
            relStrictOrderForm_subst, relSubstOne, h23, Fin.cases_zero, Fin.cases_succ, hm, m, c]
        rw [hsub_p]
        apply RelT22Proof.conjL
        let Γ3 : List (RelBussForm 2) :=
          .le hm c :: relStrictOrderForm hm m :: Γ2
        have hmin_mem : relIsMinUpToForm ∈ Γ3 := by simp [Γ3, Γ2]
        have hmin_use : RelT22Proof 2 (relIsMinUpToForm :: Γ3) [] := by
          apply RelT22Proof.allBL _ _ c hm
          · exact relT22_ax_mem _ (by simp [Γ3]) List.mem_cons_self
          · have hsub_s : (RelBussForm.neg (ctx := 3)
                (relStrictOrderForm (.var 0) (.var 1))).subst (relSubstOne hm) =
                .neg (relStrictOrderForm hm m) := by
              have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
              simp only [RelBussForm.subst, RelPV1Term.subst, relStrictOrderForm_subst,
                relSubstOne, h13, Fin.cases_zero, Fin.cases_succ, hm, m]
            rw [hsub_s]
            apply RelT22Proof.negL
            exact relT22_ax_mem _ (by simp [Γ3]) List.mem_cons_self
        exact .cut Γ3 [] _ rfl (relT22_ax_mem _ hmin_mem List.mem_cons_self) hmin_use
    exact .cut Γ2 [] _ rfl (relT22_ax_mem _ hp_mem List.mem_cons_self) hp_use
  exact .cut _ _ relHasMinUpToForm relHasMinUpToForm_isRelSigma2b dOP' dRef

/-! ### Section 2.2: `Theorem 3` (`APC₂ ⊢ OP`) & `Proposition 4` via `DWPHPCoveringPrinciple` -/

/-- A finite tournament on `Fin c`: irreflexive and complete between distinct vertices. -/
def IsTournament {c : Nat} (beats : Fin c → Fin c → Bool) : Prop :=
  (∀ x, beats x x = false) ∧
  (∀ x y, x ≠ y → (beats x y = true ∧ beats y x = false) ∨ (beats y x = true ∧ beats x y = false))

/-- A subset `S : List (Fin c)` dominates a tournament if every vertex outside `S` is beaten by
some vertex in `S`. -/
def IsDominatingSet {c : Nat} (beats : Fin c → Fin c → Bool) (S : List (Fin c)) : Prop :=
  ∀ y : Fin c, y ∈ S ∨ ∃ s ∈ S, beats s y = true

private theorem sum_filter_cons_split {c : Nat} (beats : Fin c → Fin c → Bool) (a : Fin c) :
    ∀ L : List (Fin c),
      (L.map fun x => ((a :: L).filter fun y => beats x y).length).sum =
        (L.filter fun x => beats x a).length +
          (L.map fun x => (L.filter fun y => beats x y).length).sum := by
  -- Generalize the inner filtered list to an arbitrary `M` so induction works cleanly.
  suffices hgen : ∀ (L M : List (Fin c)),
      (L.map fun x => ((a :: M).filter fun y => beats x y).length).sum =
        (L.filter fun x => beats x a).length +
          (L.map fun x => (M.filter fun y => beats x y).length).sum from fun L => hgen L L
  intro L
  induction L with
  | nil => intro _; simp
  | cons b bs ih =>
      intro M
      simp only [List.map_cons, List.sum_cons, ih M]
      simp only [List.filter_cons]
      cases hba : beats b a <;>
        simp only [hba, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_beats_partition {c : Nat} (beats : Fin c → Fin c → Bool)
    (ht : IsTournament beats) (a : Fin c) :
    ∀ (L : List (Fin c)), (∀ y ∈ L, y ≠ a) →
      (L.filter fun y => beats a y).length + (L.filter fun x => beats x a).length = L.length
  | [], _ => rfl
  | b :: bs, hmem => by
      have hne : b ≠ a := hmem b List.mem_cons_self
      have ih := filter_beats_partition beats ht a bs (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      simp only [List.filter_cons, List.length_cons]
      rcases ht.2 a b hne.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem sumFin_out_ge_half_pairs {c : Nat} (beats : Fin c → Fin c → Bool)
    (ht : IsTournament beats) (V : List (Fin c)) (hnd : V.Nodup) :
    V.length * (V.length - 1) ≤
      2 * (V.map fun x => (V.filter fun y => beats x y).length).sum := by
  induction V with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hih := ih hrest_nd
      have hsum_rest := sum_filter_cons_split beats a rest
      have hpart := filter_beats_partition beats ht a rest (fun y hy heq => ha_nin (heq ▸ hy))
      have haa : beats a a = false := ht.1 a
      simp only [List.map_cons, List.sum_cons, hsum_rest]
      simp only [List.filter_cons, haa, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_sub_cancel]
      cases rest with
      | nil => simp
      | cons b bs =>
          simp only [List.length_cons, Nat.add_sub_cancel] at hih hpart ⊢
          have hmul : (bs.length + 1 + 1) * (bs.length + 1) =
              (bs.length + 1) * bs.length + 2 * (bs.length + 1) := by ring
          omega

private theorem exists_high_outdeg_in_list {c : Nat} (beats : Fin c → Fin c → Bool)
    (ht : IsTournament beats) (V : List (Fin c)) (hnd : V.Nodup) (hne : V ≠ []) :
    ∃ x ∈ V, V.length - 1 ≤ 2 * (V.filter fun y => beats x y).length := by
  have hsum := sumFin_out_ge_half_pairs beats ht V hnd
  have haux : ∀ (L : List (Fin c)) (f : Fin c → Nat) (B : Nat),
      L ≠ [] → L.length * B ≤ (L.map f).sum → ∃ x ∈ L, B ≤ f x := by
    intro L f B hneL hle
    induction L with
    | nil => exact absurd rfl hneL
    | cons a ls ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hle
        by_cases hfa : B ≤ f a
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · cases ls with
          | nil => simp at hle; omega
          | cons b bs =>
              have hrest : (b :: bs).length * B ≤ ((b :: bs).map f).sum := by
                have h1 : ((b :: bs).length + 1) * B = (b :: bs).length * B + B := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              obtain ⟨x, hx, hfx⟩ := ih (List.cons_ne_nil b bs) hrest
              exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
  have hmul : V.length * (V.length - 1) ≤
      (V.map fun x => 2 * (V.filter fun y => beats x y).length).sum := by
    have h2 : ∀ L : List (Fin c), (L.map fun x => 2 * (V.filter fun y => beats x y).length).sum =
        2 * (L.map fun x => (V.filter fun y => beats x y).length).sum := by
      intro L; induction L with
      | nil => simp
      | cons u us ihu => simp only [List.map_cons, List.sum_cons, ihu, Nat.mul_add]
    rw [h2]; exact hsum
  exact haux V (fun x => 2 * (V.filter fun y => beats x y).length) (V.length - 1) hne hmul

/-- **Tournament Dominating Set (`bkt14_thm3_tournament_dominating_set`, BKT '14 Theorem 3):**
Every tournament on `Fin c` (`c ≥ 1`) has a dominating set `S` of size `|S| ≤ bitLen c`, found by
greedy out-degree halving (`|V'| ≤ |V| / 2` at each step). -/
theorem bkt14_thm3_tournament_dominating_set {c : Nat} (beats : Fin c → Fin c → Bool)
    (ht : IsTournament beats) :
    ∃ S : List (Fin c), S.length ≤ bitLen c ∧ IsDominatingSet beats S := by
  suffices hgen : ∀ (k : Nat) (V : List (Fin c)), V.Nodup → V.length ≤ k →
      ∃ S : List (Fin c), S.length ≤ bitLen k ∧
        ∀ y ∈ V, y ∈ S ∨ ∃ s ∈ S, beats s y = true by
    obtain ⟨S, hlen, hdom⟩ := hgen c (List.finRange c) (List.nodup_finRange c)
      (by rw [List.length_finRange])
    exact ⟨S, hlen, fun y => hdom y (List.mem_finRange y)⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro V hnd hVlen
      cases V with
      | nil => exact ⟨[], Nat.zero_le _, fun _ hm => nomatch hm⟩
      | cons a rest =>
          have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
          have hkpos : k ≠ 0 := by simp at hVlen; omega
          obtain ⟨x, hxV, hdeg⟩ := exists_high_outdeg_in_list beats ht (a :: rest) hnd hne
          let V' := (a :: rest).filter (fun y => decide (y ≠ x) && !(beats x y))
          have hnd' : V'.Nodup := hnd.filter _
          have hdisj_len :
              V'.length + 1 + ((a :: rest).filter fun y => beats x y).length ≤
                (a :: rest).length := by
            have hpart : ∀ (L : List (Fin c)), L.Nodup → x ∈ L →
                (L.filter (fun y => decide (y ≠ x) && !(beats x y))).length + 1 +
                  (L.filter (fun y => beats x y)).length = L.length := by
              intro L hL hxL
              induction L with
              | nil => cases hxL
              | cons u us ihu =>
                  obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hL
                  rcases List.mem_cons.mp hxL with heq | hxus
                  · subst heq
                    have hsub : ∀ v ∈ us, decide (v ≠ x) = true := fun v hv =>
                      decide_eq_true (fun hvu => hu_nin (hvu ▸ hv))
                    have heq1 : (us.filter (fun y => decide (y ≠ x) && !(beats x y))) =
                        us.filter (fun y => !(beats x y)) := by
                      apply List.filter_congr; intro v hv; rw [hsub v hv, Bool.true_and]
                    have hsum_all : ∀ l : List (Fin c),
                        (l.filter (fun y => !(beats x y))).length +
                          (l.filter (fun y => beats x y)).length = l.length := by
                      intro l
                      induction l with
                      | nil => simp
                      | cons w ws ihw =>
                          simp only [List.filter_cons]
                          cases hxw : beats x w <;>
                            simp only [hxw, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                              ↓reduceIte, List.length_cons] <;> omega
                    have hsum_us := hsum_all us
                    have hxx_dec : (decide (x ≠ x) && !false) = false := by simp
                    simp only [List.filter_cons, ht.1 x, hxx_dec, Bool.false_eq_true, ↓reduceIte,
                      heq1, List.length_cons]
                    omega
                  · have hne_ux : u ≠ x := fun h => hu_nin (h ▸ hxus)
                    have ih' := ihu hus_nd hxus
                    simp only [List.filter_cons, decide_eq_true hne_ux, Bool.true_and,
                      List.length_cons]
                    cases hxu : beats x u <;>
                      simp only [hxu, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                        ↓reduceIte, List.length_cons] <;> omega
            exact Nat.le_of_eq (hpart (a :: rest) hnd hxV)
          have hV'le : V'.length ≤ k / 2 := by
            simp only [List.length_cons, Nat.add_sub_cancel] at hdeg hVlen hdisj_len
            omega
          obtain ⟨S', hS'len, hS'dom⟩ := ih (k / 2) (by omega) V' hnd' hV'le
          refine ⟨x :: S', ?_, ?_⟩
          · rw [List.length_cons, bitLen_pos hkpos]; omega
          · intro y hy
            by_cases hyx : y = x
            · subst hyx; exact Or.inl List.mem_cons_self
            · cases hxy : beats x y with
              | true => exact Or.inr ⟨x, List.mem_cons_self, hxy⟩
              | false =>
                  have hyV' : y ∈ V' := List.mem_filter.mpr
                    ⟨hy, by simp [hyx, hxy]⟩
                  rcases hS'dom y hyV' with hmem | ⟨s, hs, hsy⟩
                  · exact Or.inl (List.mem_cons_of_mem _ hmem)
                  · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hsy⟩

/-- A partial order `leq` on `[c]` is directed if any two elements have a common lower bound. -/
def IsDirectedOn (c : Nat) (leq : Nat → Nat → Bool) : Prop :=
  ∀ x < c, ∀ y < c, ∃ z < c, leq z x = true ∧ leq z y = true

/-- **Directed Ordering Principle via Tournament Dominating Set
(`bkt14_thm3_directed_op_via_tournament`, BKT '14 Theorem 3):**
Every directed partial order on `[c]` (`c ≥ 1`) has a minimal element, found by taking a
logarithmic-size dominating set `S` of the induced tournament and computing a common lower bound
of `S` by `|S| ≤ bitLen c` steps of directedness. -/
theorem bkt14_thm3_directed_op_via_tournament {c : Nat} (hc : 0 < c)
    (leq : Nat → Nat → Bool) (hpo : IsPartialOrderOn c leq) (hdir : IsDirectedOn c leq) :
    HasMinimalOn c leq := by
  let beats : Fin c → Fin c → Bool := fun x y =>
    if leq x.val y.val then decide (x.val ≠ y.val)
    else if leq y.val x.val then false
    else decide (x.val < y.val)
  have ht : IsTournament beats := by
    refine ⟨fun x => ?_, fun x y hne => ?_⟩
    · simp only [beats, hpo.1 x.val x.isLt, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
    · have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
      cases hxy : leq x.val y.val with
      | true =>
          have hyx : leq y.val x.val = false := by
            cases h2 : leq y.val x.val with
            | false => rfl
            | true => exact absurd (hpo.2.1 x.val x.isLt y.val y.isLt hxy h2) hne'
          left; simp [beats, hxy, hyx, hne']
      | false =>
          cases hyx : leq y.val x.val with
          | true => right; simp [beats, hxy, hyx, hne'.symm]
          | false =>
              rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
              · left
                exact ⟨by simp [beats, hxy, hyx]; exact hlt,
                  by simp [beats, hxy, hyx]; exact Nat.le_of_lt hlt⟩
              · right
                exact ⟨by simp [beats, hxy, hyx]; exact hgt,
                  by simp [beats, hxy, hyx]; exact Nat.le_of_lt hgt⟩
  obtain ⟨S, _, hdom⟩ := bkt14_thm3_tournament_dominating_set beats ht
  -- Find a common `≼`-lower bound `q < c` for every element of `S` by induction on `S`.
  have hlb : ∀ L : List (Fin c), ∃ q < c, ∀ s ∈ L, leq q s.val = true := by
    intro L; induction L with
    | nil => exact ⟨0, hc, fun _ hm => nomatch hm⟩
    | cons a ls ih =>
        obtain ⟨q', hq', hlb'⟩ := ih
        obtain ⟨q, hq, hqa, hqq'⟩ := hdir a.val a.isLt q' hq'
        refine ⟨q, hq, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hqa
        · exact hpo.2.2 q hq q' hq' s.val s.isLt hqq' (hlb' s hs')
  obtain ⟨q, hq, hq_lb⟩ := hlb S
  refine ⟨q, hq, fun r hr ⟨hrq, hrne⟩ => ?_⟩
  -- `r ≺ q` beats every `s ∈ S` (since `r ≺ q ≼ s` gives `r ≺ s`), contradicting dominance of `S`.
  have hr_beats_all : ∀ s ∈ S, beats ⟨r, hr⟩ s = true ∧ ⟨r, hr⟩ ≠ s := fun s hs => by
    have hqs : leq q s.val = true := hq_lb s hs
    have hrs : leq r s.val = true := hpo.2.2 r hr q hq s.val s.isLt hrq hqs
    have hrs_ne : r ≠ s.val := fun heq => by
      rw [heq] at hrq hrne
      exact hrne (hpo.2.1 s.val s.isLt q hq hrq hqs)
    exact ⟨by simp [beats, hrs, hrs_ne], fun h => hrs_ne (congrArg Fin.val h)⟩
  rcases hdom ⟨r, hr⟩ with hrS | ⟨s, hs, hsr⟩
  · exact (hr_beats_all ⟨r, hr⟩ hrS).2 rfl
  · have h1 := (hr_beats_all s hs).1
    have hne : (⟨r, hr⟩ : Fin c) ≠ s := (hr_beats_all s hs).2
    rcases ht.2 ⟨r, hr⟩ s hne with ⟨_, hf⟩ | ⟨_, hf⟩
    · rw [hf] at hsr; cases hsr
    · rw [hf] at h1; cases h1

/-- Lower-set indicator `L_p(x) := decide (x ≼ p)` on `Fin c`. -/
def lowerSetPred {c : Nat} (leq : Nat → Nat → Bool) (p : Fin c) : Fin c → Bool :=
  fun x => leq x.val p.val

/-- Exact `SurjUpper` characterization via `DWPHPCoveringPrinciple`: `SurjUpper P m k` implies
`m * countPred P ≤ k * N`, and conversely `m * countPred P ≤ k * N` yields `SurjUpper P m k`. -/
theorem surjUpper_iff_countPred_of_dwphp (D : DWPHPCoveringPrinciple)
    {N m k : Nat} (_hN : 0 < N) (hm : 0 < m) (P : Fin N → Bool) :
    SurjUpper P m k ↔ m * countPred P ≤ k * N := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hlt
    have hgt : k * N < m * countPred P := by omega
    -- Map `Fin (k * N)` into `Option (Fin (countPred P * m))` by indexing `P`-true elements.
    let trues := (List.finRange N).filter (fun x => P x)
    have htr_len : trues.length = countPred P := rfl
    have htr_nd : trues.Nodup := (List.nodup_finRange N).filter _
    let posOf : Fin N → Option (Fin trues.length) := fun y =>
      (List.finRange trues.length).find? (fun i => decide (trues[i.val] = y))
    have hposOf_spec : ∀ y : Fin N, P y = true →
        ∃ i : Fin trues.length, posOf y = some i ∧ trues[i.val] = y := fun y hy => by
      have hymem : y ∈ trues := List.mem_filter.mpr ⟨List.mem_finRange y, hy⟩
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hymem
      cases hfnd : posOf y with
      | some i =>
          have hs0 : decide (trues[i.val] = y) = true :=
            List.find?_some (p := fun j : Fin trues.length => decide (trues[j.val] = y)) hfnd
          exact ⟨i, rfl, of_decide_eq_true hs0⟩
      | none =>
          have hnone := List.find?_eq_none.mp hfnd ⟨idx, hidx⟩ (List.mem_finRange _)
          simp [heq] at hnone
    let F : Fin (k * N) → Option (Fin (trues.length * m)) := fun u =>
      match f u with
      | none => none
      | some (y, j) => (posOf y).map (fun i => finPair i j)
    have hmul_lt : k * N < trues.length * m := by
      have hcomm : trues.length * m = m * countPred P := Nat.mul_comm _ _
      omega
    obtain ⟨z, hz⟩ := D.no_surj_lt hmul_lt F
    let i := finFst hm z
    let j := finSnd hm z
    let y := trues[i.val]
    have hyP : P y = true := (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    obtain ⟨i', hi'eq, hi'val⟩ := hposOf_spec y hyP
    have hi_eq : i' = i := by
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff htr_nd).mp hi'val
    obtain ⟨u, hu⟩ := hf y hyP j
    apply hz u
    simp only [F, hu, hi'eq, hi_eq, Option.map_some]
    exact congrArg some (finPair_finFst_finSnd hm z)
  · intro hle
    let trues := (List.finRange N).filter (fun x => P x)
    have htr_len : trues.length = countPred P := rfl
    refine ⟨fun u =>
      if hu : u.val < trues.length * m then
        let u' : Fin (trues.length * m) := ⟨u.val, hu⟩
        some (trues[(finFst hm u').val], finSnd hm u')
      else none, fun y hy j => ?_⟩
    have hymem : y ∈ trues := List.mem_filter.mpr ⟨List.mem_finRange y, hy⟩
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hymem
    let z := finPair (⟨idx, hidx⟩ : Fin trues.length) j
    have hz_lt : z.val < k * N := by
      have hz1 : z.val < trues.length * m := z.isLt
      have hcomm : trues.length * m = m * countPred P := Nat.mul_comm _ _
      omega
    refine ⟨⟨z.val, hz_lt⟩, ?_⟩
    have hz1 : z.val < trues.length * m := z.isLt
    simp only [hz1, ↓reduceDIte]
    have hfst : finFst hm ⟨z.val, hz1⟩ = ⟨idx, hidx⟩ := finFst_finPair hm ⟨idx, hidx⟩ j
    have hsnd : finSnd hm ⟨z.val, hz1⟩ = j := finSnd_finPair hm ⟨idx, hidx⟩ j
    simp only [hfst, hsnd, heq]

/-- **Jeřábek `ε = 1/10` Approximate-Minimal Lower-Set Lemma
(`bkt14_thm3_approx_minimal_lower_set`, BKT '14 Theorem 3):**
Using `DWPHPCoveringPrinciple` and `SurjUpper` at precision `m = 10 * c` (`ε = 1/10`), finds
`p : Fin c` whose lower set `L_p` is directed: any two disjoint `L_{q₁}, L_{q₂} ⊆ L_p` would force
one of them to admit a strictly smaller `bitLen (s * s)` upper bound `r = s / 2` via
`(12/10)² / 4 = 36/100 < 1/2`, contradicting `bitLen (s * s)` minimality! -/
theorem bkt14_thm3_approx_minimal_lower_set (D : DWPHPCoveringPrinciple)
    {c : Nat} (hc : 0 < c) (leq : Nat → Nat → Bool) (hpo : IsPartialOrderOn c leq) :
    ∃ p : Fin c, ∀ q₁ < c, ∀ q₂ < c,
      leq q₁ p.val = true → leq q₂ p.val = true →
      ∃ z < c, leq z q₁ = true ∧ leq z q₂ = true := by
  -- Use `SurjUpper` with precision `m := 10 * c`, where `SurjUpper (L_p) (10 * c) (10 * s)`
  -- expresses `|L_p| ≤ s` (`10 * c * |L_p| ≤ 10 * s * c`), and minimize `bitLen (s * s)`.
  let m := 10 * c
  have hm : 0 < m := by omega
  let good : Nat → Prop := fun b =>
    ∃ (p : Fin c) (s : Nat), 1 ≤ s ∧ bitLen (s * s) = b ∧
      SurjUpper (lowerSetPred leq p) m (10 * s)
  have hex : ∃ b, good b := by
    refine ⟨bitLen (c * c), ⟨0, hc⟩, c, hc, rfl, ?_⟩
    rw [surjUpper_iff_countPred_of_dwphp D hc hm]
    have hcnt : countPred (lowerSetPred leq ⟨0, hc⟩) ≤ c := by
      unfold countPred
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
    have : m * countPred (lowerSetPred leq ⟨0, hc⟩) ≤ m * c := Nat.mul_le_mul_left m hcnt
    have hm_eq : m * c = 10 * c * c := rfl
    omega
  -- Find the minimum `b` satisfying `good b` by bounded strong induction.
  have hmin : ∀ B, good B → ∃ b₀ ≤ B, good b₀ ∧ ∀ b < b₀, ¬ good b := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
        intro hB
        by_cases hlow : ∃ b < B, good b
        · obtain ⟨b, hlt, hb⟩ := hlow
          obtain ⟨b₀, hle, hg, hmin'⟩ := ih b hlt hb
          exact ⟨b₀, Nat.le_trans hle (Nat.le_of_lt hlt), hg, hmin'⟩
        · exact ⟨B, Nat.le_refl B, hB, fun b hlt hb => hlow ⟨b, hlt, hb⟩⟩
  obtain ⟨B, hB⟩ := hex
  obtain ⟨b₀, _, ⟨p, s, hs1, hbs, hsurj⟩, hmin_b⟩ := hmin B hB
  refine ⟨p, fun q₁ hq₁ q₂ hq₂ hq1p hq2p => ?_⟩
  by_contra hdisj
  have hdisj_bool : ∀ x : Fin c,
      !(lowerSetPred leq ⟨q₁, hq₁⟩ x && lowerSetPred leq ⟨q₂, hq₂⟩ x) = true := fun x => by
    cases h1 : leq x.val q₁ <;> cases h2 : leq x.val q₂
    · simp [lowerSetPred, h1, h2]
    · simp [lowerSetPred, h1, h2]
    · simp [lowerSetPred, h1, h2]
    · exact False.elim (hdisj ⟨x.val, x.isLt, h1, h2⟩)
  -- `L_{q₁}` and `L_{q₂}` are disjoint subsets of `L_p`, so `|L_{q₁}| + |L_{q₂}| ≤ |L_p| ≤ s`.
  have hsub : ∀ x : Fin c,
      (lowerSetPred leq ⟨q₁, hq₁⟩ x || lowerSetPred leq ⟨q₂, hq₂⟩ x) = true →
      lowerSetPred leq p x = true := fun x hx => by
    rcases Bool.or_eq_true_iff.mp hx with h1 | h2
    · exact hpo.2.2 x.val x.isLt q₁ hq₁ p.val p.isLt h1 hq1p
    · exact hpo.2.2 x.val x.isLt q₂ hq₂ p.val p.isLt h2 hq2p
  have hsum_le : countPred (lowerSetPred leq ⟨q₁, hq₁⟩) + countPred (lowerSetPred leq ⟨q₂, hq₂⟩) ≤
      countPred (lowerSetPred leq p) := by
    have hdisj_eq : ∀ L : List (Fin c),
        (L.filter (fun x => lowerSetPred leq ⟨q₁, hq₁⟩ x || lowerSetPred leq ⟨q₂, hq₂⟩ x)).length =
          (L.filter (lowerSetPred leq ⟨q₁, hq₁⟩)).length +
          (L.filter (lowerSetPred leq ⟨q₂, hq₂⟩)).length := by
      intro L; induction L with
      | nil => simp
      | cons a as iha =>
          have hd := hdisj_bool a
          simp only [List.filter_cons, List.length_cons]
          cases h1 : lowerSetPred leq ⟨q₁, hq₁⟩ a <;>
          cases h2 : lowerSetPred leq ⟨q₂, hq₂⟩ a
          · simp [iha]
          · simp [iha]; omega
          · simp [iha]; omega
          · simp [h1, h2] at hd
    have hle1 : (List.filter (fun x => lowerSetPred leq ⟨q₁, hq₁⟩ x ||
        lowerSetPred leq ⟨q₂, hq₂⟩ x) (List.finRange c)).length ≤
        countPred (lowerSetPred leq p) := by
      unfold countPred
      have hmono : ∀ L : List (Fin c),
          (L.filter (fun x => lowerSetPred leq ⟨q₁, hq₁⟩ x ||
            lowerSetPred leq ⟨q₂, hq₂⟩ x)).length ≤
          (L.filter (lowerSetPred leq p)).length := by
        intro L; induction L with
        | nil => exact Nat.le_refl 0
        | cons a as iha =>
            simp only [List.filter_cons]
            cases ho : (lowerSetPred leq ⟨q₁, hq₁⟩ a || lowerSetPred leq ⟨q₂, hq₂⟩ a) with
            | false =>
                cases lowerSetPred leq p a <;> simp <;> omega
            | true =>
                rw [hsub a ho]; simp; omega
      exact hmono (List.finRange c)
    rw [hdisj_eq (List.finRange c)] at hle1
    exact hle1
  have hLp_le_s : countPred (lowerSetPred leq p) ≤ s := by
    have hcnt : (10 * c) * countPred (lowerSetPred leq p) ≤ (10 * s) * c :=
      (surjUpper_iff_countPred_of_dwphp D hc hm _).mp hsurj
    have hmul : (10 * c) * countPred (lowerSetPred leq p) ≤ (10 * c) * s := by
      have hring : (10 * s) * c = (10 * c) * s := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul hm
  have hq1_pos : 1 ≤ countPred (lowerSetPred leq ⟨q₁, hq₁⟩) := by
    unfold countPred
    have hmem : (⟨q₁, hq₁⟩ : Fin c) ∈ (List.finRange c).filter (lowerSetPred leq ⟨q₁, hq₁⟩) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hpo.1 q₁ hq₁⟩
    exact List.length_pos_of_mem hmem
  have hq2_pos : 1 ≤ countPred (lowerSetPred leq ⟨q₂, hq₂⟩) := by
    unfold countPred
    have hmem : (⟨q₂, hq₂⟩ : Fin c) ∈ (List.finRange c).filter (lowerSetPred leq ⟨q₂, hq₂⟩) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hpo.1 q₂ hq₂⟩
    exact List.length_pos_of_mem hmem
  -- Hence `s ≥ 2` and `min(|L_{q₁}|, |L_{q₂}|) ≤ r := s / 2`, so `2 * r² < s²` and `bitLen(r²) < bitLen(s²)`.
  let r := s / 2
  have hr1 : 1 ≤ r := by omega
  have hr_sq_lt : 2 * (r * r) ≤ s * s := by
    have h2r : 2 * r ≤ s := by omega
    have hsq : 4 * (r * r) ≤ s * s := by
      have h1 : (2 * r) * (2 * r) ≤ s * s := Nat.mul_le_mul h2r h2r
      have h2 : (2 * r) * (2 * r) = 4 * (r * r) := by ring
      omega
    omega
  -- Even with Jeřábek's `ε = 1/10` slack (`12/10`), `(r * 12 / 10)² ≤ 36/100 * s² < s² / 2`!
  have hbit_lt : bitLen (r * r) < bitLen (s * s) := by
    have hrpos : r * r ≠ 0 := by
      have := Nat.mul_pos hr1 hr1; omega
    have hss_pos : s * s ≠ 0 := by
      have := Nat.mul_pos hs1 hs1; omega
    have hhalf : r * r ≤ (s * s) / 2 := by omega
    have hbm : bitLen (r * r) ≤ bitLen ((s * s) / 2) := bitLen_mono hhalf
    have hdiv : bitLen ((s * s) / 2) = bitLen (s * s) - 1 := bitLen_div_two (s * s)
    have hbl_pos : 1 ≤ bitLen (s * s) := by
      rw [bitLen_pos hss_pos]; omega
    omega
  -- One of `L_{q₁}` or `L_{q₂}` has count `≤ r`, yielding a `SurjUpper` witness contradicting `hmin_b`.
  by_cases h1le : countPred (lowerSetPred leq ⟨q₁, hq₁⟩) ≤ r
  · apply hmin_b (bitLen (r * r)) (hbs ▸ hbit_lt)
    refine ⟨⟨q₁, hq₁⟩, r, hr1, rfl, ?_⟩
    rw [surjUpper_iff_countPred_of_dwphp D hc hm]
    have hring : (10 * r) * c = (10 * c) * r := by ring
    have hm1 := Nat.mul_le_mul_left (10 * c) h1le
    change (10 * c) * countPred (lowerSetPred leq ⟨q₁, hq₁⟩) ≤ (10 * r) * c
    omega
  · have h2le : countPred (lowerSetPred leq ⟨q₂, hq₂⟩) ≤ r := by omega
    apply hmin_b (bitLen (r * r)) (hbs ▸ hbit_lt)
    refine ⟨⟨q₂, hq₂⟩, r, hr1, rfl, ?_⟩
    rw [surjUpper_iff_countPred_of_dwphp D hc hm]
    have hring : (10 * r) * c = (10 * c) * r := by ring
    have hm2 := Nat.mul_le_mul_left (10 * c) h2le
    change (10 * c) * countPred (lowerSetPred leq ⟨q₂, hq₂⟩) ≤ (10 * r) * c
    omega

/-- **Theorem 3 (BKT '14, `APC₂ ⊢ OP` via `DWPHPCoveringPrinciple`):**
Every partial order on `[c]` (`c ≥ 1`) has a minimal element, proved by reducing to a directed
lower set `L_p` via `bkt14_thm3_approx_minimal_lower_set`, placing `[c] \ L_p` linearly above `L_p`
without creating new minimal elements, and applying `bkt14_thm3_directed_op_via_tournament`. -/
theorem bkt14_thm3_apc2_op_via_dwphp (D : DWPHPCoveringPrinciple)
    {c : Nat} (hc : 0 < c) (leq : Nat → Nat → Bool) (hpo : IsPartialOrderOn c leq) :
    HasMinimalOn c leq := by
  obtain ⟨p, hdir_p⟩ := bkt14_thm3_approx_minimal_lower_set D hc leq hpo
  -- Define modified relation `leq'` keeping `L_p` below `[c] \ L_p` (ordered by `<`).
  let leq' : Nat → Nat → Bool := fun x y =>
    if leq x p.val then
      if leq y p.val then leq x y else true
    else
      if leq y p.val then false else decide (x ≤ y)
  have hpo' : IsPartialOrderOn c leq' := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy hyx => ?_, fun x hx y hy z hz hxy hyz => ?_⟩
    · simp only [leq']
      cases leq x p.val <;> simp [hpo.1 x hx]
    · simp only [leq'] at hxy hyx
      cases hxp : leq x p.val <;> cases hyp : leq y p.val <;> simp [hxp, hyp] at hxy hyx
      · omega
      · exact hpo.2.1 x hx y hy hxy hyx
    · simp only [leq'] at hxy hyz ⊢
      cases hxp : leq x p.val <;> cases hyp : leq y p.val <;> cases hzp : leq z p.val <;>
        simp [hxp, hyp, hzp] at hxy hyz ⊢
      · omega
      · exact hpo.2.2 x hx y hy z hz hxy hyz
  have hdir' : IsDirectedOn c leq' := fun x hx y hy => by
    cases hxp : leq x p.val with
    | true =>
        cases hyp : leq y p.val with
        | true =>
            obtain ⟨z, hz, hzx, hzy⟩ := hdir_p x hx y hy hxp hyp
            have hzp : leq z p.val = true := hpo.2.2 z hz x hx p.val p.isLt hzx hxp
            exact ⟨z, hz, by simp [leq', hzp, hxp, hzx], by simp [leq', hzp, hyp, hzy]⟩
        | false =>
            exact ⟨x, hx, by simp [leq', hxp, hpo.1 x hx], by simp [leq', hxp, hyp]⟩
    | false =>
        cases hyp : leq y p.val with
        | true =>
            exact ⟨y, hy, by simp [leq', hyp, hxp], by simp [leq', hyp, hpo.1 y hy]⟩
        | false =>
            exact ⟨p.val, p.isLt, by simp [leq', hpo.1 p.val p.isLt, hxp],
              by simp [leq', hpo.1 p.val p.isLt, hyp]⟩
  obtain ⟨m, hm, hm_min⟩ := bkt14_thm3_directed_op_via_tournament hc leq' hpo' hdir'
  -- `m` must belong to `L_p` (otherwise `p ≺' m`, contradicting `hm_min`).
  have hmp : leq m p.val = true := by
    cases h : leq m p.val with
    | true => rfl
    | false =>
        exfalso
        have hpm_ne : p.val ≠ m := fun heq => by rw [← heq, hpo.1 p.val p.isLt] at h; cases h
        exact hm_min p.val p.isLt ⟨by simp [leq', hpo.1 p.val p.isLt, h], hpm_ne⟩
  refine ⟨m, hm, fun x hx ⟨hxm, hxne⟩ => ?_⟩
  have hxp : leq x p.val = true := hpo.2.2 x hx m hm p.val p.isLt hxm hmp
  exact hm_min x hx ⟨by simp [leq', hxp, hmp, hxm], hxne⟩

/-- **Proposition 4 (`APC₂ ⊢ HOP` via `DWPHPCoveringPrinciple`, without condition 3):**
Any partial order with `h(x) < c ∧ h(x) ≺ x` for all `x < c` (`c ≥ 1`) is refuted directly from
`bkt14_thm3_apc2_op_via_dwphp`. -/
theorem bkt14_prop4_apc2_hop_via_dwphp (D : DWPHPCoveringPrinciple)
    {c : Nat} (hc : 0 < c) (leq : Nat → Nat → Bool) (h : Nat → Nat) :
    ¬ IsHOPViolation c leq h := by
  rintro ⟨⟨hpo, _⟩, hpred, _⟩
  obtain ⟨m, hm, hmin⟩ := bkt14_thm3_apc2_op_via_dwphp D hc leq hpo
  obtain ⟨hmlt, hm_strict⟩ := hpred m hm
  exact hmin (h m) hmlt hm_strict

/-! ### Section 2.3: `Proposition 5` (`PV₁ + PHP(PV₁) ⊢ HOP`) & Negative Control -/

/-- Clocked `RelPV1Func 2` (`(c, x) ↦ (if 0 ≺ x then x else h(x)) - 1`) implementing the
BKT '14 Proposition 5 injection `[c] ↪ [c - 1]` from any `HOP` counterexample. -/
def hopPhpShiftFn : RelPV1Func 2 :=
  let c : RelPV1Func 2 := .proj 0
  let x : RelPV1Func 2 := .proj 1
  let z0 : RelPV1Func 2 := .zero 2
  let isZeroLtX : RelPV1Func 2 :=
    relAndBoolFn (relLeqQueryFn z0 x) (relNotBoolFn (relEqBFn z0 x))
  let raw : RelPV1Func 2 := relIteFn isZeroLtX x (relPredQueryFn c x)
  relPredFn raw

/-- **Proposition 5 (BKT '14, `PV₁ + PHP(PV₁) ⊢ HOP`):**
If `IsHOPViolation c O.leq O.pred` with `c ≥ 1`, then the clocked `RelPV1Func` `hopPhpShiftFn`
maps `[c]` injectively into `[c - 1]`, contradicting `PHP(PV₁)`! -/
theorem bkt14_prop5_pv1_php_implies_hop (O : TwoOracle) {c : Nat} (hc : 1 ≤ c)
    (hviol : IsHOPViolation c O.leq O.pred) :
    (∀ x < c, evalRelPV1 (encodeTwoOracle O) hopPhpShiftFn (relVec2 c x) < c - 1) ∧
    (∀ x₁ < c, ∀ x₂ < c,
      evalRelPV1 (encodeTwoOracle O) hopPhpShiftFn (relVec2 c x₁) =
        evalRelPV1 (encodeTwoOracle O) hopPhpShiftFn (relVec2 c x₂) →
      x₁ = x₂) := by
  obtain ⟨⟨⟨hrefl, hanti, htrans⟩, htot⟩, hpred, himm⟩ := hviol
  have heval : ∀ x < c,
      evalRelPV1 (encodeTwoOracle O) hopPhpShiftFn (relVec2 c x) =
        (if O.leq 0 x = true ∧ 0 ≠ x then x else O.pred x) - 1 := fun x hx => by
    have hplt : O.pred x < c := (hpred x hx).1
    simp only [hopPhpShiftFn, relAndBoolFn, relNotBoolFn, evalRelPV1_relPredFn,
      evalRelPV1_relIteFn, evalRelPV1_relLeqQueryFn, evalRelPV1_relEqBFn,
      evalRelPV1_relPredQueryFn, evalRelPV1_proj, evalRelPV1_zero, evalRelPV1_relOneFn,
      relVec2, vec2_zero, vec2_one, encodeTwoOracle_leq, encodeTwoOracle_pred,
      Nat.min_eq_left (Nat.le_of_lt hplt)]
    cases h0x : O.leq 0 x <;> by_cases hzx : (0 : Nat) = x <;> simp [h0x, hzx]
  have hraw_pos : ∀ x < c,
      let r := if O.leq 0 x = true ∧ 0 ≠ x then x else O.pred x
      1 ≤ r ∧ r < c := fun x hx => by
    dsimp only
    split_ifs with h0x
    · exact ⟨by omega, hx⟩
    · obtain ⟨hlt, hle, hne⟩ := hpred x hx
      have hx0 : O.leq x 0 = true := by
        rcases htot 0 (by omega) x hx with h1 | h2
        · by_cases hzx : 0 = x
          · subst hzx; exact hrefl 0 (by omega)
          · exact False.elim (h0x ⟨h1, hzx⟩)
        · exact h2
      have hne0 : O.pred x ≠ 0 := fun h0 => by
        rw [h0] at hle
        have hx_eq : x = 0 := hanti x hx 0 (by omega) hx0 hle
        exact hne (h0.trans hx_eq.symm)
      exact ⟨by omega, hlt⟩
  refine ⟨fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
  · rw [heval x hx]
    have hr := hraw_pos x hx
    omega
  · rw [heval x₁ hx₁, heval x₂ hx₂] at heq
    have hr₁ := hraw_pos x₁ hx₁
    have hr₂ := hraw_pos x₂ hx₂
    have hraw_eq :
        (if O.leq 0 x₁ = true ∧ 0 ≠ x₁ then x₁ else O.pred x₁) =
        (if O.leq 0 x₂ = true ∧ 0 ≠ x₂ then x₂ else O.pred x₂) := by omega
    split_ifs at hraw_eq with h1 h2 h2
    · exact hraw_eq
    · -- `0 ≺ x₁`, `x₂ ≼ 0`, and `x₁ = h(x₂) ≺ x₂ ≼ 0` contradicts `0 ≺ x₁`.
      have hx20 : O.leq x₂ 0 = true := by
        rcases htot 0 (by omega) x₂ hx₂ with ha | hb
        · by_cases hz : 0 = x₂
          · subst hz; exact hrefl 0 (by omega)
          · exact False.elim (h2 ⟨ha, hz⟩)
        · exact hb
      have hx1_lt_x2 := (hpred x₂ hx₂).2
      rw [← hraw_eq] at hx1_lt_x2
      have hx10 : O.leq x₁ 0 = true := htrans x₁ hx₁ x₂ hx₂ 0 (by omega) hx1_lt_x2.1 hx20
      exact False.elim (h1.2 (hanti 0 (by omega) x₁ hx₁ h1.1 hx10))
    · -- Symmetric: `x₁ ≼ 0`, `0 ≺ x₂`, and `h(x₁) = x₂`.
      have hx10 : O.leq x₁ 0 = true := by
        rcases htot 0 (by omega) x₁ hx₁ with ha | hb
        · by_cases hz : 0 = x₁
          · subst hz; exact hrefl 0 (by omega)
          · exact False.elim (h1 ⟨ha, hz⟩)
        · exact hb
      have hx2_lt_x1 := (hpred x₁ hx₁).2
      rw [hraw_eq] at hx2_lt_x1
      have hx20 : O.leq x₂ 0 = true := htrans x₂ hx₂ x₁ hx₁ 0 (by omega) hx2_lt_x1.1 hx10
      exact False.elim (h2.2 (hanti 0 (by omega) x₂ hx₂ h2.1 hx20))
    · -- Both `x₁, x₂ ≼ 0` and `h(x₁) = h(x₂)`: immediate-predecessor condition 3 forces `x₁ = x₂`!
      by_contra hne
      rcases htot x₁ hx₁ x₂ hx₂ with h12 | h21
      · have hstrict1 := (hpred x₁ hx₁).2
        rw [hraw_eq] at hstrict1
        exact himm x₂ hx₂ x₁ hx₁ ⟨hstrict1, ⟨h12, hne⟩⟩
      · have hstrict2 := (hpred x₂ hx₂).2
        rw [← hraw_eq] at hstrict2
        exact himm x₁ hx₁ x₂ hx₂ ⟨hstrict2, ⟨h21, Ne.symm hne⟩⟩

/-- **Proposition 5 Sharpness Negative Control (`bkt14_prop5_non_immediate_pred_negctrl`):**
Without condition 3 (immediate predecessor), the Proposition 5 map `f(x) := if 0 ≺ x then x else h(x)`
fails to be injective: on `[3]` ordered `1 ≺ 2 ≺ 0` with `h(0) = 1` (non-immediate) and `h(2) = 1`,
`f(0) = f(2) = 1` collides even though `h(x) ≺ x` holds for `x ∈ {0, 2}`. -/
theorem bkt14_prop5_non_immediate_pred_negctrl :
    let rank : Nat → Nat := fun x => if x = 1 then 0 else if x = 2 then 1 else 2
    let leq : Nat → Nat → Bool := fun x y => decide (rank x ≤ rank y)
    let h : Nat → Nat := fun x => if x = 1 then 1 else 1
    let f : Nat → Nat := fun x => if leq 0 x = true ∧ 0 ≠ x then x else h x
    IsTotalOrderOn 3 leq ∧
    strictRel leq (h 0) 0 ∧ strictRel leq (h 2) 2 ∧
    f 0 = f 2 := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, rfl⟩
  · intro x hx; interval_cases x <;> decide
  · intro x hx y hy h1 h2; interval_cases x <;> interval_cases y <;> simp_all
  · intro x hx y hy z hz h1 h2; interval_cases x <;> interval_cases y <;> interval_cases z <;>
      simp_all
  · intro x hx y hy; interval_cases x <;> interval_cases y <;> decide
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-! ## Section 3: Generalized `k`-Round Student–Teacher Game (`Theorem 6` & `Corollary 7`) -/

/-- Countably indexed first-order term signature for BKT '14 Section 2.3. -/
structure FirstOrderSig where
  -- Term type with free variables from `Nat` (`0` = parameter `z`, `i + 1` = Teacher move `z_{i+1}`).
  Term : Type
  -- Countable enumeration of terms together with their maximum referenced variable index.
  enumTerm : Nat → Term
  -- Upper bound on free variable indices in `enumTerm n` (only uses vars `≤ varBound n`).
  varBound : Nat → Nat
  -- Completeness of `enumTerm` for all terms.
  enumTerm_surj : ∀ t : Term, ∃ n : Nat, enumTerm n = t
  -- Quantifier-free formula type over the signature.
  QFForm : Type
  -- Simultaneous substitution of an assignment `Nat → Term` into a `QFForm`.
  substQF : (Nat → Term) → QFForm → QFForm

/-- First-order model `M` of a signature `Sig` interpreting terms and quantifier-free formulas. -/
structure FirstOrderModel (Sig : FirstOrderSig) where
  -- Domain of discourse.
  Dom : Type
  -- Term evaluation under a variable assignment `Nat → Dom`.
  evalTerm : (Nat → Dom) → Sig.Term → Dom
  -- Quantifier-free formula satisfaction under a variable assignment `Nat → Dom`.
  satQF : (Nat → Dom) → Sig.QFForm → Prop
  -- Substitution compatibility: evaluating `substQF σ φ` equals evaluating `φ` under `evalTerm ∘ σ`.
  satQF_subst : ∀ (ρ : Nat → Dom) (σ : Nat → Sig.Term) (φ : Sig.QFForm),
    satQF ρ (Sig.substQF σ φ) ↔ satQF (fun i => evalTerm ρ (σ i)) φ

/-- Alternating prenex formula `∃ x₁ ∀ y₁ … ∃ xₙ ∀ yₙ φ(z, x₁, y₁, …, xₙ, yₙ)` (`n` blocks). -/
structure PrenexAltForm (Sig : FirstOrderSig) (n : Nat) where
  -- Quantifier-free matrix `φ` with variable `0 = z`, `2j+1 = x_{j+1}`, `2j+2 = y_{j+1}`.
  matrix : Sig.QFForm

/-- Semantics of a suffix of `PrenexAltForm` starting at block `j ≤ n` given prefix values `a, b`. -/
def PrenexAltForm.SatSuffix {Sig : FirstOrderSig} {n : Nat} (Φ : PrenexAltForm Sig n)
    (M : FirstOrderModel Sig) (m : M.Dom) :
    (j : Nat) → (Fin j → M.Dom × M.Dom) → Prop
  | j, prefixMoves =>
      if h : j < n then
        ∃ a : M.Dom, ∀ b : M.Dom,
          Φ.SatSuffix M m (j + 1) (fun i =>
            if hi : i.val < j then prefixMoves ⟨i.val, hi⟩ else (a, b))
      else
        M.satQF (fun idx =>
          if idx = 0 then m
          else
            let blk := (idx - 1) / 2
            if hb : blk < j then
              if (idx - 1) % 2 = 0 then (prefixMoves ⟨blk, hb⟩).1 else (prefixMoves ⟨blk, hb⟩).2
            else m) Φ.matrix
termination_by j => n - j
decreasing_by omega

/-- Top-level satisfaction `M ⊨ Φ(m)` (`j = 0`). -/
def PrenexAltForm.Sat {Sig : FirstOrderSig} {n : Nat} (Φ : PrenexAltForm Sig n)
    (M : FirstOrderModel Sig) (m : M.Dom) : Prop :=
  Φ.SatSuffix M m 0 Fin.elim0

/-- A blackboard entry at depth `j ≤ n` holding `j` prior `(Student, Teacher)` move pairs. -/
structure BlackboardEntry (D : Type) (n : Nat) where
  -- Current quantifier block depth `0 ≤ j ≤ n`.
  depth : Nat
  -- Depth bound `depth ≤ n`.
  depth_le : depth ≤ n
  -- Recorded `(Student, Teacher)` move pairs for blocks `0 .. depth - 1`.
  moves : Fin depth → D × D

/-- A single Student move `⟨t_i, j_i⟩` in round `i` (selecting blackboard entry `j_i` and playing
term `t_i(z, z_1, …, z_{i-1})`). -/
structure GenStudentMove (Sig : FirstOrderSig) (i : Nat) where
  -- Index into the current blackboard (`< i + 1`).
  boardIdx : Nat
  -- Valid blackboard index bound.
  boardIdx_lt : boardIdx ≤ i
  -- Term computing the Student's existential witness from `(m, m_0, …, m_{i-1})`.
  term : Sig.Term
  -- Free-variable bound (`term` references only vars `≤ i`).
  var_le : ∃ idx, Sig.enumTerm idx = term ∧ Sig.varBound idx ≤ i

/-- A finite `k`-round Student strategy for `PrenexAltForm`. -/
abbrev GenStudentStrategy (Sig : FirstOrderSig) (k : Nat) :=
  ∀ i : Fin k, GenStudentMove Sig i.val

/-- Execute `r` rounds of a `k`-round Student strategy (`r ≤ k`) against Teacher replies
`teacher : Nat → M.Dom`, returning the blackboard of `r + 1` entries. -/
def runStudentBoard {Sig : FirstOrderSig} {n k : Nat} (M : FirstOrderModel Sig)
    (m : M.Dom) (strat : GenStudentStrategy Sig k) (teacher : Nat → M.Dom) :
    ∀ r ≤ k, List (BlackboardEntry M.Dom n)
  | 0, _ => [⟨0, Nat.zero_le n, Fin.elim0⟩]
  | r + 1, hr =>
      let prev := runStudentBoard M m strat teacher r (Nat.le_of_succ_le hr)
      let mv := strat ⟨r, hr⟩
      let picked := prev.getD mv.boardIdx ⟨0, Nat.zero_le n, Fin.elim0⟩
      let env : Nat → M.Dom := fun idx => if idx = 0 then m else teacher (idx - 1)
      let a' := M.evalTerm env mv.term
      let b' := teacher r
      let nextEntry : BlackboardEntry M.Dom n :=
        if hlt : picked.depth < n then
          ⟨picked.depth + 1, hlt, fun i =>
            if hi : i.val < picked.depth then picked.moves ⟨i.val, hi⟩ else (a', b')⟩
        else picked
      prev ++ [nextEntry]

/-- A `k`-round strategy wins on `(M, m)` against `teacher` if some quantifier-free blackboard
entry (`depth = n`) is true in `M`. -/
def GenStudentStrategy.WinsAt {Sig : FirstOrderSig} {n k : Nat}
    (Φ : PrenexAltForm Sig n) (strat : GenStudentStrategy Sig k)
    (M : FirstOrderModel Sig) (m : M.Dom) (teacher : Nat → M.Dom) : Prop :=
  ∃ e ∈ runStudentBoard (n := n) M m strat teacher k (Nat.le_refl k),
    e.depth = n ∧ Φ.SatSuffix M m e.depth e.moves

/-- Ground-level Herbrand disjunction over `k` rounds: a finite family of quantifier-free blackboard
entries generated by `strat` against fresh symbolic Teacher constants `c, c_0, c_1, …`. -/
def GenStudentStrategy.WinsEveryModel {Sig : FirstOrderSig} {n k : Nat}
    (T : FirstOrderModel Sig → Prop) (Φ : PrenexAltForm Sig n)
    (strat : GenStudentStrategy Sig k) : Prop :=
  ∀ M : FirstOrderModel Sig, T M → ∀ (m : M.Dom) (teacher : Nat → M.Dom),
    strat.WinsAt Φ M m teacher

/-- Ground term algebra model parameterized by a Boolean valuation on quantifier-free ground
formulas (the Herbrand–Henkin model of BKT '14 p. 12). -/
structure UniversalTheorySemantics (Sig : FirstOrderSig) where
  -- Predicate identifying valid models of universal theory `T`.
  IsModel : FirstOrderModel Sig → Prop
  -- Compactness / Henkin-model principle for universal theories: if for EVERY finite `k`-round
  -- strategy `strat` there exists a model `M ⊨ T`, input `m`, and Teacher replies defeating
  -- `strat`, then there exists a single Henkin model `M* ⊨ T` and input `m*` with a universal
  -- Teacher counterexample `t*` defeating EVERY quantifier-free formula generated by the
  -- complete enumeration of all term/index pairs.
  henkin_compactness :
    ∀ {n : Nat} (Φ : PrenexAltForm Sig n)
      (enumStrat : ∀ i : Nat, GenStudentMove Sig i),
      (∀ k : Nat, ¬ GenStudentStrategy.WinsEveryModel IsModel Φ (fun i : Fin k => enumStrat i.val)) →
      ∃ (M : FirstOrderModel Sig) (m : M.Dom) (teacher : Nat → M.Dom),
        IsModel M ∧
        ∀ k : Nat, ¬ GenStudentStrategy.WinsAt Φ (fun i : Fin k => enumStrat i.val) M m teacher

/-- Execute `r` rounds of an infinite enumeration strategy `enumStrat` against `teacher`. -/
def runEnumBoard {Sig : FirstOrderSig} {n : Nat} (M : FirstOrderModel Sig)
    (m : M.Dom) (enumStrat : ∀ i : Nat, GenStudentMove Sig i) (teacher : Nat → M.Dom) :
    Nat → List (BlackboardEntry M.Dom n)
  | 0 => [⟨0, Nat.zero_le n, Fin.elim0⟩]
  | r + 1 =>
      let prev := runEnumBoard M m enumStrat teacher r
      let mv := enumStrat r
      let picked := prev.getD mv.boardIdx ⟨0, Nat.zero_le n, Fin.elim0⟩
      let env : Nat → M.Dom := fun idx => if idx = 0 then m else teacher (idx - 1)
      let a' := M.evalTerm env mv.term
      let b' := teacher r
      let nextEntry : BlackboardEntry M.Dom n :=
        if hlt : picked.depth < n then
          ⟨picked.depth + 1, hlt, fun i =>
            if hi : i.val < picked.depth then picked.moves ⟨i.val, hi⟩ else (a', b')⟩
        else picked
      prev ++ [nextEntry]

private theorem runStudentBoard_eq_runEnumBoard {Sig : FirstOrderSig} {n k : Nat}
    (M : FirstOrderModel Sig) (m : M.Dom) (enumStrat : ∀ i : Nat, GenStudentMove Sig i)
    (teacher : Nat → M.Dom) :
    ∀ r (hr : r ≤ k),
      runStudentBoard (n := n) M m (fun i : Fin k => enumStrat i.val) teacher r hr =
        runEnumBoard (n := n) M m enumStrat teacher r
  | 0, _ => rfl
  | r + 1, hr => by
      have ih := runStudentBoard_eq_runEnumBoard (n := n) M m enumStrat teacher r
        (Nat.le_of_succ_le hr)
      unfold runStudentBoard runEnumBoard
      dsimp only
      rw [ih]

/-- Auxiliary quantifier-free blackboard falsity implies suffix falsity by reverse induction on
block depth `j` (BKT '14 p. 12 L598–600). -/
private theorem henkin_suffix_false_of_board_false {Sig : FirstOrderSig} {n : Nat}
    (Φ : PrenexAltForm Sig n) (M : FirstOrderModel Sig) (m : M.Dom) (teacher : Nat → M.Dom)
    (enumStrat : ∀ i : Nat, GenStudentMove Sig i)
    (hsurj : ∀ (bIdx : Nat) (t : Sig.Term) (vb : Nat),
      (∃ idx, Sig.enumTerm idx = t ∧ Sig.varBound idx ≤ vb) →
      ∃ r : Nat, bIdx ≤ r ∧ vb ≤ r ∧ (enumStrat r).boardIdx = bIdx ∧ (enumStrat r).term = t)
    (hdom : ∀ a : M.Dom, ∃ (t : Sig.Term) (vb : Nat),
      (∃ idx, Sig.enumTerm idx = t ∧ Sig.varBound idx ≤ vb) ∧
      M.evalTerm (fun idx => if idx = 0 then m else teacher (idx - 1)) t = a)
    (hfail : ∀ k : Nat, ¬ GenStudentStrategy.WinsAt Φ (fun i : Fin k => enumStrat i.val) M m teacher) :
    ∀ (r : Nat) (e : BlackboardEntry M.Dom n),
      e ∈ runEnumBoard (n := n) M m enumStrat teacher r →
      ¬ Φ.SatSuffix M m e.depth e.moves := by
  suffices hgen : ∀ (d : Nat) (r : Nat) (e : BlackboardEntry M.Dom n),
      n - e.depth = d →
      e ∈ runEnumBoard (n := n) M m enumStrat teacher r →
      ¬ Φ.SatSuffix M m e.depth e.moves by
    intro r e he; exact hgen (n - e.depth) r e rfl he
  intro d
  induction d with
  | zero =>
      intro r e hd he hsat
      have hdep : e.depth = n := by have := e.depth_le; omega
      have he' : e ∈ runStudentBoard (n := n) M m (fun i : Fin r => enumStrat i.val)
          teacher r (Nat.le_refl r) := by
        rw [runStudentBoard_eq_runEnumBoard]; exact he
      exact hfail r ⟨e, he', hdep, hsat⟩
  | succ d' ih =>
      intro r e hd he hsat
      have hlt : e.depth < n := by have := e.depth_le; omega
      rw [PrenexAltForm.SatSuffix] at hsat
      simp only [hlt, ↓reduceDIte] at hsat
      obtain ⟨a, ha⟩ := hsat
      obtain ⟨t, vb, htvb, hta⟩ := hdom a
      obtain ⟨bIdx, hbIdx_lt, hbIdx_eq⟩ := List.getElem_of_mem he
      have hlen_board : ∀ s : Nat, (runEnumBoard (n := n) M m enumStrat teacher s).length = s + 1 := by
        intro s; induction s with
        | zero => rfl
        | succ s' ihs =>
            simp only [runEnumBoard, List.length_append, List.length_singleton, ihs]
      have hprefix : ∀ (s₁ s₂ : Nat), s₁ ≤ s₂ → ∀ (idx : Nat), idx < s₁ + 1 →
          (runEnumBoard (n := n) M m enumStrat teacher s₂).getD idx
            ⟨0, Nat.zero_le n, Fin.elim0⟩ =
          (runEnumBoard (n := n) M m enumStrat teacher s₁).getD idx
            ⟨0, Nat.zero_le n, Fin.elim0⟩ := by
        intro s₁ s₂
        induction s₂ with
        | zero =>
            intro hle _ _
            have hs0 : s₁ = 0 := by omega
            subst hs0; rfl
        | succ m' ihm =>
            intro hle idx hidx
            by_cases heq : s₁ = m' + 1
            · subst heq; rfl
            · have hle' : s₁ ≤ m' := by omega
              have hlt_m : idx < (runEnumBoard (n := n) M m enumStrat teacher m').length := by
                rw [hlen_board]; omega
              dsimp only [runEnumBoard]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_m,
                ← List.getD_eq_getElem?_getD]
              exact ihm hle' idx hidx
      have hbIdx_le_r : bIdx ≤ r := by rw [hlen_board] at hbIdx_lt; omega
      obtain ⟨r', hbr', hvbr', hr'idx, hr't⟩ :=
        hsurj bIdx t (max r vb) (by
          obtain ⟨idx, h1, h2⟩ := htvb
          exact ⟨idx, h1, Nat.le_trans h2 (Nat.le_max_right r vb)⟩)
      have hr_le_r' : r ≤ r' := Nat.le_trans (Nat.le_max_left r vb) hvbr'
      let prev := runEnumBoard (n := n) M m enumStrat teacher r'
      have hpicked : prev.getD (enumStrat r').boardIdx ⟨0, Nat.zero_le n, Fin.elim0⟩ = e := by
        rw [hr'idx]
        have hp := hprefix r r' hr_le_r' bIdx (by omega)
        rw [hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbIdx_lt, Option.getD_some,
          hbIdx_eq]
      let eNext : BlackboardEntry M.Dom n :=
        ⟨e.depth + 1, hlt, fun i =>
          if hi : i.val < e.depth then e.moves ⟨i.val, hi⟩ else (a, teacher r')⟩
      have heNext_mem : eNext ∈ runEnumBoard (n := n) M m enumStrat teacher (r' + 1) := by
        unfold runEnumBoard
        apply List.mem_append_right
        rw [List.mem_singleton]
        change eNext = (if hlt' : (prev.getD (enumStrat r').boardIdx ⟨0, Nat.zero_le n, Fin.elim0⟩).depth < n
          then _ else _)
        rw [hpicked, hr't, hta]
        simp only [hlt, ↓reduceDIte, eNext]
      have hsat_next : Φ.SatSuffix M m eNext.depth eNext.moves := ha (teacher r')
      exact ih (r' + 1) eNext (by dsimp only [eNext]; omega) heNext_mem hsat_next

/-- **Theorem 6 (BKT '14, Generalized `k`-Round Student–Teacher Game):**
Let `T` be a universal theory (via `UniversalTheorySemantics`) over a signature `Sig`, and let
`Φ(z)` be an alternating prenex formula `∃ x₁ ∀ y₁ … ∃ xₙ ∀ yₙ φ(z, x̄, ȳ)`. If `Φ` holds in every
model of `T` (and every Henkin term model generated by `enumStrat` satisfies the term-surjectivity
property), then there exists a finite `k : Nat` and a `k`-round Student strategy winning in EVERY
model `M ⊨ T`. -/
theorem bkt14_thm6_generalized_student_teacher {Sig : FirstOrderSig}
    (U : UniversalTheorySemantics Sig) {n : Nat} (Φ : PrenexAltForm Sig n)
    (enumStrat : ∀ i : Nat, GenStudentMove Sig i)
    (hsurj : ∀ (bIdx : Nat) (t : Sig.Term) (vb : Nat),
      (∃ idx, Sig.enumTerm idx = t ∧ Sig.varBound idx ≤ vb) →
      ∃ r : Nat, bIdx ≤ r ∧ vb ≤ r ∧ (enumStrat r).boardIdx = bIdx ∧ (enumStrat r).term = t)
    (hhenkin_dom : ∀ (M : FirstOrderModel Sig) (m : M.Dom) (teacher : Nat → M.Dom),
      U.IsModel M →
      (∀ k : Nat, ¬ GenStudentStrategy.WinsAt Φ (fun i : Fin k => enumStrat i.val) M m teacher) →
      ∃ (M' : FirstOrderModel Sig) (m' : M'.Dom) (teacher' : Nat → M'.Dom),
        U.IsModel M' ∧
        (∀ a : M'.Dom, ∃ (t : Sig.Term) (vb : Nat),
          (∃ idx, Sig.enumTerm idx = t ∧ Sig.varBound idx ≤ vb) ∧
          M'.evalTerm (fun idx => if idx = 0 then m' else teacher' (idx - 1)) t = a) ∧
        (∀ k : Nat, ¬ GenStudentStrategy.WinsAt Φ (fun i : Fin k => enumStrat i.val) M' m' teacher'))
    (hvalid : ∀ M : FirstOrderModel Sig, U.IsModel M → ∀ m : M.Dom, Φ.Sat M m) :
    ∃ (k : Nat) (strat : GenStudentStrategy Sig k), strat.WinsEveryModel U.IsModel Φ := by
  by_contra hno
  have hnot_trunc : ∀ k : Nat,
      ¬ GenStudentStrategy.WinsEveryModel U.IsModel Φ (fun i : Fin k => enumStrat i.val) :=
    fun k hw => hno ⟨k, fun i => enumStrat i.val, hw⟩
  obtain ⟨M, m, teacher, hM, hfail⟩ := U.henkin_compactness Φ enumStrat hnot_trunc
  obtain ⟨M', m', teacher', hM', hdom', hfail'⟩ := hhenkin_dom M m teacher hM hfail
  have hroot_mem : (⟨0, Nat.zero_le n, Fin.elim0⟩ : BlackboardEntry M'.Dom n) ∈
      runEnumBoard (n := n) M' m' enumStrat teacher' 0 :=
    List.mem_singleton.mpr rfl
  exact henkin_suffix_false_of_board_false Φ M' m' teacher' enumStrat hsurj hdom' hfail'
    0 ⟨0, Nat.zero_le n, Fin.elim0⟩ hroot_mem (hvalid M' hM' m')

/-- **Corollary 7 (BKT '14, Clocked `PV₁(α)` Student–Teacher Bridge):**
Bridges any `PV1AlphaSeqProof` of a `∀Σ₂ᵇ(α)` statement directly to a constant-round clocked
`RelPV1Func` Student protocol via live `pv1Alpha_kpt_witnessing`, yielding explicit uniform
polynomial query bounds across all rounds. -/
theorem bkt14_cor7_pv1_student_teacher {ctx : Nat} (t : RelPV1Term ctx) (s : RelPV1Term (ctx + 1))
    (φ : RelBussForm (ctx + 2)) (hφ : IsRelSigma0b φ = true)
    (π : PV1AlphaSeqProof ctx [] [.exB t (.allB s φ)]) :
    ∃ (ws : List (RelPV1Func (ctx + 1))) (Q : PolyBound),
      (∀ (α : Oracle) (ρ : Fin ctx → Nat), KPTListWins α ρ t s φ ws []) ∧
      (∀ w ∈ ws, ∀ (α : Oracle) (xs : Fin (ctx + 1) → Nat),
        (evalRelPV1WithQueries w α xs).2.length ≤ Q.eval (maxBitLen xs)) := by
  obtain ⟨ws, hwins⟩ := pv1Alpha_kpt_witnessing_seq t s φ hφ π
  let Q : PolyBound := ws.foldl (fun acc w => acc.max (relQueryPoly w)) (PolyBound.const 0)
  have hle : ∀ (L : List (RelPV1Func (ctx + 1))) (acc : PolyBound) (w : RelPV1Func (ctx + 1)),
      w ∈ L → ∀ M : Nat, (relQueryPoly w).eval M ≤
        (L.foldl (fun a f => a.max (relQueryPoly f)) acc).eval M := by
    intro L
    induction L with
    | nil => intro _ _ hm; cases hm
    | cons u us ih =>
        intro acc w hm M
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hmem
        · have hmono : ∀ (R : List (RelPV1Func (ctx + 1))) (b : PolyBound),
              b.eval M ≤ (R.foldl (fun a f => a.max (relQueryPoly f)) b).eval M := by
            intro R; induction R with
            | nil => intro b; exact Nat.le_refl _
            | cons v vs ihv =>
                intro b; simp only [List.foldl_cons]
                exact Nat.le_trans (PolyBound.le_eval_max_left b (relQueryPoly v) M)
                  (ihv (b.max (relQueryPoly v)))
          exact Nat.le_trans (PolyBound.le_eval_max_right acc (relQueryPoly w) M)
            (hmono us (acc.max (relQueryPoly w)))
        · exact ih (acc.max (relQueryPoly u)) w hmem M
  exact ⟨ws, Q, hwins, fun w hw α xs =>
    Nat.le_trans (relPV1_query_count_bound α w xs) (hle ws (PolyBound.const 0) w hw (maxBitLen xs))⟩

/-! ## Section 4: Linear-Chain Partial Structures (`HOPPartialStruct`) & `RelPV1Func` Prefix Locality -/

/-- A partial `(≼, h)` structure on `[c]` represented as a duplicate-free list `chain` ordered from
`≼`-least (`chain[0]`) to `≼`-greatest (`chain[chain.length - 1]`). The predecessor `h` maps
`chain[i + 1] ↦ chain[i]` and is undefined on `chain[0]` and outside `chain`. -/
structure HOPPartialStruct (c : Nat) where
  -- Linearly ordered subset of `[c]` from `≼`-least to `≼`-greatest.
  chain : List Nat
  -- No duplicate elements in `chain`.
  nodup : chain.Nodup
  -- Every element lies in `[0, c)`.
  inRange : ∀ p ∈ chain, p < c

/-- Size `|H| = |P|` of a `HOPPartialStruct`. -/
def HOPPartialStruct.size {c : Nat} (H : HOPPartialStruct c) : Nat := H.chain.length

/-- First index of `x` in `l`, or `none` if `x ∉ l`. -/
def listPos? {α : Type} [DecidableEq α] (x : α) : List α → Option Nat
  | [] => none
  | a :: as => if a = x then some 0 else (listPos? x as).map (· + 1)

/-- Index of `p` in `H.chain` (`none` if `p ∉ H.chain`). -/
def HOPPartialStruct.rank? {c : Nat} (H : HOPPartialStruct c) (p : Nat) : Option Nat :=
  listPos? p H.chain

/-- Partial comparison `x ≼ y` defined iff both `x, y ∈ H.chain`. -/
def HOPPartialStruct.leq? {c : Nat} (H : HOPPartialStruct c) (x y : Nat) : Option Bool :=
  match H.rank? x, H.rank? y with
  | some rx, some ry => some (decide (rx ≤ ry))
  | _, _ => none

/-- Partial immediate predecessor `h(x)` defined iff `x ∈ H.chain` and `rank?(x) ≥ 1`. -/
def HOPPartialStruct.pred? {c : Nat} (H : HOPPartialStruct c) (x : Nat) : Option Nat :=
  match H.rank? x with
  | some (r + 1) => H.chain[r]?
  | _ => none

/-- Total `TwoOracle` completion of `H` using default values outside `H`'s defined domain. -/
def HOPPartialStruct.toTwoOracle {c : Nat} (H : HOPPartialStruct c) : TwoOracle where
  leq x y := (H.leq? x y).getD false
  pred x := (H.pred? x).getD 0

/-- Unary `Oracle` encoding of `H.toTwoOracle`. -/
def HOPPartialStruct.toOracle {c : Nat} (H : HOPPartialStruct c) : Oracle :=
  encodeTwoOracle H.toTwoOracle

/-- Extension relation `H' extends H`: every defined `≼` and `h` answer of `H` is preserved in `H'`. -/
def HOPPartialStruct.Extends {c : Nat} (H' H : HOPPartialStruct c) : Prop :=
  (∀ x ∈ H.chain, x ∈ H'.chain) ∧
  (∀ x y b, H.leq? x y = some b → H'.leq? x y = some b) ∧
  (∀ x y, H.pred? x = some y → H'.pred? x = some y)

/-- `listPos?` agrees with `getElem` on a `Nodup` list. -/
theorem listPos?_getElem {α : Type} [DecidableEq α] :
    ∀ {l : List α} (_hnd : l.Nodup) {i : Nat} (hi : i < l.length),
      listPos? l[i] l = some i
  | [], _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | a :: as, _, 0, _ => by simp [listPos?]
  | a :: as, hnd, i + 1, hi => by
      obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
      have hi' : i < as.length := by simp at hi; omega
      have hne : a ≠ as[i] := fun heq => ha_nin (heq ▸ List.getElem_mem hi')
      have ih := listPos?_getElem has_nd hi'
      simp only [listPos?, List.getElem_cons_succ, hne, ↓reduceIte, ih, Option.map_some]

/-- If `listPos? x l = some i`, then `i < l.length` and `l[i] = x`. -/
theorem listPos?_eq_some {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x : α} {i : Nat},
      listPos? x l = some i → ∃ (hi : i < l.length), l[i] = x
  | [], _, _, h => by simp [listPos?] at h
  | a :: as, x, i, h => by
      simp only [listPos?] at h
      split_ifs at h with hax
      · subst hax
        have hi0 : i = 0 := by injection h with h'; exact h'.symm
        subst hi0; exact ⟨Nat.zero_lt_succ _, rfl⟩
      · cases hrec : listPos? x as with
        | none => rw [hrec] at h; cases h
        | some j =>
            rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hj, hjval⟩ := listPos?_eq_some hrec
            exact ⟨Nat.succ_lt_succ hj, hjval⟩

/-- Membership iff `listPos?` is `some`. -/
theorem listPos?_isSome_iff {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (∃ i, listPos? x l = some i) ↔ x ∈ l := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hlt, rfl⟩ := listPos?_eq_some hi
    exact List.getElem_mem hlt
  · intro hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
        by_cases hax : a = x
        · subst hax; exact ⟨0, by simp [listPos?]⟩
        · rcases List.mem_cons.mp hx with rfl | hmem
          · exact absurd rfl hax
          · obtain ⟨j, hj⟩ := ih hmem
            exact ⟨j + 1, by simp [listPos?, hax, hj]⟩

/-- Relative order of `x, y ∈ H.chain` is `some (decide (i ≤ j))`. -/
theorem hopPartialStruct_leq?_getElem {c : Nat} (H : HOPPartialStruct c)
    {i j : Nat} (hi : i < H.chain.length) (hj : j < H.chain.length) :
    H.leq? H.chain[i] H.chain[j] = some (decide (i ≤ j)) := by
  simp only [HOPPartialStruct.leq?, HOPPartialStruct.rank?,
    listPos?_getElem H.nodup hi, listPos?_getElem H.nodup hj]

/-- Immediate predecessor of `H.chain[i + 1]` is `some H.chain[i]`. -/
theorem hopPartialStruct_pred?_getElem_succ {c : Nat} (H : HOPPartialStruct c)
    {i : Nat} (hi : i + 1 < H.chain.length) :
    H.pred? H.chain[i + 1] = some H.chain[i] := by
  simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?,
    listPos?_getElem H.nodup hi, List.getElem?_eq_getElem (by omega : i < H.chain.length)]

/-- Immediate predecessor of `H.chain[0]` is `none`. -/
theorem hopPartialStruct_pred?_getElem_zero {c : Nat} (H : HOPPartialStruct c)
    (h0 : 0 < H.chain.length) :
    H.pred? H.chain[0] = none := by
  simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?,
    listPos?_getElem H.nodup h0]

/-- Prepending a list `pre` of fresh points (`< c`, `Nodup`, disjoint from `H.chain`) strictly below
`H.chain` yields a valid `HOPPartialStruct c` extending `H`. -/
def HOPPartialStruct.prependFresh {c : Nat} (H : HOPPartialStruct c) (pre : List Nat)
    (hnd : pre.Nodup) (hrng : ∀ p ∈ pre, p < c)
    (hdisj : ∀ p ∈ pre, p ∉ H.chain) : HOPPartialStruct c where
  chain := pre ++ H.chain
  nodup := List.nodup_append.mpr ⟨hnd, H.nodup, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  inRange := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact hrng p h1
    · exact H.inRange p h2

/-- `prependFresh` extends `H` (preserving all defined `≼` and `h` answers of `H`). -/
theorem hopPartialStruct_prependFresh_extends {c : Nat} (H : HOPPartialStruct c) (pre : List Nat)
    (hnd : pre.Nodup) (hrng : ∀ p ∈ pre, p < c) (hdisj : ∀ p ∈ pre, p ∉ H.chain) :
    (H.prependFresh pre hnd hrng hdisj).Extends H := by
  let H' := H.prependFresh pre hnd hrng hdisj
  have hrank : ∀ x i, H.rank? x = some i → H'.rank? x = some (pre.length + i) := fun x i hi => by
    obtain ⟨hlt, rfl⟩ := listPos?_eq_some hi
    have hlt' : pre.length + i < H'.chain.length := by
      simp only [H', HOPPartialStruct.prependFresh, List.length_append]; omega
    have hget : H'.chain[pre.length + i] = H.chain[i] := by
      simp only [H', HOPPartialStruct.prependFresh, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    rw [← hget]
    exact listPos?_getElem H'.nodup hlt'
  refine ⟨fun x hx => List.mem_append_right pre hx, ?_, ?_⟩
  · intro x y b hxy
    simp only [HOPPartialStruct.leq?] at hxy ⊢
    cases hx : H.rank? x with
    | none => rw [hx] at hxy; cases hxy
    | some rx =>
        cases hy : H.rank? y with
        | none => rw [hx, hy] at hxy; cases hxy
        | some ry =>
            rw [hx, hy] at hxy
            rw [hrank x rx hx, hrank y ry hy]
            have hiff : (pre.length + rx ≤ pre.length + ry) ↔ (rx ≤ ry) := by omega
            simp only [decide_eq_decide.mpr hiff]; exact hxy
  · intro x y hxy
    simp only [HOPPartialStruct.pred?] at hxy ⊢
    cases hx : H.rank? x with
    | none => rw [hx] at hxy; cases hxy
    | some r =>
        cases r with
        | zero => rw [hx] at hxy; cases hxy
        | succ r' =>
            rw [hx] at hxy
            rw [hrank x (r' + 1) hx]
            have hadd : pre.length + (r' + 1) = (pre.length + r') + 1 := by omega
            rw [hadd]
            dsimp only at hxy ⊢
            obtain ⟨hlt, _⟩ := listPos?_eq_some hx
            have hlt' : pre.length + r' < H'.chain.length := by
              simp only [H', HOPPartialStruct.prependFresh, List.length_append]; omega
            change H'.chain[pre.length + r']? = some y
            rw [List.getElem?_eq_getElem hlt']
            rw [List.getElem?_eq_getElem (by omega : r' < H.chain.length)] at hxy
            simp only [H', HOPPartialStruct.prependFresh,
              List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hxy

/-- Extend any `H : HOPPartialStruct c` to a total structure on `[c]` (`size = c`) by prepending
all missing elements of `List.range c` strictly below `H.chain`. -/
def HOPPartialStruct.extendTotal {c : Nat} (H : HOPPartialStruct c) : HOPPartialStruct c :=
  let missing := (List.range c).filter (fun p => !decide (p ∈ H.chain))
  H.prependFresh missing
    (List.nodup_range.filter _)
    (fun p hp => List.mem_range.mp (List.mem_filter.mp hp).1)
    (fun p hp => by
      have h := (List.mem_filter.mp hp).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h)

/-- `extendTotal` extends `H` and contains every `p < c` (so `size = c`). -/
theorem hopPartialStruct_extendTotal_spec {c : Nat} (H : HOPPartialStruct c) :
    H.extendTotal.Extends H ∧
    (∀ p < c, p ∈ H.extendTotal.chain) ∧
    H.extendTotal.size = c := by
  refine ⟨?_, ?_, ?_⟩
  · exact hopPartialStruct_prependFresh_extends H _
      (List.nodup_range.filter _)
      (fun p hp => List.mem_range.mp (List.mem_filter.mp hp).1)
      (fun p hp => by
        have h := (List.mem_filter.mp hp).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h)
  · intro p hp
    by_cases hmem : p ∈ H.chain
    · exact List.mem_append_right _ hmem
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_range.mpr hp, by simp [hmem]⟩)
  · have hsub1 : H.extendTotal.chain.length ≤ (List.range c).length := by
      apply List.Subperm.length_le
      exact List.Nodup.subperm H.extendTotal.nodup fun p hp =>
        List.mem_range.mpr (H.extendTotal.inRange p hp)
    have hsub2 : (List.range c).length ≤ H.extendTotal.chain.length := by
      apply List.Subperm.length_le
      exact List.Nodup.subperm List.nodup_range fun p hp => by
        have hlt := List.mem_range.mp hp
        by_cases hmem : p ∈ H.chain
        · exact List.mem_append_right _ hmem
        · exact List.mem_append_left _
            (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hmem]⟩)
    rw [List.length_range] at hsub1 hsub2
    exact Nat.le_antisymm hsub1 hsub2

/-- Move an element `p₁ ∈ H.chain` (`p₁ ≠ H.chain[0]`) to the very bottom of `H.chain`:
`p₁ :: H.chain.erase p₁`. Preserves all `≼` among `≠ p₁`, preserves all `h(x)` for `x ≠ p₁` and
`h(x) ≠ some p₁`, and sets `h'(H.chain[0]) = some p₁`. -/
def HOPPartialStruct.moveToBottom {c : Nat} (H : HOPPartialStruct c) (p₁ : Nat)
    (hp₁ : p₁ ∈ H.chain) : HOPPartialStruct c where
  chain := p₁ :: H.chain.erase p₁
  nodup := List.nodup_cons.mpr ⟨H.nodup.not_mem_erase, H.nodup.erase p₁⟩
  inRange := fun p hp => by
    rcases List.mem_cons.mp hp with heq | hmem
    · subst heq; exact H.inRange p hp₁
    · exact H.inRange p (List.mem_of_mem_erase hmem)

/-- Exact membership preservation for `moveToBottom`. -/
theorem hopPartialStruct_moveToBottom_mem {c : Nat} (H : HOPPartialStruct c)
    (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) (x : Nat) :
    x ∈ (H.moveToBottom p₁ hp₁).chain ↔ x ∈ H.chain := by
  simp only [HOPPartialStruct.moveToBottom, List.mem_cons]
  constructor
  · rintro (rfl | hx)
    · exact hp₁
    · exact List.mem_of_mem_erase hx
  · intro hx
    by_cases hxp : x = p₁
    · exact Or.inl hxp
    · exact Or.inr ((List.mem_erase_of_ne hxp).mpr hx)

/-- Exact length preservation for `moveToBottom`. -/
theorem hopPartialStruct_moveToBottom_size {c : Nat} (H : HOPPartialStruct c)
    (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) :
    (H.moveToBottom p₁ hp₁).size = H.size := by
  simp only [HOPPartialStruct.size, HOPPartialStruct.moveToBottom, List.length_cons,
    List.length_erase_of_mem hp₁]
  have hpos : 0 < H.chain.length := List.length_pos_of_mem hp₁
  omega

/-- Exact rank relation for `moveToBottom`: if `H.rank? p₁ = some r₁`, then for every `x ≠ p₁`
with `H.rank? x = some rx`, `(H.moveToBottom p₁ hp₁).rank? x` is `rx + 1` if `rx < r₁` and `rx`
if `r₁ < rx`. -/
theorem hopPartialStruct_moveToBottom_rank {c : Nat} (H : HOPPartialStruct c)
    (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) {r₁ : Nat} (hr₁ : H.rank? p₁ = some r₁)
    {x rx : Nat} (hne : x ≠ p₁) (hrx : H.rank? x = some rx) :
    (H.moveToBottom p₁ hp₁).rank? x = some (if rx < r₁ then rx + 1 else rx) := by
  suffices hgen : ∀ (l : List Nat) (_hnd : l.Nodup) (_hp : p₁ ∈ l) {r₁ rx : Nat},
      listPos? p₁ l = some r₁ → x ≠ p₁ → listPos? x l = some rx →
      listPos? x (p₁ :: l.erase p₁) = some (if rx < r₁ then rx + 1 else rx) from
    hgen H.chain H.nodup hp₁ hr₁ hne hrx
  intro l
  induction l with
  | nil => intro _ hp; cases hp
  | cons a as ih =>
      intro hnd hp r₁' rx' hr1 hne' hrx'
      obtain ⟨_, has_nd⟩ := List.nodup_cons.mp hnd
      by_cases hap : a = p₁
      · subst hap
        simp only [listPos?, ↓reduceIte, Option.some.injEq] at hr1
        subst hr1
        have herase : (a :: as).erase a = as := by simp [List.erase_cons_head]
        rw [herase]
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact hrx'
      · have hp_as : p₁ ∈ as := (List.mem_cons.mp hp).resolve_left (Ne.symm hap)
        simp only [listPos?, hap, ↓reduceIte] at hr1
        cases hf : listPos? p₁ as with
        | none => rw [hf] at hr1; cases hr1
        | some r₁'' =>
            rw [hf] at hr1; simp only [Option.map_some, Option.some.injEq] at hr1
            subst hr1
            have herase : (a :: as).erase p₁ = a :: as.erase p₁ := by
              simp [List.erase_cons, beq_eq_false_iff_ne.mpr hap]
            rw [herase]
            by_cases hax : a = x
            · subst hax
              simp only [listPos?, ↓reduceIte, Option.some.injEq] at hrx'
              subst hrx'
              simp [listPos?, Ne.symm hne']
            · simp only [listPos?, hax, ↓reduceIte] at hrx'
              cases hfx : listPos? x as with
              | none => rw [hfx] at hrx'; cases hrx'
              | some rx'' =>
                  rw [hfx] at hrx'; simp only [Option.map_some, Option.some.injEq] at hrx'
                  subst hrx'
                  have hih := ih has_nd hp_as hf hne' hfx
                  simp only [listPos?, Ne.symm hne', hax, ↓reduceIte] at hih ⊢
                  cases hrec : listPos? x (as.erase p₁) with
                  | none => rw [hrec] at hih; cases hih
                  | some j =>
                      rw [hrec] at hih
                      simp only [Option.map_some, Option.some.injEq] at hih ⊢
                      split_ifs at hih ⊢ <;> omega

/-- Key preservation properties of `moveToBottom` (BKT '14 Claim 1, p. 15):
1. All `x ≼ y` queries with `x ≠ p₁` and `y ≠ p₁` are unchanged.
2. Every defined `H.pred? x = some y` with `x ≠ p₁` and `y ≠ p₁` is preserved.
3. For the old minimum `p₀ = H.chain[0]` (`p₀ ≠ p₁`), `(H.moveToBottom p₁ hp₁).pred? p₀ = some p₁`. -/
theorem hopPartialStruct_moveToBottom_preserves {c : Nat} (H : HOPPartialStruct c)
    (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) :
    (∀ x y, x ≠ p₁ → y ≠ p₁ → (H.moveToBottom p₁ hp₁).leq? x y = H.leq? x y) ∧
    (∀ x y, x ≠ p₁ → y ≠ p₁ → H.pred? x = some y → (H.moveToBottom p₁ hp₁).pred? x = some y) ∧
    (∀ (h0 : 0 < H.chain.length), H.chain[0] ≠ p₁ →
      (H.moveToBottom p₁ hp₁).pred? H.chain[0] = some p₁) := by
  obtain ⟨r₁, hr₁⟩ := (listPos?_isSome_iff H.chain p₁).mpr hp₁
  have hmem_iff := hopPartialStruct_moveToBottom_mem H p₁ hp₁
  refine ⟨fun x y hxp hyp => ?_, fun x y hxp hyp hpred => ?_, fun h0 hne0 => ?_⟩
  · simp only [HOPPartialStruct.leq?]
    cases hx : H.rank? x with
    | none =>
        have hxn : x ∉ (H.moveToBottom p₁ hp₁).chain := fun hm => by
          obtain ⟨i, hi⟩ := (listPos?_isSome_iff H.chain x).mpr ((hmem_iff x).mp hm)
          change listPos? x H.chain = none at hx
          rw [hi] at hx; cases hx
        have hx' : (H.moveToBottom p₁ hp₁).rank? x = none := by
          cases h' : (H.moveToBottom p₁ hp₁).rank? x with
          | none => rfl
          | some j => exact absurd ((listPos?_isSome_iff _ _).mp ⟨j, h'⟩) hxn
        rw [hx']
    | some rx =>
        cases hy : H.rank? y with
        | none =>
            have hyn : y ∉ (H.moveToBottom p₁ hp₁).chain := fun hm => by
              obtain ⟨i, hi⟩ := (listPos?_isSome_iff H.chain y).mpr ((hmem_iff y).mp hm)
              change listPos? y H.chain = none at hy
              rw [hi] at hy; cases hy
            have hy' : (H.moveToBottom p₁ hp₁).rank? y = none := by
              cases h' : (H.moveToBottom p₁ hp₁).rank? y with
              | none => rfl
              | some j => exact absurd ((listPos?_isSome_iff _ _).mp ⟨j, h'⟩) hyn
            rw [hopPartialStruct_moveToBottom_rank H p₁ hp₁ hr₁ hxp hx, hy']
        | some ry =>
            rw [hopPartialStruct_moveToBottom_rank H p₁ hp₁ hr₁ hxp hx,
              hopPartialStruct_moveToBottom_rank H p₁ hp₁ hr₁ hyp hy]
            have hrx_ne : rx ≠ r₁ := fun heq => by
              subst heq
              obtain ⟨_, hxval⟩ := listPos?_eq_some hx
              obtain ⟨_, hpval⟩ := listPos?_eq_some hr₁
              exact hxp (hxval.symm.trans hpval)
            have hry_ne : ry ≠ r₁ := fun heq => by
              subst heq
              obtain ⟨_, hyval⟩ := listPos?_eq_some hy
              obtain ⟨_, hpval⟩ := listPos?_eq_some hr₁
              exact hyp (hyval.symm.trans hpval)
            have hiff : ((if rx < r₁ then rx + 1 else rx) ≤ (if ry < r₁ then ry + 1 else ry)) ↔
                (rx ≤ ry) := by split_ifs <;> omega
            simp only [decide_eq_decide.mpr hiff]
  · simp only [HOPPartialStruct.pred?] at hpred ⊢
    cases hx : H.rank? x with
    | none => rw [hx] at hpred; cases hpred
    | some rx =>
        cases rx with
        | zero => rw [hx] at hpred; cases hpred
        | succ r' =>
            rw [hx] at hpred
            dsimp only at hpred
            obtain ⟨hxlt, hxval⟩ := listPos?_eq_some hx
            have hy_eq : H.chain[r'] = y := by
              rw [List.getElem?_eq_getElem (by omega : r' < H.chain.length)] at hpred
              exact Option.some.inj hpred
            have hry : H.rank? y = some r' := by
              rw [← hy_eq]; exact listPos?_getElem H.nodup (by omega)
            have hr1_ne_x : r' + 1 ≠ r₁ := fun heq => by
              obtain ⟨hplt, hpval⟩ := listPos?_eq_some hr₁
              have hget : H.chain[r' + 1] = H.chain[r₁] := by congr 1
              exact hxp (hxval.symm.trans (hget.trans hpval))
            have hr1_ne_y : r' ≠ r₁ := fun heq => by
              obtain ⟨hplt, hpval⟩ := listPos?_eq_some hr₁
              have hget : H.chain[r'] = H.chain[r₁] := by congr 1
              exact hyp (hy_eq.symm.trans (hget.trans hpval))
            have hrx' := hopPartialStruct_moveToBottom_rank H p₁ hp₁ hr₁ hxp hx
            have hry' := hopPartialStruct_moveToBottom_rank H p₁ hp₁ hr₁ hyp hry
            rw [hrx']
            obtain ⟨hylt', hyval'⟩ := listPos?_eq_some hry'
            by_cases hlt : r' + 1 < r₁
            · have hlt2 : r' < r₁ := by omega
              simp only [hlt, hlt2, ↓reduceIte] at hylt' hyval' ⊢
              rw [List.getElem?_eq_getElem hylt', hyval']
            · have hnot2 : ¬ (r' < r₁) := by omega
              simp only [hlt, hnot2, ↓reduceIte] at hylt' hyval' ⊢
              rw [List.getElem?_eq_getElem hylt', hyval']
  · have hrank0 : H.rank? H.chain[0] = some 0 := listPos?_getElem H.nodup h0
    have hr1_pos : 0 < r₁ := by
      by_contra h0r
      have hr0 : r₁ = 0 := by omega
      subst hr0
      obtain ⟨_, hpval⟩ := listPos?_eq_some hr₁
      exact hne0 hpval
    have hrank0' := hopPartialStruct_moveToBottom_rank H p₁ hp₁ hr₁ hne0 hrank0
    simp only [hr1_pos, ↓reduceIte, Nat.zero_add] at hrank0'
    simp only [HOPPartialStruct.pred?]
    rw [hrank0']
    simp [HOPPartialStruct.moveToBottom]

/-- Restrict `H : HOPPartialStruct c` to the subsequence of `H.chain` satisfying `keep`
(used for substructure restriction in Theorem 8 Claim 1 and Claim 2). -/
def HOPPartialStruct.restrict {c : Nat} (H : HOPPartialStruct c) (keep : Nat → Bool) :
    HOPPartialStruct c where
  chain := H.chain.filter keep
  nodup := H.nodup.filter keep
  inRange := fun p hp => H.inRange p (List.mem_filter.mp hp).1

private theorem list_filter_pos_order {α : Type} [DecidableEq α] (keep : α → Bool) :
    ∀ {l : List α} (_hnd : l.Nodup) {x y : α} {rx ry rx' ry' : Nat},
      listPos? x l = some rx → listPos? y l = some ry →
      listPos? x (l.filter keep) = some rx' → listPos? y (l.filter keep) = some ry' →
      (rx' ≤ ry' ↔ rx ≤ ry)
  | [], _, _, _, _, _, _, _, hx, _, _, _ => by simp [listPos?] at hx
  | a :: as, hnd, x, y, rx, ry, rx', ry', hx, hy, hx', hy' => by
      obtain ⟨_, has_nd⟩ := List.nodup_cons.mp hnd
      have hkx : keep x = true :=
        (List.mem_filter.mp ((listPos?_isSome_iff _ _).mp ⟨rx', hx'⟩)).2
      have hky : keep y = true :=
        (List.mem_filter.mp ((listPos?_isSome_iff _ _).mp ⟨ry', hy'⟩)).2
      cases hka : keep a with
      | false =>
          have hax : a ≠ x := fun h => by rw [h, hkx] at hka; cases hka
          have hay : a ≠ y := fun h => by rw [h, hky] at hka; cases hka
          simp only [List.filter_cons, hka, Bool.false_eq_true, ↓reduceIte] at hx' hy'
          simp only [listPos?, hax, hay, ↓reduceIte] at hx hy
          cases h1 : listPos? x as with
          | none => rw [h1] at hx; cases hx
          | some i1 =>
              rw [h1] at hx; simp only [Option.map_some, Option.some.injEq] at hx
              cases h2 : listPos? y as with
              | none => rw [h2] at hy; cases hy
              | some i2 =>
                  rw [h2] at hy; simp only [Option.map_some, Option.some.injEq] at hy
                  subst hx; subst hy
                  have ih := list_filter_pos_order keep has_nd h1 h2 hx' hy'
                  omega
      | true =>
          simp only [List.filter_cons, hka, ↓reduceIte] at hx' hy'
          by_cases hax : a = x
          · subst hax
            simp only [listPos?, ↓reduceIte, Option.some.injEq] at hx hx'
            subst hx; subst hx'; simp
          · by_cases hay : a = y
            · subst hay
              simp only [listPos?, ↓reduceIte, Option.some.injEq] at hy hy'
              subst hy; subst hy'
              simp only [listPos?, hax, ↓reduceIte] at hx hx'
              cases h1 : listPos? x as with
              | none => rw [h1] at hx; cases hx
              | some i1 =>
                  rw [h1] at hx; simp only [Option.map_some, Option.some.injEq] at hx
                  cases h1' : listPos? x (as.filter keep) with
                  | none => rw [h1'] at hx'; cases hx'
                  | some i1' =>
                      rw [h1'] at hx'; simp only [Option.map_some, Option.some.injEq] at hx'
                      subst hx; subst hx'; simp
            · simp only [listPos?, hax, hay, ↓reduceIte] at hx hy hx' hy'
              cases h1 : listPos? x as with
              | none => rw [h1] at hx; cases hx
              | some i1 =>
                  rw [h1] at hx; simp only [Option.map_some, Option.some.injEq] at hx
                  cases h2 : listPos? y as with
                  | none => rw [h2] at hy; cases hy
                  | some i2 =>
                      rw [h2] at hy; simp only [Option.map_some, Option.some.injEq] at hy
                      cases h1' : listPos? x (as.filter keep) with
                      | none => rw [h1'] at hx'; cases hx'
                      | some i1' =>
                          rw [h1'] at hx'; simp only [Option.map_some, Option.some.injEq] at hx'
                          cases h2' : listPos? y (as.filter keep) with
                          | none => rw [h2'] at hy'; cases hy'
                          | some i2' =>
                              rw [h2'] at hy'; simp only [Option.map_some, Option.some.injEq] at hy'
                              subst hx; subst hy; subst hx'; subst hy'
                              have ih := list_filter_pos_order keep has_nd h1 h2 h1' h2'
                              omega

private theorem list_filter_adj_preserved {α : Type} [DecidableEq α] (keep : α → Bool) :
    ∀ {l : List α} (_hnd : l.Nodup) {i : Nat} (hi : i + 1 < l.length),
      keep l[i] = true → keep l[i + 1] = true →
      ∃ j, listPos? l[i + 1] (l.filter keep) = some (j + 1) ∧
        GetElem?.getElem? (l.filter keep) j = some l[i]
  | [], _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | [_], _, _, hi, _, _ => by simp at hi
  | a :: b :: rest, hnd, 0, _, hka, hkb => by
      obtain ⟨ha_nin, _⟩ := List.nodup_cons.mp hnd
      have hab : a ≠ b := fun h => ha_nin (h ▸ List.mem_cons_self)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hka hkb
      refine ⟨0, ?_, ?_⟩
      · simp [List.filter_cons, hka, hkb, listPos?, hab]
      · simp [List.filter_cons, hka, hkb]
  | a :: b :: rest, hnd, i + 1, hi, hki, hki1 => by
      obtain ⟨ha_nin, hbr_nd⟩ := List.nodup_cons.mp hnd
      let br := b :: rest
      have hi' : i + 1 < br.length := by simp only [br, List.length_cons] at hi ⊢; omega
      obtain ⟨j, hj_idx, hj_get⟩ := list_filter_adj_preserved keep hbr_nd hi' hki hki1
      cases hka : keep a with
      | false =>
          refine ⟨j, ?_, ?_⟩
          · rw [List.filter_cons, hka]
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
            exact hj_idx
          · rw [List.filter_cons, hka]
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
            exact hj_get
      | true =>
          have hne : a ≠ br[i + 1] := fun h => ha_nin (h ▸ List.getElem_mem hi')
          simp only [br, List.getElem_cons_succ] at hne hj_idx
          refine ⟨j + 1, ?_, ?_⟩
          · rw [List.filter_cons, hka]
            simp only [↓reduceIte, List.getElem_cons_succ, listPos?, hne, hj_idx, Option.map_some]
          · rw [List.filter_cons, hka]
            simp only [↓reduceIte, List.getElem_cons_succ, List.getElem?_cons_succ]
            exact hj_get

/-- Key preservation properties of `HOPPartialStruct.restrict` (Theorem 8 Claim 1 and Claim 2):
1. All `H.leq? x y = some b` with `keep x = true` and `keep y = true` are preserved.
2. All `H.pred? x = some y` with `keep x = true` and `keep y = true` are preserved (adjacency is
   never broken when keeping both endpoints!). -/
theorem hopPartialStruct_restrict_preserves {c : Nat} (H : HOPPartialStruct c) (keep : Nat → Bool) :
    (∀ x y b, keep x = true → keep y = true →
      H.leq? x y = some b → (H.restrict keep).leq? x y = some b) ∧
    (∀ x y, keep x = true → keep y = true →
      H.pred? x = some y → (H.restrict keep).pred? x = some y) := by
  refine ⟨fun x y b hkx hky hxy => ?_, fun x y hkx hky hxy => ?_⟩
  · simp only [HOPPartialStruct.leq?, HOPPartialStruct.rank?] at hxy ⊢
    cases hx : listPos? x H.chain with
    | none => rw [hx] at hxy; cases hxy
    | some rx =>
        cases hy : listPos? y H.chain with
        | none => rw [hx, hy] at hxy; cases hxy
        | some ry =>
            rw [hx, hy] at hxy
            have hmx : x ∈ (H.restrict keep).chain :=
              List.mem_filter.mpr ⟨(listPos?_isSome_iff _ _).mp ⟨rx, hx⟩, hkx⟩
            have hmy : y ∈ (H.restrict keep).chain :=
              List.mem_filter.mpr ⟨(listPos?_isSome_iff _ _).mp ⟨ry, hy⟩, hky⟩
            obtain ⟨rx', hrx'⟩ := (listPos?_isSome_iff _ _).mpr hmx
            obtain ⟨ry', hry'⟩ := (listPos?_isSome_iff _ _).mpr hmy
            rw [hrx', hry']
            have hiff := list_filter_pos_order keep H.nodup hx hy hrx' hry'
            simp only [decide_eq_decide.mpr hiff]; exact hxy
  · simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?] at hxy ⊢
    cases hx : listPos? x H.chain with
    | none => rw [hx] at hxy; cases hxy
    | some rx =>
        cases rx with
        | zero => rw [hx] at hxy; cases hxy
        | succ r' =>
            rw [hx] at hxy
            dsimp only at hxy
            obtain ⟨hxlt, hxval⟩ := listPos?_eq_some hx
            have hyval : H.chain[r'] = y := by
              rw [List.getElem?_eq_getElem (by omega : r' < H.chain.length)] at hxy
              exact Option.some.inj hxy
            obtain ⟨j, hj_idx, hj_get⟩ := list_filter_adj_preserved keep H.nodup hxlt
              (by rw [hyval]; exact hky) (by rw [hxval]; exact hkx)
            rw [hxval] at hj_idx
            rw [hyval] at hj_get
            change (match listPos? x (H.chain.filter keep) with
              | some (r + 1) => GetElem?.getElem? (H.chain.filter keep) r
              | _ => none) = some y
            rw [hj_idx]; exact hj_get

/-- Witness exclusion for `HOPPartialStruct`: on any `H : HOPPartialStruct c`, every pair of
elements in `H.chain` satisfies reflexivity, antisymmetry, transitivity, and totality; every
non-minimal `x ∈ H.chain` satisfies `h(x) ≺ x`; and no `y ∈ H.chain` lies strictly between
`h(x)` and `x`. Thus no `z` whose queries are all defined in `H` can witness `HOP`. -/
theorem hopPartialStruct_no_witness {c : Nat} (H : HOPPartialStruct c) :
    (∀ x ∈ H.chain, H.leq? x x = some true) ∧
    (∀ x ∈ H.chain, ∀ y ∈ H.chain, H.leq? x y = some true → H.leq? y x = some true → x = y) ∧
    (∀ x ∈ H.chain, ∀ y ∈ H.chain, ∀ w ∈ H.chain,
      H.leq? x y = some true → H.leq? y w = some true → H.leq? x w = some true) ∧
    (∀ x ∈ H.chain, ∀ y ∈ H.chain, H.leq? x y = some true ∨ H.leq? y x = some true) ∧
    (∀ x y, H.pred? x = some y → y < c ∧ H.leq? y x = some true ∧ y ≠ x) ∧
    (∀ x y w, H.pred? x = some y → w ∈ H.chain →
      ¬(H.leq? y w = some true ∧ y ≠ w ∧ H.leq? w x = some true ∧ w ≠ x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff _ _).mpr hx
    simp [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx]
  · intro x hx y hy hxy hyx
    obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff _ _).mpr hx
    obtain ⟨ry, hry⟩ := (listPos?_isSome_iff _ _).mpr hy
    simp only [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx, hry, Option.some.injEq,
      decide_eq_true_eq] at hxy hyx
    have heq : rx = ry := by omega
    subst heq
    obtain ⟨_, hxv⟩ := listPos?_eq_some hrx
    obtain ⟨_, hyv⟩ := listPos?_eq_some hry
    exact hxv.symm.trans hyv
  · intro x hx y hy w hw hxy hyw
    obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff _ _).mpr hx
    obtain ⟨ry, hry⟩ := (listPos?_isSome_iff _ _).mpr hy
    obtain ⟨rw', hrw⟩ := (listPos?_isSome_iff _ _).mpr hw
    simp only [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx, hry, hrw, Option.some.injEq,
      decide_eq_true_eq] at hxy hyw ⊢
    omega
  · intro x hx y hy
    obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff _ _).mpr hx
    obtain ⟨ry, hry⟩ := (listPos?_isSome_iff _ _).mpr hy
    simp only [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx, hry, Option.some.injEq,
      decide_eq_true_eq]
    omega
  · intro x y hpred
    simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?] at hpred
    cases hx : listPos? x H.chain with
    | none => rw [hx] at hpred; cases hpred
    | some rx =>
        cases rx with
        | zero => rw [hx] at hpred; cases hpred
        | succ r' =>
            rw [hx] at hpred
            dsimp only at hpred
            obtain ⟨hxlt, hxval⟩ := listPos?_eq_some hx
            have hyval : H.chain[r'] = y := by
              rw [List.getElem?_eq_getElem (by omega : r' < H.chain.length)] at hpred
              exact Option.some.inj hpred
            have hry : listPos? y H.chain = some r' := by
              rw [← hyval]; exact listPos?_getElem H.nodup (by omega)
            refine ⟨H.inRange y (hyval ▸ List.getElem_mem (by omega)), ?_, ?_⟩
            · simp [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hx, hry]
            · intro heq; subst heq; rw [hx] at hry; injection hry with h'; omega
  · intro x y w hpred hw ⟨hyw, hywne, hwx, hwxne⟩
    simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?] at hpred
    cases hx : listPos? x H.chain with
    | none => rw [hx] at hpred; cases hpred
    | some rx =>
        cases rx with
        | zero => rw [hx] at hpred; cases hpred
        | succ r' =>
            rw [hx] at hpred
            dsimp only at hpred
            obtain ⟨hxlt, hxval⟩ := listPos?_eq_some hx
            have hyval : H.chain[r'] = y := by
              rw [List.getElem?_eq_getElem (by omega : r' < H.chain.length)] at hpred
              exact Option.some.inj hpred
            have hry : listPos? y H.chain = some r' := by
              rw [← hyval]; exact listPos?_getElem H.nodup (by omega)
            obtain ⟨rw', hrw⟩ := (listPos?_isSome_iff _ _).mpr hw
            simp only [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hx, hry, hrw,
              Option.some.injEq, decide_eq_true_eq] at hyw hwx
            have hne1 : r' ≠ rw' := fun heq => by
              subst heq; obtain ⟨_, hwv⟩ := listPos?_eq_some hrw
              exact hywne (hyval.symm.trans hwv)
            have hne2 : rw' ≠ r' + 1 := fun heq => by
              subst heq; obtain ⟨_, hwv⟩ := listPos?_eq_some hrw
              exact hwxne (hwv.symm.trans hxval)
            omega

/-! ### Section 4.1: Deterministic Query-Prefix Locality for Clocked `RelPV1Func` -/

/-- **Query-Prefix Locality for Clocked `RelPV1Func` (`relPV1_prefix_locality`, choice-free):**
If two oracles `α` and `β` agree on every query strictly before index `m` in
`qs := (evalRelPV1WithQueries f α xs).2` (i.e., on `qs.take m`), then:
1. `(evalRelPV1WithQueries f β xs).2.take (m + 1) = qs.take (m + 1)` (in particular, the `m`-th
   query is identical and occurs at the exact same position!).
2. If `qs.length ≤ m`, then `evalRelPV1WithQueries f β xs = evalRelPV1WithQueries f α xs`. -/
theorem relPV1_prefix_locality :
    ∀ {k : Nat} (f : RelPV1Func k) (α β : Oracle) (xs : Fin k → Nat) (m : Nat),
      (∀ q ∈ (evalRelPV1WithQueries f α xs).2.take m, α q = β q) →
      (evalRelPV1WithQueries f β xs).2.take (m + 1) =
        (evalRelPV1WithQueries f α xs).2.take (m + 1) ∧
      ((evalRelPV1WithQueries f α xs).2.length ≤ m →
        evalRelPV1WithQueries f β xs = evalRelPV1WithQueries f α xs) := by
  intro k f
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro _ _ _ _ _; exact ⟨rfl, fun _ => rfl⟩
  | oracle =>
      intro α β xs m hagree
      simp only [evalRelPV1WithQueries] at hagree ⊢
      refine ⟨by simp, fun hle => ?_⟩
      simp only [List.length_singleton] at hle
      have hmem : xs 1 ∈ [xs 1].take m := by
        cases m with
        | zero => omega
        | succ m' => simp
      rw [hagree (xs 1) hmem]
  | comp g hs ihg ihs =>
      intro α β xs m hagree
      -- Helper for `seqRelResults` prefix locality across `Fin r`.
      have hseq : ∀ {r k' : Nat} (hs' : Fin r → RelPV1Func k') (xs' : Fin k' → Nat),
          (∀ j : Fin r, ∀ n,
            (∀ q ∈ (evalRelPV1WithQueries (hs' j) α xs').2.take n, α q = β q) →
            (evalRelPV1WithQueries (hs' j) β xs').2.take (n + 1) =
              (evalRelPV1WithQueries (hs' j) α xs').2.take (n + 1) ∧
            ((evalRelPV1WithQueries (hs' j) α xs').2.length ≤ n →
              evalRelPV1WithQueries (hs' j) β xs' = evalRelPV1WithQueries (hs' j) α xs')) →
          ∀ n,
            (∀ q ∈ (seqRelResults fun j => evalRelPV1WithQueries (hs' j) α xs').2.take n,
              α q = β q) →
            (seqRelResults fun j => evalRelPV1WithQueries (hs' j) β xs').2.take (n + 1) =
              (seqRelResults fun j => evalRelPV1WithQueries (hs' j) α xs').2.take (n + 1) ∧
            ((seqRelResults fun j => evalRelPV1WithQueries (hs' j) α xs').2.length ≤ n →
              seqRelResults (fun j => evalRelPV1WithQueries (hs' j) β xs') =
              seqRelResults (fun j => evalRelPV1WithQueries (hs' j) α xs')) := by
        intro r; induction r with
        | zero => intro _ _ _ _ _ _; exact ⟨rfl, fun _ => Prod.ext (funext fun i => Fin.elim0 i) rfl⟩
        | succ r' ihr =>
            intro k' hs' xs' hloc n hagr
            simp only [seqRelResults] at hagr ⊢
            set q0a := (evalRelPV1WithQueries (hs' 0) α xs').2
            set q0b := (evalRelPV1WithQueries (hs' 0) β xs').2
            set resta := seqRelResults fun i : Fin r' => evalRelPV1WithQueries (hs' i.succ) α xs'
            set restb := seqRelResults fun i : Fin r' => evalRelPV1WithQueries (hs' i.succ) β xs'
            by_cases hn : n < q0a.length
            · have hagr0 : ∀ q ∈ q0a.take n, α q = β q := fun q hq => by
                apply hagr q; rw [List.take_append_of_le_length (Nat.le_of_lt hn)]; exact hq
              have h0 : q0b.take (n + 1) = q0a.take (n + 1) := (hloc 0 n hagr0).1
              have hlen_b : n + 1 ≤ q0b.length := by
                have hlen_eq := congrArg List.length h0
                simp only [List.length_take] at hlen_eq; omega
              refine ⟨?_, fun hle => by simp only [List.length_append] at hle; omega⟩
              rw [List.take_append_of_le_length hlen_b, List.take_append_of_le_length (by omega)]
              exact h0
            · have hge : q0a.length ≤ n := by omega
              have hagr0 : ∀ q ∈ q0a.take n, α q = β q := fun q hq => by
                apply hagr q
                rw [List.take_append]
                exact List.mem_append_left _ hq
              have h0eq := (hloc 0 n hagr0).2 hge
              have hagrR : ∀ q ∈ resta.2.take (n - q0a.length), α q = β q := fun q hq => by
                apply hagr q
                rw [List.take_append]
                exact List.mem_append_right _ hq
              have hR : restb.2.take ((n - q0a.length) + 1) = resta.2.take ((n - q0a.length) + 1) ∧
                  (resta.2.length ≤ n - q0a.length → restb = resta) :=
                ihr (fun i => hs' i.succ) xs' (fun i => hloc i.succ) (n - q0a.length) hagrR
              have hq0eq : q0b = q0a := congrArg Prod.snd h0eq
              have hv0eq : (evalRelPV1WithQueries (hs' 0) β xs').1 =
                  (evalRelPV1WithQueries (hs' 0) α xs').1 := congrArg Prod.fst h0eq
              refine ⟨?_, fun hle => ?_⟩
              · rw [hq0eq, List.take_append, List.take_append]
                have hsub : n + 1 - q0a.length = (n - q0a.length) + 1 := by omega
                rw [hsub, hR.1]
              · simp only [List.length_append] at hle
                have hReq := hR.2 (by omega)
                refine Prod.ext ?_ (by dsimp only; rw [hq0eq, congrArg Prod.snd hReq])
                dsimp only; rw [hv0eq, congrArg Prod.fst hReq]
      simp only [evalRelPV1WithQueries] at hagree ⊢
      set argsA := seqRelResults fun j => evalRelPV1WithQueries (hs j) α xs
      set argsB := seqRelResults fun j => evalRelPV1WithQueries (hs j) β xs
      by_cases hm : m < argsA.2.length
      · have hagrA : ∀ q ∈ argsA.2.take m, α q = β q := fun q hq => by
          apply hagree q; rw [List.take_append_of_le_length (Nat.le_of_lt hm)]; exact hq
        have hA : argsB.2.take (m + 1) = argsA.2.take (m + 1) :=
          (hseq hs xs (fun j => ihs j α β xs) m hagrA).1
        have hlenB : m + 1 ≤ argsB.2.length := by
          have h := congrArg List.length hA; simp only [List.length_take] at h; omega
        refine ⟨?_, fun hle => by simp only [List.length_append] at hle; omega⟩
        rw [List.take_append_of_le_length hlenB, List.take_append_of_le_length (by omega)]
        exact hA
      · have hge : argsA.2.length ≤ m := by omega
        have hagrA : ∀ q ∈ argsA.2.take m, α q = β q := fun q hq => by
          apply hagree q; rw [List.take_append]; exact List.mem_append_left _ hq
        have hAeq : argsB = argsA := (hseq hs xs (fun j => ihs j α β xs) m hagrA).2 hge
        have hagrG : ∀ q ∈ (evalRelPV1WithQueries g α argsA.1).2.take (m - argsA.2.length),
            α q = β q := fun q hq => by
          apply hagree q; rw [List.take_append]; exact List.mem_append_right _ hq
        have hG := ihg α β argsA.1 (m - argsA.2.length) hagrG
        have hA1 : argsB.1 = argsA.1 := congrArg Prod.fst hAeq
        have hA2 : argsB.2 = argsA.2 := congrArg Prod.snd hAeq
        rw [hA1, hA2]
        refine ⟨?_, fun hle => ?_⟩
        · rw [List.take_append, List.take_append]
          have hsub : m + 1 - argsA.2.length = (m - argsA.2.length) + 1 := by omega
          rw [hsub, hG.1]
        · simp only [List.length_append] at hle
          have hGeq := hG.2 (by omega)
          rw [congrArg Prod.fst hGeq, congrArg Prod.snd hGeq]
  | lrn base step0 step1 bound ihb ihs0 ihs1 ihbd =>
      intro α β xs
      let rest := tailEnv xs
      have hgen : ∀ (cur m : Nat),
          let rA := evalRelLRNWithQueries
            (evalRelPV1WithQueries base α rest)
            (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) cur
          let rB := evalRelLRNWithQueries
            (evalRelPV1WithQueries base β rest)
            (fun c p => evalRelPV1WithQueries step0 β (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1WithQueries step1 β (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1WithQueries bound β (consEnv c rest)) cur
          (∀ q ∈ rA.2.take m, α q = β q) →
          rB.2.take (m + 1) = rA.2.take (m + 1) ∧ (rA.2.length ≤ m → rB = rA) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ih =>
            intro m
            dsimp only
            intro hagr
            cases c with
            | zero =>
                simp only [evalRelLRNWithQueries] at hagr ⊢
                exact ihb α β rest m hagr
            | succ c' =>
                simp only [evalRelLRNWithQueries] at hagr ⊢
                set cur := c' + 1
                set pA := evalRelLRNWithQueries
                  (evalRelPV1WithQueries base α rest)
                  (fun c p => evalRelPV1WithQueries step0 α (consEnv c (consEnv p rest)))
                  (fun c p => evalRelPV1WithQueries step1 α (consEnv c (consEnv p rest)))
                  (fun c => evalRelPV1WithQueries bound α (consEnv c rest)) (cur / 2)
                set pB := evalRelLRNWithQueries
                  (evalRelPV1WithQueries base β rest)
                  (fun c p => evalRelPV1WithQueries step0 β (consEnv c (consEnv p rest)))
                  (fun c p => evalRelPV1WithQueries step1 β (consEnv c (consEnv p rest)))
                  (fun c => evalRelPV1WithQueries bound β (consEnv c rest)) (cur / 2)
                set sA := if cur % 2 = 0
                  then evalRelPV1WithQueries step0 α (consEnv cur (consEnv pA.1 rest))
                  else evalRelPV1WithQueries step1 α (consEnv cur (consEnv pA.1 rest))
                set bA := evalRelPV1WithQueries bound α (consEnv cur rest)
                have hassoc : (pA.2 ++ sA.2) ++ bA.2 = pA.2 ++ (sA.2 ++ bA.2) :=
                  List.append_assoc _ _ _
                by_cases hm1 : m < pA.2.length
                · have hagrP : ∀ q ∈ pA.2.take m, α q = β q := fun q hq => by
                    apply hagr q; rw [hassoc, List.take_append_of_le_length (Nat.le_of_lt hm1)]
                    exact hq
                  have hP : pB.2.take (m + 1) = pA.2.take (m + 1) :=
                    (ih (cur / 2) (by omega) m hagrP).1
                  have hlenB : m + 1 ≤ pB.2.length := by
                    have h := congrArg List.length hP; simp only [List.length_take] at h; omega
                  refine ⟨?_, fun hle => by simp only [List.length_append] at hle; omega⟩
                  rw [List.append_assoc, List.take_append_of_le_length hlenB,
                    List.append_assoc, List.take_append_of_le_length (by omega)]
                  exact hP
                · have hge1 : pA.2.length ≤ m := by omega
                  have hagrP : ∀ q ∈ pA.2.take m, α q = β q := fun q hq => by
                    apply hagr q; rw [hassoc, List.take_append]; exact List.mem_append_left _ hq
                  have hPeq : pB = pA := (ih (cur / 2) (by omega) m hagrP).2 hge1
                  have hp1 : pB.1 = pA.1 := congrArg Prod.fst hPeq
                  have hp2 : pB.2 = pA.2 := congrArg Prod.snd hPeq
                  set sB := if cur % 2 = 0
                    then evalRelPV1WithQueries step0 β (consEnv cur (consEnv pA.1 rest))
                    else evalRelPV1WithQueries step1 β (consEnv cur (consEnv pA.1 rest))
                  set bB := evalRelPV1WithQueries bound β (consEnv cur rest)
                  have hs_loc : ∀ n, (∀ q ∈ sA.2.take n, α q = β q) →
                      sB.2.take (n + 1) = sA.2.take (n + 1) ∧ (sA.2.length ≤ n → sB = sA) := by
                    intro n hns
                    dsimp only [sA, sB] at hns ⊢
                    split_ifs at hns ⊢ with hmod
                    · exact ihs0 α β (consEnv cur (consEnv pA.1 rest)) n hns
                    · exact ihs1 α β (consEnv cur (consEnv pA.1 rest)) n hns
                  have hrem : ∀ q ∈ (sA.2 ++ bA.2).take (m - pA.2.length), α q = β q := fun q hq => by
                    apply hagr q; rw [hassoc, List.take_append]; exact List.mem_append_right _ hq
                  set m2 := m - pA.2.length
                  by_cases hm2 : m2 < sA.2.length
                  · have hagrS : ∀ q ∈ sA.2.take m2, α q = β q := fun q hq => by
                      apply hrem q; rw [List.take_append_of_le_length (Nat.le_of_lt hm2)]; exact hq
                    have hS := (hs_loc m2 hagrS).1
                    have hlenSB : m2 + 1 ≤ sB.2.length := by
                      have h := congrArg List.length hS; simp only [List.length_take] at h; omega
                    refine ⟨?_, fun hle => by simp only [List.length_append] at hle; omega⟩
                    rw [hp1, hp2]
                    change (pA.2 ++ sB.2 ++ bB.2).take (m + 1) = (pA.2 ++ sA.2 ++ bA.2).take (m + 1)
                    conv_lhs => rw [List.append_assoc, List.take_append]
                    conv_rhs => rw [List.append_assoc, List.take_append]
                    have hsub : m + 1 - pA.2.length = m2 + 1 := by omega
                    rw [hsub, List.take_append_of_le_length hlenSB,
                      List.take_append_of_le_length (by omega), hS]
                  · have hge2 : sA.2.length ≤ m2 := by omega
                    have hagrS : ∀ q ∈ sA.2.take m2, α q = β q := fun q hq => by
                      apply hrem q; rw [List.take_append]; exact List.mem_append_left _ hq
                    have hSeq := (hs_loc m2 hagrS).2 hge2
                    have hagrB : ∀ q ∈ bA.2.take (m2 - sA.2.length), α q = β q := fun q hq => by
                      apply hrem q; rw [List.take_append]; exact List.mem_append_right _ hq
                    have hB : bB.2.take ((m2 - sA.2.length) + 1) =
                          bA.2.take ((m2 - sA.2.length) + 1) ∧
                        (bA.2.length ≤ m2 - sA.2.length → bB = bA) :=
                      ihbd α β (consEnv cur rest) (m2 - sA.2.length) hagrB
                    have hs1 : sB.1 = sA.1 := congrArg Prod.fst hSeq
                    have hs2 : sB.2 = sA.2 := congrArg Prod.snd hSeq
                    refine ⟨?_, fun hle => ?_⟩
                    · rw [hp1, hp2]
                      change (pA.2 ++ sB.2 ++ bB.2).take (m + 1) =
                        (pA.2 ++ sA.2 ++ bA.2).take (m + 1)
                      rw [hs2]
                      conv_lhs => rw [List.take_append]
                      conv_rhs => rw [List.take_append]
                      have hsub : m + 1 - (pA.2 ++ sA.2).length = (m2 - sA.2.length) + 1 := by
                        simp only [List.length_append]; omega
                      rw [hsub, hB.1]
                    · simp only [List.length_append] at hle
                      have hBeq := hB.2 (by omega)
                      rw [hp1, hp2]
                      change (Nat.min sB.1 bB.1, pA.2 ++ sB.2 ++ bB.2) =
                        (Nat.min sA.1 bA.1, pA.2 ++ sA.2 ++ bA.2)
                      rw [hs1, hs2, congrArg Prod.fst hBeq, congrArg Prod.snd hBeq]
      exact hgen (xs 0)

/-- Corollary of `relPV1_prefix_locality`: if `q` occurs in `qs := (evalRelPV1WithQueries f α xs).2`
at index `m`, and `β` agrees with `α` on `qs.take m`, then `q` also occurs at index `m` in
`(evalRelPV1WithQueries f β xs).2` with the exact same prefix `take m`. -/
theorem relPV1_prefix_locality_mem_at {k : Nat} (f : RelPV1Func k) (α β : Oracle)
    (xs : Fin k → Nat) {m : Nat} (hm : m < (evalRelPV1WithQueries f α xs).2.length)
    (hagree : ∀ q ∈ (evalRelPV1WithQueries f α xs).2.take m, α q = β q) :
    m < (evalRelPV1WithQueries f β xs).2.length ∧
    (evalRelPV1WithQueries f β xs).2[m]? = (evalRelPV1WithQueries f α xs).2[m]? ∧
    (evalRelPV1WithQueries f β xs).2.take m = (evalRelPV1WithQueries f α xs).2.take m := by
  have hpref := (relPV1_prefix_locality f α β xs m hagree).1
  have hlen := congrArg List.length hpref
  simp only [List.length_take] at hlen
  have hmβ : m < (evalRelPV1WithQueries f β xs).2.length := by omega
  let tβ := (evalRelPV1WithQueries f β xs).2.take (m + 1)
  let tα := (evalRelPV1WithQueries f α xs).2.take (m + 1)
  have hget : tβ[m]? = tα[m]? := congrArg (·[m]?) hpref
  dsimp only [tβ, tα] at hget
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hget
  have htake : (evalRelPV1WithQueries f β xs).2.take m =
      (evalRelPV1WithQueries f α xs).2.take m := by
    have h := congrArg (List.take m) hpref
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ m)] using h
  exact ⟨hmβ, hget, htake⟩

end PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
