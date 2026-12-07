/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beaver–Feigenbaum (1990): Multioracle Instance-Hiding and Lagrange Interpolation Core

This module establishes the finite-field polynomial algebra, exact Lagrange interpolation at `0`,
concrete multi-oracle instance-hiding definitions, and information-theoretic random-line /
degree-`t` curve privacy lemmas underlying Donald Beaver and Joan Feigenbaum, *"Hiding instances
in multioracle queries"*, *STACS '90*, LNCS 415, pp. 37–48 (1990),
`doi:10.1007/3-540-52282-4_30`.

## Main Components

1. **Concrete prime-field polynomial algebra (Section 1).** Defines the computable coefficient-list
   representation `PolyF p`, Horner evaluation `evalPoly`, degree bound `degPoly`, and exact
   correspondence `toMathlibPoly` with `Polynomial (ZMod p)`, together with the prime-field
   root-vanishing uniqueness lemma `poly_eq_zero_of_eval_eq_zero`.
2. **Exact Lagrange interpolation at `0` (Section 2).** Defines computable Lagrange weights
   `lagrangeZeroCoeff α j` and proves `bf90_lagrange_zero_interp` and
   `bf90_lagrange_zero_interp_polyF`: for every prime `p`, every `d + 1` distinct evaluation points
   `α : Fin (d + 1) → ZMod p`, and every polynomial `P` of degree `≤ d`,
   `∑ j, lagrangeZeroCoeff α j * P(α j) = P(0)` unconditionally.
3. **Concrete multi-oracle instance-hiding schemes (Section 3).** Defines `MultiOracleIH k f`
   (zero-error deterministic recovery from `k` non-communicating oracles) together with exact
   finite-counting notions of `1`-privacy (`IsOnePrivate`, `IsOnePrivateUniform`) and `t`-privacy
   (`IsTPrivate`, `IsTPrivateUniform`), with no asymptotic or oracle-complexity wrappers.
4. **Random line and degree-`t` curve privacy (Section 4).** Proves
   `bf90_random_line_pointwise_uniform` (for every nonzero `α`, `r ↦ x + α • r` is bijective on
   `(ZMod p)^n`, giving exact uniformity per oracle) and `bf90_degree_t_curve_t_private` (for any
   `t` distinct nonzero points, evaluating a random degree-`t` curve `C(z) = x + ∑ z^s • r_s` is
   bijective on `((ZMod p)^n)^t`, yielding exact `t`-wise uniformity and zero leakage to any
   coalition of size `≤ t`).
-/

namespace PNP.BF90MultioracleAndLagrangeCore

open Finset

/-! ## Section 1: Concrete Prime-Field Polynomial Algebra (`PolyF p`) -/

/-- Computable representation of a univariate polynomial over `ZMod p` as a little-endian
coefficient list `[a₀, a₁, ..., a_d]`. -/
abbrev PolyF (p : ℕ) : Type := List (ZMod p)

/-- Horner evaluation of a concrete `PolyF p` polynomial at `z : ZMod p`. -/
def evalPoly {p : ℕ} : PolyF p → ZMod p → ZMod p
  | [], _ => 0
  | a :: rest, z => a + z * evalPoly rest z

/-- Structural degree bound `P.length - 1` of a concrete `PolyF p` coefficient list. -/
def degPoly {p : ℕ} (P : PolyF p) : ℕ := P.length - 1

/-- Embed a concrete `PolyF p` coefficient list into Mathlib's `Polynomial (ZMod p)`. -/
noncomputable def toMathlibPoly {p : ℕ} : PolyF p → Polynomial (ZMod p)
  | [] => 0
  | a :: rest => Polynomial.C a + Polynomial.X * toMathlibPoly rest

/-- Evaluating a non-empty `PolyF p` at `0` returns its constant coefficient. -/
@[simp]
theorem evalPoly_cons_zero {p : ℕ} (a : ZMod p) (rest : PolyF p) :
    evalPoly (a :: rest) 0 = a := by
  simp [evalPoly]

/-- Evaluating the empty `PolyF p` yields `0`. -/
@[simp]
theorem evalPoly_nil {p : ℕ} (z : ZMod p) : evalPoly ([] : PolyF p) z = 0 := rfl

/-- Computable Horner evaluation `evalPoly P z` agrees identically with `Polynomial.eval z` on
`toMathlibPoly P`. -/
theorem evalPoly_eq_mathlib_eval {p : ℕ} (P : PolyF p) (z : ZMod p) :
    evalPoly P z = (toMathlibPoly P).eval z := by
  induction P with
  | nil => simp [evalPoly, toMathlibPoly]
  | cons a rest ih =>
    simp [evalPoly, toMathlibPoly, ih]

/-- The Mathlib polynomial `toMathlibPoly P` has `natDegree ≤ degPoly P`. -/
theorem toMathlibPoly_natDegree_le {p : ℕ} (P : PolyF p) :
    (toMathlibPoly P).natDegree ≤ degPoly P := by
  induction P with
  | nil => simp [toMathlibPoly, degPoly]
  | cons a rest ih =>
    cases rest with
    | nil => simp [toMathlibPoly, degPoly]
    | cons b bs =>
      have hlen : (b :: bs).length - 1 + 1 = (a :: b :: bs).length - 1 := by simp
      calc (Polynomial.C a + Polynomial.X * toMathlibPoly (b :: bs)).natDegree
          ≤ max (Polynomial.C a).natDegree (Polynomial.X * toMathlibPoly (b :: bs)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 (Polynomial.X.natDegree + (toMathlibPoly (b :: bs)).natDegree) := by
            gcongr
            · simp
            · exact Polynomial.natDegree_mul_le
        _ ≤ 1 + degPoly (b :: bs) := by
            have hX : (Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 :=
              Polynomial.natDegree_X_le
            omega
        _ = degPoly (a :: b :: bs) := by
            simp only [degPoly]; omega

/-- **Prime-Field Root-Vanishing Uniqueness:** Over a prime field `ZMod p`, any polynomial `P` of
degree `≤ d` vanishing on `d + 1` distinct points `α : Fin (d + 1) → ZMod p` is identically `0`. -/
theorem poly_eq_zero_of_eval_eq_zero {p d : ℕ} [Fact p.Prime]
    (P : Polynomial (ZMod p)) (hdeg : P.natDegree ≤ d)
    (α : Fin (d + 1) → ZMod p) (hinj : Function.Injective α)
    (hzero : ∀ j : Fin (d + 1), P.eval (α j) = 0) :
    P = 0 := by
  by_contra hne
  have hsub : Finset.univ.image α ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hzero j
  have hcard_img : (Finset.univ.image α).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle1 : d + 1 ≤ P.roots.toFinset.card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Two polynomials of degree `≤ d` over `ZMod p` that agree on `d + 1` distinct points are
identically equal. -/
theorem poly_eq_of_eval_eq {p d : ℕ} [Fact p.Prime]
    (P Q : Polynomial (ZMod p)) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (α : Fin (d + 1) → ZMod p) (hinj : Function.Injective α)
    (heq : ∀ j : Fin (d + 1), P.eval (α j) = Q.eval (α j)) :
    P = Q := by
  have hdiff : P - Q = 0 := by
    apply poly_eq_zero_of_eval_eq_zero (P - Q) _ α hinj
    · intro j
      simp [heq j]
    · exact (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  exact sub_eq_zero.mp hdiff

/-! ## Section 2: Exact Lagrange Interpolation at `0` -/

/-- Canonical nonzero evaluation points `α_j = (j + 1) mod p` in `ZMod p`. -/
def canonicalAlpha (p k : ℕ) (j : Fin k) : ZMod p := ((j.val + 1 : ℕ) : ZMod p)

/-- When `k < p`, the canonical evaluation points `1, 2, ..., k` in `ZMod p` are pairwise
distinct. -/
theorem canonicalAlpha_injective {p k : ℕ} (hk : k < p) :
    Function.Injective (canonicalAlpha p k) := by
  intro i j hij
  have hi : i.val + 1 < p := by omega
  have hj : j.val + 1 < p := by omega
  have hmod : (i.val + 1) % p = (j.val + 1) % p := by
    have h1 := congrArg ZMod.val hij
    simp only [canonicalAlpha, ZMod.val_natCast] at h1
    exact h1
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact Fin.ext (by omega)

/-- When `k < p`, every canonical evaluation point `α_j = j + 1` is nonzero in `ZMod p`. -/
theorem canonicalAlpha_ne_zero {p k : ℕ} (hk : k < p) (j : Fin k) :
    canonicalAlpha p k j ≠ 0 := by
  intro h0
  have hlt : j.val + 1 < p := by omega
  have hval := congrArg ZMod.val h0
  simp only [canonicalAlpha, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hval
  omega

/-- Kernel-reducible prime-field inverse `a ^ (p - 2)` on `ZMod p` (equals `a⁻¹` for every prime
`p` by Fermat's Little Theorem). -/
def zmodInv (p : ℕ) (a : ZMod p) : ZMod p :=
  if a = 0 then 0 else a ^ (p - 2)

/-- For every prime `p` and every `a : ZMod p`, `zmodInv p a = a⁻¹`. -/
theorem zmodInv_eq_inv {p : ℕ} [Fact p.Prime] (a : ZMod p) : zmodInv p a = a⁻¹ := by
  unfold zmodInv
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hmul : a * a ^ (p - 2) = 1 := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ha
    exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Computable Lagrange interpolation weight at `0`:
`λ_j = ∏_{i ≠ j} (α_j - α_i)⁻¹ * (0 - α_i)`. -/
def lagrangeZeroCoeff {p k : ℕ} (α : Fin k → ZMod p) (j : Fin k) : ZMod p :=
  ∏ i ∈ Finset.univ.erase j, zmodInv p (α j - α i) * (0 - α i)

/-- The `j`-th Lagrange basis polynomial `L_j(X) = ∏_{i ≠ j} (α_j - α_i)⁻¹ (X - α_i)`. -/
noncomputable def lagrangeBasisPoly {p k : ℕ} (α : Fin k → ZMod p) (j : Fin k) :
    Polynomial (ZMod p) :=
  ∏ i ∈ Finset.univ.erase j,
    Polynomial.C (zmodInv p (α j - α i)) * (Polynomial.X - Polynomial.C (α i))

/-- The Lagrange interpolating polynomial `∑_j y_j · L_j(X)` passing through `(α_j, y_j)`. -/
noncomputable def lagrangeInterpPoly {p k : ℕ} (α y : Fin k → ZMod p) :
    Polynomial (ZMod p) :=
  ∑ j : Fin k, Polynomial.C (y j) * lagrangeBasisPoly α j

/-- Evaluating the `j`-th Lagrange basis polynomial at its own node `α_j` gives `1`. -/
theorem lagrangeBasisPoly_eval_self {p k : ℕ} [Fact p.Prime]
    (α : Fin k → ZMod p) (hinj : Function.Injective α) (j : Fin k) :
    (lagrangeBasisPoly α j).eval (α j) = 1 := by
  unfold lagrangeBasisPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i hi
  have hne : α j - α i ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hi) (hinj h).symm)
  simp [zmodInv_eq_inv, hne]

/-- Evaluating the `j`-th Lagrange basis polynomial at any other node `α_m` (`m ≠ j`) gives `0`. -/
theorem lagrangeBasisPoly_eval_ne {p k : ℕ}
    (α : Fin k → ZMod p) {j m : Fin k} (hmj : m ≠ j) :
    (lagrangeBasisPoly α j).eval (α m) = 0 := by
  unfold lagrangeBasisPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩)
  simp

/-- Evaluating the `j`-th Lagrange basis polynomial at `0` recovers `lagrangeZeroCoeff α j`. -/
theorem lagrangeBasisPoly_eval_zero {p k : ℕ} (α : Fin k → ZMod p) (j : Fin k) :
    (lagrangeBasisPoly α j).eval 0 = lagrangeZeroCoeff α j := by
  unfold lagrangeBasisPoly lagrangeZeroCoeff
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp

/-- Each Lagrange basis polynomial over `k` nodes has `natDegree ≤ k - 1`. -/
theorem lagrangeBasisPoly_natDegree_le {p k : ℕ} (α : Fin k → ZMod p) (j : Fin k) :
    (lagrangeBasisPoly α j).natDegree ≤ k - 1 := by
  unfold lagrangeBasisPoly
  calc (∏ i ∈ Finset.univ.erase j,
          Polynomial.C (zmodInv p (α j - α i)) * (Polynomial.X - Polynomial.C (α i))).natDegree
      ≤ ∑ i ∈ Finset.univ.erase j,
          (Polynomial.C (zmodInv p (α j - α i)) * (Polynomial.X - Polynomial.C (α i))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase j, 1 := by
        apply Finset.sum_le_sum
        intro i _
        calc (Polynomial.C (zmodInv p (α j - α i)) * (Polynomial.X - Polynomial.C (α i))).natDegree
            ≤ (Polynomial.C (zmodInv p (α j - α i))).natDegree +
              (Polynomial.X - Polynomial.C (α i)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + max (Polynomial.X : Polynomial (ZMod p)).natDegree
                (Polynomial.C (α i)).natDegree := by
              gcongr
              · simp
              · exact Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
              have hX : (Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 :=
                Polynomial.natDegree_X_le
              simp only [Polynomial.natDegree_C, zero_add]
              omega
    _ = (Finset.univ.erase j).card := by simp
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

/-- The Lagrange interpolant `lagrangeInterpPoly α y` evaluates to `y m` at every node `α m`. -/
theorem lagrangeInterpPoly_eval {p k : ℕ} [Fact p.Prime]
    (α y : Fin k → ZMod p) (hinj : Function.Injective α) (m : Fin k) :
    (lagrangeInterpPoly α y).eval (α m) = y m := by
  unfold lagrangeInterpPoly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single m]
  · simp [lagrangeBasisPoly_eval_self α hinj m]
  · intro j _ hjm
    simp [lagrangeBasisPoly_eval_ne α hjm.symm]
  · intro h
    exact absurd (Finset.mem_univ m) h

/-- Evaluating `lagrangeInterpPoly α y` at `0` equals `∑ j, lagrangeZeroCoeff α j * y j`. -/
theorem lagrangeInterpPoly_eval_zero {p k : ℕ} (α y : Fin k → ZMod p) :
    (lagrangeInterpPoly α y).eval 0 = ∑ j : Fin k, lagrangeZeroCoeff α j * y j := by
  unfold lagrangeInterpPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp [lagrangeBasisPoly_eval_zero, mul_comm]

/-- `lagrangeInterpPoly α y` has `natDegree ≤ k - 1`. -/
theorem lagrangeInterpPoly_natDegree_le {p k : ℕ} (α y : Fin k → ZMod p) :
    (lagrangeInterpPoly α y).natDegree ≤ k - 1 := by
  unfold lagrangeInterpPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ => ?_⟩
  calc (Polynomial.C (y j) * lagrangeBasisPoly α j).natDegree
      ≤ (Polynomial.C (y j)).natDegree + (lagrangeBasisPoly α j).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + (k - 1) := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (lagrangeBasisPoly_natDegree_le α j) 0
    _ = k - 1 := zero_add _

/-- Any polynomial `P : Polynomial (ZMod p)` of degree `≤ d` equals its Lagrange interpolant on
any `d + 1` distinct evaluation points `α`. -/
theorem lagrange_interp_eq_of_natDegree_le {p d : ℕ} [Fact p.Prime]
    (α : Fin (d + 1) → ZMod p) (hinj : Function.Injective α)
    (P : Polynomial (ZMod p)) (hdeg : P.natDegree ≤ d) :
    lagrangeInterpPoly α (fun j => P.eval (α j)) = P := by
  apply poly_eq_of_eval_eq _ P _ hdeg α hinj
  · intro j
    exact lagrangeInterpPoly_eval α (fun i => P.eval (α i)) hinj j
  · simpa using lagrangeInterpPoly_natDegree_le α (fun j => P.eval (α j))

/-- **Exact Lagrange Interpolation at `0` (`bf90_lagrange_zero_interp`):**
For every prime `p`, every `d + 1` distinct evaluation points `α : Fin (d + 1) → ZMod p`, and
every polynomial `P : Polynomial (ZMod p)` of degree `≤ d`,
`∑ j, lagrangeZeroCoeff α j * P.eval (α j) = P.eval 0`. -/
theorem bf90_lagrange_zero_interp {p d : ℕ} [Fact p.Prime]
    (α : Fin (d + 1) → ZMod p) (hinj : Function.Injective α)
    (P : Polynomial (ZMod p)) (hdeg : P.natDegree ≤ d) :
    ∑ j : Fin (d + 1), lagrangeZeroCoeff α j * P.eval (α j) = P.eval 0 := by
  rw [← lagrangeInterpPoly_eval_zero, lagrange_interp_eq_of_natDegree_le α hinj P hdeg]

/-- **Concrete `PolyF` Lagrange Interpolation at `0` (`bf90_lagrange_zero_interp_polyF`):**
For every concrete coefficient-list polynomial `P : PolyF p` with `degPoly P ≤ d`,
`∑ j, lagrangeZeroCoeff α j * evalPoly P (α j) = evalPoly P 0`. -/
theorem bf90_lagrange_zero_interp_polyF {p d : ℕ} [Fact p.Prime]
    (α : Fin (d + 1) → ZMod p) (hinj : Function.Injective α)
    (P : PolyF p) (hdeg : degPoly P ≤ d) :
    ∑ j : Fin (d + 1), lagrangeZeroCoeff α j * evalPoly P (α j) = evalPoly P 0 := by
  simp only [evalPoly_eq_mathlib_eval]
  exact bf90_lagrange_zero_interp α hinj (toMathlibPoly P)
    ((toMathlibPoly_natDegree_le P).trans hdeg)

/-- Every Lagrange weight `lagrangeZeroCoeff α j` is nonzero whenever the nodes `α` are distinct
and nonzero. -/
theorem lagrangeZeroCoeff_ne_zero {p k : ℕ} [Fact p.Prime]
    (α : Fin k → ZMod p) (hinj : Function.Injective α) (hnz : ∀ j, α j ≠ 0) (j : Fin k) :
    lagrangeZeroCoeff α j ≠ 0 := by
  unfold lagrangeZeroCoeff
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  apply mul_ne_zero
  · rw [zmodInv_eq_inv]
    exact inv_ne_zero (sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hi) (hinj h).symm))
  · simpa using neg_ne_zero.mpr (hnz i)

/-- The Lagrange weights at `0` sum to `1` (obtained by interpolating the constant polynomial
`1`). -/
theorem lagrangeZeroCoeff_sum_eq_one {p d : ℕ} [Fact p.Prime]
    (α : Fin (d + 1) → ZMod p) (hinj : Function.Injective α) :
    ∑ j : Fin (d + 1), lagrangeZeroCoeff α j = 1 := by
  have h := bf90_lagrange_zero_interp α hinj (1 : Polynomial (ZMod p)) (by simp)
  simpa using h

/-! ## Section 3: Concrete Multi-Oracle Instance-Hiding Schemes (`MultiOracleIH`) -/

/-- **Concrete `k`-Oracle Instance-Hiding Scheme (`MultiOracleIH`):**
A client wishing to evaluate `f : X → Y` on input `x : X` draws uniform randomness `r : R`,
computes `k` queries `query x r : Fin k → Q` sent to `k` non-communicating oracles
`oracle 0, ..., oracle (k - 1)` (where oracle `j` receives only `query x r j`), and
deterministically reconstructs `f x` with **zero error** via `reconstruct`. -/
structure MultiOracleIH (k : ℕ) {X Y : Type*} (f : X → Y) where
  -- Query space sent to each individual oracle.
  Q : Type
  -- Oracle answer space returned by each individual oracle.
  A : Type
  -- Finite randomness space drawn by the client.
  R : Type
  -- Fintype instance on the query space.
  fintypeQ : Fintype Q
  -- Decidable equality on the query space.
  decEqQ : DecidableEq Q
  -- Fintype instance on the randomness space.
  fintypeR : Fintype R
  -- Deterministic query generator mapping `(x, r)` to the `k` oracle queries.
  query : X → R → Fin k → Q
  -- The `k` non-communicating oracles (oracle `j` sees only `query x r j`).
  oracle : Fin k → Q → A
  -- Deterministic client reconstruction function combining the `k` oracle answers.
  reconstruct : (Fin k → A) → Y
  -- Zero-error deterministic correctness for every input `x` and every randomness `r`.
  zero_error : ∀ (x : X) (r : R), reconstruct (fun j => oracle j (query x r j)) = f x

/-- Exact `1`-private uniformity: for every input `x`, every single oracle `j`, and every query
`q`, the number of coin strings `r` producing `query x r j = q` is exactly `|R| / |Q|`
(expressed integrally without division). -/
def MultiOracleIH.IsOnePrivateUniform {k : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f) : Prop :=
  letI := S.fintypeQ
  letI := S.decEqQ
  letI := S.fintypeR
  ∀ (x : X) (j : Fin k) (q : S.Q),
    (Finset.univ.filter (fun r : S.R => S.query x r j = q)).card *
      Fintype.card S.Q = Fintype.card S.R

/-- Perfect `1`-privacy: every single oracle `j`'s marginal query distribution is identically
distributed across all inputs `x₁, x₂ : X`, leaking `0` bits about `x`. -/
def MultiOracleIH.IsOnePrivate {k : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f) : Prop :=
  letI := S.decEqQ
  letI := S.fintypeR
  ∀ (x₁ x₂ : X) (j : Fin k) (q : S.Q),
    (Finset.univ.filter (fun r : S.R => S.query x₁ r j = q)).card =
    (Finset.univ.filter (fun r : S.R => S.query x₂ r j = q)).card

/-- Exact `t`-private uniformity: for every input `x`, every coalition `ι : Fin t → Fin k` of `t`
distinct oracles, and every `t`-tuple of queries `q : Fin t → Q`, the number of coin strings `r`
producing `(query x r (ι 0), ..., query x r (ι (t - 1))) = q` is exactly `|R| / |Q|^t`. -/
def MultiOracleIH.IsTPrivateUniform {k : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f) (t : ℕ) : Prop :=
  letI := S.fintypeQ
  letI := S.decEqQ
  letI := S.fintypeR
  ∀ (x : X) (ι : Fin t → Fin k), Function.Injective ι →
    ∀ (q : Fin t → S.Q),
      (Finset.univ.filter (fun r : S.R => (fun m => S.query x r (ι m)) = q)).card *
        (Fintype.card S.Q) ^ t = Fintype.card S.R

/-- Perfect `t`-privacy: every coalition of `t` distinct oracles sees a joint query distribution
that is identically distributed across all inputs `x₁, x₂ : X`. -/
def MultiOracleIH.IsTPrivate {k : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f) (t : ℕ) : Prop :=
  letI := S.decEqQ
  letI := S.fintypeR
  ∀ (x₁ x₂ : X) (ι : Fin t → Fin k), Function.Injective ι →
    ∀ (q : Fin t → S.Q),
      (Finset.univ.filter (fun r : S.R => (fun m => S.query x₁ r (ι m)) = q)).card =
      (Finset.univ.filter (fun r : S.R => (fun m => S.query x₂ r (ι m)) = q)).card

/-- Exact `1`-private uniformity immediately implies perfect `1`-privacy (provided `S.Q` is
nonempty). -/
theorem MultiOracleIH.isOnePrivate_of_isOnePrivateUniform {k : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f) (hne : Nonempty S.Q) (hu : S.IsOnePrivateUniform) :
    S.IsOnePrivate := by
  let := S.fintypeQ
  let := S.decEqQ
  let := S.fintypeR
  intro x₁ x₂ j q
  have hpos : 0 < Fintype.card S.Q := Fintype.card_pos
  have h1 := hu x₁ j q
  have h2 := hu x₂ j q
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

/-- Exact `t`-private uniformity immediately implies perfect `t`-privacy (provided `S.Q` is
nonempty). -/
theorem MultiOracleIH.isTPrivate_of_isTPrivateUniform {k t : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f) (hne : Nonempty S.Q) (hu : S.IsTPrivateUniform t) :
    S.IsTPrivate t := by
  let := S.fintypeQ
  let := S.decEqQ
  let := S.fintypeR
  intro x₁ x₂ ι hinj q
  have hpos : 0 < (Fintype.card S.Q) ^ t := Nat.pow_pos Fintype.card_pos
  have h1 := hu x₁ ι hinj q
  have h2 := hu x₂ ι hinj q
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

/-- A bijection `g : R → Q` between finite types has preimage cardinality `1` at every point
`q : Q`. -/
theorem card_filter_eq_one_of_bijective {R Q : Type*} [Fintype R] [DecidableEq Q]
    (g : R → Q) (hbij : Function.Bijective g) (q : Q) :
    (Finset.univ.filter (fun r : R => g r = q)).card = 1 := by
  obtain ⟨r₀, hr₀⟩ := hbij.2 q
  have hfilt : Finset.univ.filter (fun r : R => g r = q) = {r₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr
      exact hbij.1 (hr.trans hr₀.symm)
    · rintro rfl
      exact hr₀
  rw [hfilt, Finset.card_singleton]

/-- If every single oracle query map `r ↦ S.query x r j` is bijective from `S.R` to `S.Q`, then
`S` is `1`-privately uniform (with exact preimage count `1`). -/
theorem MultiOracleIH.isOnePrivateUniform_of_bijective {k : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f)
    (hbij : ∀ (x : X) (j : Fin k), Function.Bijective (fun r : S.R => S.query x r j)) :
    S.IsOnePrivateUniform := by
  let := S.fintypeQ
  let := S.decEqQ
  let := S.fintypeR
  intro x j q
  rw [card_filter_eq_one_of_bijective _ (hbij x j) q, one_mul]
  exact (Fintype.card_of_bijective (hbij x j)).symm

/-- If every `t`-oracle coalition query map `r ↦ (fun m => S.query x r (ι m))` is bijective from
`S.R` to `Fin t → S.Q`, then `S` is `t`-privately uniform (with exact preimage count `1`). -/
theorem MultiOracleIH.isTPrivateUniform_of_bijective {k t : ℕ} {X Y : Type*} {f : X → Y}
    (S : MultiOracleIH k f)
    (hbij : ∀ (x : X) (ι : Fin t → Fin k), Function.Injective ι →
      Function.Bijective (fun r : S.R => fun m : Fin t => S.query x r (ι m))) :
    S.IsTPrivateUniform t := by
  let := S.fintypeQ
  let := S.decEqQ
  let := S.fintypeR
  intro x ι hinj q
  rw [card_filter_eq_one_of_bijective _ (hbij x ι hinj) q, one_mul]
  have hcard := Fintype.card_of_bijective (hbij x ι hinj)
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard.symm

/-! ## Section 4: Random Line and Degree-`t` Curve Masking Privacy Lemmas -/

/-- Evaluate the affine line `x + z • r` in `(ZMod p)^n` at scalar `z : ZMod p`. -/
def lineEval {p n : ℕ} (x r : Fin n → ZMod p) (z : ZMod p) : Fin n → ZMod p :=
  fun i => x i + z * r i

/-- Evaluating the affine line `x + z • r` at `z = 0` recovers `x`. -/
@[simp]
theorem lineEval_zero {p n : ℕ} (x r : Fin n → ZMod p) :
    lineEval x r 0 = x := by
  ext i
  simp [lineEval]

/-- **Random Line Bijection Lemma (`bf90_random_line_bijective`):**
For every prime `p`, every input vector `x ∈ (ZMod p)^n`, and every nonzero scalar `α ≠ 0`, the
affine masking map `r ↦ x + α • r` is a bijection on `(ZMod p)^n`. -/
theorem bf90_random_line_bijective {p n : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) {α : ZMod p} (hα : α ≠ 0) :
    Function.Bijective (fun r : Fin n → ZMod p => lineEval x r α) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ h
    ext i
    have hi : x i + α * r₁ i = x i + α * r₂ i := congrFun h i
    have hmul : α * r₁ i = α * r₂ i := add_left_cancel hi
    exact mul_left_cancel₀ hα hmul
  · intro q
    refine ⟨fun i => α⁻¹ * (q i - x i), ?_⟩
    ext i
    simp only [lineEval]
    rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, add_sub_cancel]

/-- **Random Line Pointwise Uniformity Lemma (`bf90_random_line_pointwise_uniform`):**
For every prime `p`, every `x ∈ (ZMod p)^n`, every nonzero `α ≠ 0`, and every query vector
`q ∈ (ZMod p)^n`, there is a unique slope `r ∈ (ZMod p)^n` with `x + α • r = q`. Hence each
individual oracle sees the exact uniform distribution over `(ZMod p)^n`, independent of `x`. -/
theorem bf90_random_line_pointwise_uniform {p n : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) {α : ZMod p} (hα : α ≠ 0) (q : Fin n → ZMod p) :
    (Finset.univ.filter (fun r : Fin n → ZMod p => lineEval x r α = q)).card = 1 :=
  card_filter_eq_one_of_bijective _ (bf90_random_line_bijective x hα) q

/-- Evaluate the degree-`t` masking curve `C(z) = x + ∑_{s=1}^t z^s • r_s` in `(ZMod p)^n`. -/
def curveEval {p n t : ℕ} (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p))
    (z : ZMod p) : Fin n → ZMod p :=
  fun i => x i + ∑ s : Fin t, z ^ (s.val + 1) * r s i

/-- Evaluating the degree-`t` curve `C(z)` at `z = 0` recovers `x`. -/
@[simp]
theorem curveEval_zero {p n t : ℕ} (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p)) :
    curveEval x r 0 = x := by
  ext i
  simp [curveEval]

/-- For `t = 1`, `curveEval` reduces to `lineEval` with slope `r 0`. -/
theorem curveEval_one_eq_lineEval {p n : ℕ} (x : Fin n → ZMod p)
    (r : Fin 1 → (Fin n → ZMod p)) (z : ZMod p) :
    curveEval x r z = lineEval x (r 0) z := by
  ext i
  simp [curveEval, lineEval]

/-- Coordinate polynomial `Q(Z) = x₀ + ∑_{s=0}^{t-1} c_s · Z^{s+1}` associated to one coordinate
of a degree-`t` masking curve. -/
noncomputable def coordCurvePoly {p t : ℕ} (x₀ : ZMod p) (c : Fin t → ZMod p) :
    Polynomial (ZMod p) :=
  Polynomial.C x₀ + ∑ s : Fin t, Polynomial.C (c s) * Polynomial.X ^ (s.val + 1)

/-- Evaluating `coordCurvePoly x₀ c` at `z` yields `x₀ + ∑_s z^{s+1} * c s`. -/
theorem coordCurvePoly_eval {p t : ℕ} (x₀ : ZMod p) (c : Fin t → ZMod p) (z : ZMod p) :
    (coordCurvePoly x₀ c).eval z = x₀ + ∑ s : Fin t, z ^ (s.val + 1) * c s := by
  unfold coordCurvePoly
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Evaluating `coordCurvePoly x₀ c` at `0` yields `x₀`. -/
theorem coordCurvePoly_eval_zero {p t : ℕ} (x₀ : ZMod p) (c : Fin t → ZMod p) :
    (coordCurvePoly x₀ c).eval 0 = x₀ := by
  simp [coordCurvePoly_eval]

/-- `coordCurvePoly x₀ c` has `natDegree ≤ t`. -/
theorem coordCurvePoly_natDegree_le {p t : ℕ} (x₀ : ZMod p) (c : Fin t → ZMod p) :
    (coordCurvePoly x₀ c).natDegree ≤ t := by
  unfold coordCurvePoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s _ => ?_⟩
    calc (Polynomial.C (c s) * Polynomial.X ^ (s.val + 1)).natDegree
        ≤ (Polynomial.C (c s)).natDegree + (Polynomial.X ^ (s.val + 1)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (s.val + 1) := by
          simp only [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le (s.val + 1)) 0
      _ ≤ t := by omega

/-- The `(s + 1)`-st coefficient of `coordCurvePoly x₀ c` is `c s`. -/
theorem coordCurvePoly_coeff_succ {p t : ℕ} (x₀ : ZMod p) (c : Fin t → ZMod p) (s : Fin t) :
    (coordCurvePoly x₀ c).coeff (s.val + 1) = c s := by
  unfold coordCurvePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero s.val)), zero_add]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single s]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro u _ hus
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : u.val ≠ s.val := Fin.val_ne_of_ne hus
    simp [hne.symm]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- One-coordinate degree-`t` curve evaluation at `t` distinct nonzero points `S` is injective in
the `t` random coefficients `c : Fin t → ZMod p`. -/
theorem coord_curve_eval_injective {p t : ℕ} [Fact p.Prime]
    (x₀ : ZMod p) (S : Fin t → ZMod p) (hinj : Function.Injective S) (hnz : ∀ j, S j ≠ 0) :
    Function.Injective
      (fun (c : Fin t → ZMod p) (j : Fin t) => x₀ + ∑ s : Fin t, (S j) ^ (s.val + 1) * c s) := by
  intro c₁ c₂ h
  -- Extend `S` with `0` at index `0` to obtain `t + 1` distinct points where `Q₁ - Q₂` vanishes.
  let α : Fin (t + 1) → ZMod p := Fin.cases 0 S
  have hα_inj : Function.Injective α := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hab.symm (hnz j)
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (hnz i)
      | succ j => exact congrArg Fin.succ (hinj hab)
  have hQeq : coordCurvePoly x₀ c₁ = coordCurvePoly x₀ c₂ := by
    apply poly_eq_of_eval_eq _ _ (coordCurvePoly_natDegree_le x₀ c₁)
      (coordCurvePoly_natDegree_le x₀ c₂) α hα_inj
    intro a
    cases a using Fin.cases with
    | zero => simp [α, coordCurvePoly_eval_zero]
    | succ j =>
      simp only [α, Fin.cases_succ, coordCurvePoly_eval]
      exact congrFun h j
  ext s
  have hcoeff := congrArg (fun P => P.coeff (s.val + 1)) hQeq
  simpa [coordCurvePoly_coeff_succ] using hcoeff

/-- Every polynomial `Q : Polynomial (ZMod p)` of degree `≤ t` equals `coordCurvePoly (Q.eval 0)`
with higher coefficients `(Q.coeff 1, ..., Q.coeff t)`. -/
theorem poly_eq_coordCurvePoly_of_natDegree_le {p t : ℕ}
    (Q : Polynomial (ZMod p)) (hdeg : Q.natDegree ≤ t) :
    Q = coordCurvePoly (Q.eval 0) (fun s : Fin t => Q.coeff (s.val + 1)) := by
  ext m
  cases m with
  | zero =>
    unfold coordCurvePoly
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff]
    have hsum :
        (∑ s : Fin t,
          (Polynomial.C (Q.coeff (s.val + 1)) * Polynomial.X ^ (s.val + 1)).coeff 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    rw [hsum, add_zero]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k =>
    by_cases hk : k < t
    · let s : Fin t := ⟨k, hk⟩
      exact (coordCurvePoly_coeff_succ (Q.eval 0) (fun u : Fin t => Q.coeff (u.val + 1)) s).symm
    · have hgt : Q.natDegree < k + 1 := by omega
      have hQ0 : Q.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      have hC0 : (coordCurvePoly (Q.eval 0) (fun u : Fin t => Q.coeff (u.val + 1))).coeff (k + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (coordCurvePoly_natDegree_le _ _) (by omega))
      rw [hQ0, hC0]

/-- Direct constructive Lagrange surjectivity for one coordinate of a degree-`t` masking curve:
interpolating `(0, x₀), (S 0, y 0), ..., (S (t-1), y (t-1))` produces the unique `c : Fin t → ZMod p`
whose curve hits `y` at `S`. -/
theorem coord_curve_eval_surjective {p t : ℕ} [Fact p.Prime]
    (x₀ : ZMod p) (S : Fin t → ZMod p) (hinj : Function.Injective S) (hnz : ∀ j, S j ≠ 0) :
    Function.Surjective
      (fun (c : Fin t → ZMod p) (j : Fin t) => x₀ + ∑ s : Fin t, (S j) ^ (s.val + 1) * c s) := by
  intro y
  let α : Fin (t + 1) → ZMod p := Fin.cases 0 S
  let vals : Fin (t + 1) → ZMod p := Fin.cases x₀ y
  have hα_inj : Function.Injective α := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hab.symm (hnz j)
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (hnz i)
      | succ j => exact congrArg Fin.succ (hinj hab)
  let Q := lagrangeInterpPoly α vals
  have hQdeg : Q.natDegree ≤ t := by
    simpa using lagrangeInterpPoly_natDegree_le α vals
  have hQ0 : Q.eval 0 = x₀ := by
    simpa [Q, α, vals] using lagrangeInterpPoly_eval α vals hα_inj 0
  have hQeq : Q = coordCurvePoly x₀ (fun s : Fin t => Q.coeff (s.val + 1)) := by
    rw [← hQ0]
    exact poly_eq_coordCurvePoly_of_natDegree_le Q hQdeg
  refine ⟨fun s : Fin t => Q.coeff (s.val + 1), ?_⟩
  ext j
  have h1 := lagrangeInterpPoly_eval α vals hα_inj (Fin.succ j)
  have h2 : Q.eval (S j) = y j := by simpa [Q, α, vals] using h1
  rw [hQeq, coordCurvePoly_eval] at h2
  exact h2

/-- **Higher-Degree `t`-Curve Bijection Lemma (`bf90_degree_t_curve_bijective`):**
For every prime `p`, every input vector `x ∈ (ZMod p)^n`, and any `t` distinct nonzero evaluation
points `S : Fin t → ZMod p`, the joint query map
`r ↦ (curveEval x r (S 0), ..., curveEval x r (S (t - 1)))`
is a bijection on `Fin t → (Fin n → ZMod p)` (proved constructively via Lagrange interpolation of
`(0, x), (S 0, q 0), ..., (S (t - 1), q (t - 1))`). -/
theorem bf90_degree_t_curve_bijective {p n t : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) (S : Fin t → ZMod p)
    (hinj : Function.Injective S) (hnz : ∀ j, S j ≠ 0) :
    Function.Bijective
      (fun (r : Fin t → (Fin n → ZMod p)) (j : Fin t) => curveEval x r (S j)) := by
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ h
    ext s i
    have hcoord :
        (fun j : Fin t => x i + ∑ u : Fin t, (S j) ^ (u.val + 1) * r₁ u i) =
        (fun j : Fin t => x i + ∑ u : Fin t, (S j) ^ (u.val + 1) * r₂ u i) := by
      ext j
      exact congrFun (congrFun h j) i
    exact congrFun (coord_curve_eval_injective (x i) S hinj hnz hcoord) s
  · intro q
    let α : Fin (t + 1) → ZMod p := Fin.cases 0 S
    have hα_inj : Function.Injective α := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd hab.symm (hnz j)
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd hab (hnz i)
        | succ j => exact congrArg Fin.succ (hinj hab)
    let Qcoord : Fin n → Polynomial (ZMod p) :=
      fun i => lagrangeInterpPoly α (Fin.cases (x i) (fun j => q j i))
    refine ⟨fun s i => (Qcoord i).coeff (s.val + 1), ?_⟩
    ext j i
    have hQdeg : (Qcoord i).natDegree ≤ t := by
      simpa using lagrangeInterpPoly_natDegree_le α (Fin.cases (x i) (fun m => q m i))
    have hQ0 : (Qcoord i).eval 0 = x i := by
      simpa [Qcoord, α] using lagrangeInterpPoly_eval α (Fin.cases (x i) (fun m => q m i)) hα_inj 0
    have hQeq : Qcoord i = coordCurvePoly (x i) (fun s : Fin t => (Qcoord i).coeff (s.val + 1)) := by
      rw [← hQ0]
      exact poly_eq_coordCurvePoly_of_natDegree_le (Qcoord i) hQdeg
    have hQj : (Qcoord i).eval (S j) = q j i := by
      simpa [Qcoord, α] using
        lagrangeInterpPoly_eval α (Fin.cases (x i) (fun m => q m i)) hα_inj (Fin.succ j)
    rw [hQeq, coordCurvePoly_eval] at hQj
    exact hQj

/-- **Higher-Degree `t`-Privacy Lemma (`bf90_degree_t_curve_t_private`):**
For any `t` distinct nonzero evaluation points `S : Fin t → ZMod p`, every fixed input
`x ∈ (ZMod p)^n`, and every observed `t`-tuple of queries `q : Fin t → (Fin n → ZMod p)`, there
exists a unique tuple of masking slopes `r : Fin t → (Fin n → ZMod p)` producing `q`. Hence every
coalition of `t` oracles sees the exact uniform distribution over `((ZMod p)^n)^t`, leaking `0`
bits about `x`. -/
theorem bf90_degree_t_curve_t_private {p n t : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) (S : Fin t → ZMod p)
    (hinj : Function.Injective S) (hnz : ∀ j, S j ≠ 0)
    (q : Fin t → (Fin n → ZMod p)) :
    (Finset.univ.filter
      (fun r : Fin t → (Fin n → ZMod p) => (fun j => curveEval x r (S j)) = q)).card = 1 :=
  card_filter_eq_one_of_bijective _ (bf90_degree_t_curve_bijective x S hinj hnz) q

/-- **Sub-Coalition `s ≤ t` Privacy Monotonicity (`bf90_degree_t_curve_subcoalition_uniform`):**
Whenever `s ≤ t` and a coalition of `s` distinct nonzero points `S : Fin s → ZMod p` extends to
`t` distinct nonzero points `S' : Fin t → ZMod p`, every `s`-tuple of observed queries
`q : Fin s → (Fin n → ZMod p)` has exact preimage count `p ^ (n * (t - s))`, independent of `x`.
-/
theorem bf90_degree_t_curve_subcoalition_uniform {p n s t : ℕ} [Fact p.Prime]
    (hst : s ≤ t) (x : Fin n → ZMod p)
    (S' : Fin t → ZMod p) (hinj : Function.Injective S') (hnz : ∀ j, S' j ≠ 0)
    (q : Fin s → (Fin n → ZMod p)) :
    (Finset.univ.filter
      (fun r : Fin t → (Fin n → ZMod p) =>
        (fun j : Fin s => curveEval x r (S' (Fin.castLE hst j))) = q)).card *
      (Fintype.card (Fin n → ZMod p)) ^ s =
      Fintype.card (Fin t → (Fin n → ZMod p)) := by
  let evalAll : (Fin t → (Fin n → ZMod p)) → (Fin t → (Fin n → ZMod p)) :=
    fun r j => curveEval x r (S' j)
  have hbij := bf90_degree_t_curve_bijective x S' hinj hnz
  let e := Equiv.ofBijective evalAll hbij
  have hcard_eq :
      (Finset.univ.filter
        (fun r : Fin t → (Fin n → ZMod p) =>
          (fun j : Fin s => curveEval x r (S' (Fin.castLE hst j))) = q)).card =
      (Finset.univ.filter
        (fun y : Fin t → (Fin n → ZMod p) =>
          (fun j : Fin s => y (Fin.castLE hst j)) = q)).card := by
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hev : ∀ j, evalAll (e.symm y) j = y j := fun j => congrFun (e.apply_symm_apply y) j
      ext j i
      have h1 := congrFun (hev (Fin.castLE hst j)) i
      have h2 := congrFun (congrFun hy j) i
      exact h1.trans h2
  rw [hcard_eq]
  -- Count `y : Fin t → V` whose first `s` coordinates equal `q` by bijection with `Fin (t - s) → V`.
  let V := Fin n → ZMod p
  let extFn : (Fin (t - s) → V) → (Fin t → V) := fun tail j =>
    if hj : j.val < s then q ⟨j.val, hj⟩ else tail ⟨j.val - s, by omega⟩
  have htail_card :
      (Finset.univ.filter (fun y : Fin t → V => (fun j : Fin s => y (Fin.castLE hst j)) = q)).card =
      Fintype.card (Fin (t - s) → V) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun tail _ => extFn tail) ?_ ?_ ?_
    · intro tail _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext j i
      simp [extFn, j.isLt]
    · intro tail₁ _ tail₂ _ h
      ext k i
      have hk : s + k.val < t := by omega
      have hval := congrFun (congrFun h ⟨s + k.val, hk⟩) i
      have hnotlt : ¬ (s + k.val < s) := by omega
      simp only [extFn, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hval
      exact hval
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨fun k => y ⟨s + k.val, by omega⟩, Finset.mem_univ _, ?_⟩
      ext j i
      by_cases hj : j.val < s
      · simp only [extFn, hj, ↓reduceDIte]
        have h1 := congrFun (congrFun hy ⟨j.val, hj⟩) i
        simpa [Fin.castLE] using h1.symm
      · simp only [extFn, hj, ↓reduceDIte]
        have heq : (⟨s + (j.val - s), by omega⟩ : Fin t) = j :=
          Fin.ext (show s + (j.val - s) = j.val by omega)
        simp [heq]
  rw [htail_card]
  simp only [V, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, Nat.sub_add_cancel hst]

end PNP.BF90MultioracleAndLagrangeCore
