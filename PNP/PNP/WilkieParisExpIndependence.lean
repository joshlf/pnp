/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV1BoundedArithmetic
import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing
import PNP.S12FreeCutEliminationCore
import PNP.S12FreeCutElimination
import PNP.BoundedArithmeticCollapseCore

/-!
# Wilkie–Paris Unprovability of Exponentiation in `S¹₂` / `S²₂`, `S¹₂ ⊊ S¹₂ + Exp`, and Cut-Elimination Speedup

This module establishes the classical bounded-arithmetic growth-rate and independence theorems of
Parikh (1971) and Wilkie–Paris (1987), together with an explicit exponential separation between
derivations with cut and cut-free derivations in first-order sequent calculus:

## Architecture

1. **Section 1 — Quasi-Polynomial Smash Growth of `PV₁` Terms and Eventual Domination by `2^x`:**
   - Proves `pv1Term_growth_bound`: every unary `PV₁` term `t : PV1Term false 1` satisfies
     `evalTermPure (fun _ => x) t ≤ 2 ^ (c * (bitLen x + 2) ^ k)` for explicit constants `(c, k)`,
     along with its multivariate form `pv1Term_multi_growth_bound`.
   - Proves `two_pow_eventually_beats_smash_poly` constructively over `[propext, Quot.sound]`:
     for every `c, k : Nat`, `∃ x₀, ∀ x ≥ x₀, 2 ^ (c * (bitLen x + 2) ^ k) < 2 ^ x`.
   - Defines explicit `Σ₀ᵇ` bounded-arithmetic specifications `expLowerSpec` (`2^x ≤ y`, encoded
     natively as `x + 1 ≤ |y|`) and `expGraphSpec` (`y = 2^x`, encoded natively as
     `|y| = x + 1 ∧ |y - 1| = x`), proving their exact standard-model equivalences.
2. **Section 2 — Choice-Free Bounded-Formula Soundness and Wilkie–Paris Unprovability (`S¹₂ ⊬ Exp`):**
   - Defines the computable bounded-quantifier truth evaluator `evalBoundedBool` on all `BussForm`s,
     yielding standard-model soundness (`fullS12_sound_choiceFree`, `s22_sound`, `t12_sound`) and
     choice-free Parikh bounding (`parikh_bounding_choiceFree`).
   - Proves `s12_cannot_prove_superpoly_growth` for any function `g : Nat → Nat` beating all
     quasi-polynomial smash envelopes (including `2^x`, `x!`, and the exponential tower `tower x`),
     and proves `fullS12_cannot_prove_exp_total`: neither `FOS12Proof` (both open `∃y` and closed
     `∀x ∃y`), `FullS12Proof`, `S12Proof`, `IS12Proof`, `FullIS12Proof`, `T12Proof`, `S22Proof`,
     nor `PV₁` functions can prove/witness totality of exponentiation.
3. **Section 3 — Strict Separation `S¹₂ ⊊ S¹₂ + Exp` (`S12PlusExpProof`):**
   - Extends `PV1Term false` and `FOForm` with an explicit exponentiation symbol `exp(t)` and
     defining equations (`exp(0) = 1`, `exp(x + 1) = 2 * exp(x)`, `|exp(x)| = x + 1`,
     `|exp(x) - 1| = x`) in the first-order sequent calculus `S12PlusExpProof`.
   - Proves `s12PlusExp_sound`, `s12_to_s12PlusExp`, `s12PlusExp_proves_exp_total`, and the strict
     separation `s12_strictly_weaker_than_s12_plus_exp` witnessed by the pure `L_BA` sentence
     `∀x ∃y, |y| = x + 1 ∧ |y - 1| = x`.
4. **Section 4 — Explicit `Ω(2^k)` Cut vs. Cut-Free Exponential Proof-Length Speedup:**
   - Formalizes a syntactic first-order sequent calculus `ChainLKProof allowCut` with explicit tree
     proof size `ChainLKProof.size` on the iterated doubling-reachability sequents `chainSequent k`
     of syntactic size `O(k)`.
   - Constructs an explicit `O(k)`-size derivation WITH cut (`chain_cut_proof_linear`) and proves
     via a constructive `2^k`-family of finite cut-threshold interpretations that EVERY cut-free
     derivation requires size `≥ 2^k` (`chain_cutfree_proof_exp_lower_bound`), yielding
     `cut_vs_cutfree_exponential_speedup` over `[propext, Quot.sound]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WilkieParisExpIndependence

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.BoundedArithmeticCollapseCore

/-! ## Section 1: Quasi-Polynomial Smash Growth of `PV₁` Terms & Eventual Domination by `2^x` -/

/-- The maximum bit-length of a unary input vector `fun _ : Fin 1 => x` equals `bitLen x`. -/
@[simp] theorem maxBitLen_unary (x : Nat) :
    maxBitLen (fun _ : Fin 1 => x) = bitLen x := by
  change Nat.max (bitLen x) 0 = bitLen x
  exact Nat.max_eq_left (Nat.zero_le _)

/-- Every pure `PV₁` term `t : PV1Term false ctx` satisfies the polynomial bit-length bound
`bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ)`. -/
theorem pv1Term_bitLen_bound {ctx : Nat} (t : PV1Term false ctx) (ρ : Fin ctx → Nat) :
    bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
  rw [← evalPV1Pure_termToFunc]
  exact pv1_poly_bitLen t.toFunc ρ

/-- **Multivariate Quasi-Polynomial Smash Growth Bound (`pv1Term_multi_growth_bound`):**
Every `PV₁` term `t : PV1Term false ctx` is bounded above by `2 ^ (c * (maxBitLen ρ + 2) ^ k)`
for explicit constants `(c, k)` depending only on `t`. -/
theorem pv1Term_multi_growth_bound {ctx : Nat} (t : PV1Term false ctx) :
    ∃ c k : Nat, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ t ≤ 2 ^ (c * (maxBitLen ρ + 2) ^ k) := by
  let p := lenPoly t.toFunc
  refine ⟨p.coeff, p.deg, fun ρ => ?_⟩
  have hlt : evalTermPure ρ t < 2 ^ bitLen (evalTermPure ρ t) :=
    lt_two_pow_bitLen (evalTermPure ρ t)
  have hbl : bitLen (evalTermPure ρ t) ≤ p.coeff * (maxBitLen ρ + 1) ^ p.deg :=
    pv1Term_bitLen_bound t ρ
  have hmono : p.coeff * (maxBitLen ρ + 1) ^ p.deg ≤ p.coeff * (maxBitLen ρ + 2) ^ p.deg :=
    Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.le_succ _) p.deg)
  exact Nat.le_trans (Nat.le_of_lt hlt)
    (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_trans hbl hmono))

/-- **Quasi-Polynomial Smash Growth Upper Bound (`pv1Term_growth_bound`):**
For every unary `PV₁` term `t : PV1Term false 1`, there exist explicit constants `(c, k)` such
that `evalTermPure (fun _ => x) t ≤ 2 ^ (c * (bitLen x + 2) ^ k)` for all `x : Nat`. -/
theorem pv1Term_growth_bound (t : PV1Term false 1) :
    ∃ c k : Nat, ∀ x : Nat,
      evalTermPure (fun _ => x) t ≤ 2 ^ (c * (bitLen x + 2) ^ k) := by
  obtain ⟨c, k, h⟩ := pv1Term_multi_growth_bound t
  refine ⟨c, k, fun x => ?_⟩
  simpa only [maxBitLen_unary] using h (fun _ => x)

/-- Every unary `PV₁` function `f : PV1Func false 1` satisfies the same quasi-polynomial smash
upper bound `evalPV1Pure f (fun _ => x) ≤ 2 ^ (c * (bitLen x + 2) ^ k)`. -/
theorem pv1Func_growth_bound (f : PV1Func false 1) :
    ∃ c k : Nat, ∀ x : Nat,
      evalPV1Pure f (fun _ => x) ≤ 2 ^ (c * (bitLen x + 2) ^ k) := by
  let p := lenPoly f
  refine ⟨p.coeff, p.deg, fun x => ?_⟩
  have hlt : evalPV1Pure f (fun _ => x) < 2 ^ bitLen (evalPV1Pure f (fun _ => x)) :=
    lt_two_pow_bitLen _
  have hbl : bitLen (evalPV1Pure f (fun _ => x)) ≤ p.coeff * (bitLen x + 1) ^ p.deg := by
    simpa only [maxBitLen_unary, PolyBound.eval] using pv1_poly_bitLen f (fun _ => x)
  have hmono : p.coeff * (bitLen x + 1) ^ p.deg ≤ p.coeff * (bitLen x + 2) ^ p.deg :=
    Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.le_succ _) p.deg)
  exact Nat.le_trans (Nat.le_of_lt hlt)
    (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_trans hbl hmono))

private theorem sq_le_two_pow_of_ge_four : ∀ {t : Nat}, 4 ≤ t → t * t ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_or_ge k 4 with hlt | hge
      · have hk : k = 3 := by omega
        subst hk; decide
      · have hk := ih hge
        have h4k : 4 * k ≤ k * k := Nat.mul_le_mul_right k hge
        have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 hk)

private theorem lt_two_pow_self' : ∀ t : Nat, t < 2 ^ t
  | 0 => Nat.zero_lt_one
  | k + 1 => by
      have ih := lt_two_pow_self' k
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

private theorem succ_pow_mul_sub_le :
    ∀ (r n : Nat), r ≤ n → (n + 1) ^ r * (n - r) ≤ n ^ (r + 1)
  | 0, n, _ => by simp
  | r + 1, n, hr => by
      have ih := succ_pow_mul_sub_le r n (Nat.le_of_succ_le hr)
      have hstep : (n + 1) * (n - (r + 1)) ≤ n * (n - r) := by
        have h1 : n - r = (n - (r + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      calc
        (n + 1) ^ (r + 1) * (n - (r + 1))
            = (n + 1) ^ r * ((n + 1) * (n - (r + 1))) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ (n + 1) ^ r * (n * (n - r)) := Nat.mul_le_mul_left _ hstep
        _ = n * ((n + 1) ^ r * (n - r)) := by
              rw [Nat.mul_left_comm]
        _ ≤ n * n ^ (r + 1) := Nat.mul_le_mul_left n ih
        _ = n ^ (r + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]

private theorem succ_pow_le_two_mul_pow {n k : Nat} (hpos : 1 ≤ n) (h2k : 2 * k ≤ n) :
    (n + 1) ^ k ≤ 2 * n ^ k := by
  have hk_le : k ≤ n := by omega
  have hhalf : n ≤ 2 * (n - k) := by omega
  have h1 : (n + 1) ^ k * n ≤ (n + 1) ^ k * (2 * (n - k)) :=
    Nat.mul_le_mul_left _ hhalf
  have h2 : (n + 1) ^ k * (2 * (n - k)) = 2 * ((n + 1) ^ k * (n - k)) := by
    rw [Nat.mul_left_comm]
  have h3 : 2 * ((n + 1) ^ k * (n - k)) ≤ 2 * n ^ (k + 1) :=
    Nat.mul_le_mul_left 2 (succ_pow_mul_sub_le k n hk_le)
  have h4 : 2 * n ^ (k + 1) = (2 * n ^ k) * n := by
    rw [Nat.pow_succ, Nat.mul_assoc]
  have hmul : (n + 1) ^ k * n ≤ (2 * n ^ k) * n :=
    Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 (Nat.le_of_eq h4))
  exact Nat.le_of_mul_le_mul_right hmul (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)

/-- Constructive universal domination of any polynomial `c * (m + 2) ^ k` by `2 ^ m` from an
explicit threshold `M₀` onwards. -/
theorem poly_lt_two_pow_forall (c k : Nat) :
    ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m → c * (m + 2) ^ k < 2 ^ m := by
  let t := Nat.max (c + 1) (Nat.max (k + 4) 4)
  let M₀ := (k + 1) * t
  have ht4 : 4 ≤ t := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have htc : c < t := by
    have : c + 1 ≤ t := Nat.le_max_left _ _
    omega
  have htk : k + 4 ≤ t := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hsq : t * t ≤ 2 ^ t := sq_le_two_pow_of_ge_four ht4
  have hbase_le : M₀ + 2 ≤ 2 ^ t := by
    have h1 : (k + 1) * t + 2 ≤ (k + 2) * t := by
      have hsplit : (k + 2) * t = (k + 1) * t + t := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (k + 2) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    exact Nat.le_trans (Nat.le_trans h1 h2) hsq
  have hbase_lt : c * (M₀ + 2) ^ k < 2 ^ M₀ := by
    have hc_lt : c < 2 ^ t := Nat.lt_trans htc (lt_two_pow_self' t)
    have hpow_le : (M₀ + 2) ^ k ≤ (2 ^ t) ^ k := Nat.pow_le_pow_left hbase_le k
    have hpow_pos : 0 < (2 ^ t) ^ k := Nat.one_le_pow k (2 ^ t) (Nat.two_pow_pos t)
    have hmul : 2 ^ M₀ = 2 ^ t * (2 ^ t) ^ k := by
      dsimp only [M₀]
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm k t, Nat.pow_mul, Nat.mul_comm]
    rw [hmul]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c hpow_le)
      (Nat.mul_lt_mul_of_pos_right hc_lt hpow_pos)
  have hM0_ge : 2 * k ≤ M₀ + 2 := by
    have : 2 * k ≤ (k + 1) * 4 := by omega
    exact Nat.le_trans this (Nat.le_trans (Nat.mul_le_mul_left (k + 1) ht4) (Nat.le_add_right _ 2))
  refine ⟨M₀, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa only [Nat.add_zero] using hbase_lt
  | succ d ih =>
      have hstep : (M₀ + d + 2 + 1) ^ k ≤ 2 * (M₀ + d + 2) ^ k :=
        succ_pow_le_two_mul_pow (by omega) (by omega)
      have hmul : c * (M₀ + (d + 1) + 2) ^ k ≤ 2 * (c * (M₀ + d + 2) ^ k) := by
        have heq : M₀ + (d + 1) + 2 = M₀ + d + 2 + 1 := by omega
        rw [heq]
        calc
          c * (M₀ + d + 2 + 1) ^ k ≤ c * (2 * (M₀ + d + 2) ^ k) := Nat.mul_le_mul_left c hstep
          _ = 2 * (c * (M₀ + d + 2) ^ k) := by rw [Nat.mul_left_comm]
      have hpow : 2 ^ (M₀ + (d + 1)) = 2 * 2 ^ (M₀ + d) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact Nat.lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left (ih (Nat.le_add_right M₀ d)) Nat.zero_lt_two)

/-- Constructive logarithmic domination: for every `(c, k)`, there exists `x₀` such that for all
`x ≥ x₀`, `c * (bitLen x + 2) ^ k < x`. -/
theorem smash_poly_lt_id_eventually (c k : Nat) :
    ∃ x₀ : Nat, ∀ x : Nat, x₀ ≤ x → c * (bitLen x + 2) ^ k < x := by
  obtain ⟨M₀, hM₀⟩ := poly_lt_two_pow_forall (c * 2 ^ k) k
  refine ⟨2 ^ (M₀ + 1), fun x hx => ?_⟩
  have hx_pos : x ≠ 0 := by
    have h1 : 1 ≤ 2 ^ (M₀ + 1) := Nat.one_le_two_pow
    omega
  have hbl_ge : M₀ + 2 ≤ bitLen x := by
    have := bitLen_mono hx
    rwa [bitLen_two_pow] at this
  set m := bitLen x - 1
  have hm_ge : M₀ ≤ m := by omega
  have hbl_le : bitLen x + 2 ≤ 2 * (m + 2) := by omega
  have hpow : (bitLen x + 2) ^ k ≤ 2 ^ k * (m + 2) ^ k := by
    calc
      (bitLen x + 2) ^ k ≤ (2 * (m + 2)) ^ k := Nat.pow_le_pow_left hbl_le k
      _ = 2 ^ k * (m + 2) ^ k := Nat.mul_pow 2 (m + 2) k
  have h1 : c * (bitLen x + 2) ^ k ≤ (c * 2 ^ k) * (m + 2) ^ k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c hpow
  have h2 : (c * 2 ^ k) * (m + 2) ^ k < 2 ^ m := hM₀ m hm_ge
  have h3 : 2 ^ m ≤ x := two_pow_bitLen_pred_le hx_pos
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

private theorem two_pow_lt_two_pow : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have h1 : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right (a + 1) d))

/-- **Constructive Sub-Exponential Smash Domination (`two_pow_eventually_beats_smash_poly`,
`[propext, Quot.sound]`):**
For every `c, k : Nat`, there exists an explicit threshold `x₀` such that for all `x ≥ x₀`,
`2 ^ (c * (bitLen x + 2) ^ k) < 2 ^ x`. -/
theorem two_pow_eventually_beats_smash_poly (c k : Nat) :
    ∃ x₀ : Nat, ∀ x : Nat, x₀ ≤ x → 2 ^ (c * (bitLen x + 2) ^ k) < 2 ^ x := by
  obtain ⟨x₀, hx₀⟩ := smash_poly_lt_id_eventually c k
  exact ⟨x₀, fun x hx => two_pow_lt_two_pow (hx₀ x hx)⟩

/-! ### Explicit `Σ₀ᵇ` Specifications of Exponentiation (`expLowerSpec`, `expGraphSpec`) -/

/-- Exact arithmetic characterization of `2 ^ x ≤ y` in terms of binary bit-length:
`2 ^ x ≤ y ↔ x + 1 ≤ bitLen y`. -/
theorem two_pow_le_iff_succ_le_bitLen (x y : Nat) :
    2 ^ x ≤ y ↔ x + 1 ≤ bitLen y := by
  constructor
  · intro hle
    have h := bitLen_mono hle
    rwa [bitLen_two_pow] at h
  · intro hbl
    have hy : y ≠ 0 := by
      intro h0
      rw [h0, bitLen_zero] at hbl
      omega
    have hpow : 2 ^ x ≤ 2 ^ (bitLen y - 1) := Nat.pow_le_pow_right (Nat.le_succ 1) (by omega)
    exact Nat.le_trans hpow (two_pow_bitLen_pred_le hy)

/-- Exact arithmetic characterization of the graph `y = 2 ^ x` using only `bitLen` and predecessor:
`y = 2 ^ x ↔ bitLen y = x + 1 ∧ bitLen (y - 1) = x`. -/
theorem eq_two_pow_iff_bitLen (x y : Nat) :
    y = 2 ^ x ↔ bitLen y = x + 1 ∧ bitLen (y - 1) = x := by
  constructor
  · rintro rfl
    exact ⟨bitLen_two_pow x, by simpa only [onesWord] using bitLen_onesWord x⟩
  · rintro ⟨h1, h2⟩
    have hge : 2 ^ x ≤ y := (two_pow_le_iff_succ_le_bitLen x y).mpr (by omega)
    have hlt : y - 1 < 2 ^ x := by
      rw [← h2]
      exact lt_two_pow_bitLen (y - 1)
    omega

/-- Concrete atomic `Σ₀ᵇ` `BussForm 2` specifying `2 ^ x ≤ y` (where variable `0` is `y` and
variable `1` is `x`), encoded natively in `L_BA` as `succ(x) ≤ |y|`. -/
def expLowerSpec : BussForm 2 :=
  .le (succTerm (.var 1)) (bitLenTerm (.var 0))

/-- `expLowerSpec` is sharply bounded (`Σ₀ᵇ`). -/
@[simp] theorem isSigma0b_expLowerSpec : IsSigma0b expLowerSpec = true := rfl

/-- Standard-model satisfaction of `expLowerSpec` at `(y, x)` holds iff `2 ^ x ≤ y`. -/
theorem sat_expLowerSpec_iff (x y : Nat) :
    Sat (consEnv y (fun _ : Fin 1 => x)) expLowerSpec ↔ 2 ^ x ≤ y := by
  simp only [expLowerSpec, Sat, evalTermPure_succTerm, evalTermPure_bitLenTerm]
  exact (two_pow_le_iff_succ_le_bitLen x y).symm

/-- Concrete quantifier-free `Σ₀ᵇ` `BussForm 2` specifying the exact graph `y = 2 ^ x` (where
variable `0` is `y` and variable `1` is `x`), encoded natively in `L_BA` as
`|y| = succ(x) ∧ |pred(y)| = x`. -/
def expGraphSpec : BussForm 2 :=
  .conj
    (.eq (bitLenTerm (.var 0)) (succTerm (.var 1)))
    (.eq (bitLenTerm (predTerm (.var 0))) (.var 1))

/-- `expGraphSpec` is sharply bounded (`Σ₀ᵇ`). -/
@[simp] theorem isSigma0b_expGraphSpec : IsSigma0b expGraphSpec = true := rfl

/-- Standard-model satisfaction of `expGraphSpec` at `(y, x)` holds iff `y = 2 ^ x`. -/
theorem sat_expGraphSpec_iff (x y : Nat) :
    Sat (consEnv y (fun _ : Fin 1 => x)) expGraphSpec ↔ y = 2 ^ x := by
  simp only [expGraphSpec, Sat, evalTermPure_bitLenTerm, evalTermPure_succTerm,
    evalTermPure_predTerm]
  exact (eq_two_pow_iff_bitLen x y).symm

/-! ## Section 2: Choice-Free Bounded Soundness & Wilkie–Paris Unprovability (`S¹₂ ⊬ Exp`) -/

/-- Constructive Boolean evaluator for arbitrary bounded `BussForm`s (every quantifier ranges over
a finite initial segment `0..evalTermPure ρ t` or `0..bitLen (evalTermPure ρ t)`). -/
def evalBoundedBool : ∀ {ctx : Nat}, (Fin ctx → Nat) → BussForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, .neg φ => !(evalBoundedBool ρ φ)
  | _, ρ, .conj φ ψ => evalBoundedBool ρ φ && evalBoundedBool ρ ψ
  | _, ρ, .disj φ ψ => evalBoundedBool ρ φ || evalBoundedBool ρ ψ
  | _, ρ, .impl φ ψ => !(evalBoundedBool ρ φ) || evalBoundedBool ρ ψ
  | _, ρ, .exB t φ =>
      (List.range (evalTermPure ρ t + 1)).any (fun y => evalBoundedBool (consEnv y ρ) φ)
  | _, ρ, .allB t φ =>
      (List.range (evalTermPure ρ t + 1)).all (fun y => evalBoundedBool (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun y => evalBoundedBool (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun y => evalBoundedBool (consEnv y ρ) φ)

/-- Constructive correctness of `evalBoundedBool`: `evalBoundedBool ρ φ = true ↔ Sat ρ φ` for
every bounded formula `φ : BussForm ctx` (zero `Classical.choice`). -/
theorem evalBoundedBool_iff_sat {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) :
    evalBoundedBool ρ φ = true ↔ Sat ρ φ := by
  induction φ with
  | bot => simp [evalBoundedBool, Sat]
  | top => simp [evalBoundedBool, Sat]
  | eq t₁ t₂ => simp [evalBoundedBool, Sat]
  | le t₁ t₂ => simp [evalBoundedBool, Sat]
  | neg φ ih =>
      simp only [evalBoundedBool, Sat, Bool.not_eq_true']
      have h1 := ih ρ
      cases hv : evalBoundedBool ρ φ with
      | false =>
          rw [hv] at h1
          exact ⟨fun _ hp => Bool.false_ne_true (h1.mpr hp), fun _ => rfl⟩
      | true =>
          rw [hv] at h1
          exact ⟨fun hne => Bool.noConfusion hne, fun hn => absurd (h1.mp rfl) hn⟩
  | conj φ ψ ih1 ih2 =>
      simp only [evalBoundedBool, Sat, Bool.and_eq_true, ih1 ρ, ih2 ρ]
  | disj φ ψ ih1 ih2 =>
      simp only [evalBoundedBool, Sat, Bool.or_eq_true, ih1 ρ, ih2 ρ]
  | impl φ ψ ih1 ih2 =>
      simp only [evalBoundedBool, Sat, Bool.or_eq_true, Bool.not_eq_true']
      have h1 := ih1 ρ
      have h2 := ih2 ρ
      constructor
      · intro hor hp
        rcases hor with hf | ht
        · rw [hf] at h1; exact absurd (h1.mpr hp) Bool.false_ne_true
        · exact h2.mp ht
      · intro himp
        cases hv : evalBoundedBool ρ φ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (h2.mpr (himp (h1.mp hv)))
  | exB t φ ih =>
      simp only [evalBoundedBool, Sat, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨y, hy, hok⟩
        exact ⟨y, by omega, (ih (consEnv y ρ)).mp hok⟩
      · rintro ⟨y, hy, hok⟩
        exact ⟨y, by omega, (ih (consEnv y ρ)).mpr hok⟩
  | allB t φ ih =>
      simp only [evalBoundedBool, Sat, List.all_eq_true, List.mem_range]
      constructor
      · intro hall y hy
        exact (ih (consEnv y ρ)).mp (hall y (by omega))
      · intro hall y hy
        exact (ih (consEnv y ρ)).mpr (hall y (by omega))
  | exSharp t φ ih =>
      simp only [evalBoundedBool, Sat, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨y, hy, hok⟩
        exact ⟨y, by omega, (ih (consEnv y ρ)).mp hok⟩
      · rintro ⟨y, hy, hok⟩
        exact ⟨y, by omega, (ih (consEnv y ρ)).mpr hok⟩
  | allSharp t φ ih =>
      simp only [evalBoundedBool, Sat, List.all_eq_true, List.mem_range]
      constructor
      · intro hall y hy
        exact (ih (consEnv y ρ)).mp (hall y (by omega))
      · intro hall y hy
        exact (ih (consEnv y ρ)).mpr (hall y (by omega))

private theorem sat_em_choiceFree {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx) :
    Sat ρ φ ∨ ¬ Sat ρ φ := by
  cases hv : evalBoundedBool ρ φ with
  | true => exact Or.inl ((evalBoundedBool_iff_sat ρ φ).mp hv)
  | false => exact Or.inr (fun h => Bool.false_ne_true (hv.symm.trans ((evalBoundedBool_iff_sat ρ φ).mpr h)))

private theorem bounded_all_or_exists_not {ctx : Nat} (B : Nat) (ρ : Fin ctx → Nat)
    (φ : BussForm (ctx + 1)) :
    (∀ y, y ≤ B → Sat (consEnv y ρ) φ) ∨ ∃ y, y ≤ B ∧ ¬ Sat (consEnv y ρ) φ := by
  cases hv : (List.range (B + 1)).all (fun y => evalBoundedBool (consEnv y ρ) φ) with
  | true =>
      left
      intro y hy
      exact (evalBoundedBool_iff_sat (consEnv y ρ) φ).mp
        (List.all_eq_true.mp hv y (List.mem_range.mpr (by omega)))
  | false =>
      right
      have hneg : (List.range (B + 1)).any (fun y => !(evalBoundedBool (consEnv y ρ) φ)) = true := by
        have : (!(List.range (B + 1)).all (fun y => evalBoundedBool (consEnv y ρ) φ)) = true := by
          rw [hv]; rfl
        simpa only [List.all_eq_not_any_not, Bool.not_not] using this
      obtain ⟨y, hyMem, hyF⟩ := List.any_eq_true.mp hneg
      have hyLe : y ≤ B := by have := List.mem_range.mp hyMem; omega
      have hyFalse : evalBoundedBool (consEnv y ρ) φ = false := by
        cases hb : evalBoundedBool (consEnv y ρ) φ with
        | false => rfl
        | true => rw [hb] at hyF; cases hyF
      exact ⟨y, hyLe, fun hsat =>
        Bool.false_ne_true (hyFalse.symm.trans ((evalBoundedBool_iff_sat (consEnv y ρ) φ).mpr hsat))⟩

private theorem evalTermPure_substOne_consEnv' {ctx : Nat} (ρ : Fin ctx → Nat)
    (u : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
  funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem evalTermPure_substZeroInPlace_consEnv' {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv n ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv n ρ) u) ρ := by
  funext i; cases i using Fin.cases with | zero => rfl | succ j => rfl

private theorem evalTermPure_rename_succ_consEnv' {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat)
    (t : PV1Term false ctx) :
    evalTermPure (consEnv n ρ) (t.rename Fin.succ) = evalTermPure ρ t := by
  simp only [evalTermPure, evalTerm_rename]; rfl

/-- **Choice-Free Standard-Model Soundness of `FullS12ProofAx` (`[propext, Quot.sound]`):**
Every derivation in `FullS12ProofAx Ax` over a sound `BasicAxSpec Ax` is valid in `Nat`,
proved constructively via `evalBoundedBool` without `Classical.choice`. -/
theorem fullS12_sound_choiceFree {Ax : ∀ ctx, BussForm ctx → Prop} (hAxSpec : BasicAxSpec Ax)
    (hAxSound : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx},
      Ax ctx φ → evalSigma0b ρ φ = true)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ := by
  induction π with
  | ax h1 h2 => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm =>
      intro ρ _
      exact ⟨_, hm, (evalSigma0b_iff_sat ρ (hAxSpec.isSigma0b hax)).mp (hAxSound ρ hax)⟩
  | botL h => intro ρ hΓ; exact False.elim (hΓ _ h)
  | topR h => intro _ _; exact ⟨.top, h, trivial⟩
  | weaken hΓsub hΔsub _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (hΓsub γ hγ))
      exact ⟨δ, hΔsub δ hδ, hsat⟩
  | eqRefl t h => intro _ _; exact ⟨.eq t t, h, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ _ List.mem_cons_self
      have hsat : Sat ρ (φ.subst (substOne t₁)) :=
        hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨φ.subst (substOne t₂), List.mem_cons_self, ?_⟩
      rw [sat_subst, evalTermPure_substOne_consEnv', ← heq, ← evalTermPure_substOne_consEnv',
        ← sat_subst]
      exact hsat
  | negL _ ih =>
      intro ρ hΓ
      have hneg : ¬ Sat ρ _ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hm, hsat⟩
  | negR _ ih =>
      intro ρ hΓ
      rcases sat_em_choiceFree ρ _ with hp | hnp
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ hp) (hΓ _))
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
      · exact ⟨_, List.mem_cons_self, hnp⟩
  | conjL _ ih =>
      intro ρ hΓ
      obtain ⟨h1, h2⟩ := hΓ _ List.mem_cons_self
      exact ih ρ (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact h1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact h2
          · exact hΓ _ (List.mem_cons_of_mem _ m2))
  | conjR _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · exact ⟨_, List.mem_cons_self, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | disjL _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h1)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h2)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
  | disjR _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | m1
      · exact ⟨_, List.mem_cons_self, Or.inl hsat⟩
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact ⟨_, List.mem_cons_self, Or.inr hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ m2, hsat⟩
  | implL _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ himp hsat)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ, hm, hsat⟩
  | implR _ ih =>
      intro ρ hΓ
      rcases sat_em_choiceFree ρ _ with hp | hnp
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ hp) (hΓ _))
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact ⟨_, List.mem_cons_self, fun _ => hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm, hsat⟩
      · exact ⟨_, List.mem_cons_self, fun hp => False.elim (hnp hp)⟩
  | cut A _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hsat) (hΓ _))
      · exact ⟨δ, hm, hsat⟩
  | @exBL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
          rwa [evalTermPure_rename_succ_consEnv']
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
            rw [sat_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀))
      obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
      rw [sat_rename] at hsat
      exact ⟨δ₀, hδ₀, hsat⟩
  | exBR u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · rw [sat_subst, evalTermPure_substOne_consEnv'] at hs₂
          exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | allBL u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [sat_subst, evalTermPure_substOne_consEnv']
            exact hall (evalTermPure ρ u) hs₁)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allBR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases bounded_all_or_exists_not (evalTermPure ρ t) ρ φ with hall | ⟨y, hyLe, hyNot⟩
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
            rwa [evalTermPure_rename_succ_consEnv']
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [sat_rename]; exact hΓ γ₀ hγ₀)
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact False.elim (hyNot hsat)
        · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
          rw [sat_rename] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hsat⟩
  | @exSharpL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
          rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ_consEnv']
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
            rw [sat_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀))
      obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
      rw [sat_rename] at hsat
      exact ⟨δ₀, hδ₀, hsat⟩
  | @exSharpR _ _ _ t _ u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · rw [sat_subst, evalTermPure_substOne_consEnv'] at hs₂
          have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
            simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
          exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs₁', hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | @allSharpL _ _ _ t _ u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [sat_subst, evalTermPure_substOne_consEnv']
            have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
              simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
            exact hall (evalTermPure ρ u) hs₁')
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases bounded_all_or_exists_not (bitLen (evalTermPure ρ t)) ρ φ with hall | ⟨y, hyLe, hyNot⟩
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
            rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ_consEnv']
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [sat_rename]; exact hΓ γ₀ hγ₀)
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact False.elim (hyNot hsat)
        · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
          rw [sat_rename] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hsat⟩
  | @pind _ _ Δ' φ t _ _ _ ihBase ihStep =>
      intro ρ hΓ
      have hInd : ∀ n : Nat, Sat (consEnv n ρ) φ ∨ ∃ δ ∈ Δ', Sat ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                obtain ⟨δ, hδ, hsat⟩ := ihBase ρ hΓ
                rcases List.mem_cons.mp hδ with rfl | hm
                · rw [sat_subst, evalTermPure_substOne_consEnv'] at hsat
                  exact Or.inl hsat
                · exact Or.inr ⟨δ, hm, hsat⟩
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 :=
                  Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                rcases ih ((m + 1) / 2) hlt with hhalf | hside
                · obtain ⟨δ, hδ, hsat⟩ := ihStep (consEnv (m + 1) ρ) (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | m1
                    · rw [sat_subst, evalTermPure_substZeroInPlace_consEnv']
                      exact hhalf
                    · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
                      rw [sat_rename]; exact hΓ γ₀ hγ₀)
                  rcases List.mem_cons.mp hδ with rfl | m1
                  · exact Or.inl hsat
                  · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
                    rw [sat_rename] at hsat
                    exact Or.inr ⟨δ₀, hδ₀, hsat⟩
                · exact Or.inr hside
      rcases hInd (evalTermPure ρ t) with hsat | ⟨δ, hδ, hsat⟩
      · refine ⟨φ.subst (substOne t), List.mem_cons_self, ?_⟩
        rw [sat_subst, evalTermPure_substOne_consEnv']; exact hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- **Standard-Model Soundness of `S22Proof`:**
Every derivation in Buss's `S²₂` calculus (`S22Proof`) is valid in the standard model `Nat`. -/
theorem s22_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S22Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ := by
  induction π with
  | ax h1 h2 _ => intro ρ hΓ; exact ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm =>
      intro ρ _
      exact ⟨_, hm, (evalSigma0b_iff_sat ρ (bussBasicAx_isSigma0b hax)).mp (bussBasicAx_sound ρ hax)⟩
  | arithAx hax hm =>
      intro ρ _
      exact ⟨_, hm, (evalSigma0b_iff_sat ρ (arithBasicAx_isSigma0b hax)).mp (arithBasicAx_sound ρ hax)⟩
  | botL h => intro ρ hΓ; exact False.elim (hΓ _ h)
  | topR h => intro _ _; exact ⟨.top, h, trivial⟩
  | weaken hΓsub hΔsub _ _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (hΓsub γ hγ))
      exact ⟨δ, hΔsub δ hδ, hsat⟩
  | eqRefl t h => intro _ _; exact ⟨.eq t t, h, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hΓ
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := hΓ _ List.mem_cons_self
      have hsat : Sat ρ (φ.subst (substOne t₁)) :=
        hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨φ.subst (substOne t₂), List.mem_cons_self, ?_⟩
      rw [sat_subst, evalTermPure_substOne_consEnv', ← heq, ← evalTermPure_substOne_consEnv',
        ← sat_subst]
      exact hsat
  | negL _ _ ih =>
      intro ρ hΓ
      have hneg : ¬ Sat ρ _ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact False.elim (hneg hsat)
      · exact ⟨δ, hm, hsat⟩
  | negR _ _ ih =>
      intro ρ hΓ
      rcases sat_em_choiceFree ρ _ with hp | hnp
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ hp) (hΓ _))
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
      · exact ⟨_, List.mem_cons_self, hnp⟩
  | conjL _ ih =>
      intro ρ hΓ
      obtain ⟨h1, h2⟩ := hΓ _ List.mem_cons_self
      exact ih ρ (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact h1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact h2
          · exact hΓ _ (List.mem_cons_of_mem _ m2))
  | conjR _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · exact ⟨_, List.mem_cons_self, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | disjL _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h1)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h2)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
  | disjR _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | m1
      · exact ⟨_, List.mem_cons_self, Or.inl hsat⟩
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact ⟨_, List.mem_cons_self, Or.inr hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ m2, hsat⟩
  | implL _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ himp hsat)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ, hm, hsat⟩
  | implR _ _ ih =>
      intro ρ hΓ
      rcases sat_em_choiceFree ρ _ with hp | hnp
      · obtain ⟨δ, hδ, hsat⟩ := ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ hp) (hΓ _))
        rcases List.mem_cons.mp hδ with rfl | hm
        · exact ⟨_, List.mem_cons_self, fun _ => hsat⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm, hsat⟩
      · exact ⟨_, List.mem_cons_self, fun hp => False.elim (hnp hp)⟩
  | cut A _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ, hδ, hsat⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hsat) (hΓ _))
      · exact ⟨δ, hm, hsat⟩
  | @exBL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
          rwa [evalTermPure_rename_succ_consEnv']
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
            rw [sat_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀))
      obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
      rw [sat_rename] at hsat
      exact ⟨δ₀, hδ₀, hsat⟩
  | exBR u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · rw [sat_subst, evalTermPure_substOne_consEnv'] at hs₂
          exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | allBL u _ _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [sat_subst, evalTermPure_substOne_consEnv']
            exact hall (evalTermPure ρ u) hs₁)
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allBR _ _ _ t φ _ _ _ ih =>
      intro ρ hΓ
      rcases bounded_all_or_exists_not (evalTermPure ρ t) ρ φ with hall | ⟨y, hyLe, hyNot⟩
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (t.rename Fin.succ)
            rwa [evalTermPure_rename_succ_consEnv']
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [sat_rename]; exact hΓ γ₀ hγ₀)
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact False.elim (hyNot hsat)
        · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
          rw [sat_rename] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hsat⟩
  | @exSharpL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
          rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ_consEnv']
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
            rw [sat_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀))
      obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
      rw [sat_rename] at hsat
      exact ⟨δ₀, hδ₀, hsat⟩
  | @exSharpR _ _ _ t _ u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · rw [sat_subst, evalTermPure_substOne_consEnv'] at hs₂
          have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
            simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
          exact ⟨_, List.mem_cons_self, evalTermPure ρ u, hs₁', hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁, hs₁⟩
  | @allSharpL _ _ _ t _ u _ _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hδ₁, hs₁⟩ := ih1 ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
      rcases List.mem_cons.mp hδ₁ with rfl | hm₁
      · exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [sat_subst, evalTermPure_substOne_consEnv']
            have hs₁' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
              simpa only [Sat, evalTermPure_bitLenTerm] using hs₁
            exact hall (evalTermPure ρ u) hs₁')
          (fun m => hΓ _ (List.mem_cons_of_mem _ m)))
      · exact ⟨δ₁, hm₁, hs₁⟩
  | @allSharpR _ _ _ t φ _ _ _ ih =>
      intro ρ hΓ
      rcases bounded_all_or_exists_not (bitLen (evalTermPure ρ t)) ρ φ with hall | ⟨y, hyLe, hyNot⟩
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨δ, hδ, hsat⟩ := ih (consEnv y ρ) (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalTermPure (consEnv y ρ) (bitLenTerm (t.rename Fin.succ))
            rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ_consEnv']
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [sat_rename]; exact hΓ γ₀ hγ₀)
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact False.elim (hyNot hsat)
        · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
          rw [sat_rename] at hsat
          exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hsat⟩
  | @pind _ _ Δ' φ t _ _ _ _ ihBase ihStep =>
      intro ρ hΓ
      have hInd : ∀ n : Nat, Sat (consEnv n ρ) φ ∨ ∃ δ ∈ Δ', Sat ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                obtain ⟨δ, hδ, hsat⟩ := ihBase ρ hΓ
                rcases List.mem_cons.mp hδ with rfl | hm
                · rw [sat_subst, evalTermPure_substOne_consEnv'] at hsat
                  exact Or.inl hsat
                · exact Or.inr ⟨δ, hm, hsat⟩
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 :=
                  Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                rcases ih ((m + 1) / 2) hlt with hhalf | hside
                · obtain ⟨δ, hδ, hsat⟩ := ihStep (consEnv (m + 1) ρ) (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | m1
                    · rw [sat_subst, evalTermPure_substZeroInPlace_consEnv']
                      exact hhalf
                    · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
                      rw [sat_rename]; exact hΓ γ₀ hγ₀)
                  rcases List.mem_cons.mp hδ with rfl | m1
                  · exact Or.inl hsat
                  · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
                    rw [sat_rename] at hsat
                    exact Or.inr ⟨δ₀, hδ₀, hsat⟩
                · exact Or.inr hside
      rcases hInd (evalTermPure ρ t) with hsat | ⟨δ, hδ, hsat⟩
      · refine ⟨φ.subst (substOne t), List.mem_cons_self, ?_⟩
        rw [sat_subst, evalTermPure_substOne_consEnv']; exact hsat
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- **Standard-Model Soundness of `T12Proof`:**
Obtained directly by composing Buss's `T¹₂ ⊆ S²₂` embedding (`t12_embeds_into_s22`) with
`s22_sound`. -/
theorem t12_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : T12Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ :=
  s22_sound (t12_embeds_into_s22 π)

/-- **Choice-Free Parikh Bounding Theorem (`parikh_bounding_choiceFree`, `[propext, Quot.sound]`):**
From any unrestricted first-order derivation `FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]`,
extracts an explicit `PV₁` term `t` witnessing both syntactic bounded provability and standard-model
bounded satisfaction without `Classical.choice`. -/
theorem parikh_bounding_choiceFree {ctx : Nat} {φ : BussForm (ctx + 1)}
    (π : FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) :
    ∃ t : PV1Term false ctx,
      FullS12ProofAx ParikhBasicAx [] [.exB t φ] ∧
      ∀ ρ : Fin ctx → Nat, ∃ y : Nat, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ := by
  obtain ⟨t, dt⟩ := parikh_bounding_syntactic (isBounded_ofBussForm φ) π
  rw [toBussForm_ofBussForm] at dt
  refine ⟨t, dt, fun ρ => ?_⟩
  obtain ⟨δ, hδ, hsat⟩ :=
    fullS12_sound_choiceFree parikhBasicAxSpec parikhBasicAx_sound dt ρ (fun _ h => nomatch h)
  rw [List.mem_singleton.mp hδ] at hsat
  exact hsat

private theorem foForm_rename_comp' {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃)
    (φ : FOForm c₁) : (φ.rename r₁).rename r₂ = φ.rename (fun i => r₂ (r₁ i)) := by
  rw [← foForm_subst_of_rename, foForm_subst_rename, ← foForm_subst_of_rename]

private theorem foForm_rename_substOne' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (u : PV1Term false c₁) (φ : FOForm (c₁ + 1)) :
    (φ.subst (substOne u)).rename r = (φ.rename (liftRen r)).subst (substOne (u.rename r)) := by
  rw [← foForm_subst_of_rename, foForm_subst_substOne, ← foForm_subst_of_rename]
  have hlift : liftSubst (b := false) (fun i => .var (r i)) = fun i => .var (liftRen r i) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [hlift, pv1Term_subst_of_rename]

private theorem foForm_map_rename_succ' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (l : List (FOForm c₁)) :
    l.map (FOForm.rename (liftRen r) ∘ FOForm.rename Fin.succ) =
      (l.map (FOForm.rename r)).map (FOForm.rename Fin.succ) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro ψ _
  simp only [Function.comp_apply, foForm_rename_comp']
  rfl

private theorem foS12_rename {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) {Γ Δ : List (FOForm c₁)}
    (π : FOS12Proof Ax Γ Δ) :
    FOS12Proof Ax (Γ.map (·.rename r)) (Δ.map (·.rename r)) := by
  induction π generalizing c₂ with
  | ax h1 h2 => exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | @basicAx _ _ Δ' φ hax hm =>
      have hsub : Ax c₂ (φ.rename r) := by
        rw [← bussForm_subst_of_rename]
        exact hAx.subst (fun i => .var (r i)) hax
      have hm' : ofBussForm (φ.rename r) ∈ Δ'.map (·.rename r) := by
        rw [ofBussForm_rename]
        exact List.mem_map_of_mem hm
      exact .basicAx hsub hm'
  | botL h => exact .botL (List.mem_map_of_mem h)
  | topR h => exact .topR (List.mem_map_of_mem h)
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun x hx => by obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hΓ γ hγ))
        (fun x hx => by obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hΔ δ hδ))
        (ih r)
  | eqRefl t h => exact .eqRefl (t.rename r) (List.mem_map_of_mem h)
  | eqSubst t₁ t₂ φ hφ =>
      simp only [List.map_cons, FOForm.rename, foForm_rename_substOne']
      exact .eqSubst (t₁.rename r) (t₂.rename r) (φ.rename (liftRen r)) (by rwa [isFOSigma1b_rename])
  | negL _ ih => exact .negL (ih r)
  | negR _ ih => exact .negR (ih r)
  | conjL _ ih => exact .conjL (ih r)
  | conjR _ _ ih1 ih2 => exact .conjR (ih1 r) (ih2 r)
  | disjL _ _ ih1 ih2 => exact .disjL (ih1 r) (ih2 r)
  | disjR _ ih => exact .disjR (ih r)
  | implL _ _ ih1 ih2 => exact .implL (ih1 r) (ih2 r)
  | implR _ ih => exact .implR (ih r)
  | cut A _ _ ih1 ih2 => exact .cut (A.rename r) (ih1 r) (ih2 r)
  | @exBL _ _ _ t _ _ ih =>
      have hstep := ih (liftRen r)
      have hrenT : (t.rename Fin.succ).rename (liftRen r) = (t.rename r).rename Fin.succ := by
        rw [pv1Term_rename_comp, pv1Term_rename_comp]; rfl
      simp only [List.map_cons, FOForm.rename] at hstep ⊢
      rw [hrenT, List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at hstep
      exact .exBL hstep
  | @exBR _ _ _ _ φ u _ _ ih1 ih2 =>
      have h2 := ih2 r
      simp only [List.map_cons, foForm_rename_substOne'] at h2
      exact .exBR (u.rename r) (ih1 r) h2
  | @allBL _ _ _ _ φ u _ _ ih1 ih2 =>
      have h2 := ih2 r
      simp only [List.map_cons, foForm_rename_substOne'] at h2
      exact .allBL (u.rename r) (ih1 r) h2
  | @allBR _ _ _ t _ _ ih =>
      have hstep := ih (liftRen r)
      have hrenT : (t.rename Fin.succ).rename (liftRen r) = (t.rename r).rename Fin.succ := by
        rw [pv1Term_rename_comp, pv1Term_rename_comp]; rfl
      simp only [List.map_cons, FOForm.rename] at hstep ⊢
      rw [hrenT, List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at hstep
      exact .allBR hstep
  | @exSharpL _ _ _ t _ _ ih =>
      have hstep := ih (liftRen r)
      have hrenT : (t.rename Fin.succ).rename (liftRen r) = (t.rename r).rename Fin.succ := by
        rw [pv1Term_rename_comp, pv1Term_rename_comp]; rfl
      simp only [List.map_cons, FOForm.rename, bitLenTerm_rename] at hstep ⊢
      rw [hrenT, List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at hstep
      exact .exSharpL hstep
  | @exSharpR _ _ _ _ φ u _ _ ih1 ih2 =>
      have h1 := ih1 r
      have h2 := ih2 r
      simp only [List.map_cons, FOForm.rename, bitLenTerm_rename, foForm_rename_substOne'] at h1 h2
      exact .exSharpR (u.rename r) h1 h2
  | @allSharpL _ _ _ _ φ u _ _ ih1 ih2 =>
      have h1 := ih1 r
      have h2 := ih2 r
      simp only [List.map_cons, FOForm.rename, bitLenTerm_rename, foForm_rename_substOne'] at h1 h2
      exact .allSharpL (u.rename r) h1 h2
  | @allSharpR _ _ _ t _ _ ih =>
      have hstep := ih (liftRen r)
      have hrenT : (t.rename Fin.succ).rename (liftRen r) = (t.rename r).rename Fin.succ := by
        rw [pv1Term_rename_comp, pv1Term_rename_comp]; rfl
      simp only [List.map_cons, FOForm.rename, bitLenTerm_rename] at hstep ⊢
      rw [hrenT, List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at hstep
      exact .allSharpR hstep
  | exUL _ ih =>
      have hstep := ih (liftRen r)
      simp only [List.map_cons, FOForm.rename] at hstep ⊢
      rw [List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at hstep
      exact .exUL hstep
  | @exUR _ _ _ φ u _ ih =>
      have h1 := ih r
      simp only [List.map_cons, foForm_rename_substOne'] at h1
      exact .exUR (u.rename r) h1
  | @allUL _ _ _ φ u _ ih =>
      have h1 := ih r
      simp only [List.map_cons, foForm_rename_substOne'] at h1
      exact .allUL (u.rename r) h1
  | allUR _ ih =>
      have hstep := ih (liftRen r)
      simp only [List.map_cons, FOForm.rename] at hstep ⊢
      rw [List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at hstep
      exact .allUR hstep
  | pind φ t hφ _ _ ih1 ih2 =>
      have hzero : (φ.subst (substOne zeroTerm)).rename r =
          (φ.rename (liftRen r)).subst (substOne zeroTerm) := by
        simpa only [← pv1Term_subst_of_rename, zeroTerm_subst] using
          foForm_rename_substOne' r zeroTerm φ
      have hhalf : (φ.subst (substZeroInPlace (halfTerm (.var 0)))).rename (liftRen r) =
          (φ.rename (liftRen r)).subst (substZeroInPlace (halfTerm (.var 0))) := by
        rw [← foForm_subst_of_rename, foForm_subst_comp, foForm_subst_rename]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have h1 := ih1 r
      have h2 := ih2 (liftRen r)
      simp only [List.map_cons, hzero, hhalf] at h1 h2
      rw [List.map_map, List.map_map, foForm_map_rename_succ', foForm_map_rename_succ'] at h2
      simp only [List.map_cons, foForm_rename_substOne']
      exact .pind (φ.rename (liftRen r)) (t.rename r) (by rwa [isFOSigma1b_rename]) h1 h2

/-- Eliminating a closed universal quantifier `∀x, ψ(x)` in `FOS12Proof` to obtain the open sequent
`⊢ ψ(x)` in context `1`. -/
theorem foS12_allU_elim {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {ψ : FOForm 1} (π : FOS12Proof Ax [] [.allU ψ]) :
    FOS12Proof Ax [] [ψ] := by
  let r0 : Fin 0 → Fin 1 := Fin.elim0
  have h1 : FOS12Proof Ax [] [(FOForm.allU ψ).rename r0] := by
    simpa only [List.map_nil, List.map_cons] using foS12_rename hAx r0 π
  have hren : (ψ.rename (liftRen r0)).subst (substOne (.var 0)) = ψ := by
    rw [foForm_subst_rename]
    have hid : (fun i : Fin 1 => substOne (b := false) (.var 0) (liftRen r0 i)) = PV1Term.var := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [hid, foForm_subst_var]
  have h2 : FOS12Proof Ax [(FOForm.allU ψ).rename r0] [ψ] := by
    simp only [FOForm.rename]
    refine .allUL (.var 0) ?_
    rw [hren]
    exact .ax List.mem_cons_self List.mem_cons_self
  exact .cut ((FOForm.allU ψ).rename r0)
    (.weaken (fun _ h => h) (fun δ hδ => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hδ))) h1) h2

/-- **Choice-Free `FOS12` / `S¹₂` Super-Quasi-Polynomial Growth Unprovability (`[propext, Quot.sound]`):**
Purely choice-free core of `s12_cannot_prove_superpoly_growth` covering `FOS12Proof` (over both
`ParikhBasicAx` and `BussBasicAx`, open and closed), `FullS12Proof`, `S12Proof`, `IS12Proof`, and
`FullIS12Proof`. -/
theorem foS12_cannot_prove_superpoly_growth (g : Nat → Nat)
    (hg : ∀ c k : Nat, ∃ x : Nat, 2 ^ (c * (bitLen x + 2) ^ k) < g x)
    (φ : BussForm 2)
    (hspec : ∀ x y : Nat, Sat (consEnv y (fun _ : Fin 1 => x)) φ → g x ≤ y) :
    IsEmpty (FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm φ))]) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullS12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (S12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (IS12Proof [] (.exB t φ))) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullIS12Proof [] (.exB t φ))) := by
  have noTermBound : ∀ t : PV1Term false 1,
      ¬ (∀ x : Nat, ∃ y : Nat, y ≤ evalTermPure (fun _ => x) t ∧
          Sat (consEnv y (fun _ : Fin 1 => x)) φ) := by
    intro t hall
    obtain ⟨c, k, ht⟩ := pv1Term_growth_bound t
    obtain ⟨x, hx⟩ := hg c k
    obtain ⟨y, hyLe, hySat⟩ := hall x
    have hgx : g x ≤ y := hspec x y hySat
    have htx : evalTermPure (fun _ => x) t ≤ 2 ^ (c * (bitLen x + 2) ^ k) := ht x
    omega
  have hParikh : IsEmpty (FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) :=
    ⟨fun π => by
      obtain ⟨t, _, hsem⟩ := parikh_bounding_choiceFree π
      exact noTermBound t (fun x => hsem (fun _ => x))⟩
  have hBuss : IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) :=
    ⟨fun π => hParikh.false (foS12_basic_to_parikh π)⟩
  have hClosed : IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm φ))]) :=
    ⟨fun π => hBuss.false (foS12_allU_elim bussBasicAxSpec π)⟩
  have hFullS12 : ∀ t : PV1Term false 1, IsEmpty (FullS12Proof [] [.exB t φ]) := fun t =>
    ⟨fun π => noTermBound t (fun x => by
      obtain ⟨δ, hδ, hsat⟩ :=
        fullS12_sound_choiceFree bussBasicAxSpec bussBasicAx_sound π (fun _ => x) (fun _ h => nomatch h)
      rw [List.mem_singleton.mp hδ] at hsat
      exact hsat)⟩
  have hS12 : ∀ t : PV1Term false 1, IsEmpty (S12Proof [] [.exB t φ]) := fun t =>
    ⟨fun π => (hFullS12 t).false (s12_to_fullS12 π)⟩
  have hIS12 : ∀ t : PV1Term false 1, IsEmpty (IS12Proof [] (.exB t φ)) := fun t =>
    ⟨fun π => (hS12 t).false (is12_to_s12 π)⟩
  have hFullIS12 : ∀ t : PV1Term false 1, IsEmpty (FullIS12Proof [] (.exB t φ)) := fun t =>
    ⟨fun π => (hFullS12 t).false (fullIS12_to_fullS12 π)⟩
  exact ⟨hParikh, hBuss, hClosed, hFullS12, hS12, hIS12, hFullIS12⟩

/-- **Super-Quasi-Polynomial Growth Unprovability (`s12_cannot_prove_superpoly_growth`):**
Extends `foS12_cannot_prove_superpoly_growth` to include `T12Proof` and `S22Proof` for any growth
function `g : Nat → Nat` beating all quasi-polynomial smash bounds. -/
theorem s12_cannot_prove_superpoly_growth (g : Nat → Nat)
    (hg : ∀ c k : Nat, ∃ x : Nat, 2 ^ (c * (bitLen x + 2) ^ k) < g x)
    (φ : BussForm 2)
    (hspec : ∀ x y : Nat, Sat (consEnv y (fun _ : Fin 1 => x)) φ → g x ≤ y) :
    IsEmpty (FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm φ))]) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullS12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (S12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (IS12Proof [] (.exB t φ))) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullIS12Proof [] (.exB t φ))) ∧
    (∀ t : PV1Term false 1, IsEmpty (T12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (S22Proof [] [.exB t φ])) := by
  have hcore := foS12_cannot_prove_superpoly_growth g hg φ hspec
  have hS22 : ∀ t : PV1Term false 1, IsEmpty (S22Proof [] [.exB t φ]) := fun t =>
    ⟨fun π => by
      obtain ⟨c, k, ht⟩ := pv1Term_growth_bound t
      obtain ⟨x, hx⟩ := hg c k
      obtain ⟨δ, hδ, hsat⟩ := s22_sound π (fun _ => x) (fun _ h => nomatch h)
      rw [List.mem_singleton.mp hδ] at hsat
      obtain ⟨y, hyLe, hySat⟩ := hsat
      have hgx : g x ≤ y := hspec x y hySat
      have htx : evalTermPure (fun _ => x) t ≤ 2 ^ (c * (bitLen x + 2) ^ k) := ht x
      omega⟩
  have hT12 : ∀ t : PV1Term false 1, IsEmpty (T12Proof [] [.exB t φ]) := fun t =>
    ⟨fun π => (hS22 t).false (t12_embeds_into_s22 π)⟩
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
    hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2, hT12, hS22⟩

/-- **Choice-Free Wilkie–Paris Unprovability of Exponentiation for `FOS12` / `S¹₂` / `IS¹₂`
(`[propext, Quot.sound]`):**
For any bounded formula `φ : BussForm 2` whose satisfaction implies `2 ^ x ≤ y`, none of `FOS12`,
`FullS12`, `S¹₂`, `IS¹₂`, `FullIS12`, nor any `PV₁` function can prove or witness `∀x ∃y, φ(y, x)`. -/
theorem foS12_cannot_prove_exp_total (φ : BussForm 2)
    (hspec : ∀ x y : Nat, Sat (consEnv y (fun _ : Fin 1 => x)) φ → 2 ^ x ≤ y) :
    IsEmpty (FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm φ))]) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullS12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (S12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (IS12Proof [] (.exB t φ))) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullIS12Proof [] (.exB t φ))) ∧
    (∀ f : PV1Func false 1, ¬ (∀ x : Nat, 2 ^ x ≤ evalPV1Pure f (fun _ => x))) := by
  have hg : ∀ c k : Nat, ∃ x : Nat, 2 ^ (c * (bitLen x + 2) ^ k) < 2 ^ x := fun c k => by
    obtain ⟨x₀, hx₀⟩ := two_pow_eventually_beats_smash_poly c k
    exact ⟨x₀, hx₀ x₀ (Nat.le_refl x₀)⟩
  have hmain := foS12_cannot_prove_superpoly_growth (fun x => 2 ^ x) hg φ hspec
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2, ?_⟩
  intro f hf
  obtain ⟨c, k, hfb⟩ := pv1Func_growth_bound f
  obtain ⟨x, hx⟩ := hg c k
  have h1 := hf x
  have h2 := hfb x
  omega

/-- **Theorem 1 — Wilkie–Paris (1987) / Parikh (1971) Unprovability of Exponentiation
(`fullS12_cannot_prove_exp_total`, `[propext, Quot.sound]`):**
For ANY bounded formula `φ : BussForm 2` whose standard-model satisfaction implies `2 ^ x ≤ y`,
none of `FOS12Proof` (open or closed), `FullS12Proof`, `S12Proof`, `IS12Proof`, `FullIS12Proof`,
`T12Proof`, `S22Proof`, nor any pure `PV₁` function can prove or witness `∀x ∃y, φ(y, x)`. -/
theorem fullS12_cannot_prove_exp_total (φ : BussForm 2)
    (hspec : ∀ x y : Nat, Sat (consEnv y (fun _ : Fin 1 => x)) φ → 2 ^ x ≤ y) :
    IsEmpty (FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φ)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm φ))]) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullS12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (S12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (IS12Proof [] (.exB t φ))) ∧
    (∀ t : PV1Term false 1, IsEmpty (FullIS12Proof [] (.exB t φ))) ∧
    (∀ t : PV1Term false 1, IsEmpty (T12Proof [] [.exB t φ])) ∧
    (∀ t : PV1Term false 1, IsEmpty (S22Proof [] [.exB t φ])) ∧
    (∀ f : PV1Func false 1, ¬ (∀ x : Nat, 2 ^ x ≤ evalPV1Pure f (fun _ => x))) := by
  have hg : ∀ c k : Nat, ∃ x : Nat, 2 ^ (c * (bitLen x + 2) ^ k) < 2 ^ x := fun c k => by
    obtain ⟨x₀, hx₀⟩ := two_pow_eventually_beats_smash_poly c k
    exact ⟨x₀, hx₀ x₀ (Nat.le_refl x₀)⟩
  have hmain := s12_cannot_prove_superpoly_growth (fun x => 2 ^ x) hg φ hspec
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2, ?_⟩
  intro f hf
  obtain ⟨c, k, hfb⟩ := pv1Func_growth_bound f
  obtain ⟨x, hx⟩ := hg c k
  have h1 := hf x
  have h2 := hfb x
  omega

/-- Concrete Wilkie–Paris unprovability of the explicit `Σ₀ᵇ` exponential lower-bound specification
`expLowerSpec` (`∀x ∃y, x + 1 ≤ |y|`, equivalent to `∀x ∃y, 2 ^ x ≤ y`). -/
theorem s12_cannot_prove_expLowerSpec :
    IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm expLowerSpec))]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm expLowerSpec)]) ∧
    (∀ t : PV1Term false 1, IsEmpty (S22Proof [] [.exB t expLowerSpec])) := by
  have h := fullS12_cannot_prove_exp_total expLowerSpec (fun x y hsat => (sat_expLowerSpec_iff x y).mp hsat)
  exact ⟨h.2.2.1, h.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- Concrete Wilkie–Paris unprovability of the explicit `Σ₀ᵇ` exponential graph specification
`expGraphSpec` (`∀x ∃y, |y| = x + 1 ∧ |y - 1| = x`, equivalent to `∀x ∃y, y = 2 ^ x`). -/
theorem s12_cannot_prove_expGraphSpec :
    IsEmpty (FOS12Proof BussBasicAx [] [.allU (.exU (ofBussForm expGraphSpec))]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm expGraphSpec)]) ∧
    (∀ t : PV1Term false 1, IsEmpty (S22Proof [] [.exB t expGraphSpec])) := by
  have h := fullS12_cannot_prove_exp_total expGraphSpec (fun x y hsat =>
    Nat.le_of_eq ((sat_expGraphSpec_iff x y).mp hsat).symm)
  exact ⟨h.2.2.1, h.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- Factorial function `x!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Exponential tower function `tower 0 = 1`, `tower (n + 1) = 2 ^ tower n`. -/
def natTower : Nat → Nat
  | 0 => 1
  | n + 1 => 2 ^ natTower n

/-- For all `x ≥ 4`, `2 ^ x ≤ x!`. -/
theorem two_pow_le_natFact {x : Nat} (hx : 4 ≤ x) : 2 ^ x ≤ natFact x := by
  induction x with
  | zero => omega
  | succ k ih =>
      rcases Nat.lt_or_ge k 4 with hlt | hge
      · have hk : k = 3 := by omega
        subst hk; decide
      · have h1 := ih hge
        have h2 : 2 ≤ k + 1 := by omega
        rw [natFact, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        exact Nat.mul_le_mul h2 h1

/-- For all `x : Nat`, `2 ^ x ≤ natTower x`. -/
theorem two_pow_le_natTower : ∀ x : Nat, 2 ^ x ≤ natTower x
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have ih := two_pow_le_natTower n
      have hn : n < 2 ^ n := lt_two_pow_self' n
      rw [natTower]
      exact Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_trans (Nat.succ_le_of_lt hn) ih)

/-- Super-exponential hierarchy corollary (`[propext, Quot.sound]`): `FOS12` / `S¹₂` cannot prove
totality of factorial `∀x ∃y, x! ≤ y` or of the exponential tower `∀x ∃y, tower(x) ≤ y`. -/
theorem s12_cannot_prove_factorial_or_tower
    (φFact φTower : BussForm 2)
    (hFact : ∀ x y : Nat, Sat (consEnv y (fun _ : Fin 1 => x)) φFact → natFact x ≤ y)
    (hTower : ∀ x y : Nat, Sat (consEnv y (fun _ : Fin 1 => x)) φTower → natTower x ≤ y) :
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φFact)]) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [.exU (ofBussForm φTower)]) := by
  have hgFact : ∀ c k : Nat, ∃ x : Nat, 2 ^ (c * (bitLen x + 2) ^ k) < natFact x := fun c k => by
    obtain ⟨x₀, hx₀⟩ := two_pow_eventually_beats_smash_poly c k
    let x := Nat.max x₀ 4
    exact ⟨x, Nat.lt_of_lt_of_le (hx₀ x (Nat.le_max_left _ _))
      (two_pow_le_natFact (Nat.le_max_right _ _))⟩
  have hgTower : ∀ c k : Nat, ∃ x : Nat, 2 ^ (c * (bitLen x + 2) ^ k) < natTower x := fun c k => by
    obtain ⟨x₀, hx₀⟩ := two_pow_eventually_beats_smash_poly c k
    exact ⟨x₀, Nat.lt_of_lt_of_le (hx₀ x₀ (Nat.le_refl x₀)) (two_pow_le_natTower x₀)⟩
  exact ⟨(foS12_cannot_prove_superpoly_growth natFact hgFact φFact hFact).2.1,
         (foS12_cannot_prove_superpoly_growth natTower hgTower φTower hTower).2.1⟩

/-! ## Section 3: Strict Separation `S¹₂ ⊊ S¹₂ + Exp` (`S12PlusExpProof`) -/

/-- First-order arithmetic terms extending pure `PV₁` terms with an explicit unary exponentiation
function symbol `exp(t) = 2 ^ t`. -/
inductive ExpTerm (ctx : Nat) : Type
  | var (i : Fin ctx) : ExpTerm ctx
  | app {k : Nat} (f : PV1Func false k) (args : Fin k → ExpTerm ctx) : ExpTerm ctx
  | exp (t : ExpTerm ctx) : ExpTerm ctx

/-- Embed any pure `PV₁` term `PV1Term false ctx` into `ExpTerm ctx`. -/
def ExpTerm.ofPV1 {ctx : Nat} : PV1Term false ctx → ExpTerm ctx
  | .var i => .var i
  | .app f args => .app f (fun j => ExpTerm.ofPV1 (args j))

/-- Rename free variables in an `ExpTerm`. -/
def ExpTerm.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : ExpTerm c₁ → ExpTerm c₂
  | .var i => .var (r i)
  | .app f args => .app f (fun j => (args j).rename r)
  | .exp t => .exp (t.rename r)

/-- Lift a simultaneous `ExpTerm` substitution under one binder. -/
def liftExpSubst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) : Fin (c₁ + 1) → ExpTerm (c₂ + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- Single-variable `ExpTerm` substitution sending variable `0` to `u` and shifting others down. -/
def substOneExp {ctx : Nat} (u : ExpTerm ctx) : Fin (ctx + 1) → ExpTerm ctx :=
  Fin.cases u ExpTerm.var

/-- Replace variable `0` by `u` in place inside `ExpTerm (ctx + 1)`. -/
def substZeroExp {ctx : Nat} (u : ExpTerm (ctx + 1)) : Fin (ctx + 1) → ExpTerm (ctx + 1) :=
  Fin.cases u (fun i => .var i.succ)

/-- Simultaneous substitution on `ExpTerm`. -/
def ExpTerm.subst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) : ExpTerm c₁ → ExpTerm c₂
  | .var i => σ i
  | .app f args => .app f (fun j => (args j).subst σ)
  | .exp t => .exp (t.subst σ)

/-- Standard-model evaluation of an `ExpTerm` in `Nat` with `exp t ↦ 2 ^ eval t`. -/
def evalExpTerm {ctx : Nat} (ρ : Fin ctx → Nat) : ExpTerm ctx → Nat
  | .var i => ρ i
  | .app f args => evalPV1Pure f (fun j => evalExpTerm ρ (args j))
  | .exp t => 2 ^ evalExpTerm ρ t

/-- Constant `0` in `ExpTerm`. -/
def zeroExpTerm {ctx : Nat} : ExpTerm ctx := ExpTerm.ofPV1 zeroTerm

/-- Constant `1` in `ExpTerm`. -/
def oneExpTerm {ctx : Nat} : ExpTerm ctx := ExpTerm.ofPV1 oneTerm

/-- Doubling term `s0(t) = 2 * t` in `ExpTerm`. -/
def s0ExpTerm {ctx : Nat} (t : ExpTerm ctx) : ExpTerm ctx := .app .s0 (fun _ => t)

/-- Halving term `half(t) = t / 2` in `ExpTerm`. -/
def halfExpTerm {ctx : Nat} (t : ExpTerm ctx) : ExpTerm ctx := .app .half (fun _ => t)

/-- Successor term `succ(t) = t + 1` in `ExpTerm`. -/
def succExpTerm {ctx : Nat} (t : ExpTerm ctx) : ExpTerm ctx := .app succFunc (fun _ => t)

/-- Predecessor term `pred(t) = t - 1` in `ExpTerm`. -/
def predExpTerm {ctx : Nat} (t : ExpTerm ctx) : ExpTerm ctx := .app predFunc (fun _ => t)

/-- Bit-length term `bitLen(t)` in `ExpTerm`. -/
def bitLenExpTerm {ctx : Nat} (t : ExpTerm ctx) : ExpTerm ctx := .app bitLenFunc (fun _ => t)

/-- Embedding `PV1Term false` into `ExpTerm` preserves standard-model evaluation. -/
theorem evalExpTerm_ofPV1 {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx, evalExpTerm ρ (ExpTerm.ofPV1 t) = evalTermPure ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [ExpTerm.ofPV1, evalExpTerm, evalTermPure, evalTerm, evalPV1Pure]
      congr 1; funext j; exact evalExpTerm_ofPV1 ρ (args j)

/-- `ExpTerm.ofPV1` commutes with variable renaming. -/
theorem expTerm_ofPV1_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ t : PV1Term false c₁, ExpTerm.ofPV1 (t.rename r) = (ExpTerm.ofPV1 t).rename r
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, ExpTerm.ofPV1, ExpTerm.rename]
      congr 1; funext j; exact expTerm_ofPV1_rename r (args j)

/-- `ExpTerm.ofPV1` commutes with simultaneous term substitution. -/
theorem expTerm_ofPV1_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    ∀ t : PV1Term false c₁,
      ExpTerm.ofPV1 (t.subst σ) = (ExpTerm.ofPV1 t).subst (fun i => ExpTerm.ofPV1 (σ i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, ExpTerm.ofPV1, ExpTerm.subst]
      congr 1; funext j; exact expTerm_ofPV1_subst σ (args j)

/-- `evalExpTerm` commutes with variable renaming. -/
theorem evalExpTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) :
    ∀ t : ExpTerm c₁, evalExpTerm ρ (t.rename r) = evalExpTerm (fun i => ρ (r i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [ExpTerm.rename, evalExpTerm]
      congr 1; funext j; exact evalExpTerm_rename r ρ (args j)
  | .exp t => by
      simp only [ExpTerm.rename, evalExpTerm, evalExpTerm_rename r ρ t]

/-- `evalExpTerm` commutes with simultaneous term substitution. -/
theorem evalExpTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) (ρ : Fin c₂ → Nat) :
    ∀ t : ExpTerm c₁, evalExpTerm ρ (t.subst σ) = evalExpTerm (fun i => evalExpTerm ρ (σ i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [ExpTerm.subst, evalExpTerm]
      congr 1; funext j; exact evalExpTerm_subst σ ρ (args j)
  | .exp t => by
      simp only [ExpTerm.subst, evalExpTerm, evalExpTerm_subst σ ρ t]

/-- First-order bounded/unbounded formulas over `ExpTerm` (the language `L_BA(exp)`). -/
inductive ExpForm : Nat → Type
  | bot {ctx : Nat} : ExpForm ctx
  | top {ctx : Nat} : ExpForm ctx
  | eq {ctx : Nat} (t₁ t₂ : ExpTerm ctx) : ExpForm ctx
  | le {ctx : Nat} (t₁ t₂ : ExpTerm ctx) : ExpForm ctx
  | neg {ctx : Nat} (φ : ExpForm ctx) : ExpForm ctx
  | conj {ctx : Nat} (φ ψ : ExpForm ctx) : ExpForm ctx
  | disj {ctx : Nat} (φ ψ : ExpForm ctx) : ExpForm ctx
  | impl {ctx : Nat} (φ ψ : ExpForm ctx) : ExpForm ctx
  | exB {ctx : Nat} (t : ExpTerm ctx) (φ : ExpForm (ctx + 1)) : ExpForm ctx
  | allB {ctx : Nat} (t : ExpTerm ctx) (φ : ExpForm (ctx + 1)) : ExpForm ctx
  | exSharp {ctx : Nat} (t : ExpTerm ctx) (φ : ExpForm (ctx + 1)) : ExpForm ctx
  | allSharp {ctx : Nat} (t : ExpTerm ctx) (φ : ExpForm (ctx + 1)) : ExpForm ctx
  | exU {ctx : Nat} (φ : ExpForm (ctx + 1)) : ExpForm ctx
  | allU {ctx : Nat} (φ : ExpForm (ctx + 1)) : ExpForm ctx

/-- Embed every `L_BA` first-order formula `FOForm ctx` into `ExpForm ctx`. -/
def ofFOForm {ctx : Nat} : FOForm ctx → ExpForm ctx
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (ExpTerm.ofPV1 t₁) (ExpTerm.ofPV1 t₂)
  | .le t₁ t₂ => .le (ExpTerm.ofPV1 t₁) (ExpTerm.ofPV1 t₂)
  | .neg φ => .neg (ofFOForm φ)
  | .conj φ ψ => .conj (ofFOForm φ) (ofFOForm ψ)
  | .disj φ ψ => .disj (ofFOForm φ) (ofFOForm ψ)
  | .impl φ ψ => .impl (ofFOForm φ) (ofFOForm ψ)
  | .exB t φ => .exB (ExpTerm.ofPV1 t) (ofFOForm φ)
  | .allB t φ => .allB (ExpTerm.ofPV1 t) (ofFOForm φ)
  | .exSharp t φ => .exSharp (ExpTerm.ofPV1 t) (ofFOForm φ)
  | .allSharp t φ => .allSharp (ExpTerm.ofPV1 t) (ofFOForm φ)
  | .exU φ => .exU (ofFOForm φ)
  | .allU φ => .allU (ofFOForm φ)

/-- Rename free variables in an `ExpForm`. -/
def ExpForm.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : ExpForm c₁ → ExpForm c₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .exB t φ => .exB (t.rename r) (φ.rename (liftRen r))
  | .allB t φ => .allB (t.rename r) (φ.rename (liftRen r))
  | .exSharp t φ => .exSharp (t.rename r) (φ.rename (liftRen r))
  | .allSharp t φ => .allSharp (t.rename r) (φ.rename (liftRen r))
  | .exU φ => .exU (φ.rename (liftRen r))
  | .allU φ => .allU (φ.rename (liftRen r))

/-- Simultaneous term substitution on `ExpForm`. -/
def ExpForm.subst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) : ExpForm c₁ → ExpForm c₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .exB t φ => .exB (t.subst σ) (φ.subst (liftExpSubst σ))
  | .allB t φ => .allB (t.subst σ) (φ.subst (liftExpSubst σ))
  | .exSharp t φ => .exSharp (t.subst σ) (φ.subst (liftExpSubst σ))
  | .allSharp t φ => .allSharp (t.subst σ) (φ.subst (liftExpSubst σ))
  | .exU φ => .exU (φ.subst (liftExpSubst σ))
  | .allU φ => .allU (φ.subst (liftExpSubst σ))

/-- Standard-model satisfaction of an `ExpForm` in `Nat`. -/
def ExpSat : ∀ {ctx : Nat}, (Fin ctx → Nat) → ExpForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalExpTerm ρ t₁ = evalExpTerm ρ t₂
  | _, ρ, .le t₁ t₂ => evalExpTerm ρ t₁ ≤ evalExpTerm ρ t₂
  | _, ρ, .neg φ => ¬ ExpSat ρ φ
  | _, ρ, .conj φ ψ => ExpSat ρ φ ∧ ExpSat ρ ψ
  | _, ρ, .disj φ ψ => ExpSat ρ φ ∨ ExpSat ρ ψ
  | _, ρ, .impl φ ψ => ExpSat ρ φ → ExpSat ρ ψ
  | _, ρ, .exB t φ => ∃ y : Nat, y ≤ evalExpTerm ρ t ∧ ExpSat (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y : Nat, y ≤ evalExpTerm ρ t → ExpSat (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ∃ y : Nat, y ≤ bitLen (evalExpTerm ρ t) ∧ ExpSat (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y : Nat, y ≤ bitLen (evalExpTerm ρ t) → ExpSat (consEnv y ρ) φ
  | _, ρ, .exU φ => ∃ y : Nat, ExpSat (consEnv y ρ) φ
  | _, ρ, .allU φ => ∀ y : Nat, ExpSat (consEnv y ρ) φ

private theorem liftExpSubst_ofPV1 {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (fun i => ExpTerm.ofPV1 (liftSubst σ i)) = liftExpSubst (fun i => ExpTerm.ofPV1 (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => exact expTerm_ofPV1_rename Fin.succ (σ j)

/-- `ofFOForm` commutes with variable renaming. -/
theorem ofFOForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : FOForm c₁, ofFOForm (φ.rename r) = (ofFOForm φ).rename r
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [FOForm.rename, ofFOForm, ExpForm.rename, expTerm_ofPV1_rename]
  | .le t₁ t₂ => by simp only [FOForm.rename, ofFOForm, ExpForm.rename, expTerm_ofPV1_rename]
  | .neg φ => congrArg ExpForm.neg (ofFOForm_rename r φ)
  | .conj φ ψ => congrArg₂ ExpForm.conj (ofFOForm_rename r φ) (ofFOForm_rename r ψ)
  | .disj φ ψ => congrArg₂ ExpForm.disj (ofFOForm_rename r φ) (ofFOForm_rename r ψ)
  | .impl φ ψ => congrArg₂ ExpForm.impl (ofFOForm_rename r φ) (ofFOForm_rename r ψ)
  | .exB t φ => congrArg₂ ExpForm.exB (expTerm_ofPV1_rename r t) (ofFOForm_rename (liftRen r) φ)
  | .allB t φ => congrArg₂ ExpForm.allB (expTerm_ofPV1_rename r t) (ofFOForm_rename (liftRen r) φ)
  | .exSharp t φ => congrArg₂ ExpForm.exSharp (expTerm_ofPV1_rename r t) (ofFOForm_rename (liftRen r) φ)
  | .allSharp t φ => congrArg₂ ExpForm.allSharp (expTerm_ofPV1_rename r t) (ofFOForm_rename (liftRen r) φ)
  | .exU φ => congrArg ExpForm.exU (ofFOForm_rename (liftRen r) φ)
  | .allU φ => congrArg ExpForm.allU (ofFOForm_rename (liftRen r) φ)

/-- `ofFOForm` commutes with simultaneous term substitution. -/
theorem ofFOForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    ∀ φ : FOForm c₁, ofFOForm (φ.subst σ) = (ofFOForm φ).subst (fun i => ExpTerm.ofPV1 (σ i))
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [FOForm.subst, ofFOForm, ExpForm.subst, expTerm_ofPV1_subst]
  | .le t₁ t₂ => by simp only [FOForm.subst, ofFOForm, ExpForm.subst, expTerm_ofPV1_subst]
  | .neg φ => congrArg ExpForm.neg (ofFOForm_subst σ φ)
  | .conj φ ψ => congrArg₂ ExpForm.conj (ofFOForm_subst σ φ) (ofFOForm_subst σ ψ)
  | .disj φ ψ => congrArg₂ ExpForm.disj (ofFOForm_subst σ φ) (ofFOForm_subst σ ψ)
  | .impl φ ψ => congrArg₂ ExpForm.impl (ofFOForm_subst σ φ) (ofFOForm_subst σ ψ)
  | .exB t φ => by
      simp only [FOForm.subst, ofFOForm, ExpForm.subst, expTerm_ofPV1_subst,
        ofFOForm_subst (liftSubst σ), liftExpSubst_ofPV1]
  | .allB t φ => by
      simp only [FOForm.subst, ofFOForm, ExpForm.subst, expTerm_ofPV1_subst,
        ofFOForm_subst (liftSubst σ), liftExpSubst_ofPV1]
  | .exSharp t φ => by
      simp only [FOForm.subst, ofFOForm, ExpForm.subst, expTerm_ofPV1_subst,
        ofFOForm_subst (liftSubst σ), liftExpSubst_ofPV1]
  | .allSharp t φ => by
      simp only [FOForm.subst, ofFOForm, ExpForm.subst, expTerm_ofPV1_subst,
        ofFOForm_subst (liftSubst σ), liftExpSubst_ofPV1]
  | .exU φ => by
      simp only [FOForm.subst, ofFOForm, ExpForm.subst, ofFOForm_subst (liftSubst σ),
        liftExpSubst_ofPV1]
  | .allU φ => by
      simp only [FOForm.subst, ofFOForm, ExpForm.subst, ofFOForm_subst (liftSubst σ),
        liftExpSubst_ofPV1]

private theorem consEnv_liftRenExp {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) (y : Nat) :
    (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem consEnv_liftExpSubst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) (ρ : Fin c₂ → Nat)
    (y : Nat) :
    (fun i => evalExpTerm (consEnv y ρ) (liftExpSubst σ i)) =
      consEnv y (fun i => evalExpTerm ρ (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalExpTerm_rename Fin.succ (consEnv y ρ) (σ j)

/-- `ExpSat` commutes with variable renaming. -/
theorem expSat_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) :
    ∀ φ : ExpForm c₁, ExpSat ρ (φ.rename r) ↔ ExpSat (fun i => ρ (r i)) φ
  | .bot | .top => Iff.rfl
  | .eq t₁ t₂ => by simp only [ExpForm.rename, ExpSat, evalExpTerm_rename]
  | .le t₁ t₂ => by simp only [ExpForm.rename, ExpSat, evalExpTerm_rename]
  | .neg φ => not_congr (expSat_rename r ρ φ)
  | .conj φ ψ => and_congr (expSat_rename r ρ φ) (expSat_rename r ρ ψ)
  | .disj φ ψ => or_congr (expSat_rename r ρ φ) (expSat_rename r ρ ψ)
  | .impl φ ψ => imp_congr (expSat_rename r ρ φ) (expSat_rename r ρ ψ)
  | .exB t φ => by
      simp only [ExpForm.rename, ExpSat, evalExpTerm_rename]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [expSat_rename, consEnv_liftRenExp])
  | .allB t φ => by
      simp only [ExpForm.rename, ExpSat, evalExpTerm_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSat_rename, consEnv_liftRenExp])
  | .exSharp t φ => by
      simp only [ExpForm.rename, ExpSat, evalExpTerm_rename]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [expSat_rename, consEnv_liftRenExp])
  | .allSharp t φ => by
      simp only [ExpForm.rename, ExpSat, evalExpTerm_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSat_rename, consEnv_liftRenExp])
  | .exU φ => by
      simp only [ExpForm.rename, ExpSat]
      exact exists_congr fun y => by rw [expSat_rename, consEnv_liftRenExp]
  | .allU φ => by
      simp only [ExpForm.rename, ExpSat]
      exact forall_congr' fun y => by rw [expSat_rename, consEnv_liftRenExp]

/-- `ExpSat` commutes with simultaneous term substitution. -/
theorem expSat_subst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) (ρ : Fin c₂ → Nat) :
    ∀ φ : ExpForm c₁, ExpSat ρ (φ.subst σ) ↔ ExpSat (fun i => evalExpTerm ρ (σ i)) φ
  | .bot | .top => Iff.rfl
  | .eq t₁ t₂ => by simp only [ExpForm.subst, ExpSat, evalExpTerm_subst]
  | .le t₁ t₂ => by simp only [ExpForm.subst, ExpSat, evalExpTerm_subst]
  | .neg φ => not_congr (expSat_subst σ ρ φ)
  | .conj φ ψ => and_congr (expSat_subst σ ρ φ) (expSat_subst σ ρ ψ)
  | .disj φ ψ => or_congr (expSat_subst σ ρ φ) (expSat_subst σ ρ ψ)
  | .impl φ ψ => imp_congr (expSat_subst σ ρ φ) (expSat_subst σ ρ ψ)
  | .exB t φ => by
      simp only [ExpForm.subst, ExpSat, evalExpTerm_subst]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [expSat_subst, consEnv_liftExpSubst])
  | .allB t φ => by
      simp only [ExpForm.subst, ExpSat, evalExpTerm_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSat_subst, consEnv_liftExpSubst])
  | .exSharp t φ => by
      simp only [ExpForm.subst, ExpSat, evalExpTerm_subst]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [expSat_subst, consEnv_liftExpSubst])
  | .allSharp t φ => by
      simp only [ExpForm.subst, ExpSat, evalExpTerm_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSat_subst, consEnv_liftExpSubst])
  | .exU φ => by
      simp only [ExpForm.subst, ExpSat]
      exact exists_congr fun y => by rw [expSat_subst, consEnv_liftExpSubst]
  | .allU φ => by
      simp only [ExpForm.subst, ExpSat]
      exact forall_congr' fun y => by rw [expSat_subst, consEnv_liftExpSubst]

/-- `ExpSat` agrees with `Sat` on every embedded `BussForm`. -/
theorem expSat_ofFOForm_ofBussForm {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : BussForm ctx, ExpSat ρ (ofFOForm (ofBussForm φ)) ↔ Sat ρ φ
  | .bot | .top => Iff.rfl
  | .eq t₁ t₂ => by simp only [ofBussForm, ofFOForm, ExpSat, Sat, evalExpTerm_ofPV1]
  | .le t₁ t₂ => by simp only [ofBussForm, ofFOForm, ExpSat, Sat, evalExpTerm_ofPV1]
  | .neg φ => not_congr (expSat_ofFOForm_ofBussForm ρ φ)
  | .conj φ ψ => and_congr (expSat_ofFOForm_ofBussForm ρ φ) (expSat_ofFOForm_ofBussForm ρ ψ)
  | .disj φ ψ => or_congr (expSat_ofFOForm_ofBussForm ρ φ) (expSat_ofFOForm_ofBussForm ρ ψ)
  | .impl φ ψ => imp_congr (expSat_ofFOForm_ofBussForm ρ φ) (expSat_ofFOForm_ofBussForm ρ ψ)
  | .exB t φ => by
      simp only [ofBussForm, ofFOForm, ExpSat, Sat, evalExpTerm_ofPV1]
      exact exists_congr fun y => and_congr Iff.rfl (expSat_ofFOForm_ofBussForm (consEnv y ρ) φ)
  | .allB t φ => by
      simp only [ofBussForm, ofFOForm, ExpSat, Sat, evalExpTerm_ofPV1]
      exact forall_congr' fun y => imp_congr Iff.rfl (expSat_ofFOForm_ofBussForm (consEnv y ρ) φ)
  | .exSharp t φ => by
      simp only [ofBussForm, ofFOForm, ExpSat, Sat, evalExpTerm_ofPV1]
      exact exists_congr fun y => and_congr Iff.rfl (expSat_ofFOForm_ofBussForm (consEnv y ρ) φ)
  | .allSharp t φ => by
      simp only [ofBussForm, ofFOForm, ExpSat, Sat, evalExpTerm_ofPV1]
      exact forall_congr' fun y => imp_congr Iff.rfl (expSat_ofFOForm_ofBussForm (consEnv y ρ) φ)

/-- Defining axioms for the exponentiation symbol `exp(t) = 2 ^ t`:
`exp(0) = 1`, `exp(t + 1) = 2 * exp(t)`, `|exp(t)| = t + 1`, and `|exp(t) - 1| = t`. -/
inductive ExpDefAx (ctx : Nat) : ExpForm ctx → Prop
  | expZero : ExpDefAx ctx (.eq (.exp zeroExpTerm) oneExpTerm)
  | expSucc (t : ExpTerm ctx) :
      ExpDefAx ctx (.eq (.exp (succExpTerm t)) (s0ExpTerm (.exp t)))
  | expBitLen (t : ExpTerm ctx) :
      ExpDefAx ctx (.eq (bitLenExpTerm (.exp t)) (succExpTerm t))
  | expPredBitLen (t : ExpTerm ctx) :
      ExpDefAx ctx (.eq (bitLenExpTerm (predExpTerm (.exp t))) t)

/-- Standard-model soundness of every `ExpDefAx` defining equation. -/
theorem expDefAx_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : ExpForm ctx} (h : ExpDefAx ctx φ) :
    ExpSat ρ φ := by
  cases h with
  | expZero => rfl
  | expSucc t =>
      change 2 ^ evalPV1Pure succFunc (fun _ => evalExpTerm ρ t) = 2 * 2 ^ evalExpTerm ρ t
      rw [evalPV1Pure_succFunc, Nat.pow_succ, Nat.mul_comm]
  | expBitLen t =>
      change evalPV1Pure bitLenFunc (fun _ => 2 ^ evalExpTerm ρ t) =
        evalPV1Pure succFunc (fun _ => evalExpTerm ρ t)
      rw [evalPV1Pure_bitLenFunc, evalPV1Pure_succFunc]
      exact bitLen_two_pow (evalExpTerm ρ t)
  | expPredBitLen t =>
      change evalPV1Pure bitLenFunc (fun _ => evalPV1Pure predFunc (fun _ => 2 ^ evalExpTerm ρ t)) =
        evalExpTerm ρ t
      rw [evalPV1Pure_bitLenFunc, evalPV1Pure_predFunc]
      exact bitLen_onesWord (evalExpTerm ρ t)

/-- First-order sequent calculus `S¹₂ + Exp` (`S12PlusExpProof`), extending `FOS12Proof BussBasicAx`
with the explicit exponentiation term constructor `exp` and its defining axioms `ExpDefAx`. -/
inductive S12PlusExpProof : ∀ {ctx : Nat}, List (ExpForm ctx) → List (ExpForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm ctx} :
      φ ∈ Γ → φ ∈ Δ → S12PlusExpProof Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → ofFOForm (ofBussForm φ) ∈ Δ → S12PlusExpProof Γ Δ
  | expAx {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm ctx} :
      ExpDefAx ctx φ → φ ∈ Δ → S12PlusExpProof Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} :
      .bot ∈ Γ → S12PlusExpProof Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} :
      .top ∈ Δ → S12PlusExpProof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (ExpForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      S12PlusExpProof Γ₁ Δ₁ → S12PlusExpProof Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (ExpForm ctx)} (t : ExpTerm ctx) :
      .eq t t ∈ Δ → S12PlusExpProof Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (ExpForm ctx)}
      (t₁ t₂ : ExpTerm ctx) (φ : ExpForm (ctx + 1)) :
      S12PlusExpProof (.eq t₁ t₂ :: φ.subst (substOneExp t₁) :: Γ) (φ.subst (substOneExp t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm ctx} :
      S12PlusExpProof Γ (φ :: Δ) → S12PlusExpProof (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm ctx} :
      S12PlusExpProof (φ :: Γ) Δ → S12PlusExpProof Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ ψ : ExpForm ctx} :
      S12PlusExpProof (φ :: ψ :: Γ) Δ → S12PlusExpProof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ ψ : ExpForm ctx} :
      S12PlusExpProof Γ (φ :: Δ) → S12PlusExpProof Γ (ψ :: Δ) →
      S12PlusExpProof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ ψ : ExpForm ctx} :
      S12PlusExpProof (φ :: Γ) Δ → S12PlusExpProof (ψ :: Γ) Δ →
      S12PlusExpProof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ ψ : ExpForm ctx} :
      S12PlusExpProof Γ (φ :: ψ :: Δ) → S12PlusExpProof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ ψ : ExpForm ctx} :
      S12PlusExpProof Γ (φ :: Δ) → S12PlusExpProof (ψ :: Γ) Δ →
      S12PlusExpProof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ ψ : ExpForm ctx} :
      S12PlusExpProof (φ :: Γ) (ψ :: Δ) → S12PlusExpProof Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (ExpForm ctx)} (A : ExpForm ctx) :
      S12PlusExpProof Γ (A :: Δ) → S12PlusExpProof (A :: Γ) Δ → S12PlusExpProof Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)} :
      S12PlusExpProof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)}
      (u : ExpTerm ctx) :
      S12PlusExpProof Γ (.le u t :: Δ) → S12PlusExpProof Γ (φ.subst (substOneExp u) :: Δ) →
      S12PlusExpProof Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)}
      (u : ExpTerm ctx) :
      S12PlusExpProof Γ (.le u t :: Δ) → S12PlusExpProof (φ.subst (substOneExp u) :: Γ) Δ →
      S12PlusExpProof (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)} :
      S12PlusExpProof (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)} :
      S12PlusExpProof
        (.le (.var 0) (bitLenExpTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)}
      (u : ExpTerm ctx) :
      S12PlusExpProof Γ (.le u (bitLenExpTerm t) :: Δ) →
      S12PlusExpProof Γ (φ.subst (substOneExp u) :: Δ) →
      S12PlusExpProof Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)}
      (u : ExpTerm ctx) :
      S12PlusExpProof Γ (.le u (bitLenExpTerm t) :: Δ) →
      S12PlusExpProof (φ.subst (substOneExp u) :: Γ) Δ →
      S12PlusExpProof (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {t : ExpTerm ctx} {φ : ExpForm (ctx + 1)} :
      S12PlusExpProof
        (.le (.var 0) (bitLenExpTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof Γ (.allSharp t φ :: Δ)
  | exUL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm (ctx + 1)} :
      S12PlusExpProof (φ :: Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof (.exU φ :: Γ) Δ
  | exUR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm (ctx + 1)} (u : ExpTerm ctx) :
      S12PlusExpProof Γ (φ.subst (substOneExp u) :: Δ) → S12PlusExpProof Γ (.exU φ :: Δ)
  | allUL {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm (ctx + 1)} (u : ExpTerm ctx) :
      S12PlusExpProof (φ.subst (substOneExp u) :: Γ) Δ → S12PlusExpProof (.allU φ :: Γ) Δ
  | allUR {ctx : Nat} {Γ Δ : List (ExpForm ctx)} {φ : ExpForm (ctx + 1)} :
      S12PlusExpProof (Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof Γ (.allU φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (ExpForm ctx)} (φ : ExpForm (ctx + 1)) (t : ExpTerm ctx) :
      S12PlusExpProof Γ (φ.subst (substOneExp zeroExpTerm) :: Δ) →
      S12PlusExpProof
        (φ.subst (substZeroExp (halfExpTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12PlusExpProof Γ (φ.subst (substOneExp t) :: Δ)

/-- Gödel–Gentzen double-negation-stable semantics `ExpSatDN` of `ExpForm` in `Nat`, enabling
100% choice-free soundness (`[propext, Quot.sound]`) for the full classical first-order calculus
`S12PlusExpProof` while agreeing identically with `ExpSat` on atomic formulas, falsum, and
universal closures. -/
def ExpSatDN : ∀ {ctx : Nat}, (Fin ctx → Nat) → ExpForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalExpTerm ρ t₁ = evalExpTerm ρ t₂
  | _, ρ, .le t₁ t₂ => evalExpTerm ρ t₁ ≤ evalExpTerm ρ t₂
  | _, ρ, .neg φ => ¬ ExpSatDN ρ φ
  | _, ρ, .conj φ ψ => ExpSatDN ρ φ ∧ ExpSatDN ρ ψ
  | _, ρ, .disj φ ψ => ¬ (¬ ExpSatDN ρ φ ∧ ¬ ExpSatDN ρ ψ)
  | _, ρ, .impl φ ψ => ExpSatDN ρ φ → ExpSatDN ρ ψ
  | _, ρ, .exB t φ => ¬ ∀ y : Nat, y ≤ evalExpTerm ρ t → ¬ ExpSatDN (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y : Nat, y ≤ evalExpTerm ρ t → ExpSatDN (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ¬ ∀ y : Nat, y ≤ bitLen (evalExpTerm ρ t) → ¬ ExpSatDN (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y : Nat, y ≤ bitLen (evalExpTerm ρ t) → ExpSatDN (consEnv y ρ) φ
  | _, ρ, .exU φ => ¬ ∀ y : Nat, ¬ ExpSatDN (consEnv y ρ) φ
  | _, ρ, .allU φ => ∀ y : Nat, ExpSatDN (consEnv y ρ) φ

/-- Every formula is constructively double-negation stable under `ExpSatDN` (`¬¬ P → P`),
requiring zero `Classical.choice`. -/
theorem expSatDN_dne {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : ExpForm ctx, ¬¬ ExpSatDN ρ φ → ExpSatDN ρ φ
  | .bot, h => h (fun f => f)
  | .top, _ => trivial
  | .eq t₁ t₂, h => Decidable.byContradiction (p := evalExpTerm ρ t₁ = evalExpTerm ρ t₂) h
  | .le t₁ t₂, h => Decidable.byContradiction (p := evalExpTerm ρ t₁ ≤ evalExpTerm ρ t₂) h
  | .neg _, h => fun hp => h (fun hn => hn hp)
  | .conj φ ψ, h =>
      ⟨expSatDN_dne ρ φ (fun hn => h (fun ⟨h1, _⟩ => hn h1)),
       expSatDN_dne ρ ψ (fun hn => h (fun ⟨_, h2⟩ => hn h2))⟩
  | .disj _ _, h => fun hboth => h (fun hdisj => hdisj hboth)
  | .impl _ ψ, h => fun hp => expSatDN_dne ρ ψ (fun hnq => h (fun himp => hnq (himp hp)))
  | .exB _ _, h => fun hall => h (fun hex => hex hall)
  | .allB _ φ, h => fun y hy => expSatDN_dne (consEnv y ρ) φ (fun hn => h (fun hall => hn (hall y hy)))
  | .exSharp _ _, h => fun hall => h (fun hex => hex hall)
  | .allSharp _ φ, h =>
      fun y hy => expSatDN_dne (consEnv y ρ) φ (fun hn => h (fun hall => hn (hall y hy)))
  | .exU _, h => fun hall => h (fun hex => hex hall)
  | .allU φ, h => fun y => expSatDN_dne (consEnv y ρ) φ (fun hn => h (fun hall => hn (hall y)))

/-- `ExpSatDN` commutes with variable renaming. -/
theorem expSatDN_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) :
    ∀ φ : ExpForm c₁, ExpSatDN ρ (φ.rename r) ↔ ExpSatDN (fun i => ρ (r i)) φ
  | .bot | .top => Iff.rfl
  | .eq t₁ t₂ => by simp only [ExpForm.rename, ExpSatDN, evalExpTerm_rename]
  | .le t₁ t₂ => by simp only [ExpForm.rename, ExpSatDN, evalExpTerm_rename]
  | .neg φ => not_congr (expSatDN_rename r ρ φ)
  | .conj φ ψ => and_congr (expSatDN_rename r ρ φ) (expSatDN_rename r ρ ψ)
  | .disj φ ψ => not_congr (and_congr (not_congr (expSatDN_rename r ρ φ))
      (not_congr (expSatDN_rename r ρ ψ)))
  | .impl φ ψ => imp_congr (expSatDN_rename r ρ φ) (expSatDN_rename r ρ ψ)
  | .exB t φ => by
      simp only [ExpForm.rename, ExpSatDN, evalExpTerm_rename]
      exact not_congr (forall_congr' fun y => imp_congr Iff.rfl
        (not_congr (by rw [expSatDN_rename, consEnv_liftRenExp])))
  | .allB t φ => by
      simp only [ExpForm.rename, ExpSatDN, evalExpTerm_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSatDN_rename, consEnv_liftRenExp])
  | .exSharp t φ => by
      simp only [ExpForm.rename, ExpSatDN, evalExpTerm_rename]
      exact not_congr (forall_congr' fun y => imp_congr Iff.rfl
        (not_congr (by rw [expSatDN_rename, consEnv_liftRenExp])))
  | .allSharp t φ => by
      simp only [ExpForm.rename, ExpSatDN, evalExpTerm_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSatDN_rename, consEnv_liftRenExp])
  | .exU φ => by
      simp only [ExpForm.rename, ExpSatDN]
      exact not_congr (forall_congr' fun y => not_congr (by rw [expSatDN_rename, consEnv_liftRenExp]))
  | .allU φ => by
      simp only [ExpForm.rename, ExpSatDN]
      exact forall_congr' fun y => by rw [expSatDN_rename, consEnv_liftRenExp]

/-- `ExpSatDN` commutes with simultaneous term substitution. -/
theorem expSatDN_subst {c₁ c₂ : Nat} (σ : Fin c₁ → ExpTerm c₂) (ρ : Fin c₂ → Nat) :
    ∀ φ : ExpForm c₁, ExpSatDN ρ (φ.subst σ) ↔ ExpSatDN (fun i => evalExpTerm ρ (σ i)) φ
  | .bot | .top => Iff.rfl
  | .eq t₁ t₂ => by simp only [ExpForm.subst, ExpSatDN, evalExpTerm_subst]
  | .le t₁ t₂ => by simp only [ExpForm.subst, ExpSatDN, evalExpTerm_subst]
  | .neg φ => not_congr (expSatDN_subst σ ρ φ)
  | .conj φ ψ => and_congr (expSatDN_subst σ ρ φ) (expSatDN_subst σ ρ ψ)
  | .disj φ ψ => not_congr (and_congr (not_congr (expSatDN_subst σ ρ φ))
      (not_congr (expSatDN_subst σ ρ ψ)))
  | .impl φ ψ => imp_congr (expSatDN_subst σ ρ φ) (expSatDN_subst σ ρ ψ)
  | .exB t φ => by
      simp only [ExpForm.subst, ExpSatDN, evalExpTerm_subst]
      exact not_congr (forall_congr' fun y => imp_congr Iff.rfl
        (not_congr (by rw [expSatDN_subst, consEnv_liftExpSubst])))
  | .allB t φ => by
      simp only [ExpForm.subst, ExpSatDN, evalExpTerm_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSatDN_subst, consEnv_liftExpSubst])
  | .exSharp t φ => by
      simp only [ExpForm.subst, ExpSatDN, evalExpTerm_subst]
      exact not_congr (forall_congr' fun y => imp_congr Iff.rfl
        (not_congr (by rw [expSatDN_subst, consEnv_liftExpSubst])))
  | .allSharp t φ => by
      simp only [ExpForm.subst, ExpSatDN, evalExpTerm_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [expSatDN_subst, consEnv_liftExpSubst])
  | .exU φ => by
      simp only [ExpForm.subst, ExpSatDN]
      exact not_congr (forall_congr' fun y => not_congr (by rw [expSatDN_subst, consEnv_liftExpSubst]))
  | .allU φ => by
      simp only [ExpForm.subst, ExpSatDN]
      exact forall_congr' fun y => by rw [expSatDN_subst, consEnv_liftExpSubst]

/-- Standard-model satisfaction implies `ExpSatDN` for every `BussForm`. -/
theorem expSatDN_of_sat {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : BussForm ctx, Sat ρ φ ↔ ExpSatDN ρ (ofFOForm (ofBussForm φ))
  | .bot | .top => Iff.rfl
  | .eq t₁ t₂ => by simp only [ofBussForm, ofFOForm, Sat, ExpSatDN, evalExpTerm_ofPV1]
  | .le t₁ t₂ => by simp only [ofBussForm, ofFOForm, Sat, ExpSatDN, evalExpTerm_ofPV1]
  | .neg φ => not_congr (expSatDN_of_sat ρ φ)
  | .conj φ ψ => and_congr (expSatDN_of_sat ρ φ) (expSatDN_of_sat ρ ψ)
  | .disj φ ψ => by
      have h1 := expSatDN_of_sat ρ φ
      have h2 := expSatDN_of_sat ρ ψ
      simp only [ofBussForm, ofFOForm, Sat, ExpSatDN]
      constructor
      · intro hor ⟨hn1, hn2⟩
        exact hor.elim (fun a => hn1 (h1.mp a)) (fun b => hn2 (h2.mp b))
      · intro hnd
        rcases sat_em_choiceFree ρ φ with hp | hnp
        · exact Or.inl hp
        · rcases sat_em_choiceFree ρ ψ with hq | hnq
          · exact Or.inr hq
          · exact False.elim (hnd ⟨fun a => hnp (h1.mpr a), fun b => hnq (h2.mpr b)⟩)
  | .impl φ ψ => imp_congr (expSatDN_of_sat ρ φ) (expSatDN_of_sat ρ ψ)
  | .exB t φ => by
      simp only [ofBussForm, ofFOForm, Sat, ExpSatDN, evalExpTerm_ofPV1]
      constructor
      · rintro ⟨y, hy, hsat⟩ hall
        exact hall y hy ((expSatDN_of_sat (consEnv y ρ) φ).mp hsat)
      · intro hne
        rcases bounded_all_or_exists_not (evalTermPure ρ t) ρ (.neg φ) with hall | ⟨y, hy, hnn⟩
        · exact False.elim (hne (fun y hy hdn => hall y hy ((expSatDN_of_sat (consEnv y ρ) φ).mpr hdn)))
        · rcases sat_em_choiceFree (consEnv y ρ) φ with hs | hns
          · exact ⟨y, hy, hs⟩
          · exact False.elim (hnn hns)
  | .allB t φ => by
      simp only [ofBussForm, ofFOForm, Sat, ExpSatDN, evalExpTerm_ofPV1]
      exact forall_congr' fun y => imp_congr Iff.rfl (expSatDN_of_sat (consEnv y ρ) φ)
  | .exSharp t φ => by
      simp only [ofBussForm, ofFOForm, Sat, ExpSatDN, evalExpTerm_ofPV1]
      constructor
      · rintro ⟨y, hy, hsat⟩ hall
        exact hall y hy ((expSatDN_of_sat (consEnv y ρ) φ).mp hsat)
      · intro hne
        rcases bounded_all_or_exists_not (bitLen (evalTermPure ρ t)) ρ (.neg φ) with hall | ⟨y, hy, hnn⟩
        · exact False.elim (hne (fun y hy hdn => hall y hy ((expSatDN_of_sat (consEnv y ρ) φ).mpr hdn)))
        · rcases sat_em_choiceFree (consEnv y ρ) φ with hs | hns
          · exact ⟨y, hy, hs⟩
          · exact False.elim (hnn hns)
  | .allSharp t φ => by
      simp only [ofBussForm, ofFOForm, Sat, ExpSatDN, evalExpTerm_ofPV1]
      exact forall_congr' fun y => imp_congr Iff.rfl (expSatDN_of_sat (consEnv y ρ) φ)

private theorem expDefAx_sound_dn {ctx : Nat} (ρ : Fin ctx → Nat) {φ : ExpForm ctx}
    (h : ExpDefAx ctx φ) : ExpSatDN ρ φ := by
  cases h with
  | expZero => rfl
  | expSucc t =>
      change 2 ^ evalPV1Pure succFunc (fun _ => evalExpTerm ρ t) = 2 * 2 ^ evalExpTerm ρ t
      rw [evalPV1Pure_succFunc, Nat.pow_succ, Nat.mul_comm]
  | expBitLen t =>
      change evalPV1Pure bitLenFunc (fun _ => 2 ^ evalExpTerm ρ t) =
        evalPV1Pure succFunc (fun _ => evalExpTerm ρ t)
      rw [evalPV1Pure_bitLenFunc, evalPV1Pure_succFunc]
      exact bitLen_two_pow (evalExpTerm ρ t)
  | expPredBitLen t =>
      change evalPV1Pure bitLenFunc (fun _ => evalPV1Pure predFunc (fun _ => 2 ^ evalExpTerm ρ t)) =
        evalExpTerm ρ t
      rw [evalPV1Pure_bitLenFunc, evalPV1Pure_predFunc]
      exact bitLen_onesWord (evalExpTerm ρ t)

/-- **Choice-Free Standard-Model Soundness of `S¹₂ + Exp` (`s12PlusExp_sound`,
`[propext, Quot.sound]`):**
No derivation in `S12PlusExpProof Γ Δ` can have all antecedent formulas true and all succedent
formulas false under `ExpSatDN` in `Nat` (in particular `S12PlusExpProof` is consistent). -/
theorem s12PlusExp_sound {ctx : Nat} {Γ Δ : List (ExpForm ctx)} (π : S12PlusExpProof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, ExpSatDN ρ γ) → (∀ δ ∈ Δ, ¬ ExpSatDN ρ δ) → False := by
  induction π with
  | ax h1 h2 => intro ρ hΓ hΔ; exact hΔ _ h2 (hΓ _ h1)
  | basicAx hax hm =>
      intro ρ _ hΔ
      exact hΔ _ hm ((expSatDN_of_sat ρ _).mp
        ((evalSigma0b_iff_sat ρ (bussBasicAx_isSigma0b hax)).mp (bussBasicAx_sound ρ hax)))
  | expAx hax hm => intro ρ _ hΔ; exact hΔ _ hm (expDefAx_sound_dn ρ hax)
  | botL h => intro ρ hΓ _; exact hΓ _ h
  | topR h => intro ρ _ hΔ; exact hΔ _ h trivial
  | weaken hΓsub hΔsub _ ih =>
      intro ρ hΓ hΔ
      exact ih ρ (fun γ hγ => hΓ γ (hΓsub γ hγ)) (fun δ hδ => hΔ δ (hΔsub δ hδ))
  | eqRefl t h => intro ρ _ hΔ; exact hΔ _ h rfl
  | eqSubst t₁ t₂ φ =>
      intro ρ hΓ hΔ
      have heq : evalExpTerm ρ t₁ = evalExpTerm ρ t₂ := hΓ _ List.mem_cons_self
      have hs1 : ExpSatDN ρ (φ.subst (substOneExp t₁)) :=
        hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      apply hΔ _ List.mem_cons_self
      rw [expSatDN_subst] at hs1 ⊢
      have hfun : (fun i => evalExpTerm ρ (substOneExp t₁ i)) =
          (fun i => evalExpTerm ρ (substOneExp t₂ i)) := by
        funext i; cases i using Fin.cases with
        | zero => exact heq
        | succ _ => rfl
      rwa [← hfun]
  | negL _ ih =>
      intro ρ hΓ hΔ
      exact ih ρ (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΓ _ List.mem_cons_self) (hΔ δ))
  | negR _ ih =>
      intro ρ hΓ hΔ
      apply hΔ _ List.mem_cons_self
      intro hp
      exact ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hp) (hΓ γ))
        (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ))
  | conjL _ ih =>
      intro ρ hΓ hΔ
      obtain ⟨h1, h2⟩ := hΓ _ List.mem_cons_self
      exact ih ρ (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact h1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact h2
          · exact hΓ _ (List.mem_cons_of_mem _ m2)) hΔ
  | conjR _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have hnc : ¬ (ExpSatDN ρ _ ∧ ExpSatDN ρ _) := hΔ _ List.mem_cons_self
      have hΔ' : ∀ δ ∈ _, ¬ ExpSatDN ρ δ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply ih1 ρ hΓ
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro h1
        apply ih2 ρ hΓ
        intro δ₂ hδ₂
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · intro h2; exact hnc ⟨h1, h2⟩
        · exact hΔ' _ hm₂
      · exact hΔ' _ hm
  | disjL _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have hdisj : ¬ (¬ ExpSatDN ρ _ ∧ ¬ ExpSatDN ρ _) := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply hdisj
      exact ⟨fun h1 => ih1 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h1) (hΓ' γ)) hΔ,
             fun h2 => ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h2) (hΓ' γ)) hΔ⟩
  | disjR _ ih =>
      intro ρ hΓ hΔ
      have hnd : ¬¬ (¬ ExpSatDN ρ _ ∧ ¬ ExpSatDN ρ _) := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hnd
      rintro ⟨hn1, hn2⟩
      exact ih ρ hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact hn1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hn2
          · exact hΔ' _ m2)
  | implL _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have himp := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply ih1 ρ hΓ'
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hp
        exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ himp hp) (hΓ' γ)) hΔ
      · exact hΔ δ hm
  | @implR _ _ _ φ ψ _ ih =>
      intro ρ hΓ hΔ
      have hni : ¬ (ExpSatDN ρ φ → ExpSatDN ρ ψ) := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hni
      intro hp
      apply expSatDN_dne ρ ψ
      intro hnq
      exact ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hp) (hΓ γ))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnq) (hΔ' δ))
  | cut A _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      apply ih1 ρ hΓ
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hA
        exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hA) (hΓ γ)) hΔ
      · exact hΔ δ hm
  | @exBL _ _ _ t φ _ ih =>
      intro ρ hΓ hΔ
      have hex : ¬ ∀ y, y ≤ evalExpTerm ρ t → ¬ ExpSatDN (consEnv y ρ) φ := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply hex
      intro y hy hySat
      exact ih (consEnv y ρ)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalExpTerm (consEnv y ρ) (t.rename Fin.succ)
            rwa [evalExpTerm_rename]
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact hySat
            · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
              rw [expSatDN_rename]; exact hΓ' γ₀ hγ₀)
        (fun δ hδ => by
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          rw [expSatDN_rename]; exact hΔ δ₀ hδ₀)
  | @exBR _ _ _ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have hne : ¬¬ ∀ y, y ≤ evalExpTerm ρ t → ¬ ExpSatDN (consEnv y ρ) φ := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hne
      intro hall
      apply ih1 ρ hΓ
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hle
        apply ih2 ρ hΓ
        intro δ₂ hδ₂
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · intro hsub
          rw [expSatDN_subst] at hsub
          have heq : (fun i => evalExpTerm ρ (substOneExp u i)) = consEnv (evalExpTerm ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [heq] at hsub
          exact hall (evalExpTerm ρ u) hle hsub
        · exact hΔ' _ hm₂
      · exact hΔ' _ hm
  | @allBL _ _ _ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have hall := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply ih1 ρ hΓ'
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hle
        exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [expSatDN_subst]
            have heq : (fun i => evalExpTerm ρ (substOneExp u i)) = consEnv (evalExpTerm ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [heq]; exact hall _ hle)
          (hΓ' γ)) hΔ
      · exact hΔ δ hm
  | @allBR _ _ _ t φ _ ih =>
      intro ρ hΓ hΔ
      have hna := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hna
      intro y hy
      apply expSatDN_dne (consEnv y ρ) φ
      intro hnf
      exact ih (consEnv y ρ)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalExpTerm (consEnv y ρ) (t.rename Fin.succ)
            rwa [evalExpTerm_rename]
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [expSatDN_rename]; exact hΓ γ₀ hγ₀)
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | m1
          · exact hnf
          · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
            rw [expSatDN_rename]; exact hΔ' δ₀ hδ₀)
  | @exSharpL _ _ _ t φ _ ih =>
      intro ρ hΓ hΔ
      have hex : ¬ ∀ y, y ≤ bitLen (evalExpTerm ρ t) → ¬ ExpSatDN (consEnv y ρ) φ :=
        hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply hex
      intro y hy hySat
      exact ih (consEnv y ρ)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalPV1Pure bitLenFunc (fun _ => evalExpTerm (consEnv y ρ) (t.rename Fin.succ))
            rw [evalPV1Pure_bitLenFunc, evalExpTerm_rename]; exact hy
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact hySat
            · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m2
              rw [expSatDN_rename]; exact hΓ' γ₀ hγ₀)
        (fun δ hδ => by
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          rw [expSatDN_rename]; exact hΔ δ₀ hδ₀)
  | @exSharpR _ _ _ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have hne : ¬¬ ∀ y, y ≤ bitLen (evalExpTerm ρ t) → ¬ ExpSatDN (consEnv y ρ) φ :=
        hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hne
      intro hall
      apply ih1 ρ hΓ
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hle
        have hle' : evalExpTerm ρ u ≤ bitLen (evalExpTerm ρ t) := by
          simpa only [ExpSatDN, bitLenExpTerm, evalExpTerm, evalPV1Pure_bitLenFunc] using hle
        apply ih2 ρ hΓ
        intro δ₂ hδ₂
        rcases List.mem_cons.mp hδ₂ with rfl | hm₂
        · intro hsub
          rw [expSatDN_subst] at hsub
          have heq : (fun i => evalExpTerm ρ (substOneExp u i)) = consEnv (evalExpTerm ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [heq] at hsub
          exact hall (evalExpTerm ρ u) hle' hsub
        · exact hΔ' _ hm₂
      · exact hΔ' _ hm
  | @allSharpL _ _ _ t φ u _ _ ih1 ih2 =>
      intro ρ hΓ hΔ
      have hall := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply ih1 ρ hΓ'
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hle
        have hle' : evalExpTerm ρ u ≤ bitLen (evalExpTerm ρ t) := by
          simpa only [ExpSatDN, bitLenExpTerm, evalExpTerm, evalPV1Pure_bitLenFunc] using hle
        exact ih2 ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by
            rw [expSatDN_subst]
            have heq : (fun i => evalExpTerm ρ (substOneExp u i)) = consEnv (evalExpTerm ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [heq]; exact hall _ hle')
          (hΓ' γ)) hΔ
      · exact hΔ δ hm
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ hΓ hΔ
      have hna := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hna
      intro y hy
      apply expSatDN_dne (consEnv y ρ) φ
      intro hnf
      exact ih (consEnv y ρ)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · change y ≤ evalPV1Pure bitLenFunc (fun _ => evalExpTerm (consEnv y ρ) (t.rename Fin.succ))
            rw [evalPV1Pure_bitLenFunc, evalExpTerm_rename]; exact hy
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [expSatDN_rename]; exact hΓ γ₀ hγ₀)
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | m1
          · exact hnf
          · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
            rw [expSatDN_rename]; exact hΔ' δ₀ hδ₀)
  | @exUL _ _ _ φ _ ih =>
      intro ρ hΓ hΔ
      have hex : ¬ ∀ y, ¬ ExpSatDN (consEnv y ρ) φ := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      apply hex
      intro y hySat
      exact ih (consEnv y ρ)
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact hySat
          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
            rw [expSatDN_rename]; exact hΓ' γ₀ hγ₀)
        (fun δ hδ => by
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          rw [expSatDN_rename]; exact hΔ δ₀ hδ₀)
  | @exUR _ _ _ φ u _ ih =>
      intro ρ hΓ hΔ
      have hne : ¬¬ ∀ y, ¬ ExpSatDN (consEnv y ρ) φ := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hne
      intro hall
      apply ih ρ hΓ
      intro δ hδ
      rcases List.mem_cons.mp hδ with rfl | hm
      · intro hsub
        rw [expSatDN_subst] at hsub
        have heq : (fun i => evalExpTerm ρ (substOneExp u i)) = consEnv (evalExpTerm ρ u) ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [heq] at hsub
        exact hall (evalExpTerm ρ u) hsub
      · exact hΔ' δ hm
  | @allUL _ _ _ φ u _ ih =>
      intro ρ hΓ hΔ
      have hall := hΓ _ List.mem_cons_self
      have hΓ' := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact ih ρ (fun γ hγ => (List.mem_cons.mp hγ).elim
        (fun e => e ▸ by
          rw [expSatDN_subst]
          have heq : (fun i => evalExpTerm ρ (substOneExp u i)) = consEnv (evalExpTerm ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [heq]; exact hall (evalExpTerm ρ u))
        (hΓ' γ)) hΔ
  | @allUR _ _ _ φ _ ih =>
      intro ρ hΓ hΔ
      have hna := hΔ _ List.mem_cons_self
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      apply hna
      intro y
      apply expSatDN_dne (consEnv y ρ) φ
      intro hnf
      exact ih (consEnv y ρ)
        (fun γ hγ => by
          obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
          rw [expSatDN_rename]; exact hΓ γ₀ hγ₀)
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | m1
          · exact hnf
          · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
            rw [expSatDN_rename]; exact hΔ' δ₀ hδ₀)
  | @pind _ _ Δ' φ t _ _ ihBase ihStep =>
      intro ρ hΓ hΔ
      have hΔ' := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hInd : ∀ n : Nat, ExpSatDN (consEnv n ρ) φ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            apply expSatDN_dne (consEnv n ρ) φ
            intro hnf
            cases n with
            | zero =>
                apply ihBase ρ hΓ
                intro δ hδ
                rcases List.mem_cons.mp hδ with rfl | hm
                · intro hsub
                  rw [expSatDN_subst] at hsub
                  have heq : (fun i => evalExpTerm ρ (substOneExp zeroExpTerm i)) = consEnv 0 ρ := by
                    funext i; cases i using Fin.cases <;> rfl
                  rw [heq] at hsub
                  exact hnf hsub
                · exact hΔ' δ hm
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 :=
                  Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                have hhalf := ih ((m + 1) / 2) hlt
                apply ihStep (consEnv (m + 1) ρ)
                  (fun γ hγ => by
                    rcases List.mem_cons.mp hγ with rfl | m1
                    · rw [expSatDN_subst]
                      have heq : (fun i => evalExpTerm (consEnv (m + 1) ρ)
                          (substZeroExp (halfExpTerm (.var 0)) i)) = consEnv ((m + 1) / 2) ρ := by
                        funext i; cases i using Fin.cases <;> rfl
                      rw [heq]; exact hhalf
                    · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp m1
                      rw [expSatDN_rename]; exact hΓ γ₀ hγ₀)
                intro δ hδ
                rcases List.mem_cons.mp hδ with rfl | m1
                · exact hnf
                · obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp m1
                  rw [expSatDN_rename]; exact hΔ' δ₀ hδ₀
      apply hΔ _ List.mem_cons_self
      rw [expSatDN_subst]
      have heq : (fun i => evalExpTerm ρ (substOneExp t i)) = consEnv (evalExpTerm ρ t) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [heq]
      exact hInd (evalExpTerm ρ t)

/-- `S¹₂ + Exp` is consistent: there is no derivation of `⊢ ⊥`. -/
theorem s12PlusExp_consistent : IsEmpty (S12PlusExpProof ([] : List (ExpForm 0)) [.bot]) :=
  ⟨fun π => s12PlusExp_sound π Fin.elim0 (fun _ h => nomatch h) (fun δ hδ => by
    rw [List.mem_singleton.mp hδ]; exact id)⟩

private theorem map_ofFOForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (l : List (FOForm c₁)) :
    (l.map (·.rename r)).map ofFOForm = (l.map ofFOForm).map (·.rename r) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro φ _
  exact ofFOForm_rename r φ

/-- Every unrestricted first-order `S¹₂` derivation (`FOS12Proof BussBasicAx`) embeds directly
into `S¹₂ + Exp` (`S12PlusExpProof`). -/
theorem s12_to_s12PlusExp {ctx : Nat} {Γ Δ : List (FOForm ctx)}
    (π : FOS12Proof BussBasicAx Γ Δ) :
    S12PlusExpProof (Γ.map ofFOForm) (Δ.map ofFOForm) := by
  induction π with
  | ax h1 h2 => exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | basicAx hax hm => exact .basicAx hax (List.mem_map_of_mem hm)
  | botL h => exact .botL (List.mem_map_of_mem h)
  | topR h => exact .topR (List.mem_map_of_mem h)
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun x hx => by obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hΓ γ hγ))
        (fun x hx => by obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hΔ δ hδ))
        ih
  | eqRefl t h => exact .eqRefl (ExpTerm.ofPV1 t) (List.mem_map_of_mem h)
  | eqSubst t₁ t₂ φ _ =>
      have h1 : ofFOForm (φ.subst (substOne t₁)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 t₁)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      have h2 : ofFOForm (φ.subst (substOne t₂)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 t₂)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, h1, h2]
      exact .eqSubst (ExpTerm.ofPV1 t₁) (ExpTerm.ofPV1 t₂) (ofFOForm φ)
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut (ofFOForm A) ih1 ih2
  | exBL _ ih =>
      simp only [List.map_cons, ofFOForm, expTerm_ofPV1_rename, map_ofFOForm_rename] at ih ⊢
      exact .exBL ih
  | @exBR _ _ _ _ φ u _ _ ih1 ih2 =>
      have hsub : ofFOForm (φ.subst (substOne u)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 u)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, hsub] at ih1 ih2 ⊢
      exact .exBR (ExpTerm.ofPV1 u) ih1 ih2
  | @allBL _ _ _ _ φ u _ _ ih1 ih2 =>
      have hsub : ofFOForm (φ.subst (substOne u)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 u)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, hsub] at ih1 ih2 ⊢
      exact .allBL (ExpTerm.ofPV1 u) ih1 ih2
  | allBR _ ih =>
      simp only [List.map_cons, ofFOForm, expTerm_ofPV1_rename, map_ofFOForm_rename] at ih ⊢
      exact .allBR ih
  | @exSharpL _ _ _ t _ _ ih =>
      have hbl : ExpTerm.ofPV1 (bitLenTerm (t.rename Fin.succ)) =
          bitLenExpTerm ((ExpTerm.ofPV1 t).rename Fin.succ) := by
        simp only [bitLenTerm, bitLenExpTerm, ExpTerm.ofPV1, expTerm_ofPV1_rename]
      simp only [List.map_cons, ofFOForm, hbl, map_ofFOForm_rename] at ih ⊢
      exact .exSharpL ih
  | @exSharpR _ _ _ t φ u _ _ ih1 ih2 =>
      have hbl : ExpTerm.ofPV1 (bitLenTerm t) = bitLenExpTerm (ExpTerm.ofPV1 t) := rfl
      have hsub : ofFOForm (φ.subst (substOne u)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 u)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, hbl, hsub] at ih1 ih2 ⊢
      exact .exSharpR (ExpTerm.ofPV1 u) ih1 ih2
  | @allSharpL _ _ _ t φ u _ _ ih1 ih2 =>
      have hbl : ExpTerm.ofPV1 (bitLenTerm t) = bitLenExpTerm (ExpTerm.ofPV1 t) := rfl
      have hsub : ofFOForm (φ.subst (substOne u)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 u)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, hbl, hsub] at ih1 ih2 ⊢
      exact .allSharpL (ExpTerm.ofPV1 u) ih1 ih2
  | @allSharpR _ _ _ t _ _ ih =>
      have hbl : ExpTerm.ofPV1 (bitLenTerm (t.rename Fin.succ)) =
          bitLenExpTerm ((ExpTerm.ofPV1 t).rename Fin.succ) := by
        simp only [bitLenTerm, bitLenExpTerm, ExpTerm.ofPV1, expTerm_ofPV1_rename]
      simp only [List.map_cons, ofFOForm, hbl, map_ofFOForm_rename] at ih ⊢
      exact .allSharpR ih
  | exUL _ ih =>
      simp only [List.map_cons, ofFOForm, map_ofFOForm_rename] at ih ⊢
      exact .exUL ih
  | @exUR _ _ _ φ u _ ih =>
      have hsub : ofFOForm (φ.subst (substOne u)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 u)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, hsub] at ih ⊢
      exact .exUR (ExpTerm.ofPV1 u) ih
  | @allUL _ _ _ φ u _ ih =>
      have hsub : ofFOForm (φ.subst (substOne u)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 u)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, ofFOForm, hsub] at ih ⊢
      exact .allUL (ExpTerm.ofPV1 u) ih
  | allUR _ ih =>
      simp only [List.map_cons, ofFOForm, map_ofFOForm_rename] at ih ⊢
      exact .allUR ih
  | pind φ t _ _ _ ih1 ih2 =>
      have h0 : ofFOForm (φ.subst (substOne zeroTerm)) =
          (ofFOForm φ).subst (substOneExp zeroExpTerm) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      have ht : ofFOForm (φ.subst (substOne t)) =
          (ofFOForm φ).subst (substOneExp (ExpTerm.ofPV1 t)) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      have hhalf : ofFOForm (φ.subst (substZeroInPlace (halfTerm (.var 0)))) =
          (ofFOForm φ).subst (substZeroExp (halfExpTerm (.var 0))) := by
        rw [ofFOForm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      simp only [List.map_cons, h0, hhalf, map_ofFOForm_rename] at ih1 ih2
      simp only [List.map_cons, ht]
      exact .pind (ofFOForm φ) (ExpTerm.ofPV1 t) ih1 ih2

/-- The pure `L_BA` closed sentence asserting totality of exponentiation:
`∀x ∃y, |y| = x + 1 ∧ |y - 1| = x` (equivalent in `Nat` to `∀x ∃y, y = 2 ^ x`). -/
def expTotalSentence : FOForm 0 :=
  .allU (.exU (ofBussForm expGraphSpec))

/-- Explicit syntactic proof in `S¹₂ + Exp` of `∀x ∃y, y = 2 ^ x` (`expTotalSentence`) via the
witness term `exp(x)` and the defining axioms `expBitLen`, `expPredBitLen`. -/
theorem s12PlusExp_proves_exp_total :
    S12PlusExpProof [] [ofFOForm expTotalSentence] := by
  refine .allUR ?_
  simp only [List.map_nil, ofFOForm]
  refine .exUR (.exp (.var 0)) ?_
  have hsub : (ofFOForm (ofBussForm expGraphSpec)).subst (substOneExp (.exp (.var 0))) =
      .conj
        (.eq (bitLenExpTerm (.exp (.var 0))) (succExpTerm (.var 0)))
        (.eq (bitLenExpTerm (predExpTerm (.exp (.var 0)))) (.var 0)) := rfl
  rw [hsub]
  exact .conjR
    (.expAx (.expBitLen (.var 0)) List.mem_cons_self)
    (.expAx (.expPredBitLen (.var 0)) List.mem_cons_self)

/-- **Strict Separation `S¹₂ ⊊ S¹₂ + Exp` (`s12_strictly_weaker_than_s12_plus_exp`,
`[propext, Quot.sound]`):**
1. Every `FOS12Proof BussBasicAx` derivation embeds into `S12PlusExpProof`.
2. `S12PlusExpProof` is sound and consistent (`IsEmpty (S12PlusExpProof [] [.bot])`).
3. There exists an explicit pure `L_BA` sentence `ψ = ∀x ∃y, y = 2 ^ x` (`expTotalSentence`) that
   is syntactically provable in `S¹₂ + Exp` yet strictly unprovable in `FOS12` / `S¹₂`. -/
theorem s12_strictly_weaker_than_s12_plus_exp :
    (∀ {ctx : Nat} {Γ Δ : List (FOForm ctx)},
      FOS12Proof BussBasicAx Γ Δ → S12PlusExpProof (Γ.map ofFOForm) (Δ.map ofFOForm)) ∧
    IsEmpty (S12PlusExpProof ([] : List (ExpForm 0)) [.bot]) ∧
    ∃ ψ : FOForm 0,
      S12PlusExpProof [] [ofFOForm ψ] ∧
      IsEmpty (FOS12Proof BussBasicAx [] [ψ]) :=
  ⟨fun π => s12_to_s12PlusExp π,
   s12PlusExp_consistent,
   ⟨expTotalSentence, s12PlusExp_proves_exp_total,
     (foS12_cannot_prove_exp_total expGraphSpec (fun x y hsat =>
       Nat.le_of_eq ((sat_expGraphSpec_iff x y).mp hsat).symm)).2.2.1⟩⟩

/-! ## Section 4: Explicit `Ω(2^k)` Cut vs. Cut-Free Exponential Proof-Length Speedup -/

/-- First-order relational formulas over a unary predicate `P(x)` and a family of binary step
relations `D_i(x, y)` (representing `2^i`-step reachability), with de Bruijn variable context `ctx`. -/
inductive ChainForm : Nat → Type
  | bot {ctx : Nat} : ChainForm ctx
  | top {ctx : Nat} : ChainForm ctx
  | predP {ctx : Nat} (x : Fin ctx) : ChainForm ctx
  | relD {ctx : Nat} (lvl : Nat) (x y : Fin ctx) : ChainForm ctx
  | neg {ctx : Nat} (φ : ChainForm ctx) : ChainForm ctx
  | conj {ctx : Nat} (φ ψ : ChainForm ctx) : ChainForm ctx
  | disj {ctx : Nat} (φ ψ : ChainForm ctx) : ChainForm ctx
  | impl {ctx : Nat} (φ ψ : ChainForm ctx) : ChainForm ctx
  | exU {ctx : Nat} (φ : ChainForm (ctx + 1)) : ChainForm ctx
  | allU {ctx : Nat} (φ : ChainForm (ctx + 1)) : ChainForm ctx
  deriving DecidableEq

/-- Rename free variables in a `ChainForm`. -/
def ChainForm.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : ChainForm c₁ → ChainForm c₂
  | .bot => .bot
  | .top => .top
  | .predP x => .predP (r x)
  | .relD i x y => .relD i (r x) (r y)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .exU φ => .exU (φ.rename (liftRen r))
  | .allU φ => .allU (φ.rename (liftRen r))

/-- Instantiate variable `0` by variable `u` in a `ChainForm (ctx + 1)`. -/
def ChainForm.inst0 {ctx : Nat} (u : Fin ctx) (φ : ChainForm (ctx + 1)) : ChainForm ctx :=
  φ.rename (Fin.cases u id)

/-- Syntactic symbol length of a `ChainForm`. -/
def ChainForm.size {ctx : Nat} : ChainForm ctx → Nat
  | .bot | .top => 1
  | .predP _ => 2
  | .relD _ _ _ => 3
  | .neg φ => φ.size + 1
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => φ.size + ψ.size + 1
  | .exU φ | .allU φ => φ.size + 1

/-- Base step axiom `A_0 := ∀x ∀y, D_0(x, y) → (P(x) → P(y))` in any context `ctx`. -/
def stepBaseAx (ctx : Nat) : ChainForm ctx :=
  .allU (.allU (.impl (.relD 0 1 0) (.impl (.predP 1) (.predP 0))))

/-- Level-`i` inductive reachability formula `Q_i := ∀x ∀y, D_i(x, y) → (P(x) → P(y))`. -/
def reachProp (ctx i : Nat) : ChainForm ctx :=
  .allU (.allU (.impl (.relD i 1 0) (.impl (.predP 1) (.predP 0))))

/-- Level-`i` doubling-split axiom `A_{i+1} := ∀x ∀y, D_{i+1}(x, y) → ∃z, D_i(x, z) ∧ D_i(z, y)`. -/
def splitAx (ctx i : Nat) : ChainForm ctx :=
  .allU (.allU (.impl (.relD (i + 1) 1 0)
    (.exU (.conj (.relD i 2 0) (.relD i 0 1)))))

/-- Antecedent axiom list `[A_0, A_1, ..., A_k]` of the `k`-th Statman/Pudlák doubling chain. -/
def chainAxioms (ctx : Nat) : Nat → List (ChainForm ctx)
  | 0 => [stepBaseAx ctx]
  | k + 1 => splitAx ctx k :: chainAxioms ctx k

/-- Complete antecedent of the `k`-th doubling-chain sequent in context `2` (variables `0 = a`,
`1 = b`): `D_k(a, b), P(a), A_k, ..., A_1, A_0 ⊢ P(b)`. -/
def chainAntecedent (k : Nat) : List (ChainForm 2) :=
  .relD k 0 1 :: .predP 0 :: chainAxioms 2 k

/-- Total syntactic size of a formula list. -/
def listFormSize {ctx : Nat} (l : List (ChainForm ctx)) : Nat :=
  l.foldl (fun acc φ => acc + φ.size) 0

/-- The `k`-th doubling-chain sequent has linear syntactic size `O(k)`. -/
theorem chainAntecedent_size (k : Nat) :
    listFormSize (chainAntecedent k) + (ChainForm.predP (ctx := 2) 1).size ≤ 16 * k + 18 := by
  have hfold : ∀ (l : List (ChainForm 2)) (init : Nat),
      l.foldl (fun acc φ => acc + φ.size) init = init + l.foldl (fun acc φ => acc + φ.size) 0 := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a l ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + a.size), ih a.size]; omega
  have hbase : (stepBaseAx 2).size = 11 := rfl
  have hsplit : ∀ m : Nat, (splitAx 2 m).size = 14 := fun _ => rfl
  have hax : ∀ m : Nat, listFormSize (chainAxioms 2 m) = 14 * m + 11 := by
    intro m
    induction m with
    | zero =>
        unfold listFormSize chainAxioms
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hbase]
    | succ m ih =>
        unfold listFormSize at ih ⊢
        simp only [chainAxioms, List.foldl_cons, Nat.zero_add]
        rw [hfold, ih, hsplit m]
        omega
  unfold chainAntecedent listFormSize
  simp only [List.foldl_cons, Nat.zero_add]
  rw [hfold, hfold]
  have haxk := hax k
  unfold listFormSize at haxk
  have h1 : (ChainForm.relD (ctx := 2) k 0 1).size = 3 := rfl
  have h2 : (ChainForm.predP (ctx := 2) 0).size = 2 := rfl
  have h3 : (ChainForm.predP (ctx := 2) 1).size = 2 := rfl
  omega

/-- First-order Gentzen sequent calculus `ChainLKProof allowCut Γ Δ` with explicit proof-tree data
(allowing `cut` when `allowCut = true` and forbidding `cut` when `allowCut = false`). -/
inductive ChainLKProof (allowCut : Bool) : ∀ {ctx : Nat}, List (ChainForm ctx) → List (ChainForm ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm ctx} :
      φ ∈ Γ → φ ∈ Δ → ChainLKProof allowCut Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} :
      .bot ∈ Γ → ChainLKProof allowCut Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} :
      .top ∈ Δ → ChainLKProof allowCut Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (ChainForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      ChainLKProof allowCut Γ₁ Δ₁ → ChainLKProof allowCut Γ₂ Δ₂
  | negL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm ctx} :
      ChainLKProof allowCut Γ (φ :: Δ) → ChainLKProof allowCut (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm ctx} :
      ChainLKProof allowCut (φ :: Γ) Δ → ChainLKProof allowCut Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ ψ : ChainForm ctx} :
      ChainLKProof allowCut (φ :: ψ :: Γ) Δ → ChainLKProof allowCut (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ ψ : ChainForm ctx} :
      ChainLKProof allowCut Γ (φ :: Δ) → ChainLKProof allowCut Γ (ψ :: Δ) →
      ChainLKProof allowCut Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ ψ : ChainForm ctx} :
      ChainLKProof allowCut (φ :: Γ) Δ → ChainLKProof allowCut (ψ :: Γ) Δ →
      ChainLKProof allowCut (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ ψ : ChainForm ctx} :
      ChainLKProof allowCut Γ (φ :: ψ :: Δ) → ChainLKProof allowCut Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ ψ : ChainForm ctx} :
      ChainLKProof allowCut Γ (φ :: Δ) → ChainLKProof allowCut (ψ :: Γ) Δ →
      ChainLKProof allowCut (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ ψ : ChainForm ctx} :
      ChainLKProof allowCut (φ :: Γ) (ψ :: Δ) → ChainLKProof allowCut Γ (.impl φ ψ :: Δ)
  | exL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm (ctx + 1)} :
      ChainLKProof allowCut (φ :: Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) →
      ChainLKProof allowCut (.exU φ :: Γ) Δ
  | exR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm (ctx + 1)} (u : Fin ctx) :
      ChainLKProof allowCut Γ (φ.inst0 u :: Δ) → ChainLKProof allowCut Γ (.exU φ :: Δ)
  | allL {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm (ctx + 1)} (u : Fin ctx) :
      ChainLKProof allowCut (φ.inst0 u :: Γ) Δ → ChainLKProof allowCut (.allU φ :: Γ) Δ
  | allR {ctx : Nat} {Γ Δ : List (ChainForm ctx)} {φ : ChainForm (ctx + 1)} :
      ChainLKProof allowCut (Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      ChainLKProof allowCut Γ (.allU φ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (ChainForm ctx)} (hcut : allowCut = true) (A : ChainForm ctx) :
      ChainLKProof allowCut Γ (A :: Δ) → ChainLKProof allowCut (A :: Γ) Δ →
      ChainLKProof allowCut Γ Δ

/-- Exact proof-tree inference size of a `ChainLKProof` derivation. -/
def ChainLKProof.size {allowCut : Bool} {ctx : Nat} {Γ Δ : List (ChainForm ctx)} :
    ChainLKProof allowCut Γ Δ → Nat
  | .ax _ _ | .botL _ | .topR _ => 1
  | .weaken _ _ d | .negL d | .negR d | .conjL d | .disjR d | .implR d
  | .exL d | .exR _ d | .allL _ d | .allR d => d.size + 1
  | .conjR d₁ d₂ | .disjL d₁ d₂ | .implL d₁ d₂ | .cut _ _ d₁ d₂ => d₁.size + d₂.size + 1

private theorem stepBaseAx_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    (stepBaseAx c₁).rename r = stepBaseAx c₂ := rfl

private theorem reachProp_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (i : Nat) :
    (reachProp c₁ i).rename r = reachProp c₂ i := rfl

private theorem splitAx_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (i : Nat) :
    (splitAx c₁ i).rename r = splitAx c₂ i := rfl

/-- Constant-size (`≤ 26` nodes) derivation step `Q_i, A_{i+1} ⊢ Q_{i+1}` used to chain cuts in
linear total size. -/
private def chainStepCut {ctx : Nat} (i : Nat) :
    { d : ChainLKProof true [reachProp ctx i, splitAx ctx i] [reachProp ctx (i + 1)] // d.size ≤ 26 } := by
  let dBody : ChainLKProof true
      [.predP (ctx := ctx + 2) 1, .relD (i + 1) 1 0, reachProp (ctx + 2) i, splitAx (ctx + 2) i]
      [.predP 0] := by
    refine .weaken (Γ₁ := [splitAx (ctx + 2) i, .predP 1, .relD (i + 1) 1 0, reachProp (ctx + 2) i])
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢
        rcases hγ with rfl | rfl | rfl | rfl <;> simp)
      (fun _ h => h) ?_
    refine .allL (1 : Fin (ctx + 2)) ?_
    refine .allL (0 : Fin (ctx + 2)) ?_
    change ChainLKProof true
      (.impl (.relD (i + 1) 1 0) (.exU (.conj (.relD i 2 0) (.relD i 0 1))) :: _) _
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    refine .exL ?_
    refine .conjL ?_
    have hR : reachProp (ctx + 3) i ∈
        (.relD i 2 0 :: .relD i 0 1 ::
          ([.predP (ctx := ctx + 2) 1, .relD (i + 1) 1 0,
            reachProp (ctx + 2) i] : List (ChainForm (ctx + 2))).map (·.rename Fin.succ)) := by
      simp [reachProp_rename]
    refine .weaken
      (Γ₁ := [reachProp (ctx + 3) i, reachProp (ctx + 3) i, .relD i 2 0, .relD i 0 1, .predP 2])
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl | rfl | rfl | rfl
        · exact hR
        · exact hR
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · simp [ChainForm.rename])
      (fun _ h => h) ?_
    refine .allL (2 : Fin (ctx + 3)) ?_
    refine .allL (0 : Fin (ctx + 3)) ?_
    change ChainLKProof true
      (.impl (.relD i 2 0) (.impl (.predP 2) (.predP 0)) :: _) _
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    refine .weaken
      (Γ₁ := [reachProp (ctx + 3) i, .relD i 0 1, .predP 0])
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl | rfl <;> simp)
      (fun _ h => h) ?_
    refine .allL (0 : Fin (ctx + 3)) ?_
    refine .allL (1 : Fin (ctx + 3)) ?_
    change ChainLKProof true
      (.impl (.relD i 0 1) (.impl (.predP 0) (.predP 1)) :: _) _
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    exact .ax List.mem_cons_self List.mem_cons_self
  let dFull : ChainLKProof true [reachProp ctx i, splitAx ctx i] [reachProp ctx (i + 1)] :=
    .allR (.allR (.implR (.implR dBody)))
  exact ⟨dFull, by
    change dBody.size + 4 ≤ 26
    have hb : dBody.size = 22 := rfl
    omega⟩

private def chainDeriveReach (ctx : Nat) :
    ∀ k : Nat, { d : ChainLKProof true (chainAxioms ctx k) [reachProp ctx k] // d.size ≤ 29 * k + 1 }
  | 0 => ⟨.ax List.mem_cons_self List.mem_cons_self, by change 1 ≤ 29 * 0 + 1; omega⟩
  | k + 1 =>
      let ⟨dPrev, hPrev⟩ := chainDeriveReach ctx k
      let ⟨dStep, hStep⟩ := chainStepCut (ctx := ctx) k
      let dCut : ChainLKProof true (chainAxioms ctx (k + 1)) [reachProp ctx (k + 1)] :=
        .cut rfl (reachProp ctx k)
          (.weaken (fun γ hγ => List.mem_cons_of_mem _ hγ)
            (fun δ hδ => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hδ))) dPrev)
          (.weaken (fun γ hγ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
              rcases hγ with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self)
            (fun _ h => h) dStep)
      ⟨dCut, by
        change (dPrev.size + 1) + (dStep.size + 1) + 1 ≤ 29 * (k + 1) + 1
        omega⟩

/-- **Linear-Size Proof With Cut (`chain_cut_proof_linear`):**
For every `k : Nat`, the `k`-th doubling-chain sequent `chainAntecedent k ⊢ P(b)` has an explicit
`ChainLKProof true` derivation WITH cut of size `≤ 29 * k + 11` (`O(k)`). -/
def chain_cut_proof_linear (k : Nat) :
    { d : ChainLKProof true (chainAntecedent k) [.predP 1] // d.size ≤ 29 * k + 11 } := by
  let ⟨dReach, hReach⟩ := chainDeriveReach 2 k
  let dUse : ChainLKProof true [reachProp 2 k, .relD k 0 1, .predP 0] [.predP 1] := by
    refine .allL (0 : Fin 2) ?_
    refine .allL (1 : Fin 2) ?_
    change ChainLKProof true (.impl (.relD k 0 1) (.impl (.predP 0) (.predP 1)) :: _) _
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    refine .implL (.ax (by simp) List.mem_cons_self) ?_
    exact .ax List.mem_cons_self List.mem_cons_self
  let dFinal : ChainLKProof true (chainAntecedent k) [.predP 1] :=
    .cut rfl (reachProp 2 k)
      (.weaken (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hδ))) dReach)
      (.weaken (fun γ hγ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => h) dUse)
  exact ⟨dFinal, by
    change (dReach.size + 1) + (dUse.size + 1) + 1 ≤ 29 * k + 11
    have hu : dUse.size = 7 := rfl
    omega⟩

/-! ### Cut-Free Exponential Lower Bound via `2^k` Threshold Interpretations -/

/-- Decidable syntactic check whether a `ChainForm` is quantifier-free, negation-free, and
disjunction-free. -/
def isPosQF {ctx : Nat} : ChainForm ctx → Bool
  | .bot | .top | .predP _ | .relD _ _ _ => true
  | .neg _ | .disj _ _ | .exU _ | .allU _ => false
  | .conj φ ψ | .impl φ ψ => isPosQF φ && isPosQF ψ

/-- Recognizer for a midpoint-split existential body `D_i(x, 0) ∧ D_i(0, y)` where `x, y > 0`. -/
def isSplitConj {ctx : Nat} : ChainForm (ctx + 1) → Bool
  | .conj (.relD i x z₁) (.relD j z₂ y) =>
      decide (i = j ∧ z₁.val = 0 ∧ z₂.val = 0 ∧ 0 < x.val ∧ 0 < y.val)
  | _ => false

/-- Admissible antecedent shape for cut-free subformulas of `chainAntecedent k`:
no negation or disjunction, every implication antecedent is positive quantifier-free (`isPosQF`),
and every existential `.exU ψ` satisfies `isSplitConj ψ = true`. -/
def isAdmissibleAnt {ctx : Nat} : ChainForm ctx → Bool
  | .bot | .top | .predP _ | .relD _ _ _ => true
  | .neg _ | .disj _ _ => false
  | .conj φ ψ => isAdmissibleAnt φ && isAdmissibleAnt ψ
  | .impl φ ψ => isPosQF φ && isAdmissibleAnt ψ
  | .allU φ => isAdmissibleAnt φ
  | .exU ψ => isSplitConj ψ

private theorem isPosQF_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : ChainForm c₁, isPosQF (φ.rename r) = isPosQF φ
  | .bot | .top | .predP _ | .relD _ _ _ | .neg _ | .disj _ _ | .exU _ | .allU _ => rfl
  | .conj φ ψ | .impl φ ψ =>
      congrArg₂ Bool.and (isPosQF_rename r φ) (isPosQF_rename r ψ)

private theorem isSplitConj_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ ψ : ChainForm (c₁ + 1), isSplitConj ψ = true → isSplitConj (ψ.rename (liftRen r)) = true
  | .conj (.relD i x z₁) (.relD j z₂ y), h => by
      simp only [isSplitConj, decide_eq_true_eq] at h
      obtain ⟨rfl, hz1, hz2, hx, hy⟩ := h
      have hlift0 : ∀ w : Fin (c₁ + 1), w.val = 0 → (liftRen r w).val = 0 := by
        intro w hw; cases w using Fin.cases with
        | zero => rfl
        | succ _ => exact absurd hw (Nat.succ_ne_zero _)
      have hliftPos : ∀ w : Fin (c₁ + 1), 0 < w.val → 0 < (liftRen r w).val := by
        intro w hw; cases w using Fin.cases with
        | zero => exact absurd hw (Nat.lt_irrefl 0)
        | succ w' => exact Nat.succ_pos (r w').val
      simp only [ChainForm.rename, isSplitConj, decide_eq_true_eq]
      exact ⟨trivial, hlift0 z₁ hz1, hlift0 z₂ hz2, hliftPos x hx, hliftPos y hy⟩
  | .conj (.relD _ _ _) .bot, h | .conj (.relD _ _ _) .top, h
  | .conj (.relD _ _ _) (.predP _), h | .conj (.relD _ _ _) (.neg _), h
  | .conj (.relD _ _ _) (.conj _ _), h | .conj (.relD _ _ _) (.disj _ _), h
  | .conj (.relD _ _ _) (.impl _ _), h | .conj (.relD _ _ _) (.exU _), h
  | .conj (.relD _ _ _) (.allU _), h
  | .conj .bot _, h | .conj .top _, h | .conj (.predP _) _, h
  | .conj (.neg _) _, h | .conj (.conj _ _) _, h | .conj (.disj _ _) _, h
  | .conj (.impl _ _) _, h | .conj (.exU _) _, h | .conj (.allU _) _, h
  | .bot, h | .top, h | .predP _, h | .relD _ _ _, h
  | .neg _, h | .disj _ _, h | .impl _ _, h | .exU _, h | .allU _, h => by cases h

private theorem isAdmissibleAnt_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : ChainForm c₁, isAdmissibleAnt φ = true → isAdmissibleAnt (φ.rename r) = true
  | .bot, _ | .top, _ | .predP _, _ | .relD _ _ _, _ => rfl
  | .neg _, h | .disj _ _, h => by cases h
  | .conj φ ψ, h => by
      simp only [isAdmissibleAnt, Bool.and_eq_true] at h
      simp only [ChainForm.rename, isAdmissibleAnt, Bool.and_eq_true]
      exact ⟨isAdmissibleAnt_rename r φ h.1, isAdmissibleAnt_rename r ψ h.2⟩
  | .impl φ ψ, h => by
      simp only [isAdmissibleAnt, Bool.and_eq_true] at h
      simp only [ChainForm.rename, isAdmissibleAnt, Bool.and_eq_true, isPosQF_rename]
      exact ⟨h.1, isAdmissibleAnt_rename r ψ h.2⟩
  | .allU φ, h => isAdmissibleAnt_rename (liftRen r) φ h
  | .exU ψ, h => isSplitConj_rename r ψ h

/-- Threshold interpretation `ChainSat c ρ φ` on `(ℕ, D_i(x, y) ↔ x + 2^i = y, P_c(x) ↔ x ≤ c)`,
with the universal base step axiom `stepBaseAx` evaluated as `True` so that each `allL`
instantiation of `stepBaseAx` at a variable `u` removes at most the single threshold `c = ρ u`. -/
def ChainSat (c : Nat) : ∀ {ctx : Nat}, (Fin ctx → Nat) → ChainForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .predP x => ρ x ≤ c
  | _, ρ, .relD i x y => ρ x + 2 ^ i = ρ y
  | _, ρ, .neg φ => ¬ ChainSat c ρ φ
  | _, ρ, .conj φ ψ => ChainSat c ρ φ ∧ ChainSat c ρ ψ
  | _, ρ, .disj φ ψ => ChainSat c ρ φ ∨ ChainSat c ρ ψ
  | _, ρ, .impl φ ψ => ChainSat c ρ φ → ChainSat c ρ ψ
  | _, ρ, .exU φ => ∃ y : Nat, ChainSat c (consEnv y ρ) φ
  | ctx, ρ, .allU φ =>
      if .allU φ = stepBaseAx ctx then True
      else ∀ y : Nat, ChainSat c (consEnv y ρ) φ

/-- Decidable Boolean evaluator for positive quantifier-free `ChainForm`s. -/
def evalPosQF (c : Nat) : ∀ {ctx : Nat}, (Fin ctx → Nat) → ChainForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .predP x => decide (ρ x ≤ c)
  | _, ρ, .relD i x y => decide (ρ x + 2 ^ i = ρ y)
  | _, ρ, .conj φ ψ => evalPosQF c ρ φ && evalPosQF c ρ ψ
  | _, ρ, .disj φ ψ => evalPosQF c ρ φ || evalPosQF c ρ ψ
  | _, ρ, .impl φ ψ => !(evalPosQF c ρ φ) || evalPosQF c ρ ψ
  | _, _, .neg _ | _, _, .exU _ | _, _, .allU _ => false

private theorem evalPosQF_iff_chainSat (c : Nat) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : ChainForm ctx} (hqf : isPosQF φ = true) :
    evalPosQF c ρ φ = true ↔ ChainSat c ρ φ := by
  induction φ with
  | bot => simp [evalPosQF, ChainSat]
  | top => simp [evalPosQF, ChainSat]
  | predP x => simp [evalPosQF, ChainSat]
  | relD i x y => simp [evalPosQF, ChainSat]
  | neg _ _ | disj _ _ _ _ | exU _ _ | allU _ _ => cases hqf
  | conj φ ψ ih1 ih2 =>
      simp only [isPosQF, Bool.and_eq_true] at hqf
      simp only [evalPosQF, ChainSat, Bool.and_eq_true, ih1 ρ hqf.1, ih2 ρ hqf.2]
  | impl φ ψ ih1 ih2 =>
      simp only [isPosQF, Bool.and_eq_true] at hqf
      simp only [evalPosQF, ChainSat, Bool.or_eq_true, Bool.not_eq_true']
      have h1 := ih1 ρ hqf.1
      have h2 := ih2 ρ hqf.2
      constructor
      · intro hor hp
        rcases hor with hf | ht
        · rw [hf] at h1; exact absurd (h1.mpr hp) Bool.false_ne_true
        · exact h2.mp ht
      · intro himp
        cases hv : evalPosQF c ρ φ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (h2.mpr (himp (h1.mp hv)))

private theorem liftRen_eq_zero_iff {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (i : Fin (c₁ + 1)) :
    liftRen r i = 0 ↔ i = 0 := by
  cases i using Fin.cases with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ j =>
      simp only [liftRen, Fin.cases_succ]
      constructor
      · intro h
        have hv := congrArg Fin.val h
        change (r j).val + 1 = 0 at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        change j.val + 1 = 0 at hv
        omega

private theorem liftRen2_eq_zero_iff {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (i : Fin (c₁ + 2)) :
    liftRen (liftRen r) i = 0 ↔ i = 0 :=
  liftRen_eq_zero_iff (liftRen r) i

private theorem liftRen2_eq_one_iff {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (i : Fin (c₁ + 2)) :
    liftRen (liftRen r) i = 1 ↔ i = 1 := by
  cases i using Fin.cases with
  | zero =>
      simp only [liftRen, Fin.cases_zero]
      constructor
      · intro h
        have hv := congrArg Fin.val h
        change 0 = 1 % (c₂ + 2) at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        change 0 = 1 % (c₁ + 2) at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
  | succ j =>
      cases j using Fin.cases with
      | zero =>
          constructor <;> intro _ <;> rfl
      | succ k =>
          simp only [liftRen, Fin.cases_succ]
          constructor
          · intro h
            have hv := congrArg Fin.val h
            change ((r k).val + 1) + 1 = 1 % (c₂ + 2) at hv
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · intro h
            have hv := congrArg Fin.val h
            change (k.val + 1) + 1 = 1 % (c₁ + 2) at hv
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega

private theorem rename_eq_stepBaseAx_iff {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : ChainForm c₁) :
    φ.rename r = stepBaseAx c₂ ↔ φ = stepBaseAx c₁ := by
  constructor
  · intro h
    cases φ with
    | allU φ₁ =>
        cases φ₁ with
        | allU φ₂ =>
            cases φ₂ with
            | impl a b =>
                cases a with
                | relD i x y =>
                    cases b with
                    | impl p1 p2 =>
                        cases p1 with
                        | predP u =>
                            cases p2 with
                            | predP v =>
                                simp only [ChainForm.rename, stepBaseAx, ChainForm.allU.injEq,
                                  ChainForm.impl.injEq, ChainForm.relD.injEq,
                                  ChainForm.predP.injEq] at h
                                obtain ⟨⟨rfl, hx, hy⟩, hu, hv⟩ := h
                                rw [liftRen2_eq_one_iff] at hx hu
                                rw [liftRen2_eq_zero_iff] at hy hv
                                subst hx; subst hy; subst hu; subst hv
                                rfl
                            | _ => simp [ChainForm.rename, stepBaseAx] at h
                        | _ => simp [ChainForm.rename, stepBaseAx] at h
                    | _ => simp [ChainForm.rename, stepBaseAx] at h
                | _ => simp [ChainForm.rename, stepBaseAx] at h
            | _ => simp [ChainForm.rename, stepBaseAx] at h
        | _ => simp [ChainForm.rename, stepBaseAx] at h
    | _ => simp [ChainForm.rename, stepBaseAx] at h
  · rintro rfl; rfl

private theorem chainSat_rename (c : Nat) {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) :
    ∀ φ : ChainForm c₁, ChainSat c ρ (φ.rename r) ↔ ChainSat c (fun i => ρ (r i)) φ
  | .bot | .top => Iff.rfl
  | .predP _ => Iff.rfl
  | .relD _ _ _ => Iff.rfl
  | .neg φ => not_congr (chainSat_rename c r ρ φ)
  | .conj φ ψ => and_congr (chainSat_rename c r ρ φ) (chainSat_rename c r ρ ψ)
  | .disj φ ψ => or_congr (chainSat_rename c r ρ φ) (chainSat_rename c r ρ ψ)
  | .impl φ ψ => imp_congr (chainSat_rename c r ρ φ) (chainSat_rename c r ρ ψ)
  | .exU φ => by
      simp only [ChainForm.rename, ChainSat]
      exact exists_congr fun y => by rw [chainSat_rename, consEnv_liftRenExp]
  | .allU φ => by
      simp only [ChainForm.rename, ChainSat]
      rcases Decidable.em (ChainForm.allU φ = stepBaseAx c₁) with h | h
      · have h' : (ChainForm.allU φ).rename r = stepBaseAx c₂ := (rename_eq_stepBaseAx_iff r _).mpr h
        simp only [ChainForm.rename] at h'
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ (ChainForm.allU φ).rename r = stepBaseAx c₂ :=
          fun hc => h ((rename_eq_stepBaseAx_iff r _).mp hc)
        simp only [ChainForm.rename] at h'
        simp only [h, h', ↓reduceIte]
        exact forall_congr' fun y => by rw [chainSat_rename, consEnv_liftRenExp]

private theorem filter_length_add_not (S : List Nat) (p : Nat → Bool) :
    S.length = (S.filter (fun c => !(p c))).length + (S.filter p).length := by
  induction S with
  | nil => rfl
  | cons a l ih =>
      simp only [List.length_cons, List.filter_cons]
      cases p a <;> simp <;> omega

private theorem length_le_filter_ne_succ (S : List Nat) (hnd : S.Nodup) (v : Nat) :
    S.length ≤ (S.filter (fun c => decide (c ≠ v))).length + 1 := by
  induction S with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, List.filter_cons]
      rcases Decidable.em (a = v) with h | h
      · subst h
        have hf : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hall : l.filter (fun c => decide (c ≠ a)) = l := by
          apply List.filter_eq_self.mpr
          intro x hx
          exact decide_eq_true (fun hxa => hnd.1 (hxa ▸ hx))
        rw [hall]
      · have ht : decide (a ≠ v) = true := decide_eq_true h
        rw [ht]
        simp only [↓reduceIte, List.length_cons]
        have hsub := ih hnd.2
        omega

private theorem chain_cutfree_covers_bad {ctx : Nat} {Γ Δ : List (ChainForm ctx)}
    (π : ChainLKProof false Γ Δ) :
    ∀ (ρ : Fin ctx → Nat) (S : List Nat),
      S.Nodup →
      (∀ γ ∈ Γ, isAdmissibleAnt γ = true) →
      (∀ δ ∈ Δ, isPosQF δ = true) →
      (∀ c ∈ S, (∀ γ ∈ Γ, ChainSat c ρ γ) ∧ (∀ δ ∈ Δ, ¬ ChainSat c ρ δ)) →
      S.length ≤ π.size := by
  induction π with
  | ax h1 h2 =>
      intro ρ S _ _ _ hbad
      cases S with
      | nil => exact Nat.zero_le _
      | cons c _ =>
          have hc := hbad c List.mem_cons_self
          exact False.elim (hc.2 _ h2 (hc.1 _ h1))
  | botL h =>
      intro ρ S _ _ _ hbad
      cases S with
      | nil => exact Nat.zero_le _
      | cons c _ => exact False.elim ((hbad c List.mem_cons_self).1 _ h)
  | topR h =>
      intro ρ S _ _ _ hbad
      cases S with
      | nil => exact Nat.zero_le _
      | cons c _ => exact False.elim ((hbad c List.mem_cons_self).2 _ h trivial)
  | weaken hΓsub hΔsub _ ih =>
      intro ρ S hnd hΓadm hΔqf hbad
      have h1 := ih ρ S hnd
        (fun γ hγ => hΓadm γ (hΓsub γ hγ))
        (fun δ hδ => hΔqf δ (hΔsub δ hδ))
        (fun c hc => ⟨fun γ hγ => (hbad c hc).1 γ (hΓsub γ hγ),
                      fun δ hδ => (hbad c hc).2 δ (hΔsub δ hδ)⟩)
      exact Nat.le_trans h1 (Nat.le_succ _)
  | negL _ _ =>
      intro _ _ _ hΓadm _ _
      exact absurd (hΓadm _ List.mem_cons_self) Bool.false_ne_true
  | negR _ _ =>
      intro _ _ _ _ hΔqf _
      exact absurd (hΔqf _ List.mem_cons_self) Bool.false_ne_true
  | conjL _ ih =>
      intro ρ S hnd hΓadm hΔqf hbad
      have hconj := hΓadm _ List.mem_cons_self
      simp only [isAdmissibleAnt, Bool.and_eq_true] at hconj
      have h1 := ih ρ S hnd
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact hconj.1
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact hconj.2
            · exact hΓadm _ (List.mem_cons_of_mem _ m2))
        hΔqf
        (fun c hc => ⟨fun γ hγ => by
          obtain ⟨ha, hb⟩ := (hbad c hc).1 _ List.mem_cons_self
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact ha
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact hb
            · exact (hbad c hc).1 _ (List.mem_cons_of_mem _ m2), (hbad c hc).2⟩)
      exact Nat.le_trans h1 (Nat.le_succ _)
  | @conjR _ Γ' Δ' φ ψ d₁ d₂ ih1 ih2 =>
      intro ρ S hnd hΓadm hΔqf hbad
      have hconj := hΔqf _ List.mem_cons_self
      simp only [isPosQF, Bool.and_eq_true] at hconj
      have hΔ' : ∀ δ ∈ Δ', isPosQF δ = true := fun δ hδ => hΔqf δ (List.mem_cons_of_mem _ hδ)
      let p : Nat → Bool := fun c => evalPosQF c ρ φ
      let S₁ := S.filter (fun c => !(p c))
      let S₂ := S.filter p
      have h1 := ih1 ρ S₁ (hnd.filter _) hΓadm
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hconj.1) (hΔ' δ))
        (fun c hc => by
          obtain ⟨hcm, hcf⟩ := List.mem_filter.mp hc
          refine ⟨(hbad c hcm).1, fun δ hδ => ?_⟩
          rcases List.mem_cons.mp hδ with rfl | hm
          · intro hsat
            have ht : p c = true := (evalPosQF_iff_chainSat c ρ hconj.1).mpr hsat
            rw [ht] at hcf; cases hcf
          · exact (hbad c hcm).2 δ (List.mem_cons_of_mem _ hm))
      have h2 := ih2 ρ S₂ (hnd.filter _) hΓadm
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hconj.2) (hΔ' δ))
        (fun c hc => by
          obtain ⟨hcm, hct⟩ := List.mem_filter.mp hc
          refine ⟨(hbad c hcm).1, fun δ hδ => ?_⟩
          rcases List.mem_cons.mp hδ with rfl | hm
          · intro hsat2
            have hsat1 : ChainSat c ρ φ := (evalPosQF_iff_chainSat c ρ hconj.1).mp hct
            exact (hbad c hcm).2 _ List.mem_cons_self ⟨hsat1, hsat2⟩
          · exact (hbad c hcm).2 δ (List.mem_cons_of_mem _ hm))
      have hlen := filter_length_add_not S p
      dsimp only [S₁, S₂] at h1 h2
      change S.length ≤ d₁.size + d₂.size + 1
      omega
  | disjL _ _ _ _ =>
      intro _ _ _ hΓadm _ _
      exact absurd (hΓadm _ List.mem_cons_self) Bool.false_ne_true
  | disjR _ _ =>
      intro _ _ _ _ hΔqf _
      exact absurd (hΔqf _ List.mem_cons_self) Bool.false_ne_true
  | @implL _ Γ' Δ' φ ψ d₁ d₂ ih1 ih2 =>
      intro ρ S hnd hΓadm hΔqf hbad
      have himp := hΓadm _ List.mem_cons_self
      simp only [isAdmissibleAnt, Bool.and_eq_true] at himp
      have hΓ' : ∀ γ ∈ Γ', isAdmissibleAnt γ = true := fun γ hγ => hΓadm γ (List.mem_cons_of_mem _ hγ)
      let p : Nat → Bool := fun c => evalPosQF c ρ φ
      let S₁ := S.filter (fun c => !(p c))
      let S₂ := S.filter p
      have h1 := ih1 ρ S₁ (hnd.filter _) hΓ'
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ himp.1) (hΔqf δ))
        (fun c hc => by
          obtain ⟨hcm, hcf⟩ := List.mem_filter.mp hc
          refine ⟨fun γ hγ => (hbad c hcm).1 γ (List.mem_cons_of_mem _ hγ), fun δ hδ => ?_⟩
          rcases List.mem_cons.mp hδ with rfl | hm
          · intro hsat
            have ht : p c = true := (evalPosQF_iff_chainSat c ρ himp.1).mpr hsat
            rw [ht] at hcf; cases hcf
          · exact (hbad c hcm).2 δ hm)
      have h2 := ih2 ρ S₂ (hnd.filter _)
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ himp.2) (hΓ' γ)) hΔqf
        (fun c hc => by
          obtain ⟨hcm, hct⟩ := List.mem_filter.mp hc
          refine ⟨fun γ hγ => ?_, (hbad c hcm).2⟩
          rcases List.mem_cons.mp hγ with rfl | hm
          · have hsat1 : ChainSat c ρ φ := (evalPosQF_iff_chainSat c ρ himp.1).mp hct
            exact (hbad c hcm).1 _ List.mem_cons_self hsat1
          · exact (hbad c hcm).1 γ (List.mem_cons_of_mem _ hm))
      have hlen := filter_length_add_not S p
      dsimp only [S₁, S₂] at h1 h2
      change S.length ≤ d₁.size + d₂.size + 1
      omega
  | @implR _ Γ' Δ' φ ψ _ ih =>
      intro ρ S hnd hΓadm hΔqf hbad
      have himp := hΔqf _ List.mem_cons_self
      simp only [isPosQF, Bool.and_eq_true] at himp
      have hΔ' : ∀ δ ∈ Δ', isPosQF δ = true := fun δ hδ => hΔqf δ (List.mem_cons_of_mem _ hδ)
      -- Wait: if `¬ (P → Q)` holds classically with decidable `P`, then `P ∧ ¬ Q`.
      have h1 := ih ρ S hnd
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ by
          have : ∀ {c : Nat} (χ : ChainForm c), isPosQF χ = true → isAdmissibleAnt χ = true := by
            intro c χ
            induction χ with
            | bot | top | predP _ | relD _ _ _ => intro _; rfl
            | neg _ _ | disj _ _ _ _ | exU _ _ | allU _ _ => intro h; cases h
            | conj _ _ iha ihb =>
                intro h; simp only [isPosQF, Bool.and_eq_true] at h
                simp only [isAdmissibleAnt, Bool.and_eq_true]; exact ⟨iha h.1, ihb h.2⟩
            | impl _ _ _ ihb =>
                intro h; simp only [isPosQF, Bool.and_eq_true] at h
                simp only [isAdmissibleAnt, Bool.and_eq_true]; exact ⟨h.1, ihb h.2⟩
          exact this φ himp.1) (hΓadm γ))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ himp.2) (hΔ' δ))
        (fun c hc => by
          have hni : ¬ (ChainSat c ρ φ → ChainSat c ρ ψ) := (hbad c hc).2 _ List.mem_cons_self
          have hp : ChainSat c ρ φ := by
            cases hv : evalPosQF c ρ φ with
            | true => exact (evalPosQF_iff_chainSat c ρ himp.1).mp hv
            | false =>
                exfalso; apply hni; intro hp
                exact absurd ((evalPosQF_iff_chainSat c ρ himp.1).mpr hp) (by rw [hv]; exact Bool.false_ne_true)
          have hnq : ¬ ChainSat c ρ ψ := fun hq => hni (fun _ => hq)
          exact ⟨fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hp) ((hbad c hc).1 γ),
                 fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hnq)
                   (fun m => (hbad c hc).2 δ (List.mem_cons_of_mem _ m))⟩)
      exact Nat.le_trans h1 (Nat.le_succ _)
  | @exL _ Γ' Δ' φ d ih =>
      intro ρ S hnd hΓadm hΔqf hbad
      cases S with
      | nil => exact Nat.zero_le _
      | cons c₀ S' =>
          have hexAdm := hΓadm (.exU φ) List.mem_cons_self
          have hΓ' : ∀ γ ∈ Γ', isAdmissibleAnt γ = true := fun γ hγ => hΓadm γ (List.mem_cons_of_mem _ hγ)
          cases φ with
          | conj a b =>
              cases a with
              | relD i x z₁ =>
                  cases b with
                  | relD j z₂ y =>
                      simp only [isAdmissibleAnt, isSplitConj, decide_eq_true_eq] at hexAdm
                      obtain ⟨rfl, _, _, _, _⟩ := hexAdm
                      obtain ⟨z, hz1, hz2⟩ := (hbad c₀ List.mem_cons_self).1 _ List.mem_cons_self
                      have h1 := ih (consEnv z ρ) (c₀ :: S') hnd
                        (fun γ hγ => by
                          rcases List.mem_cons.mp hγ with rfl | hm
                          · rfl
                          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hm
                            exact isAdmissibleAnt_rename Fin.succ γ₀ (hΓ' γ₀ hγ₀))
                        (fun δ hδ => by
                          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
                          rw [isPosQF_rename]; exact hΔqf δ₀ hδ₀)
                        (fun c hc => ⟨fun γ hγ => by
                          rcases List.mem_cons.mp hγ with rfl | hm
                          · exact ⟨hz1, hz2⟩
                          · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hm
                            rw [chainSat_rename]
                            exact (hbad c hc).1 γ₀ (List.mem_cons_of_mem _ hγ₀),
                          fun δ hδ => by
                            obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
                            rw [chainSat_rename]
                            exact (hbad c hc).2 δ₀ hδ₀⟩)
                      exact Nat.le_trans h1 (Nat.le_succ _)
                  | _ => simp [isAdmissibleAnt, isSplitConj] at hexAdm
              | _ => simp [isAdmissibleAnt, isSplitConj] at hexAdm
          | _ => simp [isAdmissibleAnt, isSplitConj] at hexAdm
  | exR _ _ _ =>
      intro _ _ _ _ hΔqf _
      exact absurd (hΔqf _ List.mem_cons_self) Bool.false_ne_true
  | @allL cctx Γ' Δ' φ u d ih =>
      intro ρ S hnd hΓadm hΔqf hbad
      have hφAdm : isAdmissibleAnt φ = true := hΓadm (.allU φ) List.mem_cons_self
      have hΓ' : ∀ γ ∈ Γ', isAdmissibleAnt γ = true := fun γ hγ => hΓadm γ (List.mem_cons_of_mem _ hγ)
      have hInstAdm : isAdmissibleAnt (φ.inst0 u) = true := isAdmissibleAnt_rename _ φ hφAdm
      rcases Decidable.em (ChainForm.allU φ = stepBaseAx cctx) with hbase | hbase
      · -- Instantiating `stepBaseAx` at `u` removes at most the single threshold `c = ρ u`.
        let S' := S.filter (fun c => decide (c ≠ ρ u))
        have h1 := ih ρ S' (hnd.filter _)
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hInstAdm) (hΓ' γ))
          hΔqf
          (fun c hc => by
            obtain ⟨hcm, hne⟩ := List.mem_filter.mp hc
            have hne' : c ≠ ρ u := of_decide_eq_true hne
            refine ⟨fun γ hγ => ?_, (hbad c hcm).2⟩
            rcases List.mem_cons.mp hγ with rfl | hm
            · have hφeq : φ = .allU (.impl (.relD 0 1 0) (.impl (.predP 1) (.predP 0))) := by
                exact ChainForm.allU.inj hbase
              subst hφeq
              change ChainSat c ρ
                (.allU (.impl (.relD 0 (Fin.succ u) 0) (.impl (.predP (Fin.succ u)) (.predP 0))))
              simp only [ChainSat, stepBaseAx, ChainForm.allU.injEq, reduceCtorEq, ↓reduceIte]
              intro y hrel hpu
              change ρ u + 2 ^ 0 = y at hrel
              change ρ u ≤ c at hpu
              change y ≤ c
              omega
            · exact (hbad c hcm).1 γ (List.mem_cons_of_mem _ hm))
        have hlen := length_le_filter_ne_succ S hnd (ρ u)
        dsimp only [S'] at h1
        change S.length ≤ d.size + 1
        omega
      · -- Any other `allU` formula holds universally under `ChainSat`, so `S` passes unchanged.
        have h1 := ih ρ S hnd
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hInstAdm) (hΓ' γ))
          hΔqf
          (fun c hc => ⟨fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hm
            · have hall := (hbad c hc).1 (.allU φ) List.mem_cons_self
              simp only [ChainSat, hbase, ↓reduceIte] at hall
              rw [ChainForm.inst0, chainSat_rename]
              have heq : (fun i => ρ (Fin.cases u id i)) = consEnv (ρ u) ρ := by
                funext i; cases i using Fin.cases <;> rfl
              rw [heq]
              exact hall (ρ u)
            · exact (hbad c hc).1 γ (List.mem_cons_of_mem _ hm), (hbad c hc).2⟩)
        exact Nat.le_trans h1 (Nat.le_succ _)
  | allR _ _ =>
      intro _ _ _ _ hΔqf _
      exact absurd (hΔqf _ List.mem_cons_self) Bool.false_ne_true
  | cut hcut _ _ _ _ _ => cases hcut

private theorem chainAxioms_admissible (ctx : Nat) :
    ∀ k : Nat, ∀ γ ∈ chainAxioms ctx k, isAdmissibleAnt γ = true
  | 0, γ, hγ => by rw [List.mem_singleton.mp hγ]; rfl
  | k + 1, γ, hγ => by
      rcases List.mem_cons.mp hγ with rfl | hm
      · simp only [splitAx, isAdmissibleAnt, isSplitConj, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨rfl, trivial, rfl, rfl, ?_, ?_⟩
        · change 0 < 2 % (ctx + 3)
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · change 0 < 1 % (ctx + 3)
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · exact chainAxioms_admissible ctx k γ hm

private theorem chainAxioms_sat (c : Nat) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ k : Nat, ∀ γ ∈ chainAxioms ctx k, ChainSat c ρ γ
  | 0, γ, hγ => by
      rw [List.mem_singleton.mp hγ]
      simp only [stepBaseAx, ChainSat, ↓reduceIte]
  | k + 1, γ, hγ => by
      rcases List.mem_cons.mp hγ with rfl | hm
      · simp only [splitAx, ChainSat, stepBaseAx, ChainForm.allU.injEq, ChainForm.impl.injEq,
          ChainForm.relD.injEq, Nat.succ_ne_zero, false_and, and_false, ↓reduceIte]
        intro x y hrel
        change x + 2 ^ (k + 1) = y at hrel
        refine ⟨x + 2 ^ k, rfl, ?_⟩
        change (x + 2 ^ k) + 2 ^ k = y
        rw [Nat.pow_succ] at hrel
        omega
      · exact chainAxioms_sat c ρ k γ hm

private def natRangeDown : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natRangeDown n

private theorem natRangeDown_length (n : Nat) : (natRangeDown n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natRangeDown, ih]

private theorem mem_natRangeDown {n c : Nat} : c ∈ natRangeDown n → c < n := by
  induction n with
  | zero => intro h; cases h
  | succ n ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.lt_succ_self c
      · exact Nat.lt_succ_of_lt (ih hm)

private theorem nodup_natRangeDown (n : Nat) : (natRangeDown n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl n (mem_natRangeDown hm), ih⟩

/-- **Exponential Cut-Free Proof-Size Lower Bound (`chain_cutfree_proof_exp_lower_bound`,
`[propext, Quot.sound]`):**
Every cut-free derivation `π : ChainLKProof false (chainAntecedent k) [.predP 1]` of the `k`-th
doubling-chain sequent has proof-tree size `≥ 2 ^ k`. -/
theorem chain_cutfree_proof_exp_lower_bound (k : Nat)
    (π : ChainLKProof false (chainAntecedent k) [.predP 1]) :
    2 ^ k ≤ π.size := by
  let ρ : Fin 2 → Nat := vec2 0 (2 ^ k)
  let S : List Nat := natRangeDown (2 ^ k)
  have hnd : S.Nodup := nodup_natRangeDown (2 ^ k)
  have hAdm : ∀ γ ∈ chainAntecedent k, isAdmissibleAnt γ = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | m1
    · rfl
    · rcases List.mem_cons.mp m1 with rfl | m2
      · rfl
      · exact chainAxioms_admissible 2 k γ m2
  have hQf : ∀ δ ∈ ([.predP 1] : List (ChainForm 2)), isPosQF δ = true := fun δ hδ => by
    rw [List.mem_singleton.mp hδ]; rfl
  have hBad : ∀ c ∈ S,
      (∀ γ ∈ chainAntecedent k, ChainSat c ρ γ) ∧
      (∀ δ ∈ ([.predP 1] : List (ChainForm 2)), ¬ ChainSat c ρ δ) := by
    intro c hc
    have hclt : c < 2 ^ k := mem_natRangeDown hc
    constructor
    · intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | m1
      · change 0 + 2 ^ k = 2 ^ k; omega
      · rcases List.mem_cons.mp m1 with rfl | m2
        · change 0 ≤ c; exact Nat.zero_le c
        · exact chainAxioms_sat c ρ k γ m2
    · intro δ hδ
      rw [List.mem_singleton.mp hδ]
      change ¬ (2 ^ k ≤ c)
      omega
  have hle := chain_cutfree_covers_bad π ρ S hnd hAdm hQf hBad
  rwa [natRangeDown_length] at hle

/-- **Explicit `Ω(2^k)` Cut vs. Cut-Free Exponential Proof-Length Speedup
(`cut_vs_cutfree_exponential_speedup`, `[propext, Quot.sound]`):**
For every `k : Nat`, the explicit first-order sequent `chainAntecedent k ⊢ P(b)` has syntactic
size `≤ 16 * k + 18`, admits a linear-size (`≤ 29 * k + 11`) proof WITH cut, and requires
proof size `≥ 2 ^ k` in EVERY cut-free derivation. -/
theorem cut_vs_cutfree_exponential_speedup (k : Nat) :
    listFormSize (chainAntecedent k) + (ChainForm.predP (ctx := 2) 1).size ≤ 16 * k + 18 ∧
    (∃ d : ChainLKProof true (chainAntecedent k) [.predP 1], d.size ≤ 29 * k + 11) ∧
    (∀ d : ChainLKProof false (chainAntecedent k) [.predP 1], 2 ^ k ≤ d.size) :=
  ⟨chainAntecedent_size k,
   ⟨(chain_cut_proof_linear k).1, (chain_cut_proof_linear k).2⟩,
   chain_cutfree_proof_exp_lower_bound k⟩

end PNP.WilkieParisExpIndependence


