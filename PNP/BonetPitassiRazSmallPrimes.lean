/-
Copyright 2026 Josh Liebow-Feeser.

Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
<LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according
to those terms.
-/

import PNP.BonetPitassiRazModExpCRT

/-!
# Bonet–Pitassi–Raz (2000) Choice-Free Elementary Number Theory & Coprime Cancellation

This module provides the choice-free (`[propext, Quot.sound]`) number-theoretic foundations
used by the small-prime Chinese Remainder Theorem and `NC¹` iterated-product Frege proofs:

1. **Primality, Positive Bézout Identity & Euclid's Lemma (`Section 1`):**
   Defines decidable primality (`IsPrime`, `isPrimeBool`), computable positive Bézout coefficients
   (`bezoutPos`) without signed integers, Euclid's lemma (`isPrime_dvd_mul`), and list-product
   coprimality (`isPrime_coprime_prodList`).
2. **Erdős Central-Binomial Bound & Small Primes (`Section 2`):**
   Constructs `smallPrimes B` via `2 ^ n ≤ natBinom (2 * n) n`, `padicVal`, and Legendre's
   formula (`padicVal_fact`), certifying `2 ^ B ≤ prodList (smallPrimes B)` with every prime
   `p ≤ 2 * (B + 1) * (B + 5)` and `(smallPrimes B).length ≤ B`.
3. **Fermat's Little Theorem, Lagrange's Root Bound, Primitive Roots & Discrete Logs (`Section 3`):**
   Constructs computable `primRoot p` and `dlog p x` for every prime `p`, proving the discrete-log
   homomorphism `dlog p ((x * y) % p) = (dlog p x + dlog p y) % (p - 1)`.
4. **Propositional Frege Coprime Cancellation (`Section 4`):**
   Proves `frege_coprime_cancel_mod`: `Q * P ≡ 0 (mod q)` together with a Bézout witness for
   `gcd(P, q) = 1` yields `Q ≡ 0 (mod q)` in polynomial-size pure Frege.
-/

namespace PNP.BonetPitassiRazSmallPrimes

open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.FregeTreeAndDepth

/-! ## Section 1: Decidable Primality, Positive Bézout Identity & Euclid's Lemma -/

/-- Primality predicate via trial division up to `√p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d * d ≤ p → p % d ≠ 0

/-- Fuel-bounded trial-division helper for `isPrimeBool`. -/
def isPrimeAux (p d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
      if p < d * d then true
      else if p % d == 0 then false
      else isPrimeAux p (d + 1) fuel

/-- Computable Boolean primality test. -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && isPrimeAux p 2 p

/-- Correctness of the fuel-bounded trial-division helper `isPrimeAux`. -/
private theorem isPrimeAux_eq_true_iff (p : Nat) :
    ∀ fuel d, 2 ≤ d → p < d + fuel →
      (isPrimeAux p d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ p → p % k ≠ 0)
  | 0, d, hd, hlt => by
      dsimp only [isPrimeAux]
      constructor
      · intro _ k hdk hkk
        have h1 : 2 * d ≤ k * k := Nat.mul_le_mul (by omega) hdk
        omega
      · intro _; rfl
  | fuel + 1, d, hd, hlt => by
      dsimp only [isPrimeAux]
      if hgt : p < d * d then
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hgt))]
        constructor
        · intro _ k hdk hkk
          have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
          omega
        · intro _; rfl
      else
        rw [ite_eq_right_iff.mpr (fun hy => False.elim (hgt hy))]
        if hdiv : p % d = 0 then
          have hb : (p % d == 0) = true := beq_iff_eq.mpr hdiv
          rw [hb, ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl))]
          constructor
          · intro h; cases h
          · intro hall; exact False.elim (hall d (Nat.le_refl d) (by omega) hdiv)
        else
          have hb : (p % d == 0) = false := beq_false_of_ne hdiv
          rw [hb, ite_eq_right_iff.mpr (fun hy => Bool.noConfusion hy)]
          rw [isPrimeAux_eq_true_iff p fuel (d + 1) (by omega) (by omega)]
          constructor
          · intro h k hdk hkk
            if hkd : k = d then
              rw [hkd]; exact hdiv
            else
              exact h k (by omega) hkk
          · intro h k hdk hkk
            exact h k (by omega) hkk

/-- `isPrimeBool p = true` if and only if `IsPrime p`. -/
theorem isPrimeBool_eq_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  dsimp only [isPrimeBool, IsPrime]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, haux⟩
    exact ⟨h2, (isPrimeAux_eq_true_iff p p 2 (Nat.le_refl 2) (by omega)).mp haux⟩
  · rintro ⟨h2, hall⟩
    exact ⟨h2, (isPrimeAux_eq_true_iff p p 2 (Nat.le_refl 2) (by omega)).mpr hall⟩

/-- Equivalence of `IsPrime p` with standard divisor characterization `d ∣ p → d = 1 ∨ d = p`. -/
theorem isPrime_iff_dvd (p : Nat) :
    IsPrime p ↔ 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  constructor
  · rintro ⟨h2, hnd⟩
    refine ⟨h2, fun d ⟨q, hq⟩ => ?_⟩
    if hd0 : d = 0 then
      rw [hd0, Nat.zero_mul] at hq; exact False.elim (by omega)
    else if hd1 : d = 1 then
      exact Or.inl hd1
    else if hq1 : q = 1 then
      rw [hq1, Nat.mul_one] at hq; exact Or.inr hq.symm
    else if hq0 : q = 0 then
      rw [hq0, Nat.mul_zero] at hq; exact False.elim (by omega)
    else
      rcases Nat.lt_or_ge d q with hlt | hge
      · have hdd : d * d ≤ p := by rw [hq]; exact Nat.mul_le_mul_left d (by omega)
        have hmod : p % d = 0 := by rw [hq, Nat.mul_mod_right]
        exact False.elim (hnd d (by omega) hdd hmod)
      · have hqq : q * q ≤ p := by rw [hq]; exact Nat.mul_le_mul_right q hge
        have hmod : p % q = 0 := by rw [hq, Nat.mul_mod_left]
        exact False.elim (hnd q (by omega) hqq hmod)
  · rintro ⟨h2, hdvd⟩
    refine ⟨h2, fun d hd hdd hmod => ?_⟩
    have hdiv : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd d hdiv with rfl | hEq
    · omega
    · rw [hEq] at hdd
      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p h2
      omega

/-- Computable positive Euclidean Bézout algorithm returning `(u, v, dir)` with no signed integers. -/
def bezoutPos (a b : Nat) : Nat × Nat × Bool :=
  if hb : b = 0 then (1, 0, true)
  else
    let r := a % b
    let q := a / b
    have : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    let res := bezoutPos b r
    (res.2.1, res.1 + res.2.1 * q, !res.2.2)
termination_by b

/-- Helper: `Nat.gcd a b = Nat.gcd b (a % b)`. -/
theorem gcd_eq_gcd_mod (a b : Nat) : Nat.gcd a b = Nat.gcd b (a % b) := by
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]

/-- Specification of `bezoutPos`: exact positive Bézout equation and size bounds `u ≤ b`, `v ≤ a`. -/
theorem bezoutPos_spec (a b : Nat) :
    let res := bezoutPos a b
    (if res.2.2 then res.1 * a = res.2.1 * b + Nat.gcd a b
     else res.2.1 * b = res.1 * a + Nat.gcd a b) ∧
    (1 ≤ b → res.1 ≤ b) ∧
    (1 ≤ a → 1 ≤ b → res.2.1 ≤ a) := by
  unfold bezoutPos
  if hb : b = 0 then
    rw [dite_eq_left_iff.mpr (fun hn => False.elim (hn hb))]
    subst hb
    refine ⟨by simp [Nat.gcd_zero_right], fun h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
  else
    rw [dite_eq_right_iff.mpr (fun hy => False.elim (hb hy))]
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := bezoutPos_spec b (a % b)
    dsimp only at ih ⊢
    rcases ih with ⟨heq, hu', hv'⟩
    have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := gcd_eq_gcd_mod a b
    have heq' : if !(bezoutPos b (a % b)).2.2 then
          (bezoutPos b (a % b)).2.1 * a =
            ((bezoutPos b (a % b)).1 + (bezoutPos b (a % b)).2.1 * (a / b)) * b + Nat.gcd a b
        else
          ((bezoutPos b (a % b)).1 + (bezoutPos b (a % b)).2.1 * (a / b)) * b =
            (bezoutPos b (a % b)).2.1 * a + Nat.gcd a b := by
      let u' := (bezoutPos b (a % b)).1
      let v' := (bezoutPos b (a % b)).2.1
      have h1 : v' * a = v' * (b * (a / b)) + v' * (a % b) := by rw [← Nat.mul_add, hdm]
      have h2 : (u' + v' * (a / b)) * b = u' * b + v' * (b * (a / b)) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (a / b) b]
      cases hd : (bezoutPos b (a % b)).2.2
      · rw [hd] at heq
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
        simp only [Bool.not_false, ↓reduceIte]
        change v' * a = (u' + v' * (a / b)) * b + Nat.gcd a b
        change v' * (a % b) = u' * b + Nat.gcd b (a % b) at heq
        rw [h1, h2, heq, hgcd]; omega
      · rw [hd] at heq
        simp only [↓reduceIte] at heq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change (u' + v' * (a / b)) * b = v' * a + Nat.gcd a b
        change u' * b = v' * (a % b) + Nat.gcd b (a % b) at heq
        rw [h1, h2, heq, hgcd]; omega
    refine ⟨heq', ?_, ?_⟩
    · intro hb1
      if hr0 : a % b = 0 then
        have h0 : bezoutPos b (a % b) = (1, 0, true) := by rw [hr0]; unfold bezoutPos; simp
        change (bezoutPos b (a % b)).2.1 ≤ b
        rw [h0]; dsimp only; omega
      else
        exact hv' hb1 (Nat.pos_of_ne_zero hr0)
    · intro ha1 hb1
      if hr0 : a % b = 0 then
        have h0 : bezoutPos b (a % b) = (1, 0, true) := by rw [hr0]; unfold bezoutPos; simp
        change (bezoutPos b (a % b)).1 + (bezoutPos b (a % b)).2.1 * (a / b) ≤ a
        rw [h0]; dsimp only; omega
      else
        have h1 : (bezoutPos b (a % b)).1 ≤ a % b := hu' (Nat.pos_of_ne_zero hr0)
        have h2 : (bezoutPos b (a % b)).2.1 ≤ b := hv' hb1 (Nat.pos_of_ne_zero hr0)
        have h3 : (bezoutPos b (a % b)).2.1 * (a / b) ≤ b * (a / b) := Nat.mul_le_mul_right _ h2
        omega
termination_by b

/-- Convenience disjunction extracted from `bezoutPos_spec` for coprime positive naturals. -/
theorem bezoutPos_coprime {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    let res := bezoutPos a b
    res.1 ≤ b ∧ res.2.1 ≤ a ∧
    (res.1 * a = res.2.1 * b + 1 ∨ res.2.1 * b = res.1 * a + 1) := by
  have hs := bezoutPos_spec a b
  dsimp only at hs ⊢
  rw [hcop] at hs
  refine ⟨hs.2.1 hb, hs.2.2 ha hb, ?_⟩
  cases hdir : (bezoutPos a b).2.2
  · rw [hdir] at hs; exact Or.inr hs.1
  · rw [hdir] at hs; exact Or.inl hs.1

/-- Euclid's coprime divisibility lemma: `gcd a b = 1` and `a ∣ b * c` imply `a ∣ c`. -/
theorem coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  rcases hdvd with ⟨k, hk⟩
  have hs := bezoutPos_spec a b
  dsimp only at hs
  rw [hcop] at hs
  let u := (bezoutPos a b).1
  let v := (bezoutPos a b).2.1
  cases hdir : (bezoutPos a b).2.2
  · rw [hdir] at hs
    have heq : v * b = u * a + 1 := hs.1
    have h1 : a * (v * k) = a * (u * c) + c := by
      calc a * (v * k) = v * (a * k) := by rw [Nat.mul_left_comm]
        _ = v * (b * c) := by rw [← hk]
        _ = (v * b) * c := (Nat.mul_assoc ..).symm
        _ = (u * a + 1) * c := by rw [heq]
        _ = u * a * c + c := by rw [Nat.add_mul, Nat.one_mul]
        _ = a * (u * c) + c := by rw [Nat.mul_comm u a, Nat.mul_assoc]
    have hsub : c = a * (v * k - u * c) := by
      have hle : u * c ≤ v * k := by
        if ha0 : a = 0 then
          rw [ha0, Nat.gcd_zero_left] at hcop
          rw [ha0, Nat.zero_mul] at hk
          rw [hcop, Nat.one_mul] at hk; subst hk; omega
        else
          have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
          have : a * (u * c) ≤ a * (v * k) := by omega
          exact Nat.le_of_mul_le_mul_left this ha_pos
      rw [Nat.mul_sub_left_distrib]; omega
    exact ⟨v * k - u * c, hsub⟩
  · rw [hdir] at hs
    have heq : u * a = v * b + 1 := hs.1
    have h1 : a * (u * c) = a * (v * k) + c := by
      calc a * (u * c) = (u * a) * c := by rw [← Nat.mul_assoc, Nat.mul_comm a u]
        _ = (v * b + 1) * c := by rw [heq]
        _ = v * (b * c) + c := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        _ = v * (a * k) + c := by rw [hk]
        _ = a * (v * k) + c := by rw [Nat.mul_left_comm]
    if ha0 : a = 0 then
      rw [ha0, Nat.gcd_zero_left] at hcop
      rw [ha0, Nat.zero_mul, hcop, Nat.one_mul] at hk
      exact ⟨0, by rw [hk, Nat.mul_zero]⟩
    else
      have hsub : c = a * (u * c - v * k) := by
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hle : v * k ≤ u * c := Nat.le_of_mul_le_mul_left (by omega : a * (v * k) ≤ a * (u * c)) ha_pos
        rw [Nat.mul_sub_left_distrib]; omega
      exact ⟨u * c - v * k, hsub⟩

/-- A prime `p` not dividing `a` is coprime to `a`. -/
theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases ((isPrime_iff_dvd p).mp hp).2 _ hdvd with h1 | hp'
  · exact h1
  · have hpa : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
    exact False.elim (hnd hpa)

/-- Euclid's lemma for primes: `IsPrime p` and `p ∣ a * b` imply `p ∣ a ∨ p ∣ b`. -/
theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  if ha : a % p = 0 then
    exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  else
    have hnd : ¬(p ∣ a) := fun h => ha (Nat.mod_eq_zero_of_dvd h)
    exact Or.inr (coprime_dvd_of_dvd_mul (isPrime_coprime_of_not_dvd hp hnd) hdvd)

/-- Coprimality is closed under right multiplication: `gcd a b = 1` and `gcd a c = 1` imply `gcd a (b * c) = 1`. -/
theorem coprime_mul_right {a b c : Nat} (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have hd_a : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
  have hd_bc : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hcop_b : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have h1 : Nat.gcd (Nat.gcd a (b * c)) b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd_a
    have h2 : Nat.gcd (Nat.gcd a (b * c)) b ∣ b := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
    rw [hb] at h3
    exact Nat.dvd_one.mp h3
  have hd_c : Nat.gcd a (b * c) ∣ c := coprime_dvd_of_dvd_mul hcop_b hd_bc
  have hfin : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd hd_a hd_c
  rw [hc] at hfin
  exact Nat.dvd_one.mp hfin

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | a :: as => a * prodList as

/-- Product of positive naturals is positive. -/
theorem prodList_pos : ∀ L : List Nat, (∀ a ∈ L, 0 < a) → 0 < prodList L
  | [], _ => by dsimp only [prodList]; omega
  | a :: as, h => by
      dsimp only [prodList]
      exact Nat.mul_pos (h a (List.mem_cons_self ..))
        (prodList_pos as (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Product of an appended list equals the product of the two list products. -/
theorem prodList_append : ∀ L₁ L₂ : List Nat,
    prodList (L₁ ++ L₂) = prodList L₁ * prodList L₂
  | [], L₂ => by simp [prodList]
  | a :: as, L₂ => by
      simp only [List.cons_append, prodList, prodList_append as L₂, Nat.mul_assoc]

/-- Every element of `L` divides `prodList L`. -/
theorem dvd_prodList_of_mem : ∀ {L : List Nat} {a : Nat}, a ∈ L → a ∣ prodList L
  | [], _, h => nomatch h
  | x :: xs, a, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨prodList xs, rfl⟩
      · exact Nat.dvd_trans (dvd_prodList_of_mem hmem) (Nat.dvd_mul_left (prodList xs) x)

/-- If every element of `L` is at least `c`, then `c ^ L.length ≤ prodList L`. -/
theorem pow_length_le_prodList (c : Nat) : ∀ L : List Nat,
    (∀ a ∈ L, c ≤ a) → c ^ L.length ≤ prodList L
  | [], _ => by simp [prodList]
  | a :: as, h => by
      simp only [List.length_cons, prodList, Nat.pow_succ, Nat.mul_comm _ c]
      exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
        (pow_length_le_prodList c as (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- If every element of `L` is at most `c`, then `prodList L ≤ c ^ L.length`. -/
theorem prodList_le_pow_length (c : Nat) : ∀ L : List Nat,
    (∀ a ∈ L, a ≤ c) → prodList L ≤ c ^ L.length
  | [], _ => by simp [prodList]
  | a :: as, h => by
      simp only [List.length_cons, prodList, Nat.pow_succ, Nat.mul_comm _ c]
      exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
        (prodList_le_pow_length c as (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- If `a` is coprime to every element of `L`, then `a` is coprime to `prodList L`. -/
theorem coprime_prodList {a : Nat} : ∀ L : List Nat,
    (∀ x ∈ L, Nat.gcd a x = 1) → Nat.gcd a (prodList L) = 1
  | [], _ => by simp [prodList, Nat.gcd_one_right]
  | x :: xs, h =>
      coprime_mul_right (h x (List.mem_cons_self ..))
        (coprime_prodList xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- A prime `p` distinct from every prime in `L` is coprime to `prodList L`. -/
theorem isPrime_coprime_prodList {p : Nat} {L : List Nat}
    (hp : IsPrime p) (hL : ∀ q ∈ L, IsPrime q) (hne : ∀ q ∈ L, q ≠ p) :
    Nat.gcd p (prodList L) = 1 :=
  coprime_prodList L fun q hq =>
    isPrime_coprime_of_not_dvd hp fun hdvd => by
      rcases ((isPrime_iff_dvd q).mp (hL q hq)).2 p hdvd with h1 | hEq
      · exact False.elim (by have := hp.1; omega)
      · exact hne q hq hEq.symm

/-- List of all primes at most `N`, in strictly increasing order. -/
def primesUpTo (N : Nat) : List Nat :=
  (List.range (N + 1)).filter isPrimeBool

/-- Membership in `primesUpTo N` is exact: `p ≤ N ∧ IsPrime p`. -/
theorem mem_primesUpTo_iff (N p : Nat) : p ∈ primesUpTo N ↔ p ≤ N ∧ IsPrime p := by
  dsimp only [primesUpTo]
  rw [List.mem_filter, List.mem_range, isPrimeBool_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

/-- Choice-free cancellation of left multiplication in strict inequality. -/
private theorem lt_of_mul_lt_mul_left_cf {a b c : Nat} (h : a * b < a * c) : b < c := by
  if hbc : b < c then
    exact hbc
  else
    have hle : a * c ≤ a * b := Nat.mul_le_mul_left a (by omega)
    omega

/-- Choice-free strict monotonicity of `List.range n`. -/
private theorem pairwise_lt_range : ∀ n, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ]
      exact List.pairwise_append.mpr ⟨pairwise_lt_range n,
        List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil,
        fun a ha b hb => by
          rcases List.mem_singleton.mp hb with rfl
          exact List.mem_range.mp ha⟩

/-- Choice-free `List.filter` empty lemma. -/
private theorem filter_eq_nil_of_false {α : Type} (p : α → Bool) :
    ∀ L : List α, (∀ x ∈ L, p x = false) → L.filter p = []
  | [], _ => rfl
  | x :: xs, hall => by
      dsimp only [List.filter]
      rw [hall x (List.mem_cons_self ..)]
      exact filter_eq_nil_of_false p xs fun y hy => hall y (List.mem_cons_of_mem x hy)

/-- Choice-free single-occurrence erasure from a `List Nat`. -/
private def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseNat a xs

/-- Choice-free membership preservation under `eraseNat`. -/
private theorem mem_eraseNat_of_ne {a x : Nat} (hne : x ≠ a) :
    ∀ L : List Nat, x ∈ L → x ∈ eraseNat a L
  | [], h => nomatch h
  | y :: ys, h => by
      dsimp only [eraseNat]
      if hy : y = a then
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hy)]
        rcases List.mem_cons.mp h with rfl | hys
        · exact False.elim (hne hy)
        · exact hys
      else
        rw [ite_eq_right_iff.mpr fun hya => False.elim (hy hya)]
        rcases List.mem_cons.mp h with rfl | hys
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y (mem_eraseNat_of_ne hne ys hys)

/-- Choice-free length drop under `eraseNat` when `a ∈ L`. -/
private theorem length_eraseNat_of_mem {a : Nat} :
    ∀ L : List Nat, a ∈ L → (eraseNat a L).length + 1 = L.length
  | [], h => nomatch h
  | y :: ys, h => by
      dsimp only [eraseNat]
      if hy : y = a then
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hy)]
        rfl
      else
        rw [ite_eq_right_iff.mpr fun hya => False.elim (hy hya)]
        rcases List.mem_cons.mp h with rfl | hys
        · exact False.elim (hy rfl)
        · have ih := length_eraseNat_of_mem ys hys
          dsimp only [List.length_cons]
          omega

/-- `primesUpTo N` is strictly increasing. -/
theorem primesUpTo_pairwise_lt (N : Nat) : (primesUpTo N).Pairwise (· < ·) :=
  List.Pairwise.filter _ (pairwise_lt_range (N + 1))

/-- `primesUpTo N` has no duplicate elements. -/
theorem primesUpTo_nodup (N : Nat) : (primesUpTo N).Nodup :=
  (primesUpTo_pairwise_lt N).imp fun h => Nat.ne_of_lt h

/-! ## Section 2: Erdős Central-Binomial Bound & `smallPrimes B` -/

/-- Factorial of a natural number. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Positivity of `natFact n`. -/
theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => by dsimp only [natFact]; omega
  | n + 1 => Nat.mul_pos (by omega) (natFact_pos n)

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def natBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natBinom n k + natBinom n (k + 1)

/-- `natBinom n k = 0` whenever `n < k`. -/
theorem natBinom_eq_zero_of_lt : ∀ n k, n < k → natBinom n k = 0
  | _, 0, h => False.elim (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      dsimp only [natBinom]
      rw [natBinom_eq_zero_of_lt n k (by omega), natBinom_eq_zero_of_lt n (k + 1) (by omega)]

/-- `natBinom n n = 1`. -/
theorem natBinom_self : ∀ n, natBinom n n = 1
  | 0 => rfl
  | n + 1 => by
      dsimp only [natBinom]
      rw [natBinom_self n, natBinom_eq_zero_of_lt n (n + 1) (by omega)]

/-- Symmetry of binomial coefficients: `C(n, n - k) = C(n, k)` for `k ≤ n`. -/
theorem natBinom_symm : ∀ n k, k ≤ n → natBinom n (n - k) = natBinom n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (by omega)
  | n + 1, 0, _ => by simpa [natBinom] using natBinom_self (n + 1)
  | n + 1, k + 1, h => by
      if hkn : k = n then
        subst hkn
        rw [Nat.sub_self, natBinom_self]
        rfl
      else
        have heq : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [heq]
        dsimp only [natBinom]
        have h1 := natBinom_symm n (k + 1) (by omega)
        have h2 := natBinom_symm n k (by omega)
        have heq2 : n - k = n - (k + 1) + 1 := by omega
        rw [heq2] at h2
        rw [h1, h2, Nat.add_comm]

/-- Central binomial lower bound `2 ^ n ≤ C(2n, n)` via Pascal's recurrence and symmetry. -/
theorem two_pow_le_central_binom : ∀ n, 2 ^ n ≤ natBinom (2 * n) n
  | 0 => by simp [natBinom]
  | n + 1 => by
      have ih := two_pow_le_central_binom n
      have h1 : natBinom (2 * (n + 1)) (n + 1) =
          natBinom (2 * n + 1) n + natBinom (2 * n + 1) (n + 1) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]; rfl
      have hsym : natBinom (2 * n + 1) (n + 1) = natBinom (2 * n + 1) n := by
        have hs := natBinom_symm (2 * n + 1) n (by omega)
        rw [show 2 * n + 1 - n = n + 1 by omega] at hs
        exact hs
      have hstep : natBinom (2 * n) n ≤ natBinom (2 * n + 1) n := by
        cases n with
        | zero => simp [natBinom]
        | succ m =>
            change natBinom (2 * (m + 1)) (m + 1) ≤
              natBinom (2 * (m + 1)) m + natBinom (2 * (m + 1)) (m + 1)
            omega
      rw [Nat.pow_succ, Nat.mul_two, h1, hsym]
      omega

/-- Factorial identity `C(n, k) * k! * (n - k)! = n!` for `k ≤ n`. -/
theorem natBinom_mul_fact : ∀ n k, k ≤ n →
    natBinom n k * natFact k * natFact (n - k) = natFact n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (by omega)
  | n + 1, 0, _ => by simp [natBinom, natFact]
  | n + 1, k + 1, h => by
      if hkn : k = n then
        subst hkn
        rw [Nat.sub_self, natBinom_self]
        simp [natFact]
      else
        have ih1 := natBinom_mul_fact n k (by omega)
        have ih2 := natBinom_mul_fact n (k + 1) (by omega)
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2]
        dsimp only [natBinom]
        have hf1 : natFact (k + 1) = (k + 1) * natFact k := rfl
        have hf2 : natFact (n - k) = (n - k) * natFact (n - (k + 1)) := by
          rw [hsub1]; rfl
        have hterm1 : natBinom n k * natFact (k + 1) * natFact (n - k) = (k + 1) * natFact n := by
          calc natBinom n k * natFact (k + 1) * natFact (n - k)
              = (k + 1) * (natBinom n k * natFact k * natFact (n - k)) := by
                  rw [hf1, Nat.mul_left_comm (natBinom n k) (k + 1), Nat.mul_assoc (k + 1)]
            _ = (k + 1) * natFact n := by rw [ih1]
        have hterm2 : natBinom n (k + 1) * natFact (k + 1) * natFact (n - k) =
            (n - k) * natFact n := by
          calc natBinom n (k + 1) * natFact (k + 1) * natFact (n - k)
              = (n - k) * (natBinom n (k + 1) * natFact (k + 1) * natFact (n - (k + 1))) := by
                  rw [hf2, Nat.mul_left_comm _ (n - k)]
            _ = (n - k) * natFact n := by rw [ih2]
        rw [Nat.add_mul, Nat.add_mul, hterm1, hterm2, ← Nat.add_mul,
          show (k + 1) + (n - k) = n + 1 by omega]
        rfl

/-- Fuel-bounded `p`-adic valuation helper. -/
def padicValAux (p m : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
      if 2 ≤ p ∧ 0 < m ∧ m % p = 0 then 1 + padicValAux p (m / p) fuel else 0

/-- Computable `p`-adic valuation `v_p(m)` for natural numbers. -/
def padicVal (p m : Nat) : Nat :=
  padicValAux p m m

/-- Fuel independence of `padicValAux` once `m ≤ fuel`. -/
private theorem padicValAux_eq_of_ge (p : Nat) :
    ∀ fuel₁ fuel₂ m, m ≤ fuel₁ → m ≤ fuel₂ →
      padicValAux p m fuel₁ = padicValAux p m fuel₂
  | 0, fuel₂, m, h1, _ => by
      have hm0 : m = 0 := by omega
      subst hm0
      cases fuel₂ with
      | zero => rfl
      | succ f => dsimp only [padicValAux]; simp
  | fuel₁ + 1, 0, m, _, h2 => by
      have hm0 : m = 0 := by omega
      subst hm0
      dsimp only [padicValAux]; simp
  | fuel₁ + 1, fuel₂ + 1, m, h1, h2 => by
      dsimp only [padicValAux]
      if hc : 2 ≤ p ∧ 0 < m ∧ m % p = 0 then
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
        have hlt : m / p < m := Nat.div_lt_self hc.2.1 (by omega)
        rw [padicValAux_eq_of_ge p fuel₁ fuel₂ (m / p) (by omega) (by omega)]
      else
        rw [ite_eq_right_iff.mpr (fun hy => False.elim (hc hy)),
            ite_eq_right_iff.mpr (fun hy => False.elim (hc hy))]

/-- One-step recurrence for `padicVal p m` when `2 ≤ p`, `0 < m`, and `m % p = 0`. -/
theorem padicVal_step {p m : Nat} (hp : 2 ≤ p) (hm : 0 < m) (hdiv : m % p = 0) :
    padicVal p m = 1 + padicVal p (m / p) := by
  dsimp only [padicVal]
  cases hm_eq : m with
  | zero => omega
  | succ m' =>
      dsimp only [padicValAux]
      have hc : 2 ≤ p ∧ 0 < m' + 1 ∧ (m' + 1) % p = 0 := ⟨hp, by omega, hm_eq ▸ hdiv⟩
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
      have hlt : (m' + 1) / p < m' + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [padicValAux_eq_of_ge p m' ((m' + 1) / p) ((m' + 1) / p) (by omega) (Nat.le_refl _)]

/-- `padicVal p m = 0` when `p` does not divide `m` (or `m = 0`). -/
theorem padicVal_eq_zero_of_not_dvd {p m : Nat} (hnd : m % p ≠ 0) :
    padicVal p m = 0 := by
  dsimp only [padicVal]
  cases m with
  | zero => rfl
  | succ m' =>
      dsimp only [padicValAux]
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnd h.2.2))]

/-- `padicVal p 1 = 0` for `2 ≤ p`. -/
theorem padicVal_one {p : Nat} (hp : 2 ≤ p) : padicVal p 1 = 0 :=
  padicVal_eq_zero_of_not_dvd (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- `padicVal p p = 1` for every prime `p`. -/
theorem padicVal_prime_self {p : Nat} (hp : IsPrime p) : padicVal p p = 1 := by
  have hp2 := hp.1
  rw [padicVal_step hp2 (by omega) (Nat.mod_self p), Nat.div_self (by omega), padicVal_one hp2]

/-- `padicVal p q = 0` for distinct primes `p ≠ q`. -/
theorem padicVal_prime_other {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    padicVal p q = 0 := by
  refine padicVal_eq_zero_of_not_dvd fun hmod => ?_
  rcases ((isPrime_iff_dvd q).mp hq).2 p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hEq
  · have := hp.1; omega
  · exact hne hEq

/-- `p ^ padicVal p m` divides `m` whenever `2 ≤ p` and `0 < m`. -/
theorem pow_padicVal_dvd (p : Nat) : ∀ m, 2 ≤ p → 0 < m → p ^ padicVal p m ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hp hm
      if hdiv : m % p = 0 then
        rw [padicVal_step hp hm hdiv, Nat.add_comm, Nat.pow_succ]
        have hlt : m / p < m := Nat.div_lt_self hm (by omega)
        have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hdiv)) (by omega)
        rcases ih (m / p) hlt hp hpos with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmul : m / p * p = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
        calc m = m / p * p := hmul.symm
          _ = p ^ padicVal p (m / p) * k * p := by rw [← hk]
          _ = p ^ padicVal p (m / p) * p * k := by rw [Nat.mul_right_comm]
      else
        rw [padicVal_eq_zero_of_not_dvd hdiv, Nat.pow_zero]
        exact Nat.one_dvd m

/-- `p ^ (padicVal p m + 1)` does not divide `m` whenever `2 ≤ p` and `0 < m`. -/
theorem not_pow_succ_padicVal_dvd (p : Nat) :
    ∀ m, 2 ≤ p → 0 < m → ¬(p ^ (padicVal p m + 1) ∣ m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hp hm hdvd
      if hdiv : m % p = 0 then
        rw [padicVal_step hp hm hdiv, Nat.add_comm 1, Nat.pow_succ, Nat.pow_succ] at hdvd
        have hlt : m / p < m := Nat.div_lt_self hm (by omega)
        have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hdiv)) (by omega)
        rcases hdvd with ⟨k, hk⟩
        have hmul : m / p * p = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
        have hsub : m / p = p ^ (padicVal p (m / p) + 1) * k := by
          have h1 : m / p * p = p ^ (padicVal p (m / p) + 1) * k * p := by
            rw [hmul, Nat.pow_succ p (padicVal p (m / p)), Nat.mul_right_comm]
            exact hk
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h1
        exact ih (m / p) hlt hp hpos ⟨k, hsub⟩
      else
        rw [padicVal_eq_zero_of_not_dvd hdiv, Nat.zero_add, Nat.pow_one] at hdvd
        exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)

/-- Multiplicativity of `padicVal p` for prime `p`: `v_p(a * b) = v_p(a) + v_p(b)`. -/
theorem padicVal_mul {p : Nat} (hp : IsPrime p) :
    ∀ a b, 0 < a → 0 < b → padicVal p (a * b) = padicVal p a + padicVal p b := by
  have hp2 := hp.1
  intro a
  induction a using Nat.strongRecOn with
  | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
          intro ha hb
          if hda : a % p = 0 then
            have hdiv_ab : (a * b) % p = 0 := by rw [Nat.mul_mod, hda, Nat.zero_mul, Nat.zero_mod]
            have hlt : a / p < a := Nat.div_lt_self ha (by omega)
            have hpos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero hda)) (by omega)
            have hmul : (a * b) / p = (a / p) * b := by
              have h1 : a / p * p = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hda)
              have h2 : a * b = (a / p * b) * p := by rw [Nat.mul_right_comm, h1]
              rw [h2, Nat.mul_div_cancel _ (by omega : 0 < p)]
            rw [padicVal_step hp2 (Nat.mul_pos ha hb) hdiv_ab, hmul,
                padicVal_step hp2 ha hda, iha (a / p) hlt b hpos hb, Nat.add_assoc]
          else if hdb : b % p = 0 then
            have hdiv_ab : (a * b) % p = 0 := by rw [Nat.mul_mod, hdb, Nat.mul_zero, Nat.zero_mod]
            have hlt : b / p < b := Nat.div_lt_self hb (by omega)
            have hpos : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb (Nat.dvd_of_mod_eq_zero hdb)) (by omega)
            have hmul : (a * b) / p = a * (b / p) := by
              have h1 : b / p * p = b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdb)
              have h2 : a * b = (a * (b / p)) * p := by rw [Nat.mul_assoc, h1]
              rw [h2, Nat.mul_div_cancel _ (by omega : 0 < p)]
            rw [padicVal_step hp2 (Nat.mul_pos ha hb) hdiv_ab, hmul,
                padicVal_step hp2 hb hdb, ihb (b / p) hlt ha hpos]
            omega
          else
            have hnd : (a * b) % p ≠ 0 := fun h0 =>
              match isPrime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with
              | Or.inl h => hda (Nat.mod_eq_zero_of_dvd h)
              | Or.inr h => hdb (Nat.mod_eq_zero_of_dvd h)
            rw [padicVal_eq_zero_of_not_dvd hnd,
                padicVal_eq_zero_of_not_dvd hda,
                padicVal_eq_zero_of_not_dvd hdb]

/-- Product of prime powers `∏_{p ∈ L} p ^ padicVal p m`. -/
def primeFactorProd (L : List Nat) (m : Nat) : Nat :=
  prodList (L.map fun p => p ^ padicVal p m)

/-- `primeFactorProd` is multiplicative on positive inputs when `L` consists of primes. -/
theorem primeFactorProd_mul : ∀ L : List Nat, (∀ p ∈ L, IsPrime p) →
    ∀ a b, 0 < a → 0 < b →
      primeFactorProd L (a * b) = primeFactorProd L a * primeFactorProd L b
  | [], _, _, _, _, _ => by simp [primeFactorProd, prodList]
  | p :: ps, hL, a, b, ha, hb => by
      have hp := hL p (List.mem_cons_self ..)
      have ih := primeFactorProd_mul ps (fun q hq => hL q (List.mem_cons_of_mem p hq)) a b ha hb
      simp only [primeFactorProd, List.map_cons, prodList] at ih ⊢
      rw [padicVal_mul hp a b ha hb, Nat.pow_add, ih]
      calc p ^ padicVal p a * p ^ padicVal p b *
            (prodList (List.map (fun p => p ^ padicVal p a) ps) *
             prodList (List.map (fun p => p ^ padicVal p b) ps))
          = p ^ padicVal p a * (p ^ padicVal p b *
            prodList (List.map (fun p => p ^ padicVal p a) ps)) *
            prodList (List.map (fun p => p ^ padicVal p b) ps) := by
              rw [Nat.mul_assoc (p ^ padicVal p a), Nat.mul_assoc (p ^ padicVal p a),
                  ← Nat.mul_assoc (p ^ padicVal p b)]
        _ = p ^ padicVal p a * (prodList (List.map (fun p => p ^ padicVal p a) ps) *
            p ^ padicVal p b) *
            prodList (List.map (fun p => p ^ padicVal p b) ps) := by
              rw [Nat.mul_comm (p ^ padicVal p b)]
        _ = p ^ padicVal p a * prodList (List.map (fun p => p ^ padicVal p a) ps) *
            (p ^ padicVal p b * prodList (List.map (fun p => p ^ padicVal p b) ps)) := by
              rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (p ^ padicVal p a)]

/-- `primeFactorProd L 1 = 1` whenever every `p ∈ L` has `2 ≤ p`. -/
theorem primeFactorProd_one : ∀ L : List Nat, (∀ p ∈ L, IsPrime p) → primeFactorProd L 1 = 1
  | [], _ => rfl
  | p :: ps, hL => by
      have hp := hL p (List.mem_cons_self ..)
      have ih := primeFactorProd_one ps (fun q hq => hL q (List.mem_cons_of_mem p hq))
      simp only [primeFactorProd, List.map_cons, prodList] at ih ⊢
      rw [padicVal_one hp.1, Nat.pow_zero, Nat.one_mul, ih]

/-- `primeFactorProd L q = 1` when `q` is a prime not in `L`. -/
private theorem primeFactorProd_prime_not_mem : ∀ L : List Nat, (∀ p ∈ L, IsPrime p) →
    ∀ q, IsPrime q → q ∉ L → primeFactorProd L q = 1
  | [], _, _, _, _ => rfl
  | p :: ps, hL, q, hq, hnot => by
      have hp := hL p (List.mem_cons_self ..)
      have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hnot' : q ∉ ps := fun h => hnot (List.mem_cons_of_mem p h)
      have ih := primeFactorProd_prime_not_mem ps (fun r hr => hL r (List.mem_cons_of_mem p hr)) q hq hnot'
      simp only [primeFactorProd, List.map_cons, prodList] at ih ⊢
      rw [padicVal_prime_other hp hq hne, Nat.pow_zero, Nat.one_mul, ih]

/-- `primeFactorProd L q = q` when `q` is a prime in a duplicate-free list of primes `L`. -/
theorem primeFactorProd_prime_of_mem : ∀ L : List Nat, (∀ p ∈ L, IsPrime p) → L.Nodup →
    ∀ q, IsPrime q → q ∈ L → primeFactorProd L q = q
  | [], _, _, _, _, h => nomatch h
  | p :: ps, hL, hnd, q, hq, hmem => by
      have hp := hL p (List.mem_cons_self ..)
      have hps := fun r hr => hL r (List.mem_cons_of_mem p hr)
      rcases List.nodup_cons.mp hnd with ⟨hp_not, hnd_ps⟩
      simp only [primeFactorProd, List.map_cons, prodList]
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [padicVal_prime_self hp, Nat.pow_one]
        change q * primeFactorProd ps q = q
        rw [primeFactorProd_prime_not_mem ps hps q hq hp_not, Nat.mul_one]
      · have hne : p ≠ q := fun h => hp_not (h ▸ htail)
        rw [padicVal_prime_other hp hq hne, Nat.pow_zero, Nat.one_mul]
        exact primeFactorProd_prime_of_mem ps hps hnd_ps q hq htail

/-- Computable least prime divisor of `m ≥ 2`. -/
def leastDivAux (m d : Nat) : Nat → Nat
  | 0 => m
  | fuel + 1 => if m % d = 0 then d else leastDivAux m (d + 1) fuel

/-- Specification of `leastDivAux`: returns a prime divisor of `m` when started at `d = 2`. -/
private theorem leastDivAux_spec (m : Nat) :
    ∀ fuel d, 2 ≤ d → d ≤ m → m < d + fuel →
      (∀ k, 2 ≤ k → k < d → m % k ≠ 0) →
      IsPrime (leastDivAux m d fuel) ∧ leastDivAux m d fuel ∣ m
  | 0, d, _, hdm, hlt, _ => False.elim (by omega)
  | fuel + 1, d, hd, hdm, hlt, hmin => by
      dsimp only [leastDivAux]
      if hdiv : m % d = 0 then
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hdiv))]
        refine ⟨⟨hd, fun k hk hkk hkd => ?_⟩, Nat.dvd_of_mod_eq_zero hdiv⟩
        have hk_lt : k < d := by
          if hge : d ≤ k then
            have : 2 * d ≤ k * k := Nat.mul_le_mul (by omega) hge
            omega
          else omega
        have hk_dvd : k ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hkd) (Nat.dvd_of_mod_eq_zero hdiv)
        exact hmin k hk hk_lt (Nat.mod_eq_zero_of_dvd hk_dvd)
      else
        rw [ite_eq_right_iff.mpr (fun hy => False.elim (hdiv hy))]
        have hd1 : d + 1 ≤ m := by
          if hEq : d = m then rw [hEq, Nat.mod_self] at hdiv; exact False.elim (hdiv rfl)
          else omega
        refine leastDivAux_spec m fuel (d + 1) (by omega) hd1 (by omega) (fun k hk hkd => ?_)
        if hk_eq : k = d then rw [hk_eq]; exact hdiv
        else exact hmin k hk (by omega)

/-- Fundamental Theorem of Arithmetic factorization product: every positive `m` whose prime
divisors are all `≤ N` equals `primeFactorProd (primesUpTo N) m`. -/
theorem eq_primeFactorProd (N : Nat) :
    ∀ m, 0 < m → (∀ q, IsPrime q → q ∣ m → q ≤ N) →
      m = primeFactorProd (primesUpTo N) m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm hbound
      have hL : ∀ p ∈ primesUpTo N, IsPrime p := fun p hp => ((mem_primesUpTo_iff N p).mp hp).2
      if hm1 : m = 1 then
        subst hm1; exact (primeFactorProd_one (primesUpTo N) hL).symm
      else
        have hm2 : 2 ≤ m := by omega
        have hspec := leastDivAux_spec m m 2 (Nat.le_refl 2) hm2 (by omega) (fun _ h1 h2 => False.elim (by omega))
        let q := leastDivAux m 2 m
        have hq_prime : IsPrime q := hspec.1
        have hq_dvd : q ∣ m := hspec.2
        have hq_le : q ≤ N := hbound q hq_prime hq_dvd
        have hq_mem : q ∈ primesUpTo N := (mem_primesUpTo_iff N q).mpr ⟨hq_le, hq_prime⟩
        have hlt : m / q < m := Nat.div_lt_self hm (by have := hq_prime.1; omega)
        have hpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hq_dvd) (by have := hq_prime.1; omega)
        have hfac : m = q * (m / q) := (Nat.mul_div_cancel' hq_dvd).symm
        have ih_sub := ih (m / q) hlt hpos (fun r hr hrd =>
          hbound r hr (Nat.dvd_trans hrd ⟨q, by rw [Nat.mul_comm]; exact hfac⟩))
        rw [hfac, primeFactorProd_mul (primesUpTo N) hL q (m / q) (by have := hq_prime.1; omega) hpos,
            primeFactorProd_prime_of_mem (primesUpTo N) hL (primesUpTo_nodup N) q hq_prime hq_mem,
            ← ih_sub]

/-- Truncated Legendre sum `∑_{i=0}^{k-1} ⌊m / p^(i+1)⌋`. -/
def legendreSumAux (p m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => legendreSumAux p m k + m / p ^ (k + 1)

/-- Legendre sum up to `k = m`. -/
def legendreSum (p m : Nat) : Nat :=
  legendreSumAux p m m

/-- Helper: `⌊(m + 1) / d⌋ = ⌊m / d⌋ + (if d ∣ (m + 1) then 1 else 0)` for `0 < d`. -/
private theorem succ_div_eq (m d : Nat) (hd : 0 < d) :
    (m + 1) / d = m / d + if (m + 1) % d = 0 then 1 else 0 := by
  have h1 := Nat.div_add_mod m d
  have h2 := Nat.div_add_mod (m + 1) d
  have hm1 := Nat.mod_lt m hd
  have hm2 := Nat.mod_lt (m + 1) hd
  if h0 : (m + 1) % d = 0 then
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h0))]
    rw [h0, Nat.add_zero] at h2
    have hlt : d * (m / d) < d * ((m + 1) / d) := by omega
    have hle : m / d + 1 ≤ (m + 1) / d := lt_of_mul_lt_mul_left_cf hlt
    have hgt : d * ((m + 1) / d) < d * (m / d + 2) := by
      rw [Nat.mul_add, Nat.mul_two]; omega
    have hle2 : (m + 1) / d < m / d + 2 := lt_of_mul_lt_mul_left_cf hgt
    omega
  else
    rw [ite_eq_right_iff.mpr (fun hy => False.elim (h0 hy)), Nat.add_zero]
    have hle1 : m / d ≤ (m + 1) / d := Nat.div_le_div_right (by omega)
    have hlt : d * ((m + 1) / d) < d * (m / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hle2 : (m + 1) / d < m / d + 1 := lt_of_mul_lt_mul_left_cf hlt
    omega

/-- Counting powers of `p` dividing `n`: equals `min k (padicVal p n)`. -/
private theorem count_pow_dvd_eq (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    ∀ k, legendreSumAux p n k - legendreSumAux p (n - 1) k = min k (padicVal p n) := by
  intro k
  induction k with
  | zero => simp [legendreSumAux]
  | succ k ih =>
      dsimp only [legendreSumAux]
      have hn_eq : n = (n - 1) + 1 := by omega
      have hmono : legendreSumAux p (n - 1) k ≤ legendreSumAux p n k := by
        clear ih
        induction k with
        | zero => exact Nat.le_refl 0
        | succ j ihj =>
            dsimp only [legendreSumAux]
            exact Nat.add_le_add ihj (Nat.div_le_div_right (by omega))
      have hd_pos : 0 < p ^ (k + 1) := Nat.pow_pos (by omega)
      have hstep : n / p ^ (k + 1) = (n - 1) / p ^ (k + 1) + if n % p ^ (k + 1) = 0 then 1 else 0 := by
        have hs := succ_div_eq (n - 1) (p ^ (k + 1)) hd_pos
        rw [← hn_eq] at hs; exact hs
      have hdiv_iff : n % p ^ (k + 1) = 0 ↔ k + 1 ≤ padicVal p n := by
        constructor
        · intro h0
          if hlt : padicVal p n < k + 1 then
            have hpow_dvd : p ^ (padicVal p n + 1) ∣ p ^ (k + 1) :=
              Nat.pow_dvd_pow p (by omega)
            exact False.elim (not_pow_succ_padicVal_dvd p n hp hn
              (Nat.dvd_trans hpow_dvd (Nat.dvd_of_mod_eq_zero h0)))
          else omega
        · intro hle
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_padicVal_dvd p n hp hn))
      rw [hstep]
      if hle : k + 1 ≤ padicVal p n then
        have h0 : n % p ^ (k + 1) = 0 := hdiv_iff.mpr hle
        rw [ite_eq_left_iff.mpr (fun hn' => False.elim (hn' h0))]
        rw [Nat.min_eq_left (by omega : k ≤ padicVal p n)] at ih
        rw [Nat.min_eq_left hle]
        have hsub : ∀ a b c : Nat, b ≤ a → (a + (c + 1)) - (b + c) = (a - b) + 1 :=
          fun _ _ _ _ => by omega
        rw [hsub _ _ _ hmono, ih]
      else
        have h0 : n % p ^ (k + 1) ≠ 0 := fun h => hle (hdiv_iff.mp h)
        rw [ite_eq_right_iff.mpr (fun hy => False.elim (h0 hy))]
        rw [Nat.min_eq_right (by omega : padicVal p n ≤ k)] at ih
        rw [Nat.min_eq_right (by omega : padicVal p n ≤ k + 1)]
        have hsub : ∀ a b c : Nat, b ≤ a → (a + (c + 0)) - (b + c) = a - b :=
          fun _ _ _ _ => by omega
        rw [hsub _ _ _ hmono, ih]

/-- `padicVal p n ≤ n` for `2 ≤ p` and `0 < n`. -/
private theorem padicVal_le_self {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) : padicVal p n ≤ n := by
  have h1 : padicVal p n < 2 ^ padicVal p n := Nat.lt_two_pow_self
  have h2 : 2 ^ padicVal p n ≤ p ^ padicVal p n := Nat.pow_le_pow_left hp _
  have h3 : p ^ padicVal p n ≤ n := Nat.le_of_dvd hn (pow_padicVal_dvd p n hp hn)
  omega

/-- Monotonicity: `legendreSumAux p m k = legendreSumAux p m m` once `m ≤ k` and `2 ≤ p`. -/
private theorem legendreSumAux_eq_of_ge {p m : Nat} (hp : 2 ≤ p) :
    ∀ k, m ≤ k → legendreSumAux p m k = legendreSumAux p m m := by
  intro k
  induction k with
  | zero =>
      intro h
      have hm0 : m = 0 := by omega
      rw [hm0]
  | succ k ih =>
      intro hle
      if hEq : m = k + 1 then
        rw [hEq]
      else
        dsimp only [legendreSumAux]
        have hlt : m < p ^ (k + 1) := by
          have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
          have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp _
          omega
        rw [Nat.div_eq_of_lt hlt, Nat.add_zero, ih (by omega)]

/-- Legendre's formula: `v_p(m!) = legendreSum p m` for every prime `p`. -/
theorem padicVal_fact {p : Nat} (hp : IsPrime p) :
    ∀ m, padicVal p (natFact m) = legendreSum p m
  | 0 => by dsimp only [natFact, legendreSum, legendreSumAux]; exact padicVal_one hp.1
  | m + 1 => by
      dsimp only [natFact, legendreSum]
      rw [padicVal_mul hp (m + 1) (natFact m) (by omega) (natFact_pos m),
          padicVal_fact hp m]
      dsimp only [legendreSum]
      have hc := count_pow_dvd_eq p (m + 1) hp.1 (by omega) (m + 1)
      rw [Nat.add_sub_cancel] at hc
      have hmin : min (m + 1) (padicVal p (m + 1)) = padicVal p (m + 1) :=
        Nat.min_eq_right (padicVal_le_self hp.1 (by omega))
      rw [hmin] at hc
      have hge := legendreSumAux_eq_of_ge (m := m) hp.1 (m + 1) (by omega)
      have hmono : ∀ j, legendreSumAux p m j ≤ legendreSumAux p (m + 1) j := by
        intro j
        induction j with
        | zero => exact Nat.le_refl 0
        | succ j ihj =>
            dsimp only [legendreSumAux]
            exact Nat.add_le_add ihj (Nat.div_le_div_right (by omega))
      have hmono_m := hmono (m + 1)
      rw [hge] at hc hmono_m
      omega

/-- Helper: `2 * n / d - 2 * (n / d) ≤ 1`, and equals `0` when `2 * n < d`. -/
private theorem central_binom_legendre_term (n d : Nat) :
    2 * n / d - 2 * (n / d) ≤ 1 ∧ 2 * (n / d) ≤ 2 * n / d := by
  if hd : d = 0 then
    subst hd
    rw [Nat.div_zero, Nat.div_zero]
    exact ⟨Nat.zero_le 1, Nat.le_refl 0⟩
  else
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have h1 := Nat.div_add_mod n d
    have h2 := Nat.div_add_mod (2 * n) d
    have hm1 := Nat.mod_lt n hd_pos
    have hm2 := Nat.mod_lt (2 * n) hd_pos
    have hlow : d * (2 * (n / d)) ≤ d * (2 * n / d) := by
      have hmul : d * (2 * (n / d)) = 2 * (d * (n / d)) := by rw [Nat.mul_left_comm]
      have h2n : 2 * (d * (n / d)) + 2 * (n % d) = 2 * n := by omega
      have hlt : 2 * n / d * d + 2 * n % d = 2 * n := by rw [Nat.mul_comm]; exact h2
      have hrem : 2 * n % d < d := hm2
      if hgt : 2 * n / d < 2 * (n / d) then
        have hle : 2 * n / d + 1 ≤ 2 * (n / d) := by omega
        have hm := Nat.mul_le_mul_left d hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      else
        exact Nat.mul_le_mul_left d (by omega)
    have hhigh : d * (2 * n / d) < d * (2 * (n / d) + 2) := by
      have : d * (2 * (n / d) + 2) = 2 * (d * (n / d)) + 2 * d := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm d 2]
      omega
    have hl := Nat.le_of_mul_le_mul_left hlow hd_pos
    have hh := lt_of_mul_lt_mul_left_cf hhigh
    exact ⟨by omega, hl⟩

/-- Kummer/Erdős prime-power bound on the central binomial coefficient:
`p ^ v_p(C(2n, n)) ≤ 2 * n` for every prime `p` and `1 ≤ n`. -/
theorem padicVal_central_binom_pow_le {p n : Nat} (hp : IsPrime p) (hn : 1 ≤ n) :
    p ^ padicVal p (natBinom (2 * n) n) ≤ 2 * n := by
  have hbin_pos : 0 < natBinom (2 * n) n := by
    have h := two_pow_le_central_binom n
    have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hfac := natBinom_mul_fact (2 * n) n (by omega)
  rw [show 2 * n - n = n by omega] at hfac
  have hv_eq : padicVal p (natBinom (2 * n) n) + 2 * padicVal p (natFact n) =
      padicVal p (natFact (2 * n)) := by
    have h1 := congrArg (padicVal p) hfac
    rw [padicVal_mul hp _ _ (Nat.mul_pos hbin_pos (natFact_pos n)) (natFact_pos n),
        padicVal_mul hp _ _ hbin_pos (natFact_pos n)] at h1
    omega
  rw [padicVal_fact hp n, padicVal_fact hp (2 * n)] at hv_eq
  dsimp only [legendreSum] at hv_eq
  rw [← legendreSumAux_eq_of_ge (m := n) hp.1 (2 * n) (by omega)] at hv_eq
  -- Prove by induction on `k` that if `2 * n < p ^ k`, then
  -- `legendreSumAux p (2 * n) k - 2 * legendreSumAux p n k ≤ t` where `t = max j with p ^ j ≤ 2 * n`.
  -- Even simpler: prove `∀ k, p ^ (legendreSumAux p (2 * n) k - 2 * legendreSumAux p n k) ≤ 2 * n`
  -- AND `2 * legendreSumAux p n k ≤ legendreSumAux p (2 * n) k`!
  have hmain : ∀ k, 2 * legendreSumAux p n k ≤ legendreSumAux p (2 * n) k ∧
      (legendreSumAux p (2 * n) k - 2 * legendreSumAux p n k ≤ k ∧
       p ^ (legendreSumAux p (2 * n) k - 2 * legendreSumAux p n k) ≤ 2 * n) := by
    intro k
    induction k with
    | zero =>
        simp only [legendreSumAux, Nat.mul_zero, Nat.sub_self, Nat.pow_zero]
        exact ⟨Nat.le_refl 0, Nat.le_refl 0, by omega⟩
    | succ k ih =>
        dsimp only [legendreSumAux]
        rcases ih with ⟨hle, htk, hpow⟩
        have hterm := central_binom_legendre_term n (p ^ (k + 1))
        refine ⟨by omega, by omega, ?_⟩
        if hbig : 2 * n < p ^ (k + 1) then
          have hd1 : 2 * n / p ^ (k + 1) = 0 := Nat.div_eq_of_lt hbig
          have hd2 : n / p ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hd1, hd2, Nat.add_zero, Nat.add_zero]
          exact hpow
        else
          have hle_pow : p ^ (k + 1) ≤ 2 * n := by omega
          have hpow_mono : p ^ (legendreSumAux p (2 * n) k + 2 * n / p ^ (k + 1) -
              2 * (legendreSumAux p n k + n / p ^ (k + 1))) ≤ p ^ (k + 1) :=
            Nat.pow_le_pow_right (by have := hp.1; omega) (by omega)
          exact Nat.le_trans hpow_mono hle_pow
  have h2n := hmain (2 * n)
  have hdiff : padicVal p (natBinom (2 * n) n) =
      legendreSumAux p (2 * n) (2 * n) - 2 * legendreSumAux p n (2 * n) := by omega
  rw [hdiff]
  exact h2n.2.2

/-- Polynomial upper bound on primes needed for `smallPrimes B`: `2 * (B + 1) * (B + 5)`. -/
def smallPrimesBound (B : Nat) : Nat :=
  2 * (B + 1) * (B + 5)

/-- Helper: `smallPrimesBound B ≤ 2 ^ (B + 5)` for all `B`. -/
theorem smallPrimesBound_le_two_pow (B : Nat) : smallPrimesBound B ≤ 2 ^ (B + 5) := by
  induction B with
  | zero =>
      dsimp only [smallPrimesBound]
      have h25 : 2 ^ 5 = 32 := rfl
      omega
  | succ B ih =>
      dsimp only [smallPrimesBound] at ih ⊢
      rw [show B + 1 + 5 = (B + 5) + 1 by omega, Nat.pow_succ, Nat.mul_two]
      cases B with
      | zero =>
          have h25 : 2 ^ 5 = 32 := rfl
          omega
      | succ B' =>
          have hsq : 2 * (B' + 1 + 1 + 1) * (B' + 1 + 5 + 1) ≤
              2 * (2 * (B' + 1 + 1) * (B' + 1 + 5)) := by
            have hl : 2 * (B' + 1 + 1 + 1) * (B' + 1 + 5 + 1) =
                2 * (B' * B') + 20 * B' + 42 := by
              have h1 : (B' + 3) * (B' + 7) = B' * B' + 10 * B' + 21 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              rw [show B' + 1 + 1 + 1 = B' + 3 by omega, show B' + 1 + 5 + 1 = B' + 7 by omega,
                  Nat.mul_assoc 2, h1, Nat.mul_add, Nat.mul_add]; omega
            have hr : 2 * (2 * (B' + 1 + 1) * (B' + 1 + 5)) =
                4 * (B' * B') + 32 * B' + 48 := by
              have h1 : (B' + 2) * (B' + 6) = B' * B' + 8 * B' + 12 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              rw [show B' + 1 + 1 = B' + 2 by omega, show B' + 1 + 5 = B' + 6 by omega,
                  Nat.mul_assoc 2 (B' + 2), h1, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
              have : 2 * (2 * (B' * B')) = 4 * (B' * B') := by rw [← Nat.mul_assoc]
              omega
            omega
          omega

/-- Helper: `smallPrimesBound B ≤ 16 * (B + 16) ^ 2`. -/
theorem smallPrimesBound_le_quad (B : Nat) : smallPrimesBound B ≤ 16 * (B + 16) ^ 2 := by
  dsimp only [smallPrimesBound]
  rw [Nat.pow_two]
  have h1 : (B + 1) * (B + 5) ≤ (B + 16) * (B + 16) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * ((B + 1) * (B + 5)) ≤ 16 * ((B + 16) * (B + 16)) := Nat.mul_le_mul (by omega) h1
  rw [← Nat.mul_assoc 2] at h2
  exact h2

/-- Erdős prime-counting lower bound: `B ≤ (primesUpTo (smallPrimesBound B)).length`. -/
theorem le_primesUpTo_length (B : Nat) :
    B ≤ (primesUpTo (smallPrimesBound B)).length := by
  let k := B + 5
  let n := k * (B + 1)
  have hN_eq : 2 * n = smallPrimesBound B := by
    dsimp only [n, k, smallPrimesBound]
    rw [Nat.mul_assoc, Nat.mul_comm (B + 5) (B + 1), ← Nat.mul_assoc]
  have hN_le : 2 * n ≤ 2 ^ k := by rw [hN_eq]; exact smallPrimesBound_le_two_pow B
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (by omega)
  have hbin_pos : 0 < natBinom (2 * n) n := by
    have h := two_pow_le_central_binom n
    have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  -- Every prime divisor of `C(2n, n)` divides `(2n)!`, hence is `≤ 2n`.
  have hdiv_bound : ∀ q, IsPrime q → q ∣ natBinom (2 * n) n → q ≤ smallPrimesBound B := by
    intro q hq hqd
    have hfac := natBinom_mul_fact (2 * n) n (by omega)
    have hq_fact : q ∣ natFact (2 * n) := by
      rw [← hfac]
      exact Nat.dvd_trans hqd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    have hfact_le : ∀ m, q ∣ natFact m → q ≤ m := by
      intro m
      induction m with
      | zero =>
          intro h; dsimp only [natFact] at h
          have := Nat.dvd_one.mp h; have := hq.1; omega
      | succ m ihm =>
          intro h; dsimp only [natFact] at h
          rcases isPrime_dvd_mul hq h with h1 | h2
          · exact Nat.le_of_dvd (by omega) h1
          · exact Nat.le_trans (ihm h2) (by omega)
    rw [← hN_eq]
    exact hfact_le (2 * n) hq_fact
  have hpf := eq_primeFactorProd (smallPrimesBound B) (natBinom (2 * n) n) hbin_pos hdiv_bound
  have hprod_le : primeFactorProd (primesUpTo (smallPrimesBound B)) (natBinom (2 * n) n) ≤
      (2 ^ k) ^ (primesUpTo (smallPrimesBound B)).length := by
    dsimp only [primeFactorProd]
    have hlen : (List.map (fun p => p ^ padicVal p (natBinom (2 * n) n))
        (primesUpTo (smallPrimesBound B))).length = (primesUpTo (smallPrimesBound B)).length :=
      List.length_map ..
    rw [← hlen]
    refine prodList_le_pow_length (2 ^ k) _ fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨p, hp_mem, rfl⟩
    have hp := ((mem_primesUpTo_iff _ p).mp hp_mem).2
    exact Nat.le_trans (padicVal_central_binom_pow_le hp hn_pos) hN_le
  have hpow_le : 2 ^ n ≤ 2 ^ (k * (primesUpTo (smallPrimesBound B)).length) := by
    have hbin_le : natBinom (2 * n) n ≤ (2 ^ k) ^ (primesUpTo (smallPrimesBound B)).length := by
      rw [hpf]; exact hprod_le
    rw [← Nat.pow_mul] at hbin_le
    exact Nat.le_trans (two_pow_le_central_binom n) hbin_le
  have hexp_le : n ≤ k * (primesUpTo (smallPrimesBound B)).length := by
    if hgt : k * (primesUpTo (smallPrimesBound B)).length < n then
      let e := k * (primesUpTo (smallPrimesBound B)).length
      have h1 : 2 ^ e < 2 ^ (e + 1) := by
        rw [Nat.pow_succ 2 e, Nat.mul_two]; have := Nat.two_pow_pos e; omega
      have h2 : 2 ^ (e + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ n ≤ 2 ^ e := hpow_le
      omega
    else omega
  have hB1 : B + 1 ≤ (primesUpTo (smallPrimesBound B)).length :=
    Nat.le_of_mul_le_mul_left hexp_le (by omega : 0 < k)
  omega

/-- Take the minimal prefix of `L` whose product multiplied by `acc` reaches `T`. -/
def takeUntilProd (T acc : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => if T ≤ acc then [] else p :: takeUntilProd T (acc * p) ps

/-- Minimal prefix of primes whose product reaches `2 ^ B`. -/
def smallPrimes (B : Nat) : List Nat :=
  takeUntilProd (2 ^ B) 1 (primesUpTo (smallPrimesBound B))

/-- Helper: `takeUntilProd T acc L = []` whenever `T ≤ acc`. -/
private theorem takeUntilProd_eq_nil_of_ge {T acc : Nat} (h : T ≤ acc) :
    ∀ L, takeUntilProd T acc L = []
  | [] => rfl
  | p :: ps => by dsimp only [takeUntilProd]; rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]

/-- Helper properties of `takeUntilProd`. -/
private theorem takeUntilProd_spec (T : Nat) :
    ∀ L acc, 1 ≤ acc → (∀ p ∈ L, 2 ≤ p) →
      (∀ p ∈ takeUntilProd T acc L, p ∈ L) ∧
      (L.Pairwise (· < ·) → (takeUntilProd T acc L).Pairwise (· < ·)) ∧
      (T ≤ acc * prodList L → T ≤ acc * prodList (takeUntilProd T acc L)) ∧
      (∀ M, 1 ≤ M → (∀ p ∈ L, p ≤ M) → acc < T →
        acc * prodList (takeUntilProd T acc L) < T * M) ∧
      (∀ k, T ≤ acc * 2 ^ k → (takeUntilProd T acc L).length ≤ k)
  | [], acc, _, _ => by
      dsimp only [takeUntilProd, prodList]
      refine ⟨(fun _ h => nomatch h), (fun _ => List.Pairwise.nil), (fun h => h),
              (fun M hM _ hlt => ?_), (fun _ _ => Nat.zero_le _)⟩
      rw [Nat.mul_one]
      have h1 : T ≤ T * M := Nat.le_mul_of_pos_right T hM
      omega
  | p :: ps, acc, hacc, hge2 => by
      dsimp only [takeUntilProd]
      have hp2 : 2 ≤ p := hge2 p (List.mem_cons_self ..)
      have hps2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => hge2 q (List.mem_cons_of_mem p hq)
      if hdone : T ≤ acc then
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hdone))]
        refine ⟨(fun _ h => nomatch h), (fun _ => List.Pairwise.nil),
                (fun _ => by change T ≤ acc * 1; rw [Nat.mul_one]; exact hdone),
                (fun _ _ _ hlt => False.elim (by omega)),
                (fun _ _ => Nat.zero_le _)⟩
      else
        rw [ite_eq_right_iff.mpr (fun hy => False.elim (hdone hy))]
        have ih := takeUntilProd_spec T ps (acc * p) (Nat.mul_pos hacc (by omega)) hps2
        rcases ih with ⟨hmem, hpw, hge, hlt_M, hlen⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | htail
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem p (hmem q htail)
        · intro hLpw
          rcases List.pairwise_cons.mp hLpw with ⟨hpl, hps_pw⟩
          exact List.pairwise_cons.mpr ⟨fun q hq => hpl q (hmem q hq), hpw hps_pw⟩
        · intro htot
          dsimp only [prodList] at htot ⊢
          rw [← Nat.mul_assoc] at htot ⊢
          exact hge htot
        · intro M hM hleM _
          dsimp only [prodList]
          rw [← Nat.mul_assoc]
          if hnow : T ≤ acc * p then
            rw [takeUntilProd_eq_nil_of_ge hnow ps]
            dsimp only [prodList]
            rw [Nat.mul_one]
            have h1 : acc * p < T * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            have h2 : T * p ≤ T * M := Nat.mul_le_mul_left T (hleM p (List.mem_cons_self ..))
            omega
          else
            exact hlt_M M hM (fun q hq => hleM q (List.mem_cons_of_mem p hq)) (by omega)
        · intro k hk
          cases k with
          | zero =>
              rw [Nat.pow_zero, Nat.mul_one] at hk
              exact False.elim (hdone hk)
          | succ k' =>
              dsimp only [List.length_cons]
              have hk' : T ≤ acc * p * 2 ^ k' := by
                have h2 : acc * 2 ^ (k' + 1) = acc * 2 * 2 ^ k' := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
                have h3 : acc * 2 * 2 ^ k' ≤ acc * p * 2 ^ k' :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left acc hp2)
                omega
              have := hlen k' hk'
              omega

/-- Master specification of `smallPrimes B`:
every element is prime and `≤ smallPrimesBound B`, strictly increasing, `(smallPrimes B).length ≤ B`,
and `2 ^ B ≤ prodList (smallPrimes B) < 2 ^ B * (smallPrimesBound B + 1)`. -/
theorem smallPrimes_spec (B : Nat) :
    (∀ p ∈ smallPrimes B, IsPrime p) ∧
    (smallPrimes B).Pairwise (· < ·) ∧
    (∀ p ∈ smallPrimes B, p ≤ smallPrimesBound B) ∧
    2 ^ B ≤ prodList (smallPrimes B) ∧
    prodList (smallPrimes B) < 2 ^ B * (smallPrimesBound B + 1) ∧
    (smallPrimes B).length ≤ B := by
  let L := primesUpTo (smallPrimesBound B)
  have hge2 : ∀ p ∈ L, 2 ≤ p := fun p hp => ((mem_primesUpTo_iff _ p).mp hp).2.1
  have hsp := takeUntilProd_spec (2 ^ B) L 1 (Nat.le_refl 1) hge2
  rcases hsp with ⟨hmem, hpw, hge, hlt_M, hlen⟩
  have hL_prod : 2 ^ B ≤ 1 * prodList L := by
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (le_primesUpTo_length B))
      (pow_length_le_prodList 2 L hge2)
  refine ⟨fun p hp => ((mem_primesUpTo_iff _ p).mp (hmem p hp)).2,
          hpw (primesUpTo_pairwise_lt _),
          fun p hp => ((mem_primesUpTo_iff _ p).mp (hmem p hp)).1,
          ?_, ?_, ?_⟩
  · have h := hge hL_prod; rw [Nat.one_mul] at h; exact h
  · if hB : B = 0 then
      subst hB
      have hnil : smallPrimes 0 = [] := takeUntilProd_eq_nil_of_ge (by decide : 2 ^ 0 ≤ 1) L
      rw [hnil]; dsimp only [prodList, smallPrimesBound]; omega
    else
      have h1lt : 1 < 2 ^ B := by
        have h1 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hM : 1 ≤ smallPrimesBound B :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have h := hlt_M (smallPrimesBound B) hM (fun p hp => ((mem_primesUpTo_iff _ p).mp hp).1) h1lt
      rw [Nat.one_mul] at h
      have hadd : 2 ^ B * smallPrimesBound B ≤ 2 ^ B * (smallPrimesBound B + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact Nat.lt_of_lt_of_le h hadd
  · exact hlen B (by rw [Nat.one_mul]; exact Nat.le_refl _)

/-! ## Section 3: Fermat's Little Theorem, Lagrange's Root Bound, `primRoot` & `dlog` -/

/-- Modular exponentiation `a ^ e mod p`. -/
def powMod (a : Nat) : Nat → Nat → Nat
  | 0, p => 1 % p
  | e + 1, p => (a * powMod a e p) % p

/-- `powMod a e p = a ^ e % p`. -/
theorem powMod_eq_pow_mod (a : Nat) : ∀ e p, powMod a e p = a ^ e % p
  | 0, p => by simp [powMod]
  | e + 1, p => by
      dsimp only [powMod]
      rw [powMod_eq_pow_mod a e p, Nat.pow_succ, Nat.mul_comm (a ^ e) a,
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- `powMod a e p < p` whenever `0 < p`. -/
theorem powMod_lt {a e p : Nat} (hp : 0 < p) : powMod a e p < p := by
  rw [powMod_eq_pow_mod]; exact Nat.mod_lt _ hp

/-- `powMod a (e₁ + e₂) p = (powMod a e₁ p * powMod a e₂ p) % p`. -/
theorem powMod_add (a e₁ e₂ p : Nat) :
    powMod a (e₁ + e₂) p = (powMod a e₁ p * powMod a e₂ p) % p := by
  rw [powMod_eq_pow_mod, powMod_eq_pow_mod, powMod_eq_pow_mod, Nat.pow_add, Nat.mul_mod]

/-- `powMod (powMod a e₁ p) e₂ p = powMod a (e₁ * e₂) p`. -/
theorem powMod_mul (a e₁ e₂ p : Nat) :
    powMod (powMod a e₁ p) e₂ p = powMod a (e₁ * e₂) p := by
  rw [powMod_eq_pow_mod, powMod_eq_pow_mod, powMod_eq_pow_mod, Nat.pow_mul]
  induction e₂ with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

/-- `powMod (a % p) e p = powMod a e p`. -/
theorem powMod_mod_left (a e p : Nat) : powMod (a % p) e p = powMod a e p := by
  induction e with
  | zero => rfl
  | succ k ih =>
      dsimp only [powMod]
      rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- If `IsPrime p` and `a % p ≠ 0`, then `powMod a e p ≠ 0`. -/
theorem powMod_ne_zero {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∀ e, powMod a e p ≠ 0
  | 0 => by
      dsimp only [powMod]
      rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; omega
  | e + 1 => by
      dsimp only [powMod]
      intro h0
      have hdvd : p ∣ a * powMod a e p := Nat.dvd_of_mod_eq_zero h0
      rcases isPrime_dvd_mul hp hdvd with h1 | h2
      · exact ha (Nat.mod_eq_zero_of_dvd h1)
      · exact powMod_ne_zero hp ha e (Nat.mod_eq_zero_of_dvd h2 |> fun hm => by
          rw [Nat.mod_eq_of_lt (powMod_lt (by have := hp.1; omega))] at hm; exact hm)

/-- Helper: every prime `q` dividing `natFact m` satisfies `q ≤ m`. -/
private theorem prime_le_of_dvd_fact {q : Nat} (hq : IsPrime q) :
    ∀ m, q ∣ natFact m → q ≤ m
  | 0, h => by
      dsimp only [natFact] at h
      have := Nat.dvd_one.mp h; have := hq.1; omega
  | m + 1, h => by
      dsimp only [natFact] at h
      rcases isPrime_dvd_mul hq h with h1 | h2
      · exact Nat.le_of_dvd (by omega) h1
      · exact Nat.le_trans (prime_le_of_dvd_fact hq m h2) (by omega)

/-- For prime `p` and `1 ≤ k < p`, `p` divides `natBinom p k`. -/
theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ natBinom p k := by
  have hfac := natBinom_mul_fact p k (by omega)
  have hp_fact : p ∣ natFact p := by
    have heq : p = (p - 1) + 1 := by have := hp.1; omega
    rw [heq]; exact ⟨natFact (p - 1), rfl⟩
  rw [← hfac] at hp_fact
  rcases isPrime_dvd_mul hp hp_fact with h1 | h2
  · rcases isPrime_dvd_mul hp h1 with h3 | h4
    · exact h3
    · exact False.elim (by have := prime_le_of_dvd_fact hp k h4; omega)
  · exact False.elim (by have := prime_le_of_dvd_fact hp (p - k) h2; omega)

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- `sumList (L₁ ++ L₂) = sumList L₁ + sumList L₂`. -/
theorem sumList_append : ∀ L₁ L₂, sumList (L₁ ++ L₂) = sumList L₁ + sumList L₂
  | [], L₂ => by simp [sumList]
  | x :: xs, L₂ => by simp only [List.cons_append, sumList, sumList_append xs L₂, Nat.add_assoc]

/-- Binomial sum `∑_{k=0}^{m-1} f k`. -/
def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => finSum f m + f m

/-- Distributive law for `finSum`. -/
private theorem mul_finSum (c : Nat) (f : Nat → Nat) :
    ∀ m, c * finSum f m = finSum (fun k => c * f k) m
  | 0 => by simp [finSum]
  | m + 1 => by dsimp only [finSum]; rw [Nat.mul_add, mul_finSum c f m]

/-- Additive law for `finSum`. -/
private theorem finSum_add (f g : Nat → Nat) :
    ∀ m, finSum f m + finSum g m = finSum (fun k => f k + g k) m
  | 0 => rfl
  | m + 1 => by dsimp only [finSum]; rw [← finSum_add f g m]; omega

/-- Index shift for `finSum`: `finSum f (m + 1) = f 0 + finSum (fun k => f (k + 1)) m`. -/
private theorem finSum_succ_shift (f : Nat → Nat) :
    ∀ m, finSum f (m + 1) = f 0 + finSum (fun k => f (k + 1)) m
  | 0 => by simp [finSum]
  | m + 1 => by
      change finSum f (m + 1) + f (m + 1) = f 0 + (finSum (fun k => f (k + 1)) m + f (m + 1))
      rw [finSum_succ_shift f m, Nat.add_assoc]

/-- Binomial theorem `(a + 1) ^ n = ∑_{k=0}^n C(n, k) * a ^ k`. -/
theorem add_one_pow_eq_finSum (a : Nat) :
    ∀ n, (a + 1) ^ n = finSum (fun k => natBinom n k * a ^ k) (n + 1)
  | 0 => by simp [finSum, natBinom]
  | n + 1 => by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, add_one_pow_eq_finSum a n]
      have hmul : finSum (fun k => natBinom n k * a ^ k) (n + 1) * a =
          finSum (fun k => natBinom n k * a ^ (k + 1)) (n + 1) := by
        rw [Nat.mul_comm, mul_finSum]
        congr 1; funext k
        rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm a]
      rw [hmul, finSum_succ_shift (fun k => natBinom (n + 1) k * a ^ k) (n + 1)]
      rw [finSum_succ_shift (fun k => natBinom n k * a ^ k) n]
      have h0 : natBinom (n + 1) 0 * a ^ 0 = natBinom n 0 * a ^ 0 := by simp [natBinom]
      rw [h0]
      have htail : finSum (fun k => natBinom n k * a ^ (k + 1)) (n + 1) +
          finSum (fun k => natBinom n (k + 1) * a ^ (k + 1)) n =
          finSum (fun k => natBinom (n + 1) (k + 1) * a ^ (k + 1)) (n + 1) := by
        have hpad : finSum (fun k => natBinom n (k + 1) * a ^ (k + 1)) n =
            finSum (fun k => natBinom n (k + 1) * a ^ (k + 1)) (n + 1) := by
          dsimp only [finSum]
          rw [natBinom_eq_zero_of_lt n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
        rw [hpad, finSum_add]
        congr 1; funext k
        dsimp only [natBinom]; rw [Nat.add_mul]
      omega

/-- Divisibility of a `finSum` when every term is divisible by `p`. -/
private theorem dvd_finSum {p : Nat} (f : Nat → Nat) :
    ∀ m, (∀ k, k < m → p ∣ f k) → p ∣ finSum f m
  | 0, _ => ⟨0, rfl⟩
  | m + 1, h => Nat.dvd_add (dvd_finSum f m (fun k hk => h k (by omega))) (h m (by omega))

/-- Freshman's dream modulo a prime `p`: `(a + 1) ^ p % p = (a ^ p + 1) % p`. -/
theorem freshman_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [add_one_pow_eq_finSum a p]
  dsimp only [finSum]
  rw [natBinom_self, Nat.one_mul]
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  rw [hp_eq, finSum_succ_shift (fun k => natBinom ((p - 1) + 1) k * a ^ k) (p - 1)]
  rw [← hp_eq]
  simp only [natBinom, Nat.pow_zero, Nat.mul_one]
  have hmid : p ∣ finSum (fun k => natBinom p (k + 1) * a ^ (k + 1)) (p - 1) :=
    dvd_finSum _ (p - 1) fun k hk =>
      Nat.dvd_mul_right_of_dvd (prime_dvd_binom hp (by omega) (by omega)) _
  rcases hmid with ⟨q, hq⟩
  rw [hq, show 1 + p * q + a ^ p = (a ^ p + 1) + p * q by omega, Nat.add_mul_mod_self_left]

/-- Fermat's Little Theorem (additive form): `a ^ p % p = a % p` for every prime `p`. -/
theorem fermat_pow_mod {p : Nat} (hp : IsPrime p) : ∀ a, a ^ p % p = a % p
  | 0 => by
      have heq : p = (p - 1) + 1 := by have := hp.1; omega
      rw [heq, Nat.pow_succ, Nat.mul_zero]
  | a + 1 => by
      rw [freshman_dream hp a, Nat.add_mod, fermat_pow_mod hp a, ← Nat.add_mod]

/-- Fermat's Little Theorem: `powMod a (p - 1) p = 1` for every prime `p` and `a % p ≠ 0`. -/
theorem fermat_little {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    powMod a (p - 1) p = 1 := by
  rw [powMod_eq_pow_mod]
  have hf := fermat_pow_mod hp a
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have hpow : a ^ p = a * a ^ (p - 1) := by
    conv => lhs; rw [hp_eq, Nat.pow_succ, Nat.mul_comm]
  have ha_pos : 1 ≤ a := by
    if h0 : a = 0 then subst h0; simp at ha
    else omega
  have hpow_pos : 1 ≤ a ^ (p - 1) := Nat.pow_pos (by omega)
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hsub : a * a ^ (p - 1) - a = a * (a ^ (p - 1) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [← hsub, ← hpow]
    have h1 := Nat.div_add_mod (a ^ p) p
    have h2 := Nat.div_add_mod a p
    rw [hf] at h1
    have hge : a ≤ a ^ p := by
      rw [hpow]; exact Nat.le_mul_of_pos_right a hpow_pos
    have hqle : a / p ≤ a ^ p / p := Nat.div_le_div_right hge
    refine ⟨a ^ p / p - a / p, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  rcases isPrime_dvd_mul hp hdvd with h1 | h2
  · exact False.elim (ha (Nat.mod_eq_zero_of_dvd h1))
  · rcases h2 with ⟨k, hk⟩
    have heq : a ^ (p - 1) = 1 + p * k := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.1; omega)]

/-- Evaluate a polynomial (LSB-first coefficient list) modulo `p`. -/
def evalPolyMod (p : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => (c + x * evalPolyMod p cs x) % p

/-- Pointwise addition of polynomials modulo `p`. -/
def polyAddMod (p : Nat) : List Nat → List Nat → List Nat
  | [], qs => qs.map (· % p)
  | ps, [] => ps.map (· % p)
  | a :: ps, b :: qs => ((a + b) % p) :: polyAddMod p ps qs

/-- Scalar multiplication of a polynomial modulo `p`. -/
def polyScaleMod (p r : Nat) (P : List Nat) : List Nat :=
  P.map fun c => (r * c) % p

/-- Evaluation of `polyScaleMod`. -/
private theorem evalPolyMod_scale (p r : Nat) :
    ∀ P x, evalPolyMod p (polyScaleMod p r P) x = (r * evalPolyMod p P x) % p
  | [], _ => by simp [polyScaleMod, evalPolyMod]
  | c :: cs, x => by
      change ((r * c) % p + x * evalPolyMod p (polyScaleMod p r cs) x) % p =
        (r * ((c + x * evalPolyMod p cs x) % p)) % p
      rw [evalPolyMod_scale p r cs x]
      have h1 : (r * c % p + x * (r * evalPolyMod p cs x % p)) % p =
          (r * c + r * (x * evalPolyMod p cs x)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod,
            ← Nat.add_mod, Nat.mul_left_comm x r]
      rw [h1, ← Nat.mul_add]
      rw [Nat.mul_mod r ((c + x * evalPolyMod p cs x) % p), Nat.mod_mod, ← Nat.mul_mod]

/-- Reducing every polynomial coefficient modulo `p` preserves `evalPolyMod`. -/
private theorem evalPolyMod_map_mod (p : Nat) :
    ∀ P x, evalPolyMod p (P.map (· % p)) x = evalPolyMod p P x
  | [], _ => rfl
  | c :: cs, x => by
      change (c % p + x * evalPolyMod p (cs.map (· % p)) x) % p =
        (c + x * evalPolyMod p cs x) % p
      rw [evalPolyMod_map_mod p cs x, Nat.add_mod (c % p), Nat.mod_mod, ← Nat.add_mod]

/-- Evaluation of `polyAddMod`. -/
private theorem evalPolyMod_add (p : Nat) :
    ∀ P Q x, evalPolyMod p (polyAddMod p P Q) x =
      (evalPolyMod p P x + evalPolyMod p Q x) % p
  | [], [], _ => by simp [polyAddMod, evalPolyMod]
  | [], b :: qs, x => by
      dsimp only [polyAddMod]
      rw [evalPolyMod_map_mod, evalPolyMod, Nat.zero_add]
      change (b + x * evalPolyMod p qs x) % p = (b + x * evalPolyMod p qs x) % p % p
      exact (Nat.mod_mod _ _).symm
  | a :: ps, [], x => by
      dsimp only [polyAddMod]
      rw [evalPolyMod_map_mod, evalPolyMod, Nat.add_zero]
      change (a + x * evalPolyMod p ps x) % p = (a + x * evalPolyMod p ps x) % p % p
      exact (Nat.mod_mod _ _).symm
  | a :: ps, b :: qs, x => by
      simp only [polyAddMod, evalPolyMod]
      rw [evalPolyMod_add p ps qs x]
      have h1 : ((a + b) % p + x * ((evalPolyMod p ps x + evalPolyMod p qs x) % p)) % p =
          ((a + x * evalPolyMod p ps x) + (b + x * evalPolyMod p qs x)) % p := by
        rw [Nat.add_mod ((a + b) % p), Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod,
            ← Nat.add_mod, Nat.mul_add]
        congr 1; omega
      rw [h1, Nat.add_mod (a + x * evalPolyMod p ps x), ← Nat.add_mod]

/-- Synthetic quotient of `P(X) - P(r)` by `(X - r)` modulo `p`. -/
def polyDivLinear (p r : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: cs => polyAddMod p cs (polyScaleMod p r (polyDivLinear p r cs))

/-- Length of `polyAddMod`. -/
private theorem length_polyAddMod (p : Nat) :
    ∀ P Q, (polyAddMod p P Q).length = max P.length Q.length
  | [], qs => by simp [polyAddMod]
  | _ :: ps, [] => by simp [polyAddMod]
  | _ :: ps, _ :: qs => by
      simp only [polyAddMod, List.length_cons, length_polyAddMod p ps qs]
      omega

/-- Length of `polyDivLinear`: strictly decreases by `1` on nonempty polynomials. -/
private theorem length_polyDivLinear (p r : Nat) :
    ∀ P, (polyDivLinear p r P).length = P.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c :: cs => by
      dsimp only [polyDivLinear]
      rw [length_polyAddMod, polyScaleMod, List.length_map, length_polyDivLinear p r (c :: cs)]
      simp only [List.length_cons]
      omega

/-- Last coefficient of a polynomial (default `0`). -/
def polyLead (P : List Nat) : Nat :=
  P.getLastD 0

/-- Helper: `getLastD` on `a :: xs` ignores `a` whenever `xs ≠ []`. -/
private theorem getLastD_cons_ne_nil (a d : Nat) :
    ∀ xs : List Nat, xs ≠ [] → (a :: xs).getLastD d = xs.getLastD d
  | [], h => False.elim (h rfl)
  | _ :: _, _ => rfl

/-- Helper: `polyLead` of `polyAddMod` preserves `polyLead P` when `Q.length < P.length`. -/
private theorem polyLead_polyAddMod_of_lt (p : Nat) :
    ∀ P Q, Q.length < P.length → polyLead (polyAddMod p P Q) = polyLead P % p
  | [], _, h => False.elim (by simp at h)
  | [a], [], _ => by simp [polyAddMod, polyLead]
  | a :: b :: ps, [], _ => by
      have ih := polyLead_polyAddMod_of_lt p (b :: ps) [] (by simp)
      dsimp only [polyAddMod, polyLead] at ih ⊢
      rw [List.map_cons, getLastD_cons_ne_nil (a % p) 0 ((b :: ps).map (· % p)) (by simp),
          getLastD_cons_ne_nil a 0 (b :: ps) (by simp)]
      exact ih
  | a :: b :: ps, _ :: qs, h => by
      have ih := polyLead_polyAddMod_of_lt p (b :: ps) qs (by simp at h; omega)
      dsimp only [polyAddMod, polyLead] at ih ⊢
      have hne : polyAddMod p (b :: ps) qs ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [length_polyAddMod] at hlen
        have hge : (b :: ps).length ≤ max (b :: ps).length qs.length := Nat.le_max_left _ _
        dsimp only [List.length] at hlen hge
        omega
      rw [getLastD_cons_ne_nil _ 0 _ hne, getLastD_cons_ne_nil _ 0 _ (by simp)]
      exact ih
  | [_], _ :: _, h => False.elim (by simp at h)

/-- `polyDivLinear` preserves the leading coefficient modulo `p` when `2 ≤ P.length`. -/
private theorem polyLead_polyDivLinear (p r : Nat) :
    ∀ P, 2 ≤ P.length → polyLead (polyDivLinear p r P) = polyLead P % p
  | _ :: c :: cs, _ => by
      dsimp only [polyDivLinear]
      have hlt : (polyScaleMod p r (polyDivLinear p r (c :: cs))).length < (c :: cs).length := by
        rw [polyScaleMod, List.length_map, length_polyDivLinear]
        simp
      rw [polyLead_polyAddMod_of_lt p (c :: cs) _ hlt]
      simp [polyLead]

/-- Subtraction-free synthetic division identity modulo `p`:
`P(x) + r * Q(x) ≡ P(r) + x * Q(x) (mod p)`. -/
private theorem evalPolyMod_divLinear (p r : Nat) :
    ∀ P x, (evalPolyMod p P x + r * evalPolyMod p (polyDivLinear p r P) x) % p =
      (evalPolyMod p P r + x * evalPolyMod p (polyDivLinear p r P) x) % p
  | [], _ => by simp [polyDivLinear, evalPolyMod]
  | [c], _ => by simp [polyDivLinear, evalPolyMod]
  | c :: a :: cs, x => by
      let tail := a :: cs
      let Q' := polyDivLinear p r tail
      have ih := evalPolyMod_divLinear p r tail x
      change (evalPolyMod p (c :: tail) x + r * evalPolyMod p (polyAddMod p tail (polyScaleMod p r Q')) x) % p =
        (evalPolyMod p (c :: tail) r + x * evalPolyMod p (polyAddMod p tail (polyScaleMod p r Q')) x) % p
      rw [evalPolyMod_add, evalPolyMod_scale]
      dsimp only [evalPolyMod]
      have h1 : ((c + x * evalPolyMod p tail x) % p +
          r * ((evalPolyMod p tail x + r * evalPolyMod p Q' x % p) % p)) % p =
          (c + x * evalPolyMod p tail x + r * (evalPolyMod p tail x + r * evalPolyMod p Q' x)) % p := by
        have hA : (evalPolyMod p tail x + r * evalPolyMod p Q' x % p) % p =
            (evalPolyMod p tail x + r * evalPolyMod p Q' x) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hA, Nat.add_mod ((c + x * evalPolyMod p tail x) % p), Nat.mod_mod,
            Nat.mul_mod r, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have h2 : ((c + r * evalPolyMod p tail r) % p +
          x * ((evalPolyMod p tail x + r * evalPolyMod p Q' x % p) % p)) % p =
          (c + x * evalPolyMod p tail x + r * (evalPolyMod p tail r + x * evalPolyMod p Q' x)) % p := by
        have hA : (evalPolyMod p tail x + r * evalPolyMod p Q' x % p) % p =
            (evalPolyMod p tail x + r * evalPolyMod p Q' x) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hA, Nat.add_mod ((c + r * evalPolyMod p tail r) % p), Nat.mod_mod,
            Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add, Nat.mul_add,
            Nat.mul_left_comm x r]
        congr 1; omega
      rw [h1, h2, Nat.add_mod (c + x * evalPolyMod p tail x),
          Nat.add_mod (c + x * evalPolyMod p tail x),
          Nat.mul_mod r (evalPolyMod p tail x + r * evalPolyMod p Q' x),
          Nat.mul_mod r (evalPolyMod p tail r + x * evalPolyMod p Q' x),
          ih]

/-- Counting helper: number of elements in a `Nodup` list `A` that lie in `B` is bounded by `B.length`. -/
private theorem length_le_of_subset_nodup :
    ∀ {A B : List Nat}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hnd, hsub => by
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_as⟩
      have haB : a ∈ B := hsub a (List.mem_cons_self ..)
      let B' := eraseNat a B
      have hsub' : ∀ x ∈ as, x ∈ B' := fun x hx => by
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        exact mem_eraseNat_of_ne hne B (hsub x (List.mem_cons_of_mem a hx))
      have hlen_B' : B'.length + 1 = B.length := length_eraseNat_of_mem B haB
      have ih := length_le_of_subset_nodup hnd_as hsub'
      dsimp only [List.length_cons]
      omega

/-- Lagrange's root bound over `𝔽_p`: a polynomial of length `d + 1` with nonzero leading
coefficient modulo prime `p` has at most `d` roots in `{0, ..., p - 1}`. -/
theorem lagrange_root_bound {p : Nat} (hp : IsPrime p) :
    ∀ n (P : List Nat), P.length = n + 1 → polyLead P % p ≠ 0 →
      ((List.range p).filter fun x => decide (evalPolyMod p P x = 0)).length ≤ n
  | 0, P, hlen, hlead => by
      cases P with
      | nil => dsimp only [List.length] at hlen; omega
      | cons c cs =>
          cases cs with
          | nil =>
              simp only [polyLead, List.getLastD_cons, List.getLastD_nil] at hlead
              have hnil : (List.range p).filter (fun x => decide (evalPolyMod p [c] x = 0)) = [] := by
                apply filter_eq_nil_of_false
                intro x _
                exact decide_eq_false (by
                  dsimp only [evalPolyMod]; rw [Nat.mul_zero, Nat.add_zero]; exact hlead)
              rw [hnil]; exact Nat.le_refl 0
          | cons _ _ => dsimp only [List.length] at hlen; omega
  | n + 1, P, hlen, hlead => by
      let R := (List.range p).filter fun x => decide (evalPolyMod p P x = 0)
      cases hR : R with
      | nil => change R.length ≤ n + 1; rw [hR]; exact Nat.zero_le _
      | cons r rs =>
          have hr_mem : r ∈ R := by rw [hR]; exact List.mem_cons_self ..
          have hr_filt := List.mem_filter.mp hr_mem
          have hr_lt : r < p := List.mem_range.mp hr_filt.1
          have hr_root : evalPolyMod p P r = 0 := decide_eq_true_eq.mp hr_filt.2
          let Q := polyDivLinear p r P
          have hQ_len : Q.length = n + 1 := by rw [length_polyDivLinear, hlen]; omega
          have hQ_lead : polyLead Q % p ≠ 0 := by
            rw [polyLead_polyDivLinear p r P (by omega), Nat.mod_mod]
            exact hlead
          have ih := lagrange_root_bound hp n Q hQ_len hQ_lead
          let RQ := (List.range p).filter fun x => decide (evalPolyMod p Q x = 0)
          have hR_nd : R.Nodup := ((pairwise_lt_range _).filter _).imp Nat.ne_of_lt
          rw [hR] at hR_nd
          rcases List.nodup_cons.mp hR_nd with ⟨hr_not_rs, hrs_nd⟩
          have hrs_sub : ∀ x ∈ rs, x ∈ RQ := by
            intro x hx
            have hxR : x ∈ R := by rw [hR]; exact List.mem_cons_of_mem r hx
            have hxf := List.mem_filter.mp hxR
            have hx_lt : x < p := List.mem_range.mp hxf.1
            have hx_root : evalPolyMod p P x = 0 := decide_eq_true_eq.mp hxf.2
            have hxr : x ≠ r := fun h => hr_not_rs (h ▸ hx)
            have hdiv_eq : (r * evalPolyMod p Q x) % p = (x * evalPolyMod p Q x) % p := by
              have h0 := evalPolyMod_divLinear p r P x
              rw [hr_root, hx_root, Nat.zero_add, Nat.zero_add] at h0
              exact h0
            have hQ0 : evalPolyMod p Q x = 0 := by
              have hQ_lt : evalPolyMod p Q x < p := by
                cases Q with
                | nil => dsimp only [evalPolyMod]; have := hp.1; omega
                | cons _ _ => dsimp only [evalPolyMod]; exact Nat.mod_lt _ (by have := hp.1; omega)
              have hmod0 : evalPolyMod p Q x % p = 0 := by
                rcases Nat.lt_or_ge r x with hrx | hxr_le
                · have hd : p ∣ (x - r) * evalPolyMod p Q x := by
                    have hsub : x * evalPolyMod p Q x - r * evalPolyMod p Q x =
                        (x - r) * evalPolyMod p Q x := (Nat.sub_mul ..).symm
                    rw [← hsub]
                    have hge : r * evalPolyMod p Q x ≤ x * evalPolyMod p Q x :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h1 := Nat.div_add_mod (x * evalPolyMod p Q x) p
                    have h2 := Nat.div_add_mod (r * evalPolyMod p Q x) p
                    rw [hdiv_eq] at h2
                    have hqle : r * evalPolyMod p Q x / p ≤ x * evalPolyMod p Q x / p :=
                      Nat.div_le_div_right hge
                    have hpm : p * (r * evalPolyMod p Q x / p) ≤ p * (x * evalPolyMod p Q x / p) :=
                      Nat.mul_le_mul_left p hqle
                    refine ⟨x * evalPolyMod p Q x / p - r * evalPolyMod p Q x / p, ?_⟩
                    rw [Nat.mul_sub_left_distrib]
                    omega
                  rcases isPrime_dvd_mul hp hd with h1 | h2
                  · have hpos : 0 < x - r := by omega
                    have := Nat.le_of_dvd hpos h1; omega
                  · exact Nat.mod_eq_zero_of_dvd h2
                · have hxr_lt : x < r := by omega
                  have hd : p ∣ (r - x) * evalPolyMod p Q x := by
                    have hsub : r * evalPolyMod p Q x - x * evalPolyMod p Q x =
                        (r - x) * evalPolyMod p Q x := (Nat.sub_mul ..).symm
                    rw [← hsub]
                    have hge : x * evalPolyMod p Q x ≤ r * evalPolyMod p Q x :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h1 := Nat.div_add_mod (r * evalPolyMod p Q x) p
                    have h2 := Nat.div_add_mod (x * evalPolyMod p Q x) p
                    rw [hdiv_eq] at h1
                    have hqle : x * evalPolyMod p Q x / p ≤ r * evalPolyMod p Q x / p :=
                      Nat.div_le_div_right hge
                    have hpm : p * (x * evalPolyMod p Q x / p) ≤ p * (r * evalPolyMod p Q x / p) :=
                      Nat.mul_le_mul_left p hqle
                    refine ⟨r * evalPolyMod p Q x / p - x * evalPolyMod p Q x / p, ?_⟩
                    rw [Nat.mul_sub_left_distrib]
                    omega
                  rcases isPrime_dvd_mul hp hd with h1 | h2
                  · have hpos : 0 < r - x := by omega
                    have := Nat.le_of_dvd hpos h1; omega
                  · exact Nat.mod_eq_zero_of_dvd h2
              rw [Nat.mod_eq_of_lt hQ_lt] at hmod0
              exact hmod0
            exact List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, decide_eq_true_eq.mpr hQ0⟩
          have hrs_le : rs.length ≤ RQ.length := length_le_of_subset_nodup hrs_nd hrs_sub
          have hRQ_le : RQ.length ≤ n := ih
          change R.length ≤ n + 1
          rw [hR, List.length_cons]
          omega

/-- Polynomial `X ^ d - 1` modulo `p`: `[p - 1, 0, ..., 0, 1]` of length `d + 1`. -/
def polyPowSubOne (p d : Nat) : List Nat :=
  (p - 1) :: (List.replicate (d - 1) 0 ++ [1])

/-- Helper: `evalPolyMod p (List.replicate k 0 ++ [1]) x = powMod x k p`. -/
private theorem evalPolyMod_monomial (p x : Nat) :
    ∀ k, evalPolyMod p (List.replicate k 0 ++ [1]) x = powMod x k p
  | 0 => by simp [evalPolyMod, powMod]
  | k + 1 => by
      simp only [List.replicate_succ, List.cons_append, evalPolyMod, Nat.zero_add,
                 evalPolyMod_monomial p x k, powMod]

/-- Corollary of Lagrange's bound: `x ^ d ≡ 1 (mod p)` has at most `d` roots in `{1, ..., p - 1}`. -/
theorem countRootsPow_le {p d : Nat} (hp : IsPrime p) (hd : 1 ≤ d) :
    (((List.range (p - 1)).map (· + 1)).filter fun x => decide (powMod x d p = 1)).length ≤ d := by
  let P := polyPowSubOne p d
  have hlen : P.length = d + 1 := by
    dsimp only [P, polyPowSubOne]; simp; omega
  have hlead : polyLead P % p ≠ 0 := by
    dsimp only [P, polyPowSubOne, polyLead]
    have hlast : ∀ k, (List.replicate k 0 ++ [1]).getLastD 0 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.replicate_succ, List.cons_append,
              getLastD_cons_ne_nil 0 0 _ (by simp)]
          exact ih
    have hcons : ((p - 1) :: (List.replicate (d - 1) 0 ++ [1])).getLastD 0 = 1 := by
      rw [getLastD_cons_ne_nil (p - 1) 0 _ (by simp)]
      exact hlast (d - 1)
    rw [hcons, Nat.mod_eq_of_lt (by have := hp.1; omega)]; omega
  have hlag := lagrange_root_bound hp d P hlen hlead
  let A := ((List.range (p - 1)).map (· + 1)).filter fun x => decide (powMod x d p = 1)
  let B := (List.range p).filter fun x => decide (evalPolyMod p P x = 0)
  have hA_nd : A.Nodup := by
    have hpw : ((List.range (p - 1)).map (· + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact (pairwise_lt_range _).imp fun h => by omega
    exact (hpw.filter _).imp Nat.ne_of_lt
  have hsub : ∀ x ∈ A, x ∈ B := by
    intro x hx
    have hxf := List.mem_filter.mp hx
    rcases List.mem_map.mp hxf.1 with ⟨y, hy, rfl⟩
    have hy_lt : y < p - 1 := List.mem_range.mp hy
    have hpow1 : powMod (y + 1) d p = 1 := decide_eq_true_eq.mp hxf.2
    have hev : evalPolyMod p P (y + 1) = 0 := by
      dsimp only [P, polyPowSubOne, evalPolyMod]
      rw [evalPolyMod_monomial]
      have hd_eq : d = (d - 1) + 1 := by omega
      have hxm : ((y + 1) * powMod (y + 1) (d - 1) p) % p = 1 := by
        rw [hd_eq] at hpow1; exact hpow1
      rw [Nat.add_mod, hxm, show (p - 1) % p + 1 = p by
        rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; have := hp.1; omega, Nat.mod_self]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true_eq.mpr hev⟩
  exact Nat.le_trans (length_le_of_subset_nodup hA_nd hsub) hlag

/-- Multiplicative order of `a` modulo `p` (returns `0` if `a` has no order in `[1..p-1]`). -/
def multOrd (p a : Nat) : Nat :=
  (((List.range (p - 1)).map (· + 1)).find? fun d => decide (powMod a d p = 1)).getD 0

/-- Basic specification of `multOrd p a` for prime `p` and `a % p ≠ 0`. -/
theorem multOrd_spec {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    1 ≤ multOrd p a ∧ multOrd p a ≤ p - 1 ∧
    powMod a (multOrd p a) p = 1 ∧
    (∀ d, 1 ≤ d → d < multOrd p a → powMod a d p ≠ 1) := by
  let L := (List.range (p - 1)).map (· + 1)
  have hex : ∃ d ∈ L, decide (powMod a d p = 1) = true :=
    ⟨p - 1, List.mem_map.mpr ⟨p - 2, List.mem_range.mpr (by have := hp.1; omega), by have := hp.1; omega⟩,
     decide_eq_true_eq.mpr (fermat_little hp ha)⟩
  cases hfind : L.find? (fun d => decide (powMod a d p = 1)) with
  | none =>
      rcases hex with ⟨d, hd, htrue⟩
      exact False.elim (by have := List.find?_eq_none.mp hfind d hd; rw [htrue] at this; exact this rfl)
  | some d₀ =>
      have hord : multOrd p a = d₀ := by dsimp only [multOrd]; rw [hfind]; rfl
      rw [hord]
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : powMod a d₀ p = 1 :=
        decide_eq_true_eq.mp (List.find?_some (p := fun d => decide (powMod a d p = 1)) hfind)
      rcases List.mem_map.mp hmem with ⟨k₀, hk₀, rfl⟩
      have hk₀_lt : k₀ < p - 1 := List.mem_range.mp hk₀
      refine ⟨by omega, by omega, hpred, fun d hd1 hdlt h1 => ?_⟩
      -- Show `find?` would have stopped at `d` before `k₀ + 1`!
      have haux : ∀ (M : List Nat) (x : Nat), M.Pairwise (· < ·) →
          M.find? (fun y => decide (powMod a y p = 1)) = some x →
          ∀ y ∈ M, y < x → powMod a y p ≠ 1 := by
        intro M
        induction M with
        | nil => intro _ _ hf; cases hf
        | cons u us ih =>
            intro x hpw hf y hy hlt hpow
            rcases List.pairwise_cons.mp hpw with ⟨hult, hus_pw⟩
            dsimp only [List.find?] at hf
            cases hu : decide (powMod a u p = 1) with
            | true =>
                rw [hu] at hf
                have hux : u = x := Option.some.inj hf
                subst hux
                rcases List.mem_cons.mp hy with rfl | hmem_us
                · omega
                · have := hult y hmem_us; omega
            | false =>
                rw [hu] at hf
                rcases List.mem_cons.mp hy with rfl | hmem_us
                · have : decide (powMod a y p = 1) = true := decide_eq_true_eq.mpr hpow
                  rw [hu] at this; exact Bool.noConfusion this
                · exact ih x hus_pw hf y hmem_us hlt hpow
      have hL_pw : L.Pairwise (· < ·) := by
        dsimp only [L]; rw [List.pairwise_map]; exact (pairwise_lt_range _).imp fun h => by omega
      have hd_mem : d ∈ L := List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
      exact haux L (k₀ + 1) hL_pw hfind d hd_mem hdlt h1

/-- Exact divisibility characterization of `multOrd p a`: `powMod a n p = 1 ↔ multOrd p a ∣ n`. -/
theorem powMod_eq_one_iff_multOrd_dvd {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) (n : Nat) :
    powMod a n p = 1 ↔ multOrd p a ∣ n := by
  have hsp := multOrd_spec hp ha
  let d := multOrd p a
  constructor
  · intro h1
    have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
    have hrem : powMod a (n % d) p = 1 := by
      have hmul : powMod a (d * (n / d)) p = 1 := by
        rw [← powMod_mul, hsp.2.2.1, powMod_eq_pow_mod, Nat.one_pow,
            Nat.mod_eq_of_lt (by have := hp.1; omega)]
      have hadd := powMod_add a (d * (n / d)) (n % d) p
      rw [hdm, h1, hmul, Nat.one_mul, Nat.mod_eq_of_lt (powMod_lt (by have := hp.1; omega))] at hadd
      exact hadd.symm
    have hlt : n % d < d := Nat.mod_lt n (by omega)
    if hr0 : n % d = 0 then
      exact Nat.dvd_of_mod_eq_zero hr0
    else
      exact False.elim (hsp.2.2.2 (n % d) (by omega) hlt hrem)
  · rintro ⟨k, rfl⟩
    rw [← powMod_mul, hsp.2.2.1, powMod_eq_pow_mod, Nat.one_pow,
        Nat.mod_eq_of_lt (by have := hp.1; omega)]

/-- Distinctness of powers `powMod a i p` for `0 ≤ i < multOrd p a`. -/
theorem powMod_inj_lt_multOrd {p a i j : Nat} (hp : IsPrime p) (ha : a % p ≠ 0)
    (hi : i < multOrd p a) (hj : j < multOrd p a) (heq : powMod a i p = powMod a j p) :
    i = j := by
  have hstep : ∀ u v, u < multOrd p a → v < multOrd p a → u ≤ v →
      powMod a u p = powMod a v p → u = v := by
    intro u v hu hv huv hEq
    if hlt : u < v then
      have hdiff : powMod a (v - u) p = 1 := by
        have hadd := powMod_add a u (v - u) p
        rw [show u + (v - u) = v by omega, ← hEq] at hadd
        -- Cancel `powMod a u p` modulo prime `p`!
        have hu_pos : 0 < powMod a u p := Nat.pos_of_ne_zero (powMod_ne_zero hp ha u)
        have hvu_pos : 0 < powMod a (v - u) p := Nat.pos_of_ne_zero (powMod_ne_zero hp ha (v - u))
        have hdvd : p ∣ powMod a u p * (powMod a (v - u) p - 1) := by
          have hsub : powMod a u p * powMod a (v - u) p - powMod a u p =
              powMod a u p * (powMod a (v - u) p - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          rw [← hsub]
          have h1 := Nat.div_add_mod (powMod a u p * powMod a (v - u) p) p
          rw [← hadd] at h1
          have hge : powMod a u p ≤ powMod a u p * powMod a (v - u) p :=
            Nat.le_mul_of_pos_right _ hvu_pos
          exact ⟨powMod a u p * powMod a (v - u) p / p, by omega⟩
        rcases isPrime_dvd_mul hp hdvd with h1 | h2
        · have hu_lt : powMod a u p < p := powMod_lt (by have := hp.1; omega)
          exact False.elim (by have := Nat.le_of_dvd hu_pos h1; omega)
        · have hlt_v : powMod a (v - u) p < p := powMod_lt (by have := hp.1; omega)
          rcases h2 with ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k' =>
              have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
              omega
      exact False.elim ((multOrd_spec hp ha).2.2.2 (v - u) (by omega) (by omega) hdiff)
    else omega
  rcases Nat.lt_or_ge i j with h1 | h2
  · exact hstep i j hi hj (by omega) heq
  · exact (hstep j i hj hi h2 heq.symm).symm

/-- Euler's totient function `φ(n) = #{k ∈ {1, ..., n} | gcd k n = 1}`. -/
def totient (n : Nat) : Nat :=
  (((List.range n).map (· + 1)).filter fun k => decide (Nat.gcd k n = 1)).length

/-- Positive divisors of `n` in `{1, ..., n}`. -/
def divisors (n : Nat) : List Nat :=
  ((List.range n).map (· + 1)).filter fun d => decide (n % d = 0)

/-- Number of elements of `{1, ..., p - 1}` having multiplicative order `d` modulo `p`. -/
def countOrd (p d : Nat) : Nat :=
  (((List.range (p - 1)).map (· + 1)).filter fun a => decide (multOrd p a = d)).length

/-- Partition identity on lists: if `f` maps every `x ∈ L` into a `Nodup` list `D`,
then `∑_{d ∈ D} |{x ∈ L | f x = d}| = L.length`. -/
private theorem sumList_filter_eq_length (f : Nat → Nat) :
    ∀ (D L : List Nat), D.Nodup → (∀ x ∈ L, f x ∈ D) →
      sumList (D.map fun d => (L.filter fun x => decide (f x = d)).length) = L.length
  | [], L, _, hsub => by
      cases L with
      | nil => rfl
      | cons x _ => exact nomatch hsub x (List.mem_cons_self ..)
  | d :: ds, L, hnd, hsub => by
      rcases List.nodup_cons.mp hnd with ⟨hd_not, hds_nd⟩
      simp only [List.map_cons, sumList]
      let L_eq := L.filter fun x => decide (f x = d)
      let L_ne := L.filter fun x => decide (f x ≠ d)
      have hsplit : ∀ M : List Nat,
          (M.filter fun x => decide (f x = d)).length +
          (M.filter fun x => decide (f x ≠ d)).length = M.length := by
        intro M
        induction M with
        | nil => rfl
        | cons x xs ih =>
            dsimp only [List.filter, List.length_cons]
            if hfx : f x = d then
              rw [decide_eq_true_eq.mpr hfx, decide_eq_false (show ¬(f x ≠ d) from fun h => h hfx)]
              simp only [List.length_cons]; omega
            else
              rw [decide_eq_false hfx, decide_eq_true_eq.mpr hfx]
              simp only [List.length_cons]; omega
      have hsub' : ∀ x ∈ L_ne, f x ∈ ds := fun x hx => by
        have hxf := List.mem_filter.mp hx
        have hne : f x ≠ d := decide_eq_true_eq.mp hxf.2
        rcases List.mem_cons.mp (hsub x hxf.1) with heq | hmem
        · exact False.elim (hne heq)
        · exact hmem
      have hmap_eq : ds.map (fun d' => (L.filter fun x => decide (f x = d')).length) =
          ds.map (fun d' => (L_ne.filter fun x => decide (f x = d')).length) := by
        refine List.map_congr_left fun d' hd' => ?_
        have hd'_ne : d' ≠ d := fun h => hd_not (h ▸ hd')
        congr 1
        dsimp only [L_ne]
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        if hfx : f x = d' then
          simp [hfx, hd'_ne]
        else
          simp [hfx]
      rw [hmap_eq, sumList_filter_eq_length f ds L_ne hds_nd hsub']
      exact hsplit L

/-- Gauss's totient divisor-sum identity: `∑_{d ∣ n} φ(d) = n` for `1 ≤ n`. -/
theorem sum_totient_divisors {n : Nat} (hn : 1 ≤ n) :
    sumList ((divisors n).map totient) = n := by
  let L := (List.range n).map (· + 1)
  have hD_nd : (divisors n).Nodup := by
    have hpw : L.Pairwise (· < ·) := by
      dsimp only [L]; rw [List.pairwise_map]; exact (pairwise_lt_range _).imp fun h => by omega
    exact (hpw.filter _).imp Nat.ne_of_lt
  have hmem_D : ∀ m ∈ L, n / Nat.gcd m n ∈ divisors n := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
    have hgn_dvd : Nat.gcd (k + 1) n ∣ n := Nat.gcd_dvd_right (k + 1) n
    have hgn_pos : 0 < Nat.gcd (k + 1) n := Nat.gcd_pos_of_pos_right (k + 1) (by omega)
    have hd_pos : 0 < n / Nat.gcd (k + 1) n := Nat.div_pos (Nat.le_of_dvd (by omega) hgn_dvd) hgn_pos
    have hd_le : n / Nat.gcd (k + 1) n ≤ n := Nat.div_le_self n _
    have hd_dvd : n / Nat.gcd (k + 1) n ∣ n := ⟨Nat.gcd (k + 1) n, (Nat.div_mul_cancel hgn_dvd).symm⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨n / Nat.gcd (k + 1) n - 1,
      List.mem_range.mpr (by omega), by omega⟩, decide_eq_true_eq.mpr (Nat.mod_eq_zero_of_dvd hd_dvd)⟩
  have hpart := sumList_filter_eq_length (fun m => n / Nat.gcd m n) (divisors n) L hD_nd hmem_D
  have hL_len : L.length = n := by simp [L]
  rw [hL_len] at hpart
  conv => rhs; rw [← hpart]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  have hdf := List.mem_filter.mp hd
  rcases List.mem_map.mp hdf.1 with ⟨d', hd', rfl⟩
  have hd_dvd : d' + 1 ∣ n := Nat.dvd_of_mod_eq_zero (decide_eq_true_eq.mp hdf.2)
  let q := n / (d' + 1)
  have hq_mul : q * (d' + 1) = n := Nat.div_mul_cancel hd_dvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
  let A := ((List.range (d' + 1)).map (· + 1)).filter fun k => decide (Nat.gcd k (d' + 1) = 1)
  let B := L.filter fun m => decide (n / Nat.gcd m n = d' + 1)
  -- Show `A.map (q * ·)` and `B` have the same elements and are both `Nodup`!
  have hA_nd : A.Nodup := by
    have hpw : ((List.range (d' + 1)).map (· + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]; exact (pairwise_lt_range _).imp fun h => by omega
    exact (hpw.filter _).imp Nat.ne_of_lt
  have hB_nd : B.Nodup := by
    have hpw : L.Pairwise (· < ·) := by
      dsimp only [L]; rw [List.pairwise_map]; exact (pairwise_lt_range _).imp fun h => by omega
    exact (hpw.filter _).imp Nat.ne_of_lt
  have hAq_nd : (A.map (q * ·)).Nodup := by
    have hinj : ∀ x y, q * x = q * y → x = y := fun x y h => Nat.eq_of_mul_eq_mul_left hq_pos h
    exact List.pairwise_map.mpr (hA_nd.imp fun hne h => hne (hinj _ _ h))
  have hsub1 : ∀ m ∈ A.map (q * ·), m ∈ B := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨k, hkA, rfl⟩
    have hkf := List.mem_filter.mp hkA
    rcases List.mem_map.mp hkf.1 with ⟨j, hj, rfl⟩
    have hj_lt : j < d' + 1 := List.mem_range.mp hj
    have hcop : Nat.gcd (j + 1) (d' + 1) = 1 := decide_eq_true_eq.mp hkf.2
    have hqm_le : q * (j + 1) ≤ n := by rw [← hq_mul]; exact Nat.mul_le_mul_left q (by omega)
    have hqm_pos : 1 ≤ q * (j + 1) := Nat.mul_pos hq_pos (by omega)
    have hgcd_eq : Nat.gcd (q * (j + 1)) n = q := by
      rw [← hq_mul, Nat.gcd_mul_left, hcop, Nat.mul_one]
    have hdiv_eq : n / Nat.gcd (q * (j + 1)) n = d' + 1 := by
      rw [hgcd_eq, ← hq_mul, Nat.mul_div_cancel_left _ hq_pos]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q * (j + 1) - 1, List.mem_range.mpr (by omega), by omega⟩,
      decide_eq_true_eq.mpr hdiv_eq⟩
  have hsub2 : ∀ m ∈ B, m ∈ A.map (q * ·) := by
    intro m hm
    have hmf := List.mem_filter.mp hm
    rcases List.mem_map.mp hmf.1 with ⟨i, hi, rfl⟩
    have hi_lt : i < n := List.mem_range.mp hi
    have hdiv_eq : n / Nat.gcd (i + 1) n = d' + 1 := decide_eq_true_eq.mp hmf.2
    have hgn_dvd : Nat.gcd (i + 1) n ∣ n := Nat.gcd_dvd_right (i + 1) n
    have hgn_eq : Nat.gcd (i + 1) n = q := by
      have h1 : (d' + 1) * Nat.gcd (i + 1) n = n := by
        rw [← hdiv_eq]; exact Nat.div_mul_cancel hgn_dvd
      have h2 : (d' + 1) * q = n := by rw [Nat.mul_comm]; exact hq_mul
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d' + 1) (h1.trans h2.symm)
    have hq_dvd_m : q ∣ i + 1 := hgn_eq ▸ Nat.gcd_dvd_left (i + 1) n
    rcases hq_dvd_m with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      if h0 : k = 0 then rw [h0, Nat.mul_zero] at hk; omega else omega
    have hk_le : k ≤ d' + 1 := by
      have h1 : q * k ≤ q * (d' + 1) := by rw [← hk, hq_mul]; omega
      exact Nat.le_of_mul_le_mul_left h1 hq_pos
    have hcop : Nat.gcd k (d' + 1) = 1 := by
      have h1 : q * Nat.gcd k (d' + 1) = q * 1 := by
        rw [← Nat.gcd_mul_left, ← hk, hq_mul, hgn_eq, Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left hq_pos h1
    refine List.mem_map.mpr ⟨k, ?_, hk.symm⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩,
      decide_eq_true_eq.mpr hcop⟩
  have h1 := length_le_of_subset_nodup hAq_nd hsub1
  have h2 := length_le_of_subset_nodup hB_nd hsub2
  rw [List.length_map] at h1 h2
  change A.length = B.length
  omega

/-- Helper: mapping a `Nodup` list by a function injective on its elements stays `Nodup`. -/
private theorem nodup_map_of_inj_on (f : Nat → Nat) :
    ∀ {L : List Nat}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: as, hnd, hinj => by
      rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj_on f has_nd fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hEq⟩
      have hba : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hEq
      exact ha_not (hba ▸ hb)

/-- Every divisor `d ∣ (p - 1)` has `countOrd p d ≤ totient d`. -/
theorem countOrd_le_totient {p d : Nat} (hp : IsPrime p) (hd : 1 ≤ d) :
    countOrd p d ≤ totient d := by
  let L := (List.range (p - 1)).map (· + 1)
  let S := L.filter fun a => decide (multOrd p a = d)
  cases hS : S with
  | nil => change S.length ≤ totient d; rw [hS]; exact Nat.zero_le _
  | cons g gs =>
      have hg_mem : g ∈ S := by rw [hS]; exact List.mem_cons_self ..
      have hgf := List.mem_filter.mp hg_mem
      rcases List.mem_map.mp hgf.1 with ⟨g', hg', rfl⟩
      have hg'_lt : g' < p - 1 := List.mem_range.mp hg'
      have hg_nz : (g' + 1) % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; omega
      have hg_ord : multOrd p (g' + 1) = d := decide_eq_true_eq.mp hgf.2
      -- The `d` powers `powMod (g' + 1) k p` (`k = 1..d`) are pairwise distinct roots of `x^d ≡ 1`.
      let Pows := ((List.range d).map (· + 1)).map fun k => powMod (g' + 1) k p
      let Roots := L.filter fun x => decide (powMod x d p = 1)
      have hPows_nd : Pows.Nodup := by
        have h1 : ((List.range d).map (· + 1)).Nodup :=
          (List.pairwise_map.mpr ((pairwise_lt_range _).imp fun h => by omega)).imp Nat.ne_of_lt
        have hinj : ∀ k₁ ∈ (List.range d).map (· + 1), ∀ k₂ ∈ (List.range d).map (· + 1),
            powMod (g' + 1) k₁ p = powMod (g' + 1) k₂ p → k₁ = k₂ := by
          intro k₁ hk₁ k₂ hk₂ hEq
          rcases List.mem_map.mp hk₁ with ⟨i₁, hi₁, rfl⟩
          rcases List.mem_map.mp hk₂ with ⟨i₂, hi₂, rfl⟩
          have hi₁_lt : i₁ < d := List.mem_range.mp hi₁
          have hi₂_lt : i₂ < d := List.mem_range.mp hi₂
          have hred : ∀ i, i < d → powMod (g' + 1) (i + 1) p = powMod (g' + 1) ((i + 1) % d) p := by
            intro i hi
            if hlast : i + 1 = d then
              rw [hlast, Nat.mod_self, ← hg_ord, (multOrd_spec hp hg_nz).2.2.1]; dsimp only [powMod]
              rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]
            else
              rw [Nat.mod_eq_of_lt (by omega)]
          rw [hred i₁ hi₁_lt, hred i₂ hi₂_lt] at hEq
          have hmod_eq := powMod_inj_lt_multOrd hp hg_nz
            (by rw [hg_ord]; exact Nat.mod_lt _ (by omega))
            (by rw [hg_ord]; exact Nat.mod_lt _ (by omega)) hEq
          if h1 : i₁ + 1 = d then
            if h2 : i₂ + 1 = d then omega
            else
              rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
          else
            if h2 : i₂ + 1 = d then
              rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
            else
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
        exact nodup_map_of_inj_on _ h1 hinj
      have hPows_sub : ∀ x ∈ Pows, x ∈ Roots := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
        have hpos : 0 < powMod (g' + 1) k p := Nat.pos_of_ne_zero (powMod_ne_zero hp hg_nz k)
        have hlt : powMod (g' + 1) k p < p := powMod_lt (by have := hp.1; omega)
        have hroot : powMod (powMod (g' + 1) k p) d p = 1 := by
          rw [powMod_mul, Nat.mul_comm, ← powMod_mul, ← hg_ord, (multOrd_spec hp hg_nz).2.2.1,
              powMod_eq_pow_mod, Nat.one_pow, Nat.mod_eq_of_lt (by have := hp.1; omega)]
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨powMod (g' + 1) k p - 1,
          List.mem_range.mpr (by omega), by omega⟩, decide_eq_true_eq.mpr hroot⟩
      have hRoots_sub_Pows : ∀ x ∈ Roots, x ∈ Pows := by
        intro x hx
        if hmem : x ∈ Pows then exact hmem
        else
          have hnd_cons : (x :: Pows).Nodup := List.nodup_cons.mpr ⟨hmem, hPows_nd⟩
          have hsub_cons : ∀ y ∈ x :: Pows, y ∈ Roots := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | ht
            · exact hx
            · exact hPows_sub y ht
          have hle := length_le_of_subset_nodup hnd_cons hsub_cons
          have hlen_P : Pows.length = d := by simp [Pows]
          have hlag : Roots.length ≤ d := countRootsPow_le hp hd
          simp only [List.length_cons, hlen_P] at hle
          exact False.elim (by omega)
      let Cop := ((List.range d).map (· + 1)).filter fun k => decide (Nat.gcd k d = 1)
      have hS_sub : ∀ a ∈ S, a ∈ Cop.map (fun k => powMod (g' + 1) k p) := by
        intro a ha
        have haf := List.mem_filter.mp ha
        rcases List.mem_map.mp haf.1 with ⟨a', ha', rfl⟩
        have ha'_lt : a' < p - 1 := List.mem_range.mp ha'
        have ha_nz : (a' + 1) % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; omega
        have ha_ord : multOrd p (a' + 1) = d := decide_eq_true_eq.mp haf.2
        have ha_root : a' + 1 ∈ Roots :=
          List.mem_filter.mpr ⟨haf.1, decide_eq_true_eq.mpr (by rw [← ha_ord]; exact (multOrd_spec hp ha_nz).2.2.1)⟩
        rcases List.mem_map.mp (hRoots_sub_Pows (a' + 1) ha_root) with ⟨k, hk_mem, hk_eq⟩
        refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk_mem, decide_eq_true_eq.mpr ?_⟩, hk_eq⟩
        let c := Nat.gcd k d
        have hc_dvd_k : c ∣ k := Nat.gcd_dvd_left k d
        have hc_dvd_d : c ∣ d := Nat.gcd_dvd_right k d
        have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right k (by omega)
        have hpow_dc : powMod (a' + 1) (d / c) p = 1 := by
          rw [← hk_eq, powMod_mul]
          have hmul_eq : k * (d / c) = (k / c) * d := by
            have hk_eq' : k = (k / c) * c := (Nat.div_mul_cancel hc_dvd_k).symm
            have hd_eq' : (d / c) * c = d := Nat.div_mul_cancel hc_dvd_d
            calc k * (d / c) = (k / c) * c * (d / c) := by rw [← hk_eq']
              _ = (k / c) * ((d / c) * c) := by rw [Nat.mul_assoc, Nat.mul_comm c]
              _ = (k / c) * d := by rw [hd_eq']
          rw [hmul_eq, Nat.mul_comm, ← powMod_mul, ← hg_ord, (multOrd_spec hp hg_nz).2.2.1,
              powMod_eq_pow_mod, Nat.one_pow, Nat.mod_eq_of_lt (by have := hp.1; omega)]
        have hd_dvd_dc : d ∣ d / c := by
          have hord_dvd := (powMod_eq_one_iff_multOrd_dvd hp ha_nz (d / c)).mp hpow_dc
          rw [ha_ord] at hord_dvd
          exact hord_dvd
        have hdc_pos : 0 < d / c := Nat.div_pos (Nat.le_of_dvd (by omega) hc_dvd_d) hc_pos
        have hd_le_dc : d ≤ d / c := Nat.le_of_dvd hdc_pos hd_dvd_dc
        have hmul_le : d * c ≤ d := by
          have := Nat.mul_le_mul_right c hd_le_dc
          rw [Nat.div_mul_cancel hc_dvd_d] at this; exact this
        have hc_le1 : c ≤ 1 := by
          have : d * c ≤ d * 1 := by rw [Nat.mul_one]; exact hmul_le
          exact Nat.le_of_mul_le_mul_left this (by omega)
        omega
      have hS_nd : S.Nodup := by
        have hpw : L.Pairwise (· < ·) := by
          dsimp only [L]; rw [List.pairwise_map]; exact (pairwise_lt_range _).imp fun h => by omega
        exact (hpw.filter _).imp Nat.ne_of_lt
      have hle := length_le_of_subset_nodup hS_nd hS_sub
      rw [List.length_map] at hle
      exact hle

/-- Pigeonhole on sums: if `f x ≤ g x` on `L` and `∑ f = ∑ g`, then `f x = g x` for all `x ∈ L`. -/
private theorem sumList_eq_of_le (f g : Nat → Nat) :
    ∀ L : List Nat, (∀ x ∈ L, f x ≤ g x) →
      sumList (L.map f) = sumList (L.map g) → ∀ x ∈ L, f x = g x
  | [], _, _, _, h => nomatch h
  | y :: ys, hle, hsum, x, hx => by
      simp only [List.map_cons, sumList] at hsum
      have hy_le : f y ≤ g y := hle y (List.mem_cons_self ..)
      have hys_le : ∀ z ∈ ys, f z ≤ g z := fun z hz => hle z (List.mem_cons_of_mem y hz)
      have hsum_le : ∀ M : List Nat, (∀ z ∈ M, f z ≤ g z) → sumList (M.map f) ≤ sumList (M.map g) := by
        intro M
        induction M with
        | nil => intro _; exact Nat.le_refl 0
        | cons u us ih =>
            intro hu; simp only [List.map_cons, sumList]
            exact Nat.add_le_add (hu u (List.mem_cons_self ..))
              (ih (fun z hz => hu z (List.mem_cons_of_mem u hz)))
      have htail_le := hsum_le ys hys_le
      have hy_eq : f y = g y := by omega
      have htail_eq : sumList (ys.map f) = sumList (ys.map g) := by omega
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hy_eq
      · exact sumList_eq_of_le f g ys hys_le htail_eq x hmem

/-- Computable primitive root modulo a prime `p` (`primRoot 2 = 1`). -/
def primRoot (p : Nat) : Nat :=
  (((List.range (p - 1)).map (· + 1)).find? fun g => decide (multOrd p g = p - 1)).getD 1

/-- Existence and exact specification of `primRoot p` for every prime `p`. -/
theorem primRoot_spec {p : Nat} (hp : IsPrime p) :
    1 ≤ primRoot p ∧ primRoot p < p ∧ multOrd p (primRoot p) = p - 1 := by
  let L := (List.range (p - 1)).map (· + 1)
  have hD_nd : (divisors (p - 1)).Nodup := by
    have hpw : L.Pairwise (· < ·) := by
      dsimp only [L]; rw [List.pairwise_map]; exact (pairwise_lt_range _).imp fun h => by omega
    exact (hpw.filter _).imp Nat.ne_of_lt
  have hmem_D : ∀ a ∈ L, multOrd p a ∈ divisors (p - 1) := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    have hi_lt : i < p - 1 := List.mem_range.mp hi
    have ha_nz : (i + 1) % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; omega
    have hsp := multOrd_spec hp ha_nz
    have hdvd : multOrd p (i + 1) ∣ (p - 1) :=
      (powMod_eq_one_iff_multOrd_dvd hp ha_nz (p - 1)).mp (fermat_little hp ha_nz)
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨multOrd p (i + 1) - 1,
      List.mem_range.mpr (by omega), by omega⟩, decide_eq_true_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)⟩
  have hsum_ord : sumList ((divisors (p - 1)).map (countOrd p)) = p - 1 := by
    have h := sumList_filter_eq_length (multOrd p) (divisors (p - 1)) L hD_nd hmem_D
    have hL_len : L.length = p - 1 := by simp [L]
    rw [hL_len] at h; exact h
  have hsum_tot : sumList ((divisors (p - 1)).map totient) = p - 1 :=
    sum_totient_divisors (by have := hp.1; omega)
  have hle : ∀ d ∈ divisors (p - 1), countOrd p d ≤ totient d := fun d hd => by
    rcases List.mem_map.mp (List.mem_filter.mp hd).1 with ⟨j, _, rfl⟩
    exact countOrd_le_totient hp (by omega)
  have hp1_mem : p - 1 ∈ divisors (p - 1) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p - 2, List.mem_range.mpr (by have := hp.1; omega),
      by have := hp.1; omega⟩, decide_eq_true_eq.mpr (Nat.mod_self (p - 1))⟩
  have hcnt_eq : countOrd p (p - 1) = totient (p - 1) :=
    sumList_eq_of_le (countOrd p) totient (divisors (p - 1)) hle (hsum_ord.trans hsum_tot.symm)
      (p - 1) hp1_mem
  have htot_pos : 1 ≤ totient (p - 1) := by
    have h1_mem : 1 ∈ ((List.range (p - 1)).map (· + 1)).filter fun k => decide (Nat.gcd k (p - 1) = 1) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨0, List.mem_range.mpr (by have := hp.1; omega), rfl⟩,
        decide_eq_true_eq.mpr (Nat.gcd_one_left (p - 1))⟩
    exact List.length_pos_of_mem h1_mem
  have hcnt_pos : 0 < countOrd p (p - 1) := by omega
  cases hfilt : L.filter (fun g => decide (multOrd p g = p - 1)) with
  | nil =>
      change (L.filter (fun g => decide (multOrd p g = p - 1))).length > 0 at hcnt_pos
      rw [hfilt] at hcnt_pos; simp at hcnt_pos
  | cons g₀ _ =>
      have hg₀_mem : g₀ ∈ L.filter (fun g => decide (multOrd p g = p - 1)) := by
        rw [hfilt]; exact List.mem_cons_self ..
      have hg₀f := List.mem_filter.mp hg₀_mem
      cases hfind : L.find? (fun g => decide (multOrd p g = p - 1)) with
      | none =>
          exact False.elim (by
            have := List.find?_eq_none.mp hfind g₀ hg₀f.1
            rw [hg₀f.2] at this; exact this rfl)
      | some g =>
          have hg_eq : primRoot p = g := by dsimp only [primRoot]; rw [hfind]; rfl
          rw [hg_eq]
          have hg_mem := List.mem_of_find?_eq_some hfind
          rcases List.mem_map.mp hg_mem with ⟨i, hi, rfl⟩
          have hi_lt : i < p - 1 := List.mem_range.mp hi
          exact ⟨by omega, by have := hp.1; omega,
            decide_eq_true_eq.mp (List.find?_some (p := fun g => decide (multOrd p g = p - 1)) hfind)⟩

/-- Computable discrete logarithm base `primRoot p` modulo a prime `p`. -/
def dlog (p x : Nat) : Nat :=
  ((List.range (p - 1)).find? fun e => decide (powMod (primRoot p) e p = x % p)).getD 0

/-- Exact specification of `dlog p x` for every prime `p` and `x % p ≠ 0`. -/
theorem dlog_spec {p x : Nat} (hp : IsPrime p) (hx : x % p ≠ 0) :
    dlog p x < p - 1 ∧ powMod (primRoot p) (dlog p x) p = x % p := by
  have hpr := primRoot_spec hp
  have hg_nz : primRoot p % p ≠ 0 := by rw [Nat.mod_eq_of_lt hpr.2.1]; omega
  let Pows := (List.range (p - 1)).map fun e => powMod (primRoot p) e p
  let L := (List.range (p - 1)).map (· + 1)
  have hPows_nd : Pows.Nodup := by
    have hinj : ∀ e₁ ∈ List.range (p - 1), ∀ e₂ ∈ List.range (p - 1),
        powMod (primRoot p) e₁ p = powMod (primRoot p) e₂ p → e₁ = e₂ := fun e₁ h1 e₂ h2 hEq =>
      powMod_inj_lt_multOrd hp hg_nz (by rw [hpr.2.2]; exact List.mem_range.mp h1)
        (by rw [hpr.2.2]; exact List.mem_range.mp h2) hEq
    exact nodup_map_of_inj_on _ ((pairwise_lt_range _).imp Nat.ne_of_lt) hinj
  have hPows_sub : ∀ y ∈ Pows, y ∈ L := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨e, _, rfl⟩
    have hpos : 0 < powMod (primRoot p) e p := Nat.pos_of_ne_zero (powMod_ne_zero hp hg_nz e)
    have hlt : powMod (primRoot p) e p < p := powMod_lt (by have := hp.1; omega)
    exact List.mem_map.mpr ⟨powMod (primRoot p) e p - 1, List.mem_range.mpr (by omega), by omega⟩
  have hx_in_L : x % p ∈ L := by
    have hlt : x % p < p := Nat.mod_lt x (by have := hp.1; omega)
    exact List.mem_map.mpr ⟨x % p - 1, List.mem_range.mpr (by omega), by omega⟩
  have hx_in_Pows : x % p ∈ Pows := by
    if hmem : x % p ∈ Pows then exact hmem
    else
      have hnd_cons : (x % p :: Pows).Nodup := List.nodup_cons.mpr ⟨hmem, hPows_nd⟩
      have hsub_cons : ∀ y ∈ x % p :: Pows, y ∈ L := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | ht
        · exact hx_in_L
        · exact hPows_sub y ht
      have hle := length_le_of_subset_nodup hnd_cons hsub_cons
      simp [Pows, L] at hle
      exact False.elim (by omega)
  rcases List.mem_map.mp hx_in_Pows with ⟨e₀, he₀, he₀_eq⟩
  cases hfind : (List.range (p - 1)).find? (fun e => decide (powMod (primRoot p) e p = x % p)) with
  | none =>
      exact False.elim (by
        have := List.find?_eq_none.mp hfind e₀ he₀
        rw [decide_eq_true_eq.mpr he₀_eq] at this; exact this rfl)
  | some e =>
      have he_eq : dlog p x = e := by dsimp only [dlog]; rw [hfind]; rfl
      rw [he_eq]
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hfind),
             decide_eq_true_eq.mp (List.find?_some (p := fun e => decide (powMod (primRoot p) e p = x % p)) hfind)⟩

/-- `dlog p (powMod (primRoot p) e p) = e % (p - 1)` for every prime `p`. -/
theorem dlog_powMod_primRoot {p : Nat} (hp : IsPrime p) (e : Nat) :
    dlog p (powMod (primRoot p) e p) = e % (p - 1) := by
  have hpr := primRoot_spec hp
  have hg_nz : primRoot p % p ≠ 0 := by rw [Nat.mod_eq_of_lt hpr.2.1]; omega
  have hpow_lt : powMod (primRoot p) e p < p := powMod_lt (by have := hp.1; omega)
  have hpow_nz : powMod (primRoot p) e p % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt hpow_lt]; exact powMod_ne_zero hp hg_nz e
  have hsp := dlog_spec hp hpow_nz
  rw [Nat.mod_eq_of_lt hpow_lt] at hsp
  have hred : powMod (primRoot p) e p = powMod (primRoot p) (e % (p - 1)) p := by
    have hdm : (p - 1) * (e / (p - 1)) + e % (p - 1) = e := Nat.div_add_mod e (p - 1)
    have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
    have hq1 : powMod (primRoot p) ((p - 1) * (e / (p - 1))) p = 1 := by
      rw [← powMod_mul, fermat_little hp hg_nz, powMod_eq_pow_mod, Nat.one_pow, h1mod]
    calc powMod (primRoot p) e p
        = powMod (primRoot p) ((p - 1) * (e / (p - 1)) + e % (p - 1)) p := by rw [hdm]
      _ = (powMod (primRoot p) ((p - 1) * (e / (p - 1))) p *
           powMod (primRoot p) (e % (p - 1)) p) % p := powMod_add ..
      _ = powMod (primRoot p) (e % (p - 1)) p := by
          rw [hq1, Nat.one_mul, Nat.mod_eq_of_lt (powMod_lt (by have := hp.1; omega))]
  have hsp2 : powMod (primRoot p) (dlog p (powMod (primRoot p) e p)) p =
      powMod (primRoot p) (e % (p - 1)) p := hsp.2.trans hred
  exact powMod_inj_lt_multOrd hp hg_nz (by rw [hpr.2.2]; exact hsp.1)
    (by rw [hpr.2.2]; exact Nat.mod_lt e (by have := hp.1; omega)) hsp2

/-- `dlog p 1 = 0` for every prime `p`. -/
theorem dlog_one {p : Nat} (hp : IsPrime p) : dlog p 1 = 0 := by
  have h := dlog_powMod_primRoot hp 0
  dsimp only [powMod] at h
  rw [Nat.mod_eq_of_lt (by have := hp.1; omega), Nat.zero_mod] at h
  exact h

/-- Discrete-log homomorphism: `dlog p ((x * y) % p) = (dlog p x + dlog p y) % (p - 1)`. -/
theorem dlog_mul {p x y : Nat} (hp : IsPrime p) (hx : x % p ≠ 0) (hy : y % p ≠ 0) :
    dlog p ((x * y) % p) = (dlog p x + dlog p y) % (p - 1) := by
  have hsx := dlog_spec hp hx
  have hsy := dlog_spec hp hy
  have hxy : (x * y) % p = powMod (primRoot p) (dlog p x + dlog p y) p := by
    rw [powMod_add, hsx.2, hsy.2, ← Nat.mul_mod]
  rw [hxy, dlog_powMod_primRoot hp]


/-! ## Section 4: Propositional Frege Coprime Cancellation (`frege_coprime_cancel_mod`) -/

/-- Opaque-ceiling helper for `frege_coprime_cancel_mod`. -/
private theorem frege_coprime_cancel_eq {W M M1 Mtop U K_m S u v P q : Nat} {Γ : BForm} {Q : BVec W}
    (hΓ : Γ.bSize ≤ M) (hQ : Q.maxSz M) (hM : 1 ≤ M)
    (hM1 : M1 = mulSz W M) (hM_M1 : M ≤ M1) (hM1_top : M1 ≤ Mtop)
    (hM2_top : mulSz W M1 ≤ Mtop) (hMa1_top : addSz W M1 ≤ Mtop)
    (hMma1_top : mulSz W (addSz W M1) ≤ Mtop) (hAma1_top : addSz W (mulSz W (addSz W M1)) ≤ Mtop)
    (hAa2_top : addSz W (addSz W (mulSz W M1)) ≤ Mtop)
    (hU_top : barStep W Mtop ≤ U) (hSU : S ≤ U)
    (hQP : FModEq Γ q K_m M (mulVecW Q (constVec W P)) (zeroVec W) S)
    (hupW : u * P + 1 < 2 ^ W) (hvqW : v * q + 1 < 2 ^ W) :
    (u * P = v * q + 1 →
      FVecEq Γ (addVecW Q (mulVecW (addVecW (mulVecW Q (constVec W v)) (mulVecW hQP.Q₁ (constVec W u)))
          (constVec W q)))
        (addVecW (zeroVec W) (mulVecW (mulVecW hQP.Q₂ (constVec W u)) (constVec W q)))
        ((W + 16) ^ 14 * U)) ∧
    (v * q = u * P + 1 →
      FVecEq Γ (addVecW Q (mulVecW (mulVecW hQP.Q₂ (constVec W u)) (constVec W q)))
        (addVecW (zeroVec W) (mulVecW (addVecW (mulVecW Q (constVec W v)) (mulVecW hQP.Q₁ (constVec W u)))
          (constVec W q)))
        ((W + 16) ^ 14 * U)) := by
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hMt1 : 1 ≤ Mtop := Nat.le_trans hM1_1 hM1_top
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_top)
  have hQt : Q.maxSz Mtop := maxSz_mono hQ (Nat.le_trans hM_M1 hM1_top)
  have hQ1t : hQP.Q₁.maxSz Mtop := maxSz_mono hQP.hQ₁ (Nat.le_trans hM_M1 hM1_top)
  have hQ2t : hQP.Q₂.maxSz Mtop := maxSz_mono hQP.hQ₂ (Nat.le_trans hM_M1 hM1_top)
  have hPt : (constVec W P).maxSz Mtop := maxSz_mono (maxSz_constVec W P) hMt1
  have hqt : (constVec W q).maxSz Mtop := maxSz_mono (maxSz_constVec W q) hMt1
  have hut : (constVec W u).maxSz Mtop := maxSz_mono (maxSz_constVec W u) hMt1
  have hvt : (constVec W v).maxSz Mtop := maxSz_mono (maxSz_constVec W v) hMt1
  have h1t : (constVec W 1).maxSz Mtop := maxSz_mono (maxSz_constVec W 1) hMt1
  have h0t : (zeroVec W).maxSz Mtop := maxSz_mono (maxSz_zeroVec W) hMt1
  have hmul1 : ∀ {X Y : BVec W}, X.maxSz M → Y.maxSz M → (mulVecW X Y).maxSz M1 := fun hX hY => by
    rw [hM1]; exact maxSz_mulVecW_simple hX hY
  have hQP_1 := hmul1 hQ (maxSz_mono (maxSz_constVec W P) hM)
  have hQ1q_1 := hmul1 hQP.hQ₁ (maxSz_mono (maxSz_constVec W q) hM)
  have hQ2q_1 := hmul1 hQP.hQ₂ (maxSz_mono (maxSz_constVec W q) hM)
  have hQv_1 := hmul1 hQ (maxSz_mono (maxSz_constVec W v) hM)
  have hQ1u_1 := hmul1 hQP.hQ₁ (maxSz_mono (maxSz_constVec W u) hM)
  have hQ2u_1 := hmul1 hQP.hQ₂ (maxSz_mono (maxSz_constVec W u) hM)
  have hPu_1 := hmul1 (maxSz_mono (maxSz_constVec W P) hM) (maxSz_mono (maxSz_constVec W u) hM)
  have huP_1 := hmul1 (maxSz_mono (maxSz_constVec W u) hM) (maxSz_mono (maxSz_constVec W P) hM)
  have hvq_1 := hmul1 (maxSz_mono (maxSz_constVec W v) hM) (maxSz_mono (maxSz_constVec W q) hM)
  have hqu_1 := hmul1 (maxSz_mono (maxSz_constVec W q) hM) (maxSz_mono (maxSz_constVec W u) hM)
  have huq_1 := hmul1 (maxSz_mono (maxSz_constVec W u) hM) (maxSz_mono (maxSz_constVec W q) hM)
  have hQP_u_2 : (mulVecW (mulVecW Q (constVec W P)) (constVec W u)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQP_1 (maxSz_mono (maxSz_constVec W u) hM1_1)
  have hQ1q_u_2 : (mulVecW (mulVecW hQP.Q₁ (constVec W q)) (constVec W u)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQ1q_1 (maxSz_mono (maxSz_constVec W u) hM1_1)
  have hQ2q_u_2 : (mulVecW (mulVecW hQP.Q₂ (constVec W q)) (constVec W u)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQ2q_1 (maxSz_mono (maxSz_constVec W u) hM1_1)
  have hQ1u_q_2 : (mulVecW (mulVecW hQP.Q₁ (constVec W u)) (constVec W q)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQ1u_1 (maxSz_mono (maxSz_constVec W q) hM1_1)
  have hQ2u_q_2 : (mulVecW (mulVecW hQP.Q₂ (constVec W u)) (constVec W q)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQ2u_1 (maxSz_mono (maxSz_constVec W q) hM1_1)
  have hQv_q_2 : (mulVecW (mulVecW Q (constVec W v)) (constVec W q)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple hQv_1 (maxSz_mono (maxSz_constVec W q) hM1_1)
  have hQ_uP_1 := hmul1 hQ (maxSz_mono (maxSz_constVec W (u * P)) hM)
  have hQ_Pu_2 : (mulVecW Q (mulVecW (constVec W P) (constVec W u))).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple (maxSz_mono hQ hM_M1) hPu_1
  have hQ_uPm_2 : (mulVecW Q (mulVecW (constVec W u) (constVec W P))).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple (maxSz_mono hQ hM_M1) huP_1
  have hQ_vq_2 : (mulVecW Q (mulVecW (constVec W v) (constVec W q))).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple (maxSz_mono hQ hM_M1) hvq_1
  have hS_add : (addVecW (mulVecW Q (constVec W v)) (mulVecW hQP.Q₁ (constVec W u))).maxSz (addSz W M1) :=
    maxSz_addVecW_simple hQv_1 hQ1u_1
  have hS_q : (mulVecW (addVecW (mulVecW Q (constVec W v)) (mulVecW hQP.Q₁ (constVec W u)))
      (constVec W q)).maxSz (mulSz W (addSz W M1)) :=
    maxSz_mulVecW_simple hS_add (maxSz_mono (maxSz_constVec W q) (le_addSz W M1).2)
  -- Swap helper: `(X * q) * u = (X * u) * q` in `((W + 16) ^ 4) * U`.
  have hsw_qu : ∀ (X : BVec W), X.maxSz M →
      FVecEq Γ (mulVecW (mulVecW X (constVec W q)) (constVec W u))
        (mulVecW (mulVecW X (constVec W u)) (constVec W q)) ((W + 16) ^ 4 * U) := by
    intro X hX
    have hXt : X.maxSz Mtop := maxSz_mono hX (Nat.le_trans hM_M1 hM1_top)
    have hXq_u : (mulVecW (mulVecW X (constVec W q)) (constVec W u)).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (hmul1 hX (maxSz_mono (maxSz_constVec W q) hM))
        (maxSz_mono (maxSz_constVec W u) hM1_1)) hM2_top
    have hXu_q : (mulVecW (mulVecW X (constVec W u)) (constVec W q)).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (hmul1 hX (maxSz_mono (maxSz_constVec W u) hM))
        (maxSz_mono (maxSz_constVec W q) hM1_1)) hM2_top
    have hX_qu : (mulVecW X (mulVecW (constVec W q) (constVec W u))).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hX hM_M1) hqu_1) hM2_top
    have hX_uq : (mulVecW X (mulVecW (constVec W u) (constVec W q))).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hX hM_M1) huq_1) hM2_top
    have s1 := fveceq_mul_assoc_top hΓt hXt hqt hut hMt1 hU_top
    have s2 := fveceq_mul_cong_top hΓt hXt hXt (maxSz_mono hqu_1 hM1_top) (maxSz_mono huq_1 hM1_top)
      hMt1 hU_top (fveceq_refl_top X hΓt hXt hU_top) (fveceq_mul_comm_top hΓt hqt hut hMt1 hU_top)
    have s3 := fveceq_symm_top hΓt hXu_q hX_uq hU_top (fveceq_mul_assoc_top hΓt hXt hut hqt hMt1 hU_top)
    have s12 := fveceq_trans_top hΓt hXq_u hX_qu hX_uq hU_top s1 s2
    have s123 := fveceq_trans_top hΓt hXq_u hX_uq hXu_q hU_top s12 s3
    refine fveceq_mono s123 (Nat.mul_le_mul_right U ?_)
    have h16_3 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
    have h1_3 : 1 ≤ (W + 16) ^ 3 := Nat.pow_pos (by omega)
    omega
  -- Constant arithmetic helpers in `1 * U`:
  have hconst_mul : ∀ a b : Nat, a * b < 2 ^ W →
      FVecEq Γ (mulVecW (constVec W a) (constVec W b)) (constVec W (a * b)) (1 * U) := by
    intro a b hab
    have h0 := @frege_mulVecW_constVec W M Γ hΓ hM a b
    rw [Nat.mod_eq_of_lt hab] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (Nat.le_trans (constCost_le_barStep
      (Nat.le_trans (by rw [← hM1]; exact hM1_top) (le_barSz W Mtop).1)) hU_top)
  have hconst_add : ∀ a b : Nat, a + b < 2 ^ W →
      FVecEq Γ (addVecW (constVec W a) (constVec W b)) (constVec W (a + b)) (1 * U) := by
    intro a b hab
    have h0 := @frege_addVecW_constVec W M Γ hΓ hM a b
    rw [Nat.mod_eq_of_lt hab] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (Nat.le_trans (constCost_le_barStep
      (Nat.le_trans (Nat.le_trans (addSz_le_mulSz W M) (by rw [← hM1]; exact hM1_top)) (le_barSz W Mtop).1)) hU_top)
  -- Step 1: Derive `Q * constVec(u * P) + (Q₁ * u) * q = (Q₂ * u) * q` in `(W + 16) ^ 7 * U`.
  have hcore : FVecEq Γ
      (addVecW (mulVecW Q (constVec W (u * P))) (mulVecW (mulVecW hQP.Q₁ (constVec W u)) (constVec W q)))
      (mulVecW (mulVecW hQP.Q₂ (constVec W u)) (constVec W q)) ((W + 16) ^ 7 * U) := by
    have hL_in := maxSz_mono (maxSz_addVecW_simple hQP_1 hQ1q_1) hMa1_top
    have hR_in := maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) hM1_1) hQ2q_1) hMa1_top
    have hmul_eq := fveceq_mul_cong_top hΓt hL_in hR_in hut hut hMt1 hU_top
      (fveceq_mono hQP.heq (by rw [Nat.one_mul]; exact hSU)) (fveceq_refl_top _ hΓt hut hU_top)
    have hL_d := fveceq_distribL_top hΓt (maxSz_mono hQP_1 hM1_top) (maxSz_mono hQ1q_1 hM1_top) hut hMt1 hU_top
    have hQP_u_eq : FVecEq Γ (mulVecW (mulVecW Q (constVec W P)) (constVec W u))
        (mulVecW Q (constVec W (u * P))) ((W + 16) ^ 4 * U) := by
      have s1 := fveceq_mul_assoc_top hΓt hQt hPt hut hMt1 hU_top
      have s2 := fveceq_mul_cong_top hΓt hQt hQt (maxSz_mono hPu_1 hM1_top) (maxSz_mono huP_1 hM1_top)
        hMt1 hU_top (fveceq_refl_top Q hΓt hQt hU_top) (fveceq_mul_comm_top hΓt hPt hut hMt1 hU_top)
      have s3 := fveceq_mul_cong_top hΓt hQt hQt (maxSz_mono huP_1 hM1_top)
        (maxSz_mono (maxSz_constVec W (u * P)) hMt1) hMt1 hU_top
        (fveceq_refl_top Q hΓt hQt hU_top) (hconst_mul u P (by omega))
      have s12 := fveceq_trans_top hΓt (maxSz_mono hQP_u_2 hM2_top) (maxSz_mono hQ_Pu_2 hM2_top)
        (maxSz_mono hQ_uPm_2 hM2_top) hU_top s1 s2
      have s123 := fveceq_trans_top hΓt (maxSz_mono hQP_u_2 hM2_top) (maxSz_mono hQ_uPm_2 hM2_top)
        (maxSz_mono hQ_uP_1 hM1_top) hU_top s12 s3
      refine fveceq_mono s123 (Nat.mul_le_mul_right U ?_)
      have h16_3 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
      have h1_3 : 1 ≤ (W + 16) ^ 3 := Nat.pow_pos (by omega)
      omega
    have hL_rw := fveceq_add_cong_top hΓt (maxSz_mono hQP_u_2 hM2_top) (maxSz_mono hQ_uP_1 hM1_top)
      (maxSz_mono hQ1q_u_2 hM2_top) (maxSz_mono hQ1u_q_2 hM2_top) hU_top hQP_u_eq (hsw_qu hQP.Q₁ hQP.hQ₁)
    have hR_z := fveceq_mul_cong_top hΓt hR_in (maxSz_mono hQ2q_1 hM1_top) hut hut hMt1 hU_top
      (fveceq_add_zeroL_top hΓt (maxSz_mono hQ2q_1 hM1_top) hMt1 hU_top) (fveceq_refl_top _ hΓt hut hU_top)
    have hR_tot := fveceq_trans_top hΓt
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) hM1_1) hQ2q_1)
        (maxSz_mono (maxSz_constVec W u) (le_addSz W M1).2)) hMma1_top)
      (maxSz_mono hQ2q_u_2 hM2_top) (maxSz_mono hQ2u_q_2 hM2_top) hU_top hR_z (hsw_qu hQP.Q₂ hQP.hQ₂)
    have hL_tot := fveceq_trans_top hΓt
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_addVecW_simple hQP_1 hQ1q_1)
        (maxSz_mono (maxSz_constVec W u) (le_addSz W M1).2)) hMma1_top)
      (maxSz_mono (maxSz_addVecW_simple hQP_u_2 hQ1q_u_2) (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top)) hU_top hL_d hL_rw
    have hL_src := maxSz_mono (maxSz_mulVecW_simple (maxSz_addVecW_simple hQP_1 hQ1q_1)
      (maxSz_mono (maxSz_constVec W u) (le_addSz W M1).2)) hMma1_top
    have hL_dst := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)
      (Nat.le_trans (le_addSz W _).1 hAa2_top)
    have hch1 := fveceq_trans_top hΓt hL_dst hL_src
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) hM1_1) hQ2q_1)
        (maxSz_mono (maxSz_constVec W u) (le_addSz W M1).2)) hMma1_top)
      hU_top (fveceq_symm_top hΓt hL_src hL_dst hU_top hL_tot) hmul_eq
    have hch2 := fveceq_trans_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) hM1_1) hQ2q_1)
        (maxSz_mono (maxSz_constVec W u) (le_addSz W M1).2)) hMma1_top)
      (maxSz_mono hQ2u_q_2 hM2_top) hU_top hch1 hR_tot
    refine fveceq_mono hch2 (Nat.mul_le_mul_right U ?_)
    let p := W + 16
    have hp5 : p * p ^ 4 = p ^ 5 := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ p 4, Nat.mul_comm]
    have h16_5 : 16 * p ^ 5 ≤ p ^ 7 := Nat.le_trans (bar_16_mul_pow W 5) (bar_pow_le (by omega))
    have h4_5 : p ^ 4 ≤ p ^ 5 := bar_pow_le (by omega)
    have h3_5 : p ^ 3 ≤ p ^ 5 := bar_pow_le (by omega)
    have h1_5 : 1 ≤ p ^ 5 := Nat.pow_pos (by omega)
    have hm1 : p * (p ^ 4 + p ^ 4) = 2 * p ^ 5 := by
      rw [Nat.mul_add, hp5]; omega
    dsimp only [p] at hm1 h16_5 h4_5 h3_5 h1_5 ⊢
    omega
  -- Common factor step: `(Q * v) * q + (Q₁ * u) * q = (Q * v + Q₁ * u) * q` in `2 * U`.
  have hfac := fveceq_symm_top hΓt (maxSz_mono hS_q hMma1_top)
    (maxSz_mono (maxSz_addVecW_simple hQv_q_2 hQ1u_q_2) (Nat.le_trans (le_addSz W _).1 hAa2_top)) hU_top
    (fveceq_distribL_top hΓt (maxSz_mono hQv_1 hM1_top) (maxSz_mono hQ1u_1 hM1_top) hqt hMt1 hU_top)
  constructor
  · intro hb1
    -- `constVec (u * P) = 1 + v * q`, so `Q * constVec(u * P) = Q + (Q * v) * q`.
    have h1vq : FVecEq Γ (addVecW (constVec W 1) (mulVecW (constVec W v) (constVec W q)))
        (constVec W (u * P)) ((W + 16) ^ 2 * U) := by
      have c1 := fveceq_add_cong_top hΓt h1t h1t (maxSz_mono hvq_1 hM1_top)
        (maxSz_mono (maxSz_constVec W (v * q)) hMt1) hU_top
        (fveceq_refl_top _ hΓt h1t hU_top) (hconst_mul v q (by omega))
      have c2 := hconst_add 1 (v * q) (by omega)
      rw [show 1 + v * q = u * P by omega] at c2
      have c12 := fveceq_trans_top hΓt
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM1_1) hvq_1) hMa1_top)
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM)
          (maxSz_mono (maxSz_constVec W (v * q)) hM)) (Nat.le_trans (addSz_mono hM_M1) hMa1_top))
        (maxSz_mono (maxSz_constVec W (u * P)) hMt1) hU_top c1 c2
      refine fveceq_mono c12 (Nat.mul_le_mul_right U ?_)
      have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
      have h16 : 16 ≤ W + 16 := by omega
      omega
    have hQuP : FVecEq Γ (addVecW Q (mulVecW (mulVecW Q (constVec W v)) (constVec W q)))
        (mulVecW Q (constVec W (u * P))) ((W + 16) ^ 6 * U) := by
      have s1 := fveceq_mul_cong_top hΓt hQt hQt
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM1_1) hvq_1) hMa1_top)
        (maxSz_mono (maxSz_constVec W (u * P)) hMt1) hMt1 hU_top
        (fveceq_refl_top Q hΓt hQt hU_top) h1vq
      have s2 := fveceq_distribR_top hΓt hQt h1t (maxSz_mono hvq_1 hM1_top) hMt1 hU_top
      have s3 := fveceq_add_cong_top hΓt (maxSz_mono (hmul1 hQ (maxSz_mono (maxSz_constVec W 1) hM)) hM1_top)
        hQt (maxSz_mono hQ_vq_2 hM2_top) (maxSz_mono hQv_q_2 hM2_top) hU_top
        (fveceq_mul_oneR_top hΓt hQt hMt1 hU_top)
        (fveceq_symm_top hΓt (maxSz_mono hQv_q_2 hM2_top) (maxSz_mono hQ_vq_2 hM2_top) hU_top
          (fveceq_mul_assoc_top hΓt hQt hvt hqt hMt1 hU_top))
      have s23 := fveceq_trans_top hΓt
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_addSz W M1).1))
          (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM1_1) hvq_1)) hMma1_top)
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hmul1 hQ (maxSz_mono (maxSz_constVec W 1) hM))
          (le_mulSz W M1).1) hQ_vq_2) (Nat.le_trans (le_addSz W _).1 hAa2_top))
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQv_q_2)
          (Nat.le_trans (le_addSz W _).1 hAa2_top)) hU_top s2 s3
      have hs23_src := maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_addSz W M1).1))
        (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM1_1) hvq_1)) hMma1_top
      have hs23_dst := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1))
        hQv_q_2) (Nat.le_trans (le_addSz W _).1 hAa2_top)
      have fin := fveceq_trans_top hΓt hs23_dst hs23_src
        (maxSz_mono hQ_uP_1 hM1_top) hU_top (fveceq_symm_top hΓt hs23_src hs23_dst hU_top s23) s1
      refine fveceq_mono fin (Nat.mul_le_mul_right U ?_)
      let p := W + 16
      have hp5 : p ^ 3 * p ^ 2 = p ^ 5 := by rw [← Nat.pow_add]
      have h16_5 : 16 * p ^ 5 ≤ p ^ 6 := bar_16_mul_pow W 5
      have h3_5 : p ^ 3 ≤ p ^ 5 := bar_pow_le (by omega)
      have h1_5 : p ≤ p ^ 5 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 5 by omega)
      have h16 : 16 ≤ p := by dsimp only [p]; omega
      have hm : p ^ 3 * (1 + p ^ 2) = p ^ 3 + p ^ 5 := by rw [Nat.mul_add, Nat.mul_one, hp5]
      dsimp only [p] at hm h16_5 h3_5 h1_5 h16 ⊢
      omega
    have hA1 := fveceq_add_cong_top hΓt hQt hQt (maxSz_mono hS_q hMma1_top)
      (maxSz_mono (maxSz_addVecW_simple hQv_q_2 hQ1u_q_2) (Nat.le_trans (le_addSz W _).1 hAa2_top)) hU_top
      (fveceq_refl_top Q hΓt hQt hU_top)
      (fveceq_distribL_top hΓt (maxSz_mono hQv_1 hM1_top) (maxSz_mono hQ1u_1 hM1_top) hqt hMt1 hU_top)
    have hA2 := fveceq_symm_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1))
        hQv_q_2) (maxSz_mono hQ1u_q_2 (le_addSz W _).1)) hAa2_top)
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1
        (le_addSz W _).1))) (maxSz_addVecW_simple hQv_q_2 hQ1u_q_2)) hAa2_top) hU_top
      (fveceq_add_assoc_top hΓt hQt (maxSz_mono hQv_q_2 hM2_top) (maxSz_mono hQ1u_q_2 hM2_top) hU_top)
    have hA3 := fveceq_add_cong_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQv_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono hQ_uP_1 hM1_top) (maxSz_mono hQ1u_q_2 hM2_top) (maxSz_mono hQ1u_q_2 hM2_top) hU_top
      hQuP (fveceq_refl_top _ hΓt (maxSz_mono hQ1u_q_2 hM2_top) hU_top)
    have hA4 := fveceq_symm_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W M1).2.2) hQ2u_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono hQ2u_q_2 hM2_top) hU_top (fveceq_add_zeroL_top hΓt (maxSz_mono hQ2u_q_2 hM2_top) hMt1 hU_top)
    have hA_0 := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (Nat.le_trans (le_addSz W M1).1
      (le_mulSz W _).1))) hS_q) hAma1_top
    have hA_1 := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1
      (le_addSz W _).1))) (maxSz_addVecW_simple hQv_q_2 hQ1u_q_2)) hAa2_top
    have hA_2 := maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1
      (le_mulSz W M1).1)) hQv_q_2) (maxSz_mono hQ1u_q_2 (le_addSz W _).1)) hAa2_top
    have hA_3 := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)
      (Nat.le_trans (le_addSz W _).1 hAa2_top)
    have h12 := fveceq_trans_top hΓt hA_0 hA_1 hA_2 hU_top hA1 hA2
    have h13 := fveceq_trans_top hΓt hA_0 hA_2 hA_3 hU_top h12 hA3
    have h14 := fveceq_trans_top hΓt hA_0 hA_3 (maxSz_mono hQ2u_q_2 hM2_top) hU_top h13 hcore
    have h15 := fveceq_trans_top hΓt hA_0 (maxSz_mono hQ2u_q_2 hM2_top)
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W M1).2.2) hQ2u_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top)) hU_top h14 hA4
    refine fveceq_mono h15 (Nat.mul_le_mul_right U ?_)
    let p := W + 16
    have hp7 : p * p ^ 6 = p ^ 7 := by rw [show (7 : Nat) = 6 + 1 from rfl, Nat.pow_succ p 6, Nat.mul_comm]
    have h16_7 : 16 * p ^ 7 ≤ p ^ 14 := Nat.le_trans (bar_16_mul_pow W 7) (bar_pow_le (by omega))
    have h1_7 : p ≤ p ^ 7 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 7 by omega)
    have h16 : 16 ≤ p := by dsimp only [p]; omega
    have hm : p * (p ^ 6 + 1) = p ^ 7 + p := by rw [Nat.mul_add, Nat.mul_one, hp7]
    dsimp only [p] at hm h16_7 h1_7 h16 ⊢
    omega
  · intro hb2
    -- `constVec (v * q) = u * P + 1`, so `Q * (u * P) + Q = (Q * v) * q`.
    have huP1 : FVecEq Γ (addVecW (constVec W (u * P)) (constVec W 1))
        (mulVecW (constVec W v) (constVec W q)) ((W + 16) ^ 2 * U) := by
      have c1 := hconst_add (u * P) 1 (by omega)
      rw [← hb2] at c1
      have c2 := fveceq_symm_top hΓt (maxSz_mono hvq_1 hM1_top)
        (maxSz_mono (maxSz_constVec W (v * q)) hMt1) hU_top (hconst_mul v q (by omega))
      have c12 := fveceq_trans_top hΓt
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (u * P)) hM)
          (maxSz_mono (maxSz_constVec W 1) hM)) (Nat.le_trans (addSz_mono hM_M1) hMa1_top))
        (maxSz_mono (maxSz_constVec W (v * q)) hMt1) (maxSz_mono hvq_1 hM1_top) hU_top c1 c2
      refine fveceq_mono c12 (Nat.mul_le_mul_right U ?_)
      have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
      have h16 : 16 ≤ W + 16 := by omega
      omega
    have hQuP_Q : FVecEq Γ (addVecW (mulVecW Q (constVec W (u * P))) Q)
        (mulVecW (mulVecW Q (constVec W v)) (constVec W q)) ((W + 16) ^ 6 * U) := by
      have s1 := fveceq_mul_cong_top hΓt hQt hQt
        (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (u * P)) hM)
          (maxSz_mono (maxSz_constVec W 1) hM)) (Nat.le_trans (addSz_mono hM_M1) hMa1_top))
        (maxSz_mono hvq_1 hM1_top) hMt1 hU_top (fveceq_refl_top Q hΓt hQt hU_top) huP1
      have s2 := fveceq_distribR_top hΓt hQt (maxSz_mono (maxSz_constVec W (u * P)) hMt1) h1t hMt1 hU_top
      have s3 := fveceq_add_cong_top hΓt (maxSz_mono hQ_uP_1 hM1_top) (maxSz_mono hQ_uP_1 hM1_top)
        (maxSz_mono (hmul1 hQ (maxSz_mono (maxSz_constVec W 1) hM)) hM1_top) hQt hU_top
        (fveceq_refl_top _ hΓt (maxSz_mono hQ_uP_1 hM1_top) hU_top) (fveceq_mul_oneR_top hΓt hQt hMt1 hU_top)
      have s4 := fveceq_symm_top hΓt (maxSz_mono hQv_q_2 hM2_top) (maxSz_mono hQ_vq_2 hM2_top) hU_top
        (fveceq_mul_assoc_top hΓt hQt hvt hqt hMt1 hU_top)
      have s23 := fveceq_trans_top hΓt
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_addSz W M1).1))
          (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (u * P)) hM1_1)
            (maxSz_mono (maxSz_constVec W 1) hM1_1))) hMma1_top)
        (maxSz_mono (maxSz_addVecW_simple hQ_uP_1 (hmul1 hQ (maxSz_mono (maxSz_constVec W 1) hM))) hMa1_top)
        (maxSz_mono (maxSz_addVecW_simple hQ_uP_1 (maxSz_mono hQ hM_M1)) hMa1_top) hU_top s2 s3
      have s14 := fveceq_trans_top hΓt
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_addSz W M1).1))
          (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (u * P)) hM1_1)
            (maxSz_mono (maxSz_constVec W 1) hM1_1))) hMma1_top)
        (maxSz_mono hQ_vq_2 hM2_top) (maxSz_mono hQv_q_2 hM2_top) hU_top s1 s4
      have hs23_src := maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_addSz W M1).1))
        (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W (u * P)) hM1_1)
          (maxSz_mono (maxSz_constVec W 1) hM1_1))) hMma1_top
      have hs23_dst := maxSz_mono (maxSz_addVecW_simple hQ_uP_1 (maxSz_mono hQ hM_M1)) hMa1_top
      have fin := fveceq_trans_top hΓt hs23_dst hs23_src
        (maxSz_mono hQv_q_2 hM2_top) hU_top (fveceq_symm_top hΓt hs23_src hs23_dst hU_top s23) s14
      refine fveceq_mono fin (Nat.mul_le_mul_right U ?_)
      let p := W + 16
      have hp5 : p ^ 3 * p ^ 2 = p ^ 5 := by rw [← Nat.pow_add]
      have h16_5 : 16 * p ^ 5 ≤ p ^ 6 := bar_16_mul_pow W 5
      have h3_5 : p ^ 3 ≤ p ^ 5 := bar_pow_le (by omega)
      have h1_5 : p ≤ p ^ 5 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 5 by omega)
      have h16 : 16 ≤ p := by dsimp only [p]; omega
      have hm : p ^ 3 * (1 + p ^ 2) = p ^ 3 + p ^ 5 := by rw [Nat.mul_add, Nat.mul_one, hp5]
      dsimp only [p] at hm h16_5 h3_5 h1_5 h16 ⊢
      omega
    -- Add `Q` on the left of `hcore`: `Q + (Q₂ * u) * q = 0 + (Q * v + Q₁ * u) * q`.
    have hcore_L := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)
      (Nat.le_trans (le_addSz W _).1 hAa2_top)
    have hB1 := fveceq_add_cong_top hΓt hQt hQt (maxSz_mono hQ2u_q_2 hM2_top) hcore_L hU_top
      (fveceq_refl_top Q hΓt hQt hU_top)
      (fveceq_symm_top hΓt hcore_L (maxSz_mono hQ2u_q_2 hM2_top) hU_top hcore)
    have hB2 := fveceq_symm_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1))
        (maxSz_mono hQ_uP_1 (le_mulSz W M1).1)) (maxSz_mono hQ1u_q_2 (le_addSz W _).1)) hAa2_top)
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1
        (le_addSz W _).1))) (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)) hAa2_top)
      hU_top (fveceq_add_assoc_top hΓt hQt (maxSz_mono hQ_uP_1 hM1_top) (maxSz_mono hQ1u_q_2 hM2_top) hU_top)
    have hB3 := fveceq_add_cong_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ hM_M1) hQ_uP_1) hMa1_top)
      (maxSz_mono hQv_q_2 hM2_top) (maxSz_mono hQ1u_q_2 hM2_top) (maxSz_mono hQ1u_q_2 hM2_top) hU_top
      (fveceq_trans_top hΓt (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ hM_M1) hQ_uP_1) hMa1_top)
        (maxSz_mono (maxSz_addVecW_simple hQ_uP_1 (maxSz_mono hQ hM_M1)) hMa1_top)
        (maxSz_mono hQv_q_2 hM2_top) hU_top
        (fveceq_add_comm_top hΓt hQt (maxSz_mono hQ_uP_1 hM1_top) hU_top) hQuP_Q)
      (fveceq_refl_top _ hΓt (maxSz_mono hQ1u_q_2 hM2_top) hU_top)
    have hB4 := fveceq_symm_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W _).2.2) hS_q) hAma1_top)
      (maxSz_mono hS_q hMma1_top) hU_top (fveceq_add_zeroL_top hΓt (maxSz_mono hS_q hMma1_top) hMt1 hU_top)
    have hB_0 := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQ2u_q_2)
      (Nat.le_trans (le_addSz W _).1 hAa2_top)
    have hB_1 := maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W M1).1
      (le_addSz W _).1))) (maxSz_addVecW_simple (maxSz_mono hQ_uP_1 (le_mulSz W M1).1) hQ1u_q_2)) hAa2_top
    have hB_2 := maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1
      (le_mulSz W M1).1)) (maxSz_mono hQ_uP_1 (le_mulSz W M1).1)) (maxSz_mono hQ1u_q_2 (le_addSz W _).1)) hAa2_top
    have h12 := fveceq_trans_top hΓt hB_0 hB_1 hB_2 hU_top hB1 hB2
    have h13 := fveceq_trans_top hΓt hB_0 hB_2
      (maxSz_mono (maxSz_addVecW_simple hQv_q_2 hQ1u_q_2) (Nat.le_trans (le_addSz W _).1 hAa2_top)) hU_top h12 hB3
    have h14 := fveceq_trans_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQ2u_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono (maxSz_addVecW_simple hQv_q_2 hQ1u_q_2) (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono hS_q hMma1_top) hU_top h13 hfac
    have h15 := fveceq_trans_top hΓt
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQ (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQ2u_q_2)
        (Nat.le_trans (le_addSz W _).1 hAa2_top))
      (maxSz_mono hS_q hMma1_top)
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (maxSz_zeroVec W) (le_mulSz W _).2.2) hS_q) hAma1_top)
      hU_top h14 hB4
    refine fveceq_mono h15 (Nat.mul_le_mul_right U ?_)
    let p := W + 16
    have hp8 : p * p ^ 7 = p ^ 8 := by rw [show (8 : Nat) = 7 + 1 from rfl, Nat.pow_succ p 7, Nat.mul_comm]
    have hp7 : p * p ^ 6 = p ^ 7 := by rw [show (7 : Nat) = 6 + 1 from rfl, Nat.pow_succ p 6, Nat.mul_comm]
    have h16_8 : 16 * p ^ 8 ≤ p ^ 14 := Nat.le_trans (bar_16_mul_pow W 8) (bar_pow_le (by omega))
    have h7_8 : p ^ 7 ≤ p ^ 8 := bar_pow_le (by omega)
    have h1_8 : p ≤ p ^ 8 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 8 by omega)
    have h16 : 16 ≤ p := by dsimp only [p]; omega
    have hm1 : p * (1 + (p ^ 7 + 1)) = p ^ 8 + 2 * p := by
      rw [show (1 : Nat) + (p ^ 7 + 1) = p ^ 7 + 2 by omega, Nat.mul_add, hp8, Nat.mul_comm p 2]
    have hm2 : p * (1 + p ^ 6 + 1 + 1) = p ^ 7 + 3 * p := by
      rw [show (1 : Nat) + p ^ 6 + 1 + 1 = p ^ 6 + 3 by omega, Nat.mul_add, hp7, Nat.mul_comm p 3]
    dsimp only [p] at hm1 hm2 h16_8 h7_8 h1_8 h16 ⊢
    omega

/-- Coprime cancellation in `FModEq`: if `Q * P ≡ 0 (mod q)` and `u * P = v * q + 1 ∨ v * q = u * P + 1`,
then `Q ≡ 0 (mod q)` with explicit polynomial witness size and cutoff. -/
def frege_coprime_cancel_mod {W M K K_m K_u K_v S₀ S u v P q : Nat} {Γ : BForm} {Q : BVec W}
    (hΓ : Γ.bSize ≤ M) (hQ : Q.maxSz M) (hM : 1 ≤ M)
    (hzQ : ZeroAbove Γ Q K S₀) (hu : u < 2 ^ K_u) (hv : v < 2 ^ K_v)
    (hupW : u * P + 1 < 2 ^ W) (hvqW : v * q + 1 < 2 ^ W)
    (hbez : u * P = v * q + 1 ∨ v * q = u * P + 1)
    (hQP : FModEq Γ q K_m M (mulVecW Q (constVec W P)) (zeroVec W) S) :
    FModEq Γ q (K_m + K_u + K + K_v + 2) (addSz W (mulSz W M)) Q (zeroVec W)
      ((W + 16) ^ 14 * (S + S₀ + barStep W (barSz W (mulSz W M)))) := by
  let M1 := mulSz W M
  let Mtop := barSz W M1
  let U := S + S₀ + barStep W Mtop
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_top : M1 ≤ Mtop := (le_barSz W M1).1
  have hM2_top : mulSz W M1 ≤ Mtop := by
    dsimp only [Mtop, barSz]
    exact Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W M1).1 (le_addSz W _).1))
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hMa1_top : addSz W M1 ≤ Mtop := by
    dsimp only [Mtop, barSz]
    exact Nat.le_trans (le_addSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
  have hMma1_top : mulSz W (addSz W M1) ≤ Mtop := by
    dsimp only [Mtop, barSz]
    exact Nat.le_trans (mulSz_mono (le_addSz W _).1)
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hAma1_top : addSz W (mulSz W (addSz W M1)) ≤ Mtop := by
    dsimp only [Mtop, barSz]
    exact Nat.le_trans (addSz_le_mulSz W _)
      (Nat.le_trans (mulSz_mono (mulSz_mono (le_addSz W _).1)) (le_mulSz W _).1)
  have hAa2_top : addSz W (addSz W (mulSz W M1)) ≤ Mtop := by
    dsimp only [Mtop, barSz]
    exact Nat.le_trans (Nat.le_trans (le_addSz W _).1 (addSz3_le_mulSz W (mulSz W M1)))
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M1).1 (le_addSz W _).1)))
        (le_mulSz W _).1)
  have hU_top : barStep W Mtop ≤ U := Nat.le_add_left _ (S + S₀)
  have hSU : S ≤ U := Nat.le_trans (Nat.le_add_right S S₀) (Nat.le_add_right _ _)
  have hS0U : S₀ ≤ U := Nat.le_trans (Nat.le_add_left S₀ S) (Nat.le_add_right _ _)
  have hrcU : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans hM_M1 hM1_top)
      (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
  have hbarM : barStep W M ≤ U := Nat.le_trans (barStep_mono (Nat.le_trans hM_M1 hM1_top)) hU_top
  have hbarM1 : barStep W M1 ≤ U := Nat.le_trans (barStep_mono hM1_top) hU_top
  have hz_Qv := zeroAbove_mulVecW_u hΓ hQ (maxSz_mono (maxSz_constVec W v) hM) hM hbarM
    (zeroAbove_mono hzQ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hS0U))
    (zeroAbove_mono (zeroAbove_constVec hΓ v K_v hv) (Nat.le_refl K_v) (by rw [Nat.one_mul]; exact hrcU))
  have hz_Q1u := zeroAbove_mulVecW_u hΓ hQP.hQ₁ (maxSz_mono (maxSz_constVec W u) hM) hM hbarM
    (zeroAbove_mono hQP.hzQ₁ (Nat.le_refl K_m) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono (zeroAbove_constVec hΓ u K_u hu) (Nat.le_refl K_u) (by rw [Nat.one_mul]; exact hrcU))
  have hz_Q2u := zeroAbove_mulVecW_u hΓ hQP.hQ₂ (maxSz_mono (maxSz_constVec W u) hM) hM hbarM
    (zeroAbove_mono hQP.hzQ₂ (Nat.le_refl K_m) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono (zeroAbove_constVec hΓ u K_u hu) (Nat.le_refl K_u) (by rw [Nat.one_mul]; exact hrcU))
  have hz_sum := zeroAbove_addVecW_u (Nat.le_trans hΓ hM_M1)
    (maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W v) hM))
    (maxSz_mulVecW_simple hQP.hQ₁ (maxSz_mono (maxSz_constVec W u) hM)) hbarM1
    (zeroAbove_mono hz_Qv (by omega : K + K_v ≤ K_m + K_u + K + K_v + 1) (Nat.le_refl _))
    (zeroAbove_mono hz_Q1u (by omega : K_m + K_u ≤ K_m + K_u + K + K_v + 1) (Nat.le_refl _))
  have hz_c1 : 2 * (((W + 16) ^ 4 * (1 + 1) + 1) + ((W + 16) ^ 4 * (1 + 1) + 1) + 1) ≤ (W + 16) ^ 14 := by
    have h16_4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 14 := Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega))
    have h1_4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
    omega
  have hz_c2 : (W + 16) ^ 4 * (1 + 1) + 1 ≤ (W + 16) ^ 14 := by
    have h16_4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 14 := Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega))
    have h1_4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
    omega
  have heqs := frege_coprime_cancel_eq hΓ hQ hM rfl hM_M1 hM1_top hM2_top hMa1_top hMma1_top hAma1_top hAa2_top
    hU_top hSU hQP hupW hvqW
  if hb1 : u * P = v * q + 1 then
    exact ⟨addVecW (mulVecW Q (constVec W v)) (mulVecW hQP.Q₁ (constVec W u)),
      mulVecW hQP.Q₂ (constVec W u),
      maxSz_addVecW_simple (maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W v) hM))
        (maxSz_mulVecW_simple hQP.hQ₁ (maxSz_mono (maxSz_constVec W u) hM)),
      maxSz_mono (maxSz_mulVecW_simple hQP.hQ₂ (maxSz_mono (maxSz_constVec W u) hM)) (le_addSz W M1).1,
      zeroAbove_mono hz_sum (Nat.le_refl _) (Nat.mul_le_mul_right U hz_c1),
      zeroAbove_mono hz_Q2u (by omega) (Nat.mul_le_mul_right U hz_c2),
      heqs.1 hb1⟩
  else
    have hb2 : v * q = u * P + 1 := match hbez with
      | Or.inl h => False.elim (hb1 h)
      | Or.inr h => h
    exact ⟨mulVecW hQP.Q₂ (constVec W u),
      addVecW (mulVecW Q (constVec W v)) (mulVecW hQP.Q₁ (constVec W u)),
      maxSz_mono (maxSz_mulVecW_simple hQP.hQ₂ (maxSz_mono (maxSz_constVec W u) hM)) (le_addSz W M1).1,
      maxSz_addVecW_simple (maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W v) hM))
        (maxSz_mulVecW_simple hQP.hQ₁ (maxSz_mono (maxSz_constVec W u) hM)),
      zeroAbove_mono hz_Q2u (by omega) (Nat.mul_le_mul_right U hz_c2),
      zeroAbove_mono hz_sum (Nat.le_refl _) (Nat.mul_le_mul_right U hz_c1),
      heqs.2 hb2⟩


end PNP.BonetPitassiRazSmallPrimes
