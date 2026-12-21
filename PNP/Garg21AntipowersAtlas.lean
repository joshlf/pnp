/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Garg21UniformMorphicWordsCore
import PNP.Garg21ZPhiAndFibonacciBeattyCore
import PNP.Garg21FibonacciAntipowersTheorem

/-!
# Antipowers in Uniform Morphic Words and the Fibonacci Word: Negative Controls and Atlas

This module completes the standalone, zero-Mathlib, zero-`Real`, zero-black-box Lean 4
formalization of:
- Swapnil Garg, *"Antipowers in Uniform Morphic Words and the Fibonacci Word"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 23:3 (2021), Paper 14,
  `doi:10.46298/dmtcs.7134`.

## Contents

1. **Tight Walk Witness and Negative Controls (Section 1):**
   - `nc1_lemma8_claim_star_and_backward_oob`: non-injective Claim `(*)` failure witness and
     backward-window out-of-bounds vs forward-window validity at `r^n = 8, j = 2, u = 1`.
   - `nc2_thm5_shift_sign_and_length`: exact modular shift sign `-(j - i) = R - (j - i) (mod R)`
     for block length `L = (y + 2) * R - 1` and multi-letter endpoint length verification.
   - `nc3_section2_injective_counterexamples`: injective aperiodic non-recurrent (`muCeA`),
     injective eventually-periodic non-recurrent (`muCeB`), non-injective periodic (`muNonInj`),
     and a tight `m - 1 = 2` walk-length witness (`muTightL9`) for Lemma 9.
   - `nc4_beatty_and_lemma15_exact_witness`: exact Beatty floor and Fact 14 verification on
     `n = 0..12` together with exact `QPhi` verification of Lemma 15 at `n = 1..6`.
   - `nc5_prop16_n1_n2_vacuous`: vacuity of Proposition 16's hypothesis at `n in {1, 2}`.
   - `nc6_prop17_n1_n2_printed_equations_false`: falsification of the published `n in {1, 2}`
     auxiliary equations in Proposition 17 (`2 * phi^(-1) > 1`, `2 * phi^(-2) > 1/2`,
     `floor(phi / 2) = 0 != 1 = floor(F_1 * sqrt(5) / 2)`, `1/2 - phi^(-1) < 0`).
   - `nc7_thm6_printed_identities_false`: universal falsification of the printed Fibonacci-Binet
     recurrence `F_n = phi * F_{n-1} + (-phi)^(-n)`, falsification of the `n = 7` product bound
     in Theorem 6's proof, and `gammaFib i 4 >= 3 > 4 * phi / sqrt(5)`.
2. **Unified Master Capstone Atlas (Section 2):**
   - `Garg21Atlas` and `garg21_atlas` bundling all Section 1 examples, Section 2 uniform-morphic
     theorems and classification, Section 3 Beatty/Sturmian/Fibonacci-word theorems, `gammaFib`
     asymptotic bounds, Conjecture 18 implication, and all seven negative controls.
-/

set_option autoImplicit false

namespace PNP.Garg21AntipowersAtlas

open PNP.Garg21UniformMorphicWordsCore
open PNP.Garg21ZPhiAndFibonacciBeattyCore
open PNP.Garg21FibonacciAntipowersTheorem

/-! ## Section 1: Tight Walk Witness and Negative Controls -/

/-- `2`-uniform prolongable morphism on `Fin 3` (`0 -> 02, 1 -> 01, 2 -> 12`) whose fixed point
contains all `3` letters and is uniformly recurrent with tight Lemma 9 walk bound `m - 1 = 2`. -/
def muTightL9 : UniformMorphism 3 2 where
  img a t :=
    match a.val, t.val with
    | 0, 0 => Fin.mk 0 (by omega)
    | 0, _ => Fin.mk 2 (by omega)
    | 1, 0 => Fin.mk 0 (by omega)
    | 1, _ => Fin.mk 1 (by omega)
    | _, 0 => Fin.mk 1 (by omega)
    | _, _ => Fin.mk 2 (by omega)

/-- Tightness witness for Lemma 9: `muTightL9` generates a uniformly recurrent word containing
every letter in `Fin 3`, satisfies `0 in mu^2(a)` for all `a`, and fails `0 in mu^1(2)`. -/
theorem witness_lemma9_tight_walk :
    let a0 : Fin 3 := Fin.mk 0 (by omega)
    let a2 : Fin 3 := Fin.mk 2 (by omega)
    let w := morphicWord muTightL9 (by omega) a0
    IsProlongableOn muTightL9 (by omega) a0 /\
    (forall a : Fin 3, Exists fun i => w i = a) /\
    IsUniformlyRecurrent w /\
    Not (Membership.mem (iterApply muTightL9 1 [a2]) a0) /\
    Membership.mem (iterApply muTightL9 2 [a2]) a0 := by
  let a0 : Fin 3 := Fin.mk 0 (by omega)
  let a1 : Fin 3 := Fin.mk 1 (by omega)
  let a2 : Fin 3 := Fin.mk 2 (by omega)
  let w := morphicWord muTightL9 (by omega) a0
  have hprol : IsProlongableOn muTightL9 (by omega) a0 := rfl
  have hall : forall a : Fin 3, Exists fun i => w i = a := by
    have hw1 : w 1 = a2 := by
      dsimp only [w]
      rw [morphicWord_eq_iterLetter muTightL9 (by omega) a0 hprol 1 1 (by omega)]
      decide
    have hw2 : w 2 = a1 := by
      dsimp only [w]
      rw [morphicWord_eq_iterLetter muTightL9 (by omega) a0 hprol 2 2 (by omega)]
      decide
    intro a
    match a with
    | Fin.mk 0 _ => exact Exists.intro 0 (Fin.ext rfl)
    | Fin.mk 1 _ => exact Exists.intro 2 (hw2.trans (Fin.ext rfl))
    | Fin.mk 2 _ => exact Exists.intro 1 (hw1.trans (Fin.ext rfl))
  have hmem2 : forall a : Fin 3, Membership.mem (iterApply muTightL9 (3 - 1) [a]) a0 := by
    have hm0 : Membership.mem (iterApply muTightL9 2 [a0]) a0 := by decide
    have hm1 : Membership.mem (iterApply muTightL9 2 [a1]) a0 := by decide
    have hm2 : Membership.mem (iterApply muTightL9 2 [a2]) a0 := by decide
    intro a
    match a with
    | Fin.mk 0 hlt =>
      have heq : (Fin.mk 0 hlt : Fin 3) = a0 := Fin.ext rfl
      rw [heq]; exact hm0
    | Fin.mk 1 hlt =>
      have heq : (Fin.mk 1 hlt : Fin 3) = a1 := Fin.ext rfl
      rw [heq]; exact hm1
    | Fin.mk 2 hlt =>
      have heq : (Fin.mk 2 hlt : Fin 3) = a2 := Fin.ext rfl
      rw [heq]; exact hm2
  have hur : IsUniformlyRecurrent w :=
    (lemma9_uniformly_recurrent_iff muTightL9 (by omega) a0 hprol hall).mpr hmem2
  exact And.intro hprol (And.intro hall (And.intro hur (And.intro (by decide) (by decide))))

/-- Negative control 1 (Lemma 8): bundles the non-injective Claim `(*)` failure witness
`counterexample_muClaimStar` and verifies that at `r^n = 8, j = 2, u = 1`, the backward anchor
`q * j - r^n = 2 - 8 = -6 < 0` goes out of bounds while the forward window `[r0, R + r0]` stays
inside `[0, 2 * R]`. -/
theorem nc1_lemma8_claim_star_and_backward_oob :
    let a0 : Fin 3 := Fin.mk 0 (by omega)
    let a1 : Fin 3 := Fin.mk 1 (by omega)
    let a2 : Fin 3 := Fin.mk 2 (by omega)
    let w := morphicWord muClaimStar (by omega) a0
    IsProlongableOn muClaimStar (by omega) a0 /\
    ((applyWord muClaimStar [a0, a1, a0]).drop 2).take 4 = applyWord muClaimStar [a1, a2] /\
    Not (IsFactorOf [a1, a2] w) /\
    ((((1 / 2 + 1) * 2 : Nat) : Int) - (8 : Int) < 0) /\
    ((1 / 2) * 2 + (1 % 2) = 1 /\ (1 % 2) + 8 <= 2 * 8) :=
  And.intro counterexample_muClaimStar.1
    (And.intro counterexample_muClaimStar.2.1
      (And.intro counterexample_muClaimStar.2.2
        (And.intro (by decide) (And.intro (by decide) (by decide)))))

/-- Negative control 2 (Theorem 5): for `L = (y + 2) * R - 1`, block `j` is shifted modulo `R`
by `R - (j - i)` (equivalent to `-(j - i) mod R`) rather than `+(j - i)`, `gcd(R - (j - i), R) =
gcd(j - i, R)`, and concretely at `R = 8, y = 1, a = 0, i = 0, j = 1` (`L = 23`), `23 % 8 = 7 != 1`. -/
theorem nc2_thm5_shift_sign_and_length :
    (forall R y a i j : Nat, 2 <= R -> i < j -> j - i < R ->
      let L := (y + 2) * R - 1
      (a + j * L) % R = (a + i * L + (R - (j - i))) % R /\
      Nat.gcd (R - (j - i)) R = Nat.gcd (j - i) R) /\
    ((0 + 1 * ((1 + 2) * 8 - 1)) % 8 = 7 /\ Ne ((0 + 1 * ((1 + 2) * 8 - 1)) % 8) 1) /\
    (forall c sLen R : Nat, 2 <= sLen -> 1 <= R -> Ne ((c + 1) * R) ((c + sLen) * R)) := by
  refine And.intro ?_ (And.intro (And.intro (by decide) (by decide)) ?_)
  . intro R y a i j hR hij hdiff
    let L := (y + 2) * R - 1
    have hL1 : L + 1 = (y + 2) * R := by
      have : 2 * R <= (y + 2) * R := Nat.mul_le_mul_right R (by omega)
      omega
    have hEq : a + j * L + (j - i) = a + i * L + (j - i) * ((y + 2) * R) := by
      have hj : i + (j - i) = j := by omega
      have h1 : j * L = i * L + (j - i) * L := by
        have hm := Nat.add_mul i (j - i) L
        rw [hj] at hm
        exact hm
      have h2 : (j - i) * L + (j - i) = (j - i) * (L + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h1, <- hL1]
      omega
    have hMod : (a + j * L) % R = (a + i * L + (R - (j - i))) % R := by
      have hsum : a + j * L + (j - i) + (R - (j - i)) = a + j * L + R := by omega
      have h1 : (a + j * L + R) % R = (a + j * L) % R := Nat.add_mod_right _ R
      have h2 : a + j * L + R = (a + i * L + (R - (j - i))) + (j - i) * (y + 2) * R := by
        have hmul : (j - i) * ((y + 2) * R) = (j - i) * (y + 2) * R := (Nat.mul_assoc _ _ _).symm
        omega
      rw [<- h1, h2, Nat.add_mul_mod_self_right]
    have hGcd : Nat.gcd (R - (j - i)) R = Nat.gcd (j - i) R := by
      apply Nat.dvd_antisymm
      . refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hsub : R - (R - (j - i)) = j - i := by omega
        have hdvd := Nat.dvd_sub (Nat.gcd_dvd_right (R - (j - i)) R) (Nat.gcd_dvd_left (R - (j - i)) R)
        rw [hsub] at hdvd
        exact hdvd
      . refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact And.intro hMod hGcd
  . intro c sLen R hs hR heq
    have h1 : (c + 1) * R < (c + sLen) * R := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

/-- Negative control 3 (Section 2 classification and Lemma 9): bundles `counterexample_muCeA`,
`counterexample_muCeB`, `counterexample_muNonInj`, and the tight `m - 1` walk witness
`witness_lemma9_tight_walk`. -/
theorem nc3_section2_injective_counterexamples :
    (let a0 : Fin 3 := Fin.mk 0 (by omega)
     let w := morphicWord muCeA (by omega) a0
     IsInjectiveMorphism muCeA /\ IsAperiodic w /\ Not (IsUniformlyRecurrent w)) /\
    (let a0 : Fin 2 := Fin.mk 0 (by omega)
     let w := morphicWord muCeB (by omega) a0
     IsInjectiveMorphism muCeB /\ IsEventuallyPeriodic w /\ Not (IsPeriodic w) /\
       Not (Exists fun d => IsKAntipowerAt w 1 2 d)) /\
    (let a0 : Fin 3 := Fin.mk 0 (by omega)
     let w := morphicWord muNonInj (by omega) a0
     Not (IsInjectiveMorphism muNonInj) /\ IsMinimalStrictPeriod w 4 /\ Dvd.dvd 2 4 /\ w 0 = w 2) /\
    (let a0 : Fin 3 := Fin.mk 0 (by omega)
     let a2 : Fin 3 := Fin.mk 2 (by omega)
     IsUniformlyRecurrent (morphicWord muTightL9 (by omega) a0) /\
       Not (Membership.mem (iterApply muTightL9 1 [a2]) a0) /\
       Membership.mem (iterApply muTightL9 2 [a2]) a0) :=
  And.intro (And.intro counterexample_muCeA.2.1 (And.intro counterexample_muCeA.2.2.1 counterexample_muCeA.2.2.2.2))
    (And.intro (And.intro counterexample_muCeB.2.1
        (And.intro counterexample_muCeB.2.2.1
          (And.intro counterexample_muCeB.2.2.2.1 counterexample_muCeB.2.2.2.2.2)))
      (And.intro (And.intro counterexample_muNonInj.2.1
          (And.intro counterexample_muNonInj.2.2.1
            (And.intro counterexample_muNonInj.2.2.2.1 counterexample_muNonInj.2.2.2.2)))
        (And.intro witness_lemma9_tight_walk.2.2.1
          (And.intro witness_lemma9_tight_walk.2.2.2.1 witness_lemma9_tight_walk.2.2.2.2))))

-- Helper: concrete Beatty floor `floor(k * phi) = q` verified from decidable `QPhi` bounds.
private theorem floor_mul_phi_eq {k : Nat} {q : Int}
    (hlo : QPhi.le (QPhi.ofInt q) (QPhi.scaleNat k QPhi.phi))
    (hhi : QPhi.lt (QPhi.scaleNat k QPhi.phi) (QPhi.ofInt (q + 1))) :
    QPhi.qphiFloor (QPhi.scaleNat k QPhi.phi) = q :=
  QPhi.qphiFloor_eq_of_bounds hlo hhi

/-- Negative control 4 (Fact 14 and Lemma 15 exact witnesses): verifies the first `13` digits
(`n = 0..12`) of `fibWord` against exact Beatty floors `floor(k * phi)` (`k = 1..14`) and
verifies Lemma 15 (`F_n * phi = F_{n+1} - (-phi)^(-n)`) at `n = 1..6` in exact `QPhi`. -/
theorem nc4_beatty_and_lemma15_exact_witness :
    List.ofFn (fun i : Fin 13 => fibWordDigit i.val) = [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] /\
    (QPhi.qphiFloor (QPhi.scaleNat 1 QPhi.phi) = 1 /\
     QPhi.qphiFloor (QPhi.scaleNat 2 QPhi.phi) = 3 /\
     QPhi.qphiFloor (QPhi.scaleNat 13 QPhi.phi) = 21 /\
     QPhi.qphiFloor (QPhi.scaleNat 14 QPhi.phi) = 22) /\
    (forall n : Fin 13,
      ((fibWordDigit n.val : Nat) : Int) =
        2 - (QPhi.qphiFloor (QPhi.scaleNat (n.val + 2) QPhi.phi) -
          QPhi.qphiFloor (QPhi.scaleNat (n.val + 1) QPhi.phi))) /\
    (QPhi.eqv (QPhi.mul (QPhi.ofNat (fib 1)) QPhi.phi) (QPhi.sub (QPhi.ofNat (fib 2)) (QPhi.negPhiInvPow 1)) /\
     QPhi.eqv (QPhi.mul (QPhi.ofNat (fib 2)) QPhi.phi) (QPhi.sub (QPhi.ofNat (fib 3)) (QPhi.negPhiInvPow 2)) /\
     QPhi.eqv (QPhi.mul (QPhi.ofNat (fib 3)) QPhi.phi) (QPhi.sub (QPhi.ofNat (fib 4)) (QPhi.negPhiInvPow 3)) /\
     QPhi.eqv (QPhi.mul (QPhi.ofNat (fib 4)) QPhi.phi) (QPhi.sub (QPhi.ofNat (fib 5)) (QPhi.negPhiInvPow 4)) /\
     QPhi.eqv (QPhi.mul (QPhi.ofNat (fib 5)) QPhi.phi) (QPhi.sub (QPhi.ofNat (fib 6)) (QPhi.negPhiInvPow 5)) /\
     QPhi.eqv (QPhi.mul (QPhi.ofNat (fib 6)) QPhi.phi) (QPhi.sub (QPhi.ofNat (fib 7)) (QPhi.negPhiInvPow 6))) := by
  refine And.intro (by decide) (And.intro ?_ (And.intro (fun n => fact14_fibonacci_beatty n.val) ?_))
  . exact And.intro (floor_mul_phi_eq (by decide) (by decide))
      (And.intro (floor_mul_phi_eq (by decide) (by decide))
        (And.intro (floor_mul_phi_eq (by decide) (by decide))
          (floor_mul_phi_eq (by decide) (by decide))))
  . exact And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro (by decide) (And.intro (by decide) (by decide)))))

/-- Negative control 5 (Proposition 16 at `n in {1, 2}`): `F_1 = F_2 = 1`, `phi^0 > 1/2`,
`phi^(-1) > 1/2`, and for every `alpha : QPhi`, Proposition 16's hypothesis
`phi^(-n + 1) <= min(alpha, 1 - alpha)` is unsatisfiable at `n = 1` and `n = 2`. -/
theorem nc5_prop16_n1_n2_vacuous :
    fib 1 = 1 /\ fib 2 = 1 /\
    QPhi.lt (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.phiInvPow 0) /\
    QPhi.lt (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.phiInvPow 1) /\
    (forall alpha : QPhi,
      Not (QPhi.le (QPhi.phiInvPow (1 - 1)) (QPhi.min alpha (QPhi.sub (QPhi.ofInt 1) alpha)))) /\
    (forall alpha : QPhi,
      Not (QPhi.le (QPhi.phiInvPow (2 - 1)) (QPhi.min alpha (QPhi.sub (QPhi.ofInt 1) alpha)))) :=
  And.intro rfl (And.intro rfl (And.intro (by decide) (And.intro (by decide)
    (And.intro (fun alpha h => prop16_hyp_false_of_le_two (n := 1) (by omega) (by omega) alpha h)
      (fun alpha h => prop16_hyp_false_of_le_two (n := 2) (by omega) (by omega) alpha h)))))

/-- Negative control 6 (Proposition 17 at `n in {1, 2}`): refutes all printed `n in {1, 2}`
auxiliary equations in exact `QPhi`: `2 * phi^(-1) > 1`, `2 * phi^(-2) > 1/2`,
`floor(phi / 2) = 0 != 1 = floor(F_1 * sqrt(5) / 2)`, `1/2 - phi^(-1) < 0`, and
`sqrt(5)/2 - 1 < phi^(-2)/2`. -/
theorem nc6_prop17_n1_n2_printed_equations_false :
    QPhi.lt (QPhi.ofInt 1) (QPhi.mul (QPhi.ofInt 2) (QPhi.phiInvPow 1)) /\
    QPhi.lt (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.mul (QPhi.ofInt 2) (QPhi.phiInvPow 2)) /\
    QPhi.qphiFloor (QPhi.div2 QPhi.phi) = 0 /\
    QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 1)) QPhi.sqrt5)) = 1 /\
    Ne (QPhi.qphiFloor (QPhi.div2 QPhi.phi))
      (QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 1)) QPhi.sqrt5))) /\
    QPhi.lt (QPhi.sub (QPhi.ofRat 1 2 Nat.zero_lt_two) (QPhi.phiInvPow 1)) (QPhi.ofInt 0) /\
    QPhi.lt (QPhi.sub (QPhi.div2 QPhi.sqrt5) (QPhi.ofInt 1)) (QPhi.div2 (QPhi.phiInvPow 2)) := by
  have hfl0 : QPhi.qphiFloor (QPhi.div2 QPhi.phi) = 0 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  have hfl1 : QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 1)) QPhi.sqrt5)) = 1 :=
    QPhi.qphiFloor_eq_of_bounds (by decide) (by decide)
  exact And.intro (by decide)
    (And.intro (by decide)
      (And.intro hfl0
        (And.intro hfl1
          (And.intro (by rw [hfl0, hfl1]; omega)
            (And.intro (by decide) (by decide))))))

/-- Negative control 7 (Theorem 6 printed identities):
(1) the printed identity `F_n = phi * F_{n-1} + (-phi)^(-n)` is false for EVERY `n >= 1`
(including `n = 2`), (2) at `n = 7` (`F_6 = 8`), `(1 - (-phi)^(-8)/8) * (1 + phi^(-6)/8) > 1`,
and (3) for every index `i`, `gammaFib i 4 >= 3 > 4 * phi / sqrt(5)` (showing the factor `k` is
required in `gamma_i(k) < (4 * phi / sqrt(5)) * k`). -/
theorem nc7_thm6_printed_identities_false :
    (forall n : Nat, 1 <= n ->
      Not (QPhi.eqv (QPhi.ofNat (fib n))
        (QPhi.add (QPhi.mul QPhi.phi (QPhi.ofNat (fib (n - 1)))) (QPhi.negPhiInvPow n)))) /\
    QPhi.lt (QPhi.ofInt 1)
      (QPhi.mul
        (QPhi.sub (QPhi.ofInt 1) (QPhi.mul (QPhi.negPhiInvPow 8) (QPhi.ofRat 1 8 (by omega))))
        (QPhi.add (QPhi.ofInt 1) (QPhi.mul (QPhi.phiInvPow 6) (QPhi.ofRat 1 8 (by omega))))) /\
    (forall i : Nat, 3 <= gammaFib i 4 /\ QPhi.lt gargConst (QPhi.ofNat (gammaFib i 4))) := by
  refine And.intro ?_ (And.intro (by decide) ?_)
  . intro n hn heq
    let m := n - 1
    have hmn : m + 1 = n := by omega
    -- True Lemma 15 gives `F_m * phi = F_n - (-phi)^(-m)`, so `F_n = phi * F_m + (-phi)^(-m)`.
    have htrue : QPhi.eqv (QPhi.ofNat (fib n))
        (QPhi.add (QPhi.mul QPhi.phi (QPhi.ofNat (fib m))) (QPhi.negPhiInvPow m)) := by
      have h15 := fib_mul_phi_eq m
      rw [hmn] at h15
      have h1 := QPhi.add_congr (QPhi.eqv_trans (QPhi.mul_comm QPhi.phi _) h15)
        (QPhi.eqv_refl (QPhi.negPhiInvPow m))
      have h2 : QPhi.eqv (QPhi.add (QPhi.sub (QPhi.ofNat (fib n)) (QPhi.negPhiInvPow m))
          (QPhi.negPhiInvPow m)) (QPhi.ofNat (fib n)) := by
        simp only [QPhi.eqv, QPhi.sub, QPhi.add, QPhi.neg, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      exact QPhi.eqv_symm (QPhi.eqv_trans h1 h2)
    have heq_pows : QPhi.eqv (QPhi.negPhiInvPow m) (QPhi.negPhiInvPow n) := by
      have hcomb := QPhi.eqv_trans (QPhi.eqv_symm htrue) heq
      have hcancel := QPhi.add_congr hcomb (QPhi.eqv_refl (QPhi.neg (QPhi.mul QPhi.phi (QPhi.ofNat (fib m)))))
      have hl : QPhi.eqv (QPhi.add (QPhi.add (QPhi.mul QPhi.phi (QPhi.ofNat (fib m))) (QPhi.negPhiInvPow m))
          (QPhi.neg (QPhi.mul QPhi.phi (QPhi.ofNat (fib m))))) (QPhi.negPhiInvPow m) := by
        simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      have hr : QPhi.eqv (QPhi.add (QPhi.add (QPhi.mul QPhi.phi (QPhi.ofNat (fib m))) (QPhi.negPhiInvPow n))
          (QPhi.neg (QPhi.mul QPhi.phi (QPhi.ofNat (fib m))))) (QPhi.negPhiInvPow n) := by
        simp only [QPhi.eqv, QPhi.add, QPhi.neg, Int.natCast_mul]
        exact And.intro (by grind) (by grind)
      exact QPhi.eqv_trans (QPhi.eqv_symm hl) (QPhi.eqv_trans hcancel hr)
    -- `negPhiInvPow n` and `negPhiInvPow m` have opposite signs (`m + 1 = n`), contradiction.
    by_cases hpar : m % 2 = 0
    . let r := m / 2
      have hmr : m = 2 * r := by omega
      have hnr : n = 2 * r + 1 := by omega
      have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.negPhiInvPow m) := by
        rw [hmr]
        exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.negPhiInvPow_even r))).mp
          (QPhi.phiInvPow_pos (2 * r))
      have hneg : QPhi.lt (QPhi.negPhiInvPow n) (QPhi.ofInt 0) := by
        rw [hnr]
        have hlt0 : QPhi.lt (QPhi.neg (QPhi.phiInvPow (2 * r + 1))) (QPhi.ofInt 0) :=
          (QPhi.lt_congr (QPhi.eqv_refl _) (by decide : QPhi.eqv (QPhi.neg (QPhi.ofInt 0)) (QPhi.ofInt 0))).mp
            (QPhi.neg_lt_neg_iff.mpr (QPhi.phiInvPow_pos (2 * r + 1)))
        exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.negPhiInvPow_odd r)) (QPhi.eqv_refl _)).mp hlt0
      exact QPhi.lt_asymm hpos ((QPhi.lt_congr (QPhi.eqv_symm heq_pows) (QPhi.eqv_refl _)).mp hneg)
    . let r := m / 2
      have hmr : m = 2 * r + 1 := by omega
      have hnr : n = 2 * (r + 1) := by omega
      have hneg : QPhi.lt (QPhi.negPhiInvPow m) (QPhi.ofInt 0) := by
        rw [hmr]
        have hlt0 : QPhi.lt (QPhi.neg (QPhi.phiInvPow (2 * r + 1))) (QPhi.ofInt 0) :=
          (QPhi.lt_congr (QPhi.eqv_refl _) (by decide : QPhi.eqv (QPhi.neg (QPhi.ofInt 0)) (QPhi.ofInt 0))).mp
            (QPhi.neg_lt_neg_iff.mpr (QPhi.phiInvPow_pos (2 * r + 1)))
        exact (QPhi.lt_congr (QPhi.eqv_symm (QPhi.negPhiInvPow_odd r)) (QPhi.eqv_refl _)).mp hlt0
      have hpos : QPhi.lt (QPhi.ofInt 0) (QPhi.negPhiInvPow n) := by
        rw [hnr]
        exact (QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm (QPhi.negPhiInvPow_even (r + 1)))).mp
          (QPhi.phiInvPow_pos (2 * (r + 1)))
      exact QPhi.lt_asymm hneg ((QPhi.lt_congr (QPhi.eqv_refl _) (QPhi.eqv_symm heq_pows)).mp hpos)
  . intro i
    have hlb : 3 <= gammaFib i 4 := gammaFib_lower_bound i 4 (by omega)
    have hlt3 : QPhi.lt gargConst (QPhi.ofInt 3) := by decide
    exact And.intro hlb (QPhi.lt_of_lt_of_le hlt3 ((QPhi.ofInt_le_iff _ _).mpr (by omega)))

/-! ## Section 2: Unified Master Capstone Atlas -/

/-- Unified capstone certificate bundling every theorem, lemma, proposition, example, converse,
classification, asymptotic bound, Conjecture 18 implication, and negative control for
Swapnil Garg (DMTCS Vol. 23:3, 2021, Paper 14). -/
structure Garg21Atlas : Prop where
  -- Section 1 concrete 3-antipower example `011000`.
  example_three_antipower : IsKAntipowerWord [0, 1, 1, 0, 0, 0] 3 2
  -- Lemma 7 (Morse-Hedlund): aperiodic words have at least `k + 1` factors of length `k`.
  lemma7_morse_hedlund :
    forall {alpha : Type} [DecidableEq alpha] (w : Nat -> alpha),
      IsAperiodic w -> forall k : Nat,
        Exists fun S : List (List alpha) =>
          S.Nodup /\ S.length = k + 1 /\
          forall u, Membership.mem S u -> u.length = k /\ IsFactorOf u w
  -- Repaired Lemma 8: GCD lower bound `r^n < gcd(gamma % r^n, r^n) * m^2`.
  lemma8 :
    forall {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r) (a0 : Fin m),
      IsProlongableOn mu (by omega) a0 ->
      IsAperiodic (morphicWord mu hr a0) ->
      forall (t : List (Fin m)) (f g : Fin m) (n gamma : Nat),
        (forall a b, IsFactorOf [a, b] (morphicWord mu hr a0) -> IsSubwordOf [a, b] t) ->
        factor (morphicWord mu hr a0) gamma ((f :: t ++ [g]).length * r ^ n) =
          iterApply mu n (f :: t ++ [g]) ->
        r ^ n < Nat.gcd (gamma % r ^ n) (r ^ n) * m ^ 2
  -- Repaired Theorem 5: linear antipower bound for aperiodic uniformly recurrent uniform morphic words.
  theorem5 :
    forall {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r) (a0 : Fin m),
      IsProlongableOn mu (by omega) a0 ->
      IsAperiodic (morphicWord mu hr a0) ->
      IsUniformlyRecurrent (morphicWord mu hr a0) ->
      Exists fun c : Nat => 0 < c /\
        forall k a : Nat, 1 <= k ->
          Exists fun d : Nat => d <= c * k /\ IsKAntipowerAt (morphicWord mu hr a0) a k d
  -- Inline zero-black-box Lemma 9 (Queffelec Prop. 5.2 uniform recurrence criterion).
  lemma9 :
    forall {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r) (a0 : Fin m),
      IsProlongableOn mu (by omega) a0 ->
      (forall a : Fin m, Exists fun i => morphicWord mu hr a0 i = a) ->
      (IsUniformlyRecurrent (morphicWord mu hr a0) <->
        forall a : Fin m, Membership.mem (iterApply mu (m - 1) [a]) a0)
  -- Lemma 10: minimal eventual period of an injective `r`-uniform morphic word is not divisible by `r`.
  lemma10 :
    forall {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r),
      IsInjectiveMorphism mu -> forall (a0 : Fin m),
        IsProlongableOn mu (by omega) a0 -> forall l : Nat,
          IsMinimalEventualPeriod (morphicWord mu hr a0) l -> Not (Dvd.dvd r l)
  -- Lemma 11: eventually periodic recurrent words are strictly periodic.
  lemma11 :
    forall {alpha : Type} {w : Nat -> alpha} {l start : Nat},
      IsRecurrent w -> HasPeriodFrom w l start -> IsPeriodicWith w l
  -- Lemma 12: the minimal repeating unit of a periodic word is primitive.
  lemma12 :
    forall {alpha : Type} {w : Nat -> alpha} {l : Nat},
      IsMinimalStrictPeriod w l -> IsPrimitive (factor w 0 l)
  -- Theorem 13: minimal strict period is coprime to `r` and repeating unit has distinct letters.
  theorem13 :
    forall {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r),
      IsInjectiveMorphism mu -> forall (a0 : Fin m),
        IsProlongableOn mu (by omega) a0 -> forall l : Nat,
          IsMinimalStrictPeriod (morphicWord mu hr a0) l ->
          Nat.Coprime l r /\
          forall i j, i < l -> j < l -> morphicWord mu hr a0 i = morphicWord mu hr a0 j -> i = j
  -- Theorem 13 converse: every coprime `(l, r)` cyclic word is generated by an injective `r`-uniform morphism.
  theorem13_converse_cyclic :
    forall (l r : Nat) (hl : 0 < l) (hr : 2 <= r), Nat.Coprime l r ->
      let mu := cyclicUniformMorphism l r hl
      let a0 : Fin l := Fin.mk 0 hl
      IsProlongableOn mu (by omega) a0 /\
      IsInjectiveMorphism mu /\
      IsMinimalStrictPeriod (morphicWord mu hr a0) l
  -- Section 2 concrete converse example `(0, 1, 2, 3)^omega` via `5`-uniform morphism.
  example_0123 :
    let mu := cyclicUniformMorphism 4 5 (by omega)
    IsInjectiveMorphism mu /\
    IsMinimalStrictPeriod (morphicWord mu (by omega) (Fin.mk 0 (by omega))) 4
  -- Repaired Section 2 classification for uniformly recurrent injective uniform morphic words.
  injective_classification :
    forall {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r),
      IsInjectiveMorphism mu -> forall (a0 : Fin m),
        IsProlongableOn mu (by omega) a0 ->
        IsUniformlyRecurrent (morphicWord mu hr a0) ->
        (IsAperiodic (morphicWord mu hr a0) /\
          Exists fun c : Nat => 0 < c /\
            forall k a : Nat, 1 <= k ->
              Exists fun d : Nat => d <= c * k /\ IsKAntipowerAt (morphicWord mu hr a0) a k d) \/
        (Exists fun l : Nat =>
          IsMinimalStrictPeriod (morphicWord mu hr a0) l /\
          Nat.Coprime l r /\
          forall i j, i < l -> j < l -> morphicWord mu hr a0 i = morphicWord mu hr a0 j -> i = j)
  -- Inline Fact 14: exact Beatty characterization of the Fibonacci word.
  fact14 :
    forall n : Nat,
      ((fibWordDigit n : Nat) : Int) =
        2 - (QPhi.qphiFloor (QPhi.scaleNat (n + 2) QPhi.phi) -
          QPhi.qphiFloor (QPhi.scaleNat (n + 1) QPhi.phi))
  -- Exact Lemma 15 in `Z[phi]`: `F_n * phi = F_{n+1} - (-phi)^(-n)`.
  lemma15 :
    forall n : Nat,
      QPhi.eqv (QPhi.mul (QPhi.ofNat (fib n)) QPhi.phi)
        (QPhi.sub (QPhi.ofNat (fib (n + 1))) (QPhi.negPhiInvPow n))
  -- Inline Sturmian factor complexity (`p_f(d) = d + 1`) and antipower lower bound (`k - 1 <= d`).
  sturmian_and_lower_bound :
    (forall d : Nat,
      Exists fun L : List (List Bool) =>
        L.Nodup /\ L.length = d + 1 /\
        forall u, Membership.mem L u <-> u.length = d /\ IsFactorOf u fibWord) /\
    (forall i k d : Nat, IsKAntipowerAt fibWord i k d -> k - 1 <= d)
  -- Repaired Proposition 16 for all `n >= 1`.
  proposition16 :
    forall n l x : Nat, 1 <= n -> 1 <= l ->
      QPhi.le (QPhi.phiInvPow (n - 1))
        (QPhi.min (QPhi.qphiFrac (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi))
          (QPhi.sub (QPhi.ofInt 1) (QPhi.qphiFrac (QPhi.scaleNat (l * (2 * fib n)) QPhi.phi)))) ->
      Ne (factor fibWord x (2 * fib n)) (factor fibWord (x + l * (2 * fib n)) (2 * fib n))
  -- Repaired Proposition 17 for all `n >= 1`.
  proposition17 :
    forall n x : Nat, 1 <= n ->
      IsKAntipowerAt fibWord x
        (QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib n)) QPhi.sqrt5))).toNat
        (2 * fib n)
  -- Repaired Theorem 6 (exact `QPhi` constant `4 * phi / sqrt(5)` and rational bound `2895 / 1000`).
  theorem6 :
    (forall a k : Nat, 1 <= k ->
      Exists fun d : Nat =>
        IsKAntipowerAt fibWord a k d /\
        QPhi.lt (QPhi.ofNat d) (QPhi.mul (QPhi.ofNat k) gargConst)) /\
    (forall a k : Nat, 1 <= k ->
      Exists fun d : Nat => IsKAntipowerAt fibWord a k d /\ 1000 * d < 2895 * k)
  -- Minimal antipower function `gammaFib` bounds and `liminf <= 4 / sqrt(5)` witnesses.
  gamma_asymptotics :
    (forall i k : Nat, 1 <= k ->
      IsKAntipowerAt fibWord i k (gammaFib i k) /\
      k - 1 <= gammaFib i k /\
      QPhi.lt (QPhi.ofNat (gammaFib i k)) (QPhi.mul (QPhi.ofNat k) gargConst)) /\
    (forall i K : Nat, forall eps : QPhi, QPhi.lt (QPhi.ofInt 0) eps ->
      Exists fun n : Nat =>
        3 <= n /\ K <= fibAntipowerCount n /\ 1 <= fibAntipowerCount n /\
        gammaFib i (fibAntipowerCount n) <= 2 * fib n /\
        QPhi.lt (QPhi.ofNat (2 * fib n))
          (QPhi.mul (QPhi.ofNat (fibAntipowerCount n)) (QPhi.add liminfConst eps)))
  -- Conjecture 18 conditional implication: `liminf_{k -> infty} gamma_0(k) / k <= sqrt(5) / 2`.
  conjecture18_liminf :
    Conjecture18 -> forall K : Nat, forall eps : QPhi, QPhi.lt (QPhi.ofInt 0) eps ->
      Exists fun k : Nat =>
        K <= k /\ 1 <= k /\
        QPhi.lt (QPhi.ofNat (gammaFib 0 k))
          (QPhi.mul (QPhi.ofNat k) (QPhi.add (QPhi.div2 QPhi.sqrt5) eps))
  -- Negative control 1 (Lemma 8 Claim `(*)` failure & backward out-of-bounds window).
  control_nc1 :
    let a0 : Fin 3 := Fin.mk 0 (by omega)
    let a1 : Fin 3 := Fin.mk 1 (by omega)
    let a2 : Fin 3 := Fin.mk 2 (by omega)
    Not (IsFactorOf [a1, a2] (morphicWord muClaimStar (by omega) a0)) /\
    ((((1 / 2 + 1) * 2 : Nat) : Int) - (8 : Int) < 0)
  -- Negative control 2 (Theorem 5 modular shift sign).
  control_nc2 :
    (0 + 1 * ((1 + 2) * 8 - 1)) % 8 = 7 /\ Ne ((0 + 1 * ((1 + 2) * 8 - 1)) % 8) 1
  -- Negative control 3 (Section 2 injective & non-injective counterexamples + Lemma 9 tightness).
  control_nc3 :
    Not (IsUniformlyRecurrent (morphicWord muCeA (by omega) (Fin.mk 0 (by omega)))) /\
    Not (Exists fun d => IsKAntipowerAt (morphicWord muCeB (by omega) (Fin.mk 0 (by omega))) 1 2 d) /\
    IsMinimalStrictPeriod (morphicWord muNonInj (by omega) (Fin.mk 0 (by omega))) 4 /\
    Not (Membership.mem (iterApply muTightL9 1 [Fin.mk 2 (by omega)]) (Fin.mk 0 (by omega)))
  -- Negative control 4 (Fact 14 prefix witness & Lemma 15 concrete witnesses).
  control_nc4 :
    List.ofFn (fun i : Fin 13 => fibWordDigit i.val) = [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] /\
    QPhi.qphiFloor (QPhi.scaleNat 14 QPhi.phi) = 22
  -- Negative control 5 (Proposition 16 vacuity at `n in {1, 2}`).
  control_nc5 :
    forall alpha : QPhi,
      Not (QPhi.le (QPhi.phiInvPow 0) (QPhi.min alpha (QPhi.sub (QPhi.ofInt 1) alpha))) /\
      Not (QPhi.le (QPhi.phiInvPow 1) (QPhi.min alpha (QPhi.sub (QPhi.ofInt 1) alpha)))
  -- Negative control 6 (Proposition 17 printed `n in {1, 2}` equation refutations).
  control_nc6 :
    QPhi.lt (QPhi.ofInt 1) (QPhi.mul (QPhi.ofInt 2) (QPhi.phiInvPow 1)) /\
    Ne (QPhi.qphiFloor (QPhi.div2 QPhi.phi))
      (QPhi.qphiFloor (QPhi.div2 (QPhi.mul (QPhi.ofNat (fib 1)) QPhi.sqrt5)))
  -- Negative control 7 (Theorem 6 printed identity refutations and missing factor `k`).
  control_nc7 :
    (forall n : Nat, 1 <= n ->
      Not (QPhi.eqv (QPhi.ofNat (fib n))
        (QPhi.add (QPhi.mul QPhi.phi (QPhi.ofNat (fib (n - 1)))) (QPhi.negPhiInvPow n)))) /\
    (forall i : Nat, QPhi.lt gargConst (QPhi.ofNat (gammaFib i 4)))

/-- Master capstone theorem inhabiting `Garg21Atlas`. -/
theorem garg21_atlas : Garg21Atlas :=
  { example_three_antipower := example_011000_three_antipower
    lemma7_morse_hedlund := fun w haper k => lemma7_morse_hedlund_exists w haper k
    lemma8 := fun mu hr a0 hprol haper t f g n gamma ht halign =>
      lemma8_gcd_bound mu hr a0 hprol haper t f g n gamma ht halign
    theorem5 := fun mu hr a0 hprol haper hur =>
      theorem5_uniform_morphic_linear_antipowers mu hr a0 hprol haper hur
    lemma9 := fun mu hr a0 hprol hall =>
      lemma9_uniformly_recurrent_iff mu hr a0 hprol hall
    lemma10 := fun mu hr hinj a0 hprol l hmin =>
      lemma10_period_not_div_r mu hr hinj a0 hprol l hmin
    lemma11 := fun hrec hper =>
      lemma11_eventually_periodic_recurrent_is_periodic hrec hper
    lemma12 := fun hmin =>
      lemma12_minimal_repeating_unit_primitive hmin
    theorem13 := fun mu hr hinj a0 hprol l hmin =>
      And.intro (theorem13_coprime mu hr hinj a0 hprol l hmin)
        (theorem13_periodic_distinct_letters mu hr hinj a0 hprol l hmin)
    theorem13_converse_cyclic := fun l r hl hr hcop =>
      let h := theorem13_converse l r hl hr hcop
      And.intro h.1 (And.intro h.2.1 h.2.2.2)
    example_0123 := And.intro example_0123_converse.1 example_0123_converse.2.1
    injective_classification := fun mu hr hinj a0 hprol hur =>
      injective_uniform_morphic_classification mu hr hinj a0 hprol hur
    fact14 := fact14_fibonacci_beatty
    lemma15 := fib_mul_phi_eq
    sturmian_and_lower_bound := And.intro fibWord_sturmian (fun _ _ _ h => fibWord_antipower_lower_bound h)
    proposition16 := proposition16_fib_block_distinct
    proposition17 := proposition17_fib_antipower
    theorem6 := And.intro theorem6_fib_linear_antipowers theorem6_fib_linear_antipowers_rat
    gamma_asymptotics :=
      And.intro (fun i k hk =>
        And.intro (gammaFib_spec i k hk)
          (And.intro (gammaFib_lower_bound i k hk) (gammaFib_upper_bound i k hk)))
        gammaFib_liminf_witnesses
    conjecture18_liminf := conjecture18_implies_liminf_sqrt5_div2
    control_nc1 := And.intro nc1_lemma8_claim_star_and_backward_oob.2.2.1
      nc1_lemma8_claim_star_and_backward_oob.2.2.2.1
    control_nc2 := nc2_thm5_shift_sign_and_length.2.1
    control_nc3 := And.intro nc3_section2_injective_counterexamples.1.2.2
      (And.intro nc3_section2_injective_counterexamples.2.1.2.2.2
        (And.intro nc3_section2_injective_counterexamples.2.2.1.2.1
          nc3_section2_injective_counterexamples.2.2.2.2.1))
    control_nc4 := And.intro nc4_beatty_and_lemma15_exact_witness.1
      nc4_beatty_and_lemma15_exact_witness.2.1.2.2.2
    control_nc5 := fun alpha =>
      And.intro (nc5_prop16_n1_n2_vacuous.2.2.2.2.1 alpha) (nc5_prop16_n1_n2_vacuous.2.2.2.2.2 alpha)
    control_nc6 := And.intro nc6_prop17_n1_n2_printed_equations_false.1
      nc6_prop17_n1_n2_printed_equations_false.2.2.2.2.1
    control_nc7 := And.intro nc7_thm6_printed_identities_false.1
      (fun i => (nc7_thm6_printed_identities_false.2.2 i).2) }

end PNP.Garg21AntipowersAtlas
