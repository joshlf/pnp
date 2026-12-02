/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CompositeModularFregeAndV0m
import PNP.CompositeModulusPolynomialCore
import PNP.BKZModularApproximateCountingCore
import PNP.AC0ModPFregeCountingCore
import Mathlib.Data.Nat.Factorization.Basic

/-!
# BKZ Modular Counting Axioms Core: Prime-Power & Squarefree-Radical Collapse

This module formalizes the prime-power and composite-modulus collapse foundations of
Buss–Kołodziejczyk–Zdanowski (*Collapsing Modular Counting in Bounded Arithmetic and Constant Depth
Propositional Proofs*, *Transactions of the American Mathematical Society* **367**(11):7517–7563,
2015, `doi:10.1090/s0002-9947-2015-06233-3`), building directly on `PNP.CompositeModularFregeAndV0m`,
`PNP.CompositeModulusPolynomialCore`, and `PNP.BKZModularApproximateCountingCore`:

1. **Section 1 — Squarefree Radical `sqfreeRad m`, CRT Prime-Power Decomposition, & Lucas Digits:**
   - Defines `sqfreeRad m := m.primeFactors.prod id` and proves positivity (`sqfreeRad_pos`),
     divisibility (`sqfreeRad_dvd`), prime-power evaluation (`sqfreeRad_prime_pow`), coprime
     multiplicativity (`sqfreeRad_mul_coprime`), squarefreeness (`sqfreeRad_squarefree`), and the
     power-envelope divisibility `m ∣ (sqfreeRad m) ^ (Nat.log 2 m + 1)` (`dvd_sqfreeRad_pow`).
   - Proves exact pairwise and prime-power Chinese Remainder Theorem characterizations
     (`mod_mul_coprime_iff`, `mod_eq_iff_forall_prime_pow`), base-`p` digit decomposition
     (`mod_primePow_iff_digits`), the Lucas binomial characterization
     `mod_primePow_iff_lucas_choose` via `CompositeModulusPolynomialCore.lucas_choose_primePow_digit`,
     and the exact carry-suffix quotient identity `countTrue_carryBools_eq_div`.
2. **Section 2 — Constructive Carry-Suffix Squaring & Lucas Prime-Power Circuit Compilers:**
   - Defines the non-recursive carry-suffix squaring compiler `trSqFormula hm : AC0ModPFormula (m * m) n
     → AC0ModPFormula m n`, proving exact semantic preservation (`trSqFormula_eval`), constant depth
     expansion `(trSqFormula hm φ).depth ≤ 4 * φ.depth` (`trSqFormula_depth_le`), and explicit
     polynomial size `(trSqFormula hm φ).size ≤ (6 * φ.size) ^ (2 ^ φ.depth)` (`trSqFormula_size_le`).
   - Defines the constructive Lucas elementary-symmetric prime-power circuit compiler
     `lucasPrimePowGate` reducing `MOD_{p^k, r}` directly to depth-`+3` `AC⁰[p]` circuits over
     `Finset`/sublist conjunctions of fan-in `p ^ j` (`lucasPrimePowGate_eval`,
     `lucasPrimePowGate_depth_le`).
3. **Section 3 — Unconditional Proof-System Equivalences `AC⁰[p^k] ≡_p AC⁰[p]` & `AC⁰[m] ≡_p AC⁰[rad(m)]`:**
   - Derives all eight `AC0ModPFregeStep (m * m)` modular axioms for `trSqGate hm` inside
     `AC0ModPFregeDerivation m hm` in polynomial steps, proving the squaring `p`-simulation
     `ac0ModM_p_simulates_sq` (`AC⁰[m²]-Frege ≤_p AC⁰[m]-Frege`).
   - Iterates squaring via `psimulates_trans` and composes with `ac0ModM_p_simulates_divisor` to prove:
     - `ac0ModM_p_simulates_pow`: `AC⁰[m^k]-Frege ≤_p AC⁰[m]-Frege` for every `m ≥ 1, k ≥ 1`,
     - `ac0ModPk_p_equiv_ac0ModP`: `AC⁰[p^k]-Frege ≡_p AC⁰[p]-Frege` for every prime `p` and `k ≥ 1`,
     - `ac0ModM_p_equiv_ac0ModRad`: `AC⁰[m]-Frege ≡_p AC⁰[sqfreeRad m]-Frege` for every `m ≥ 1`,
     - `count_composite_crt_equiv_primes` & `count_pk_reduces_to_count_p`: CRT and prime-power
       reductions for `UniformCountSpec` / `Count_m`.
4. **Section 4 — Bounded-Arithmetic `Σ^B_0[m]` Squaring, Prime-Power, & Radical Translations:**
   - Defines exact semantic-preserving formula and string-function translations
     `sigmaB0ModSqToMod`, `sigmaB0ModPowToMod`, `sigmaB0ModMToRad`, `sigmaB0RadToModM`, and
     `strDefModMToRad` / `strDefRadToModM`, establishing exact definability equivalence of
     `V⁰[p^k]` with `V⁰[p]` and `V⁰[m]` with `V⁰[sqfreeRad m]`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKZModularCountingAxiomsCore

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeHierarchy
open PNP.CompositeModularFregeAndV0m
open PNP.CompositeModulusPolynomialCore
open PNP.BKZModularApproximateCountingCore
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore

/-! ## Section 1: Squarefree Radical, CRT Prime-Power Decomposition, & Lucas Digits -/

/-- The squarefree radical `rad(m)` of a natural number `m`: the product of all distinct prime
factors of `m` (`rad(0) = rad(1) = 1`). -/
def sqfreeRad (m : Nat) : Nat :=
  m.primeFactors.prod id

/-- For every `m : Nat`, `sqfreeRad m > 0`. -/
theorem sqfreeRad_pos (m : Nat) : 0 < sqfreeRad m := by
  dsimp only [sqfreeRad]
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- For every `m > 0`, `sqfreeRad m ∣ m`. -/
theorem sqfreeRad_dvd {m : Nat} (_hm : 0 < m) : sqfreeRad m ∣ m := by
  dsimp only [sqfreeRad]
  exact Nat.prod_primeFactors_dvd m

/-- The squarefree radical of a prime power `p ^ k` (`p` prime, `1 ≤ k`) is `p`. -/
theorem sqfreeRad_prime_pow {p k : Nat} (hp : p.Prime) (hk : 1 ≤ k) :
    sqfreeRad (p ^ k) = p := by
  dsimp only [sqfreeRad]
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton, id]

/-- `sqfreeRad` is multiplicative on coprime positive integers. -/
theorem sqfreeRad_mul_coprime {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    sqfreeRad (a * b) = sqfreeRad a * sqfreeRad b := by
  dsimp only [sqfreeRad]
  rw [Nat.primeFactors_mul (by omega) (by omega),
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

/-- Every prime factor of `sqfreeRad m` has multiplicity `1`; in particular `sqfreeRad m` is
squarefree. -/
theorem sqfreeRad_squarefree (m : Nat) : Squarefree (sqfreeRad m) := by
  dsimp only [sqfreeRad]
  intro x hx
  by_contra hnu
  obtain ⟨p, hp_prime, hpx⟩ := Nat.exists_prime_and_dvd (mt Nat.isUnit_iff.mpr hnu)
  have hpp : p * p ∣ ∏ q ∈ m.primeFactors, q := dvd_trans (mul_dvd_mul hpx hpx) hx
  have hmem : p ∈ m.primeFactors := by
    have hdvd : p ∣ ∏ q ∈ m.primeFactors, q := dvd_trans (dvd_mul_right p p) hpp
    obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hdvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    exact heq ▸ hq
  have hprod : (∏ q ∈ m.primeFactors, q) = p * ∏ q ∈ m.primeFactors.erase p, q :=
    (Finset.mul_prod_erase m.primeFactors id hmem).symm
  rw [hprod] at hpp
  have hp_pos : 0 < p := hp_prime.pos
  have hdvd_er : p ∣ ∏ q ∈ m.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left (by omega : p ≠ 0)).mp hpp
  obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hdvd_er
  have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
  exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq).symm

/-- Every prime factor `p` of `m` divides `sqfreeRad m`. -/
theorem dvd_sqfreeRad_of_mem_primeFactors {m p : Nat} (hp : p ∈ m.primeFactors) :
    p ∣ sqfreeRad m := by
  dsimp only [sqfreeRad]
  exact Finset.dvd_prod_of_mem id hp

/-- For every `m > 0`, `m` divides `(sqfreeRad m) ^ (Nat.log 2 m + 1)`. -/
theorem dvd_sqfreeRad_pow {m : Nat} (hm : 0 < m) :
    m ∣ (sqfreeRad m) ^ (Nat.log 2 m + 1) := by
  have hm0 : m ≠ 0 := by omega
  have hr0 : (sqfreeRad m) ^ (Nat.log 2 m + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.ne_of_gt (sqfreeRad_pos m))
  rw [← Nat.factorization_le_iff_dvd hm0 hr0]
  intro p
  by_cases hp : p ∈ m.primeFactors
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_rad : p ∣ sqfreeRad m := dvd_sqfreeRad_of_mem_primeFactors hp
    have hrad_fac : 1 ≤ (sqfreeRad m).factorization p := by
      have hne : (sqfreeRad m).factorization p ≠ 0 := by
        rw [Nat.Prime.dvd_iff_one_le_factorization hp_prime (Nat.ne_of_gt (sqfreeRad_pos m))] at hp_dvd_rad
        omega
      omega
    have hpow_le : 2 ^ (m.factorization p) ≤ m := by
      calc 2 ^ (m.factorization p)
            ≤ p ^ (m.factorization p) := Nat.pow_le_pow_left hp_prime.two_le _
        _ ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
    have hlog : m.factorization p ≤ Nat.log 2 m :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hm0).mpr hpow_le
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    calc m.factorization p ≤ Nat.log 2 m + 1 := by omega
      _ = (Nat.log 2 m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (Nat.log 2 m + 1) * (sqfreeRad m).factorization p := Nat.mul_le_mul_left _ hrad_fac
  · have hzero : m.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ m.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne
      exact hp hmem
    rw [hzero]; exact Nat.zero_le _

/-- Pairwise Chinese Remainder Theorem on `Nat.mod`: for coprime `a, b`,
`x % (a * b) = y % (a * b) ↔ x % a = y % a ∧ x % b = y % b`. -/
theorem mod_mul_coprime_iff {a b : Nat} (hcop : Nat.Coprime a b) (x y : Nat) :
    x % (a * b) = y % (a * b) ↔ x % a = y % a ∧ x % b = y % b := by
  change x ≡ y [MOD a * b] ↔ x ≡ y [MOD a] ∧ x ≡ y [MOD b]
  exact Nat.modEq_and_modEq_iff_modEq_mul hcop |>.symm

/-- Prime-power Chinese Remainder Theorem on `Nat.mod`: for every `m > 0`,
`x % m = y % m ↔ ∀ p ∈ m.primeFactors, x % p ^ (m.factorization p) = y % p ^ (m.factorization p)`. -/
theorem mod_eq_iff_forall_prime_pow {m : Nat} (hm : 0 < m) (x y : Nat) :
    x % m = y % m ↔
      ∀ p ∈ m.primeFactors, x % (p ^ (m.factorization p)) = y % (p ^ (m.factorization p)) := by
  have hprod : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod] at h
    simpa [Nat.support_factorization] using h.symm
  constructor
  · intro hxy p hp
    have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
    exact Nat.ModEq.of_dvd hdvd hxy
  · intro hall
    change x ≡ y [MOD m]
    rw [hprod]
    have haux : ∀ (S : Finset Nat),
        (∀ p ∈ S, p.Prime) →
        (∀ p ∈ S, x ≡ y [MOD p ^ (m.factorization p)]) →
        x ≡ y [MOD ∏ p ∈ S, p ^ (m.factorization p)] := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp [Nat.ModEq, Nat.mod_one]
      | @insert q S hq ih =>
          intro hprimes hmod
          rw [Finset.prod_insert hq]
          have hq_prime : q.Prime := hprimes q (Finset.mem_insert_self q S)
          have hS_primes : ∀ p ∈ S, p.Prime := fun p hp =>
            hprimes p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime (q ^ (m.factorization q)) (∏ p ∈ S, p ^ (m.factorization p)) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hp_prime : p.Prime := hS_primes p hp
            have hne : q ≠ p := fun h => hq (h ▸ hp)
            exact ((Nat.coprime_primes hq_prime hp_prime).mpr hne).pow _ _
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨hmod q (Finset.mem_insert_self q S),
             ih hS_primes (fun p hp => hmod p (Finset.mem_insert_of_mem hp))⟩
    exact haux m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hall

/-- Base-`p` digit characterization modulo `p ^ k`: for `0 < p`,
`s % p ^ k = r % p ^ k ↔ ∀ j < k, (s / p ^ j) % p = (r / p ^ j) % p`. -/
theorem mod_primePow_iff_digits {p : Nat} (hp : 0 < p) :
    ∀ (k s r : Nat), s % (p ^ k) = r % (p ^ k) ↔ ∀ j < k, (s / p ^ j) % p = (r / p ^ j) % p
  | 0, s, r => by simp [Nat.mod_one]
  | k + 1, s, r => by
      constructor
      · intro h j hj
        by_cases hjk : j < k
        · have hdvd : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [pow_succ]⟩
          have hk : s % (p ^ k) = r % (p ^ k) := Nat.ModEq.of_dvd hdvd h
          exact (mod_primePow_iff_digits hp k s r).mp hk j hjk
        · have hjeq : j = k := by omega
          rw [hjeq]
          have hs_eq : (s / p ^ k) % p = (s % (p ^ (k + 1))) / p ^ k := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          have hr_eq : (r / p ^ k) % p = (r % (p ^ (k + 1))) / p ^ k := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [hs_eq, hr_eq, h]
      · intro h
        have hlo : s % (p ^ k) = r % (p ^ k) :=
          (mod_primePow_iff_digits hp k s r).mpr fun j hj => h j (Nat.lt_succ_of_lt hj)
        have hhi : (s / p ^ k) % p = (r / p ^ k) % p := h k (Nat.lt_succ_self k)
        have hs : s % (p ^ (k + 1)) = s % (p ^ k) + p ^ k * ((s / p ^ k) % p) := by
          rw [pow_succ, Nat.mod_mul]
        have hr : r % (p ^ (k + 1)) = r % (p ^ k) + p ^ k * ((r / p ^ k) % p) := by
          rw [pow_succ, Nat.mod_mul]
        rw [hs, hr, hlo, hhi]

/-- **Lucas Binomial Prime-Power Characterization (`mod_primePow_iff_lucas_choose`):**
for every prime `p` and exponent `k`, `s ≡ r (mod p^k)` holds if and only if for every digit
`j < k`, the binomial coefficient `C(s, p^j)` matches `(r / p^j) % p` in `ZMod p`. -/
theorem mod_primePow_iff_lucas_choose {p k : Nat} [Fact p.Prime] (s r : Nat) :
    s % (p ^ k) = r % (p ^ k) ↔
      ∀ j < k, (Nat.choose s (p ^ j) : ZMod p) = (((r / p ^ j) % p : Nat) : ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [mod_primePow_iff_digits hp.pos k s r]
  constructor
  · intro h j hj
    rw [lucas_choose_primePow_digit (p := p) j s, h j hj]
  · intro h j hj
    have hz := h j hj
    rw [lucas_choose_primePow_digit (p := p) j s] at hz
    have hlt1 : (s / p ^ j) % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : (r / p ^ j) % p < p := Nat.mod_lt _ hp.pos
    have hval := congrArg ZMod.val hz
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hval

/-- Count of `true` entries in a Boolean list. -/
def countTrue (bs : List Bool) : Nat :=
  bs.countP id

/-- Suffix-carry Boolean list for modulus `M`: position `i` is `true` iff `bs[i] = true` and the
strict suffix `bs.drop (i + 1)` has `countTrue ≡ M - 1 (mod M)`. -/
def carryBools (M : Nat) : List Bool → List Bool
  | [] => []
  | b :: rest => (b && decide (countTrue rest % M = M - 1)) :: carryBools M rest

/-- **Exact Carry-Suffix Quotient Identity (`countTrue_carryBools_eq_div`):**
for every `M > 0` and every Boolean list `bs`, the number of carry positions equals `countTrue bs / M`. -/
theorem countTrue_carryBools_eq_div {M : Nat} (hM : 0 < M) :
    ∀ bs : List Bool, countTrue (carryBools M bs) = countTrue bs / M
  | [] => by simp [carryBools, countTrue]
  | false :: rest => by
      dsimp only [carryBools, countTrue]
      rw [List.countP_cons, List.countP_cons]
      simp only [id, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact countTrue_carryBools_eq_div hM rest
  | true :: rest => by
      dsimp only [carryBools, countTrue]
      rw [List.countP_cons, List.countP_cons]
      simp only [id, Bool.true_and, ↓reduceIte]
      have ih := countTrue_carryBools_eq_div hM rest
      dsimp only [countTrue] at ih
      set c := rest.countP id
      rw [ih]
      by_cases hmod : c % M = M - 1
      · change c / M + (if decide (c % M = M - 1) = true then 1 else 0) = (c + 1) / M
        rw [decide_eq_true hmod]; simp only [↓reduceIte]
        have hdiv : (c + 1) / M = c / M + 1 := by
          have h1 : c = M * (c / M) + c % M := (Nat.div_add_mod c M).symm
          have h2 : c + 1 = M * (c / M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [h2, Nat.mul_div_right _ hM]
        omega
      · change c / M + (if decide (c % M = M - 1) = true then 1 else 0) = (c + 1) / M
        rw [decide_eq_false hmod]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hlt : c % M + 1 < M := by
          have hlt0 : c % M < M := Nat.mod_lt c hM
          omega
        have hdiv : (c + 1) / M = c / M := by
          have h1 : c = M * (c / M) + c % M := (Nat.div_add_mod c M).symm
          have h2 : c + 1 = M * (c / M) + (c % M + 1) := by omega
          rw [h2, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt, Nat.add_zero]
        exact hdiv.symm

/-- Elementary mixed-radix modulo identity `x % (M * q) = x % M + M * ((x / M) % q)`. -/
private theorem nat_mod_mul_decomp (x M q : Nat) (hM : 0 < M) (hq : 0 < q) :
    x % (M * q) = x % M + M * ((x / M) % q) := by
  have h1 : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
  have h2 : x / M = q * ((x / M) / q) + (x / M) % q := (Nat.div_add_mod (x / M) q).symm
  have h3 : x = (M * q) * ((x / M) / q) + (x % M + M * ((x / M) % q)) := by
    calc x = M * (q * ((x / M) / q) + (x / M) % q) + x % M := by rw [← h2]; exact h1
      _ = (M * q) * ((x / M) / q) + (x % M + M * ((x / M) % q)) := by ring
  have hlt1 : x % M < M := Nat.mod_lt x hM
  have hlt2 : (x / M) % q + 1 ≤ q := Nat.mod_lt (x / M) hq
  have hlt3 : x % M + M * ((x / M) % q) < M * q := by
    have hmul : M * ((x / M) % q + 1) ≤ M * q := Nat.mul_le_mul_left M hlt2
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]

/-- Exact modular-product characterization via `carryBools`:
`countTrue bs % (M * q) = r ↔ countTrue bs % M = r % M ∧ countTrue (carryBools M bs) % q = r / M`. -/
theorem mod_mul_iff_carryBools {M q : Nat} (hM : 0 < M) (hq : 0 < q) (r : Fin (M * q))
    (bs : List Bool) :
    countTrue bs % (M * q) = r.val ↔
      countTrue bs % M = r.val % M ∧ countTrue (carryBools M bs) % q = r.val / M := by
  rw [countTrue_carryBools_eq_div hM bs]
  have h1 : countTrue bs % (M * q) = countTrue bs % M + M * ((countTrue bs / M) % q) :=
    nat_mod_mul_decomp (countTrue bs) M q hM hq
  have h2 : r.val = r.val % M + M * (r.val / M) := by
    have := Nat.div_add_mod r.val M; omega
  constructor
  · intro heq
    rw [h1, h2] at heq
    have hlo : countTrue bs % M = r.val % M := by
      have hm1 := congrArg (· % M) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hM), Nat.mod_eq_of_lt (Nat.mod_lt _ hM)] at hm1
      exact hm1
    have hhi : (countTrue bs / M) % q = r.val / M := by
      have hmul : M * ((countTrue bs / M) % q) = M * (r.val / M) := by omega
      exact Nat.eq_of_mul_eq_mul_left hM hmul
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    rw [h1, h2, hlo, hhi]

/-! ## Section 2: Carry-Suffix Squaring & Lucas Prime-Power Circuit Compilers -/

/-- Maximum residue `m - 1 : Fin m` for `0 < m`. -/
def maxResidue {m : Nat} (hm : 0 < m) : Fin m :=
  ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩

/-- Lower base-`m` digit `r % m : Fin m` of `r : Fin (m * m)`. -/
def sqLo {m : Nat} (hm : 0 < m) (r : Fin (m * m)) : Fin m :=
  ⟨r.val % m, Nat.mod_lt r.val hm⟩

/-- Upper base-`m` digit `r / m : Fin m` of `r : Fin (m * m)`. -/
def sqHi {m : Nat} (_hm : 0 < m) (r : Fin (m * m)) : Fin m :=
  ⟨r.val / m, Nat.div_lt_of_lt_mul r.isLt⟩

/-- Carry-indicator list `sqCarryList hm fs` for squaring `m² → m`: position `i` is
`f_i ∧ MOD_{m, m - 1}(fs.drop (i + 1))`. -/
def sqCarryList {m n : Nat} (hm : 0 < m) :
    List (AC0ModPFormula m n) → List (AC0ModPFormula m n)
  | [] => []
  | f :: rest => .bigAnd [f, .modPGate (maxResidue hm) rest] :: sqCarryList hm rest

/-- Depth-`≤ 4` translation of a single `MOD_{m², r}` gate into `AC⁰[m]` via carry-suffixes. -/
def trSqGate {m n : Nat} (hm : 0 < m) (r : Fin (m * m))
    (fs : List (AC0ModPFormula m n)) : AC0ModPFormula m n :=
  .bigAnd [.modPGate (sqLo hm r) fs, .modPGate (sqHi hm r) (sqCarryList hm fs)]

/-- Evaluation of `sqCarryList hm fs` maps pointwise to `carryBools m (fs.map (·.eval a))`. -/
theorem sqCarryList_eval_map {m n : Nat} (hm : 0 < m) (a : Fin n → Bool) :
    ∀ fs : List (AC0ModPFormula m n),
      (sqCarryList hm fs).map (·.eval a) = carryBools m (fs.map (·.eval a))
  | [] => rfl
  | f :: rest => by
      dsimp only [sqCarryList, List.map_cons, carryBools]
      refine congrArg₂ List.cons ?_ (sqCarryList_eval_map hm a rest)
      simp only [AC0ModPCircuit.eval, AC0ModPCircuit.eval.evalListAll, maxResidue, countTrue,
        AC0ModPCircuit.evalListCount_eq, Bool.and_true, List.countP_map]
      rfl

/-- Exact semantic evaluation of `trSqGate hm r fs`. -/
theorem trSqGate_eval {m n : Nat} (hm : 0 < m) (r : Fin (m * m))
    (fs : List (AC0ModPFormula m n)) (a : Fin n → Bool) :
    (trSqGate hm r fs).eval a =
      decide (AC0ModPCircuit.eval.evalListCount a fs % (m * m) = r.val) := by
  dsimp only [trSqGate, AC0ModPCircuit.eval, AC0ModPCircuit.eval.evalListAll]
  rw [Bool.and_true, AC0ModPCircuit.evalListCount_eq, AC0ModPCircuit.evalListCount_eq]
  have h1 : (sqCarryList hm fs).countP (fun c => c.eval a) =
      countTrue (carryBools m (fs.map (·.eval a))) := by
    rw [← sqCarryList_eval_map hm a fs]; dsimp only [countTrue]; rw [List.countP_map]; rfl
  have h2 : fs.countP (fun c => c.eval a) = countTrue (fs.map (·.eval a)) := by
    dsimp only [countTrue]; rw [List.countP_map]; rfl
  rw [h1, h2]
  have hiff := mod_mul_iff_carryBools hm hm r (fs.map (·.eval a))
  change (decide (countTrue (fs.map (·.eval a)) % m = r.val % m) &&
      decide (countTrue (carryBools m (fs.map (·.eval a))) % m = r.val / m)) =
    decide (countTrue (fs.map (·.eval a)) % (m * m) = r.val)
  by_cases h : countTrue (fs.map (·.eval a)) % (m * m) = r.val
  · rcases hiff.mp h with ⟨hlo, hhi⟩
    rw [decide_eq_true h, decide_eq_true hlo, decide_eq_true hhi]; rfl
  · rw [decide_eq_false h]
    by_contra htrue
    have hboth := Bool.and_eq_true _ _ |>.mp (Bool.eq_true_of_not_eq_false htrue)
    exact h (hiff.mpr ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩)

/-- Max-depth bound for `sqCarryList hm fs`: `≤ 2 + listMaxDepth fs`. -/
theorem sqCarryList_maxDepth_le {m n : Nat} (hm : 0 < m) :
    ∀ fs : List (AC0ModPFormula m n),
      AC0ModPCircuit.depth.listMaxDepth (sqCarryList hm fs) ≤
        2 + AC0ModPCircuit.depth.listMaxDepth fs
  | [] => by simp [sqCarryList, AC0ModPCircuit.depth.listMaxDepth]
  | f :: rest => by
      dsimp only [sqCarryList, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
      have ih := sqCarryList_maxDepth_le hm rest
      omega

/-- Depth bound for `trSqGate hm r fs`: `≤ 4 + listMaxDepth fs`. -/
theorem trSqGate_depth_le {m n : Nat} (hm : 0 < m) (r : Fin (m * m))
    (fs : List (AC0ModPFormula m n)) :
    (trSqGate hm r fs).depth ≤ 4 + AC0ModPCircuit.depth.listMaxDepth fs := by
  dsimp only [trSqGate, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
  have h1 := sqCarryList_maxDepth_le hm fs
  omega

/-- Helper: `fs.length ≤ listSumSize fs`. -/
theorem list_length_le_sumSize {m n : Nat} :
    ∀ fs : List (AC0ModPFormula m n), fs.length ≤ AC0ModPCircuit.size.listSumSize fs
  | [] => Nat.le_refl 0
  | f :: rest => by
      dsimp only [List.length_cons, AC0ModPCircuit.size.listSumSize]
      have hf : 1 ≤ f.size := f.size_pos
      have hr := list_length_le_sumSize rest
      omega

/-- Sum-size bound for `sqCarryList hm fs`:
`listSumSize (sqCarryList hm fs) ≤ fs.length * (2 + listSumSize fs) + listSumSize fs`. -/
theorem sqCarryList_sumSize_le {m n : Nat} (hm : 0 < m) :
    ∀ fs : List (AC0ModPFormula m n),
      AC0ModPCircuit.size.listSumSize (sqCarryList hm fs) ≤
        fs.length * (2 + AC0ModPCircuit.size.listSumSize fs) + AC0ModPCircuit.size.listSumSize fs
  | [] => by simp [sqCarryList, AC0ModPCircuit.size.listSumSize]
  | f :: rest => by
      dsimp only [sqCarryList, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, List.length_cons]
      have ih := sqCarryList_sumSize_le hm rest
      have hmul : rest.length * (2 + AC0ModPCircuit.size.listSumSize rest) ≤
          rest.length * (2 + (f.size + AC0ModPCircuit.size.listSumSize rest)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Quadratic size bound for `trSqGate hm r fs`:
`(trSqGate hm r fs).size ≤ (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2`. -/
theorem trSqGate_size_le {m n : Nat} (hm : 0 < m) (r : Fin (m * m))
    (fs : List (AC0ModPFormula m n)) :
    (trSqGate hm r fs).size ≤ (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 := by
  dsimp only [trSqGate, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
  have h1 := sqCarryList_sumSize_le hm fs
  have hlen := list_length_le_sumSize fs
  set S := AC0ModPCircuit.size.listSumSize fs
  have h2 : fs.length * (2 + S) ≤ S * (2 + S) := Nat.mul_le_mul_right _ hlen
  have hsq : (S + 3) ^ 2 = S * S + 6 * S + 9 := by ring
  have hmul : S * (2 + S) = 2 * S + S * S := by ring
  omega

mutual
  /-- Full structural squaring translation `AC0ModPFormula (m * m) n → AC0ModPFormula m n`. -/
  def trSqFormula {m n : Nat} (hm : 0 < m) : AC0ModPFormula (m * m) n → AC0ModPFormula m n
    | .var i => .var i
    | .const b => .const b
    | .neg φ => .neg (trSqFormula hm φ)
    | .bigOr fs => .bigOr (trSqFormulaList hm fs)
    | .bigAnd fs => .bigAnd (trSqFormulaList hm fs)
    | .modPGate r fs => trSqGate hm r (trSqFormulaList hm fs)

  /-- List helper for `trSqFormula`. -/
  def trSqFormulaList {m n : Nat} (hm : 0 < m) :
      List (AC0ModPFormula (m * m) n) → List (AC0ModPFormula m n)
    | [] => []
    | φ :: fs => trSqFormula hm φ :: trSqFormulaList hm fs
end

/-- `trSqFormulaList` equals `List.map (trSqFormula hm)`. -/
theorem trSqFormulaList_eq_map {m n : Nat} (hm : 0 < m) :
    ∀ fs : List (AC0ModPFormula (m * m) n),
      trSqFormulaList hm fs = fs.map (trSqFormula hm)
  | [] => rfl
  | φ :: fs => by
      simp only [trSqFormulaList, List.map_cons, trSqFormulaList_eq_map hm fs]

mutual
  /-- Exact semantic preservation of `trSqFormula hm`. -/
  theorem trSqFormula_eval {m n : Nat} (hm : 0 < m) (a : Fin n → Bool) :
      ∀ φ : AC0ModPFormula (m * m) n, (trSqFormula hm φ).eval a = φ.eval a
    | .var _ | .const _ => rfl
    | .neg φ => by
        dsimp only [trSqFormula, AC0ModPCircuit.eval]
        rw [trSqFormula_eval hm a φ]
    | .bigOr fs => by
        dsimp only [trSqFormula, AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListAny_eq, AC0ModPCircuit.evalListAny_eq,
          trSqFormulaList_eq_map, List.any_map]
        exact trSqFormula_any_eq hm a fs
    | .bigAnd fs => by
        dsimp only [trSqFormula, AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListAll_eq, AC0ModPCircuit.evalListAll_eq,
          trSqFormulaList_eq_map, List.all_map]
        exact trSqFormula_all_eq hm a fs
    | .modPGate r fs => by
        dsimp only [trSqFormula]
        rw [trSqGate_eval hm r _ a]
        dsimp only [AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListCount_eq, AC0ModPCircuit.evalListCount_eq,
          trSqFormulaList_eq_map, List.countP_map]
        rw [trSqFormula_count_eq hm a fs]

  private theorem trSqFormula_any_eq {m n : Nat} (hm : 0 < m) (a : Fin n → Bool) :
      ∀ fs : List (AC0ModPFormula (m * m) n),
        fs.any ((fun c => c.eval a) ∘ trSqFormula hm) = fs.any (fun c => c.eval a)
    | [] => rfl
    | φ :: fs => by
        simp only [List.any_cons, Function.comp_apply, trSqFormula_eval hm a φ,
          trSqFormula_any_eq hm a fs]

  private theorem trSqFormula_all_eq {m n : Nat} (hm : 0 < m) (a : Fin n → Bool) :
      ∀ fs : List (AC0ModPFormula (m * m) n),
        fs.all ((fun c => c.eval a) ∘ trSqFormula hm) = fs.all (fun c => c.eval a)
    | [] => rfl
    | φ :: fs => by
        simp only [List.all_cons, Function.comp_apply, trSqFormula_eval hm a φ,
          trSqFormula_all_eq hm a fs]

  private theorem trSqFormula_count_eq {m n : Nat} (hm : 0 < m) (a : Fin n → Bool) :
      ∀ fs : List (AC0ModPFormula (m * m) n),
        fs.countP ((fun c => c.eval a) ∘ trSqFormula hm) = fs.countP (fun c => c.eval a)
    | [] => rfl
    | φ :: fs => by
        simp only [List.countP_cons, Function.comp_apply, trSqFormula_eval hm a φ,
          trSqFormula_count_eq hm a fs]
end

mutual
  /-- Constant-factor depth bound: `(trSqFormula hm φ).depth ≤ 4 * φ.depth`. -/
  theorem trSqFormula_depth_le {m n : Nat} (hm : 0 < m) :
      ∀ φ : AC0ModPFormula (m * m) n, (trSqFormula hm φ).depth ≤ 4 * φ.depth
    | .var _ | .const _ => Nat.zero_le 0
    | .neg φ => trSqFormula_depth_le hm φ
    | .bigOr fs | .bigAnd fs => by
        dsimp only [trSqFormula, AC0ModPCircuit.depth]
        have h := trSqFormula_maxDepth_le hm fs; omega
    | .modPGate r fs => by
        dsimp only [trSqFormula, AC0ModPCircuit.depth]
        have h1 := trSqGate_depth_le hm r (trSqFormulaList hm fs)
        have h2 := trSqFormula_maxDepth_le hm fs; omega

  /-- List max-depth bound for `trSqFormulaList`. -/
  theorem trSqFormula_maxDepth_le {m n : Nat} (hm : 0 < m) :
      ∀ fs : List (AC0ModPFormula (m * m) n),
        AC0ModPCircuit.depth.listMaxDepth (trSqFormulaList hm fs) ≤
          4 * AC0ModPCircuit.depth.listMaxDepth fs
    | [] => Nat.zero_le 0
    | φ :: fs => by
        dsimp only [trSqFormulaList, AC0ModPCircuit.depth.listMaxDepth]
        have h1 := trSqFormula_depth_le hm φ
        have h2 := trSqFormula_maxDepth_le hm fs; omega
end

/-- Elementary power-sum inequality: `a ^ k + b ^ k ≤ (a + b) ^ k` for `1 ≤ k`. -/
private theorem add_pow_le_sum_pow {a b k : Nat} (hk : 1 ≤ k) :
    a ^ k + b ^ k ≤ (a + b) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
          have ih' := ih (Nat.succ_pos k')
          calc a ^ (k' + 1 + 1) + b ^ (k' + 1 + 1)
                = a * a ^ (k' + 1) + b * b ^ (k' + 1) := by rw [pow_succ' a, pow_succ' b]
            _ ≤ (a + b) * a ^ (k' + 1) + (a + b) * b ^ (k' + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right a b))
                  (Nat.mul_le_mul_right _ (Nat.le_add_left b a))
            _ = (a + b) * (a ^ (k' + 1) + b ^ (k' + 1)) := (Nat.mul_add _ _ _).symm
            _ ≤ (a + b) * (a + b) ^ (k' + 1) := Nat.mul_le_mul_left _ ih'
            _ = (a + b) ^ (k' + 1 + 1) := (pow_succ' (a + b) (k' + 1)).symm

mutual
  /-- Explicit polynomial-in-`φ.size` bound for fixed depth:
  `(trSqFormula hm φ).size ≤ (6 * φ.size) ^ (2 ^ φ.depth)`. -/
  theorem trSqFormula_size_le {m n : Nat} (hm : 0 < m) :
      ∀ φ : AC0ModPFormula (m * m) n,
        (trSqFormula hm φ).size ≤ (6 * φ.size) ^ (2 ^ φ.depth)
    | .var _ | .const _ => by simp [trSqFormula, AC0ModPCircuit.size, AC0ModPCircuit.depth]
    | .neg φ => by
        dsimp only [trSqFormula, AC0ModPCircuit.size, AC0ModPCircuit.depth]
        have h := trSqFormula_size_le hm φ
        have hk : 1 ≤ 2 ^ φ.depth := Nat.pow_pos (by decide : 0 < 2)
        have h6 : 1 ≤ 6 ^ (2 ^ φ.depth) := Nat.pow_pos (by decide : 0 < 6)
        have hadd := add_pow_le_sum_pow (a := 6 * φ.size) (b := 6) hk
        have heq : 6 * (1 + φ.size) = 6 * φ.size + 6 := by ring
        rw [heq]; omega
    | .bigOr fs | .bigAnd fs => by
        dsimp only [trSqFormula, AC0ModPCircuit.size, AC0ModPCircuit.depth]
        have hsum := trSqFormula_sumSize_le hm fs
        set D := AC0ModPCircuit.depth.listMaxDepth fs
        set K := 2 ^ D
        have hK : 1 ≤ K := Nat.pow_pos (by decide : 0 < 2)
        have hpow_eq : 2 ^ (1 + D) = 2 * K := by
          dsimp only [K]; rw [Nat.add_comm 1 D, pow_succ']
        have h1 : 1 + AC0ModPCircuit.size.listSumSize (trSqFormulaList hm fs) ≤
            (6 * (1 + AC0ModPCircuit.size.listSumSize fs)) ^ K := by
          have hadd := add_pow_le_sum_pow (a := 6 * AC0ModPCircuit.size.listSumSize fs) (b := 6) hK
          have h6 : 1 ≤ 6 ^ K := Nat.pow_pos (by decide : 0 < 6)
          have heq : 6 * (1 + AC0ModPCircuit.size.listSumSize fs) =
              6 * AC0ModPCircuit.size.listSumSize fs + 6 := by ring
          rw [heq]; omega
        rw [hpow_eq]
        have hbase : 1 ≤ 6 * (1 + AC0ModPCircuit.size.listSumSize fs) := by omega
        exact Nat.le_trans h1 (Nat.pow_le_pow_right hbase (by omega))
    | .modPGate r fs => by
        dsimp only [trSqFormula, AC0ModPCircuit.size, AC0ModPCircuit.depth]
        have hgate := trSqGate_size_le hm r (trSqFormulaList hm fs)
        have hsum := trSqFormula_sumSize_le hm fs
        set D := AC0ModPCircuit.depth.listMaxDepth fs
        set K := 2 ^ D
        have hK : 1 ≤ K := Nat.pow_pos (by decide : 0 < 2)
        have h3 : 3 ≤ 6 ^ K := by
          calc 3 ≤ 6 := by omega
            _ = 6 ^ 1 := (pow_one 6).symm
            _ ≤ 6 ^ K := Nat.pow_le_pow_right (by decide : 1 ≤ 6) hK
        have hbase_le : AC0ModPCircuit.size.listSumSize (trSqFormulaList hm fs) + 3 ≤
            (6 * (1 + AC0ModPCircuit.size.listSumSize fs)) ^ K := by
          have hadd := add_pow_le_sum_pow (a := 6 * AC0ModPCircuit.size.listSumSize fs) (b := 6) hK
          have heq : 6 * (1 + AC0ModPCircuit.size.listSumSize fs) =
              6 * AC0ModPCircuit.size.listSumSize fs + 6 := by ring
          rw [heq]; omega
        have hpow_eq : 2 ^ (1 + D) = K * 2 := by
          dsimp only [K]; rw [Nat.add_comm 1 D, pow_succ]
        rw [hpow_eq, pow_mul]
        exact Nat.le_trans hgate (Nat.pow_le_pow_left hbase_le 2)

  /-- List sum-size bound for `trSqFormulaList`. -/
  theorem trSqFormula_sumSize_le {m n : Nat} (hm : 0 < m) :
      ∀ fs : List (AC0ModPFormula (m * m) n),
        AC0ModPCircuit.size.listSumSize (trSqFormulaList hm fs) ≤
          (6 * AC0ModPCircuit.size.listSumSize fs) ^ (2 ^ AC0ModPCircuit.depth.listMaxDepth fs)
    | [] => by simp [trSqFormulaList, AC0ModPCircuit.size.listSumSize]
    | φ :: fs => by
        dsimp only [trSqFormulaList, AC0ModPCircuit.size.listSumSize,
          AC0ModPCircuit.depth.listMaxDepth]
        have h1 := trSqFormula_size_le hm φ
        have h2 := trSqFormula_sumSize_le hm fs
        set D := max φ.depth (AC0ModPCircuit.depth.listMaxDepth fs)
        have hK : 1 ≤ 2 ^ D := Nat.pow_pos (by decide : 0 < 2)
        have hp1 : (6 * φ.size) ^ (2 ^ φ.depth) ≤ (6 * φ.size) ^ (2 ^ D) :=
          Nat.pow_le_pow_right (by have := φ.size_pos; omega)
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_left _ _))
        have hp2 : (6 * AC0ModPCircuit.size.listSumSize fs) ^
            (2 ^ AC0ModPCircuit.depth.listMaxDepth fs) ≤
            (6 * AC0ModPCircuit.size.listSumSize fs) ^ (2 ^ D) := by
          cases hfs : AC0ModPCircuit.size.listSumSize fs with
          | zero => simp [Nat.zero_pow (Nat.pow_pos (by decide : 0 < 2))]
          | succ s =>
              exact Nat.pow_le_pow_right (by omega)
                (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_right _ _))
        have hadd := add_pow_le_sum_pow (a := 6 * φ.size)
          (b := 6 * AC0ModPCircuit.size.listSumSize fs) hK
        rw [Nat.mul_add]
        omega
end

/-- `trSqFormula` leaves CNF clauses unchanged. -/
theorem trSqFormula_clause {m n : Nat} (hm : 0 < m) (c : Clause n) :
    trSqFormula hm (clauseToAC0ModP c) = clauseToAC0ModP c := by
  dsimp only [clauseToAC0ModP, trSqFormula]
  rw [trSqFormulaList_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp_apply, litToAC0ModP]
  cases l.sign <;> rfl

/-- Ordered `t`-element sublists of a list `l` (used for constructive Lucas elementary-symmetric
prime-power circuits). -/
def sublistsOfLen {α : Type*} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | t + 1, x :: xs => (sublistsOfLen t xs).map (x :: ·) ++ sublistsOfLen (t + 1) xs

/-- Exact binomial count of `t`-element sublists whose entries are all `true`. -/
theorem countP_sublistsOfLen_all {α : Type*} (P : α → Bool) :
    ∀ (t : Nat) (l : List α),
      (sublistsOfLen t l).countP (fun s => s.all P) = Nat.choose (l.countP P) t
  | 0, _ => by simp [sublistsOfLen]
  | t + 1, [] => by simp [sublistsOfLen]
  | t + 1, x :: xs => by
      dsimp only [sublistsOfLen]
      rw [List.countP_append, List.countP_map, List.countP_cons]
      have htail := countP_sublistsOfLen_all P (t + 1) xs
      cases hx : P x with
      | false =>
          have h0 : (sublistsOfLen t xs).countP ((fun s => s.all P) ∘ (x :: ·)) = 0 := by
            refine List.countP_eq_zero.mpr fun s _ => ?_
            simp [Function.comp_apply, hx]
          rw [h0, htail]; simp
      | true =>
          have h1 : (sublistsOfLen t xs).countP ((fun s => s.all P) ∘ (x :: ·)) =
              (sublistsOfLen t xs).countP (fun s => s.all P) := by
            refine List.countP_congr fun s _ => ?_
            simp [Function.comp_apply, hx]
          rw [h1, countP_sublistsOfLen_all P t xs, htail]
          simp only [hx, ↓reduceIte, Nat.choose_succ_succ]

/-- Constructive Lucas prime-power `AC⁰[p]` gate: computes `MOD_{p^k, r}(fs)` as a conjunction
over `j < k` of `MOD_{p, (r / p^j) % p}` applied to `p^j`-fold conjunctions of sublists of `fs`. -/
def lucasPrimePowGate {p n : Nat} (hp : 0 < p) (k : Nat) (r : Fin (p ^ k))
    (fs : List (AC0ModPFormula p n)) : AC0ModPFormula p n :=
  .bigAnd ((List.range k).map fun j =>
    .modPGate ⟨(r.val / p ^ j) % p, Nat.mod_lt _ hp⟩
      ((sublistsOfLen (p ^ j) fs).map .bigAnd))

/-- Exact semantic correctness of `lucasPrimePowGate` for every prime `p` and exponent `k`. -/
theorem lucasPrimePowGate_eval {p n : Nat} [Fact p.Prime] (k : Nat) (r : Fin (p ^ k))
    (fs : List (AC0ModPFormula p n)) (a : Fin n → Bool) :
    (lucasPrimePowGate (Fact.out : p.Prime).pos k r fs).eval a =
      decide (AC0ModPCircuit.eval.evalListCount a fs % (p ^ k) = r.val) := by
  have hp : p.Prime := Fact.out
  dsimp only [lucasPrimePowGate, AC0ModPCircuit.eval]
  rw [AC0ModPCircuit.evalListAll_eq, List.all_map, AC0ModPCircuit.evalListCount_eq]
  set s := fs.countP (fun c => c.eval a)
  have hiff : s % (p ^ k) = r.val ↔
      ∀ j ∈ List.range k,
        ((sublistsOfLen (p ^ j) fs).map AC0ModPCircuit.bigAnd).countP (fun c => c.eval a) % p =
          (r.val / p ^ j) % p := by
    have hr_mod : r.val % (p ^ k) = r.val := Nat.mod_eq_of_lt r.isLt
    conv_lhs => rw [← hr_mod]
    rw [mod_primePow_iff_lucas_choose (p := p) (k := k) s r.val]
    constructor
    · intro h j hj
      have hj' := List.mem_range.mp hj
      have hcnt : ((sublistsOfLen (p ^ j) fs).map AC0ModPCircuit.bigAnd).countP (fun c => c.eval a) =
          Nat.choose s (p ^ j) := by
        rw [List.countP_map]
        have heq := List.countP_congr (p := (fun c => c.eval a) ∘ AC0ModPCircuit.bigAnd)
          (q := fun u => u.all (fun c => c.eval a)) (l := sublistsOfLen (p ^ j) fs)
          (fun u _ => by simp only [Function.comp_apply, AC0ModPCircuit.eval, AC0ModPCircuit.evalListAll_eq])
        rw [heq, countP_sublistsOfLen_all (fun c => c.eval a) (p ^ j) fs]
      rw [hcnt]
      have hz := h j hj'
      have hv := congrArg ZMod.val hz
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)] using hv
    · intro h j hj
      have hcnt : ((sublistsOfLen (p ^ j) fs).map AC0ModPCircuit.bigAnd).countP (fun c => c.eval a) =
          Nat.choose s (p ^ j) := by
        rw [List.countP_map]
        have heq := List.countP_congr (p := (fun c => c.eval a) ∘ AC0ModPCircuit.bigAnd)
          (q := fun u => u.all (fun c => c.eval a)) (l := sublistsOfLen (p ^ j) fs)
          (fun u _ => by simp only [Function.comp_apply, AC0ModPCircuit.eval, AC0ModPCircuit.evalListAll_eq])
        rw [heq, countP_sublistsOfLen_all (fun c => c.eval a) (p ^ j) fs]
      have hmod := h j (List.mem_range.mpr hj)
      rw [hcnt] at hmod
      rw [← ZMod.natCast_mod (Nat.choose s (p ^ j)) p, hmod]
  by_cases hs : s % (p ^ k) = r.val
  · rw [decide_eq_true hs]
    refine List.all_eq_true.mpr fun j hj => ?_
    dsimp only [Function.comp_apply, AC0ModPCircuit.eval]
    rw [AC0ModPCircuit.evalListCount_eq]
    exact decide_eq_true (hiff.mp hs j hj)
  · rw [decide_eq_false hs]
    by_contra htrue
    have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false htrue)
    apply hs
    refine hiff.mpr fun j hj => ?_
    have hj' := hall j hj
    dsimp only [Function.comp_apply, AC0ModPCircuit.eval] at hj'
    rw [AC0ModPCircuit.evalListCount_eq] at hj'
    exact of_decide_eq_true hj'

/-- Any element of a circuit list has depth bounded by `listMaxDepth`. -/
private theorem mem_le_listMaxDepth {p n : Nat} :
    ∀ {l : List (AC0ModPFormula p n)} {φ : AC0ModPFormula p n},
      φ ∈ l → φ.depth ≤ AC0ModPCircuit.depth.listMaxDepth l
  | [], _, h => by cases h
  | a :: as, φ, h => by
      dsimp only [AC0ModPCircuit.depth.listMaxDepth]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_le_listMaxDepth h') (Nat.le_max_right _ _)

/-- Constant `+3` depth bound for `lucasPrimePowGate`. -/
theorem lucasPrimePowGate_depth_le {p n : Nat} (hp : 0 < p) (k : Nat) (r : Fin (p ^ k))
    (fs : List (AC0ModPFormula p n)) :
    (lucasPrimePowGate hp k r fs).depth ≤ 3 + AC0ModPCircuit.depth.listMaxDepth fs := by
  have hsub_mem : ∀ (t : Nat) (l : List (AC0ModPFormula p n)) (u : List (AC0ModPFormula p n)),
      u ∈ sublistsOfLen t l → ∀ φ ∈ u, φ ∈ l := by
    intro t
    induction t with
    | zero =>
        intro l u hu φ hφ
        simp [sublistsOfLen] at hu; subst hu; cases hφ
    | succ t ih =>
        intro l
        induction l with
        | nil => intro u hu; simp [sublistsOfLen] at hu
        | cons x xs ihl =>
            intro u hu φ hφ
            dsimp only [sublistsOfLen] at hu
            rcases List.mem_append.mp hu with h1 | h2
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih xs v hv φ hφ')
            · exact List.mem_cons_of_mem _ (ihl u h2 φ hφ)
  have hsub_depth : ∀ (t : Nat) (u : List (AC0ModPFormula p n)),
      u ∈ sublistsOfLen t fs →
      AC0ModPCircuit.depth.listMaxDepth u ≤ AC0ModPCircuit.depth.listMaxDepth fs := fun t u hu =>
    AC0ModPCircuit.listMaxDepth_le _ u fun φ hφ =>
      mem_le_listMaxDepth (hsub_mem t fs u hu φ hφ)
  dsimp only [lucasPrimePowGate, AC0ModPCircuit.depth]
  have houter : AC0ModPCircuit.depth.listMaxDepth
      ((List.range k).map fun j =>
        AC0ModPCircuit.modPGate ⟨(r.val / p ^ j) % p, Nat.mod_lt _ hp⟩
          ((sublistsOfLen (p ^ j) fs).map .bigAnd)) ≤
      2 + AC0ModPCircuit.depth.listMaxDepth fs := by
    refine AC0ModPCircuit.listMaxDepth_le _ _ fun ψ hψ => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
    dsimp only [AC0ModPCircuit.depth]
    have hinner : AC0ModPCircuit.depth.listMaxDepth
        ((sublistsOfLen (p ^ j) fs).map AC0ModPCircuit.bigAnd) ≤
        1 + AC0ModPCircuit.depth.listMaxDepth fs := by
      refine AC0ModPCircuit.listMaxDepth_le _ _ fun χ hχ => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hχ
      dsimp only [AC0ModPCircuit.depth]
      have hd := hsub_depth (p ^ j) u hu
      omega
    omega
  omega

/-! ## Section 3: Unconditional Proof-System Equivalences `AC⁰[p^k] ≡_p AC⁰[p]` & `AC⁰[m] ≡_p AC⁰[rad(m)]` -/

/-- Lift `trSqFormula hm` to `AC0ModPSequent`. -/
def trSqSeq {m n : Nat} (hm : 0 < m) (S : AC0ModPSequent (m * m) n) : AC0ModPSequent m n :=
  ⟨S.lhs.map (trSqFormula hm), S.rhs.map (trSqFormula hm)⟩

/-- Depth bound for `trSqSeq`. -/
theorem trSqSeq_depth_le {m n : Nat} (hm : 0 < m) (S : AC0ModPSequent (m * m) n) :
    (trSqSeq hm S).depth ≤ 4 * S.depth := by
  dsimp only [trSqSeq, AC0ModPSequent.depth]
  rw [← trSqFormulaList_eq_map, ← trSqFormulaList_eq_map]
  have hL := trSqFormula_maxDepth_le hm S.lhs
  have hR := trSqFormula_maxDepth_le hm S.rhs
  omega

/-- Local trace-extension predicate for constructive `AC⁰[m]`-Frege proofs with uniform depth `D`,
sequent-size cap `W`, and step budget `k`. -/
def SqDerives {m n : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (D W : Nat)
    (target : AC0ModPSequent m n) (k : Nat) : Prop :=
  ∀ pre : List (AC0ModPSequent m n),
    (∀ S ∈ pre, S.depth ≤ D) →
    (∀ S ∈ avail, S ∈ pre) →
    ∃ ext : List (AC0ModPFregeStep m n),
      ac0ModPStepsValid hm cnf pre ext = true ∧
      ext.length ≤ k ∧
      (∀ s ∈ ext, (s.sequent hm).depth ≤ D ∧ (s.sequent hm).size ≤ W) ∧
      target ∈ ac0ModPRun hm pre ext

private theorem ac0ModPRun_eq_append_map' {m n : Nat} (hm : 0 < m) :
    ∀ (prev : List (AC0ModPSequent m n)) (ss : List (AC0ModPFregeStep m n)),
      ac0ModPRun hm prev ss = prev ++ ss.map (AC0ModPFregeStep.sequent hm)
  | prev, [] => by simp [ac0ModPRun]
  | prev, s :: ss => by
      simp only [ac0ModPRun, List.map_cons,
        ac0ModPRun_eq_append_map' hm (prev ++ [s.sequent hm]) ss,
        List.append_assoc, List.singleton_append]

private theorem ac0ModPStepsValid_append' {m n : Nat} (hm : 0 < m) (cnf : CNF n) :
    ∀ (prev : List (AC0ModPSequent m n)) (a b : List (AC0ModPFregeStep m n)),
      ac0ModPStepsValid hm cnf prev (a ++ b) =
        (ac0ModPStepsValid hm cnf prev a && ac0ModPStepsValid hm cnf (ac0ModPRun hm prev a) b)
  | _, [], _ => by simp [ac0ModPStepsValid, ac0ModPRun]
  | prev, s :: a, b => by
      simp only [List.cons_append, ac0ModPStepsValid, ac0ModPRun,
        ac0ModPStepsValid_append' hm cnf (prev ++ [s.sequent hm]) a b, Bool.and_assoc]

private theorem mem_iff_exists_get' {α : Type} {l : List α} {x : α} :
    x ∈ l ↔ ∃ i : Nat, ac0ModPGet l i = some x := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨i, by simp [ac0ModPGet, List.getElem?_eq_getElem hi]⟩
  · rintro ⟨i, hi⟩
    dsimp only [ac0ModPGet] at hi
    exact List.mem_of_getElem? hi

private theorem sq_of_avail {m n D W : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {S : AC0ModPSequent m n} (h : S ∈ avail) :
    SqDerives hm cnf avail D W S 0 := fun pre _ hav =>
  ⟨[], rfl, Nat.le_refl 0, (fun _ h' => by cases h'), hav S h⟩

private theorem sq_mono_k {m n D W k₁ k₂ : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {S : AC0ModPSequent m n}
    (h : SqDerives hm cnf avail D W S k₁) (hle : k₁ ≤ k₂) :
    SqDerives hm cnf avail D W S k₂ := fun pre hp ha => by
  obtain ⟨ext, hv, hl, hs, hm'⟩ := h pre hp ha
  exact ⟨ext, hv, Nat.le_trans hl hle, hs, hm'⟩

private theorem sq_step {m n D W : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} (s : AC0ModPFregeStep m n)
    (hval : ∀ pre, (∀ T ∈ avail, T ∈ pre) → s.isValid hm cnf pre = true)
    (hd : (s.sequent hm).depth ≤ D) (hw : (s.sequent hm).size ≤ W) :
    SqDerives hm cnf avail D W (s.sequent hm) 1 := fun pre _ ha =>
  ⟨[s], by simp [ac0ModPStepsValid, hval pre ha], Nat.le_refl 1,
    fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hd, hw⟩,
    by simp [ac0ModPRun]⟩

private theorem sq_bind {m n D W k₁ k₂ : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {A B : AC0ModPSequent m n}
    (h₁ : SqDerives hm cnf avail D W A k₁)
    (h₂ : SqDerives hm cnf (A :: avail) D W B k₂) :
    SqDerives hm cnf avail D W B (k₁ + k₂) := fun pre hp ha => by
  obtain ⟨e1, hv1, hl1, hs1, hm1⟩ := h₁ pre hp ha
  have hp1 : ∀ S ∈ ac0ModPRun hm pre e1, S.depth ≤ D := fun S hS => by
    rw [ac0ModPRun_eq_append_map'] at hS
    rcases List.mem_append.mp hS with hS' | hS'
    · exact hp S hS'
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS'
      exact (hs1 t ht).1
  have ha1 : ∀ S ∈ A :: avail, S ∈ ac0ModPRun hm pre e1 := fun S hS => by
    rcases List.mem_cons.mp hS with rfl | hS'
    · exact hm1
    · rw [ac0ModPRun_eq_append_map']; exact List.mem_append_left _ (ha S hS')
  obtain ⟨e2, hv2, hl2, hs2, hm2⟩ := h₂ (ac0ModPRun hm pre e1) hp1 ha1
  refine ⟨e1 ++ e2, ?_, ?_, ?_, ?_⟩
  · rw [ac0ModPStepsValid_append', hv1, hv2]; rfl
  · rw [List.length_append]; omega
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hs1 t h
    · exact hs2 t h
  · rw [ac0ModPRun_append]; exact hm2

private theorem sq_ax {m n D W : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} (φ : AC0ModPFormula m n)
    (hd : φ.depth ≤ D) (hw : 2 * φ.size + 1 ≤ W) :
    SqDerives hm cnf avail D W ⟨[φ], [φ]⟩ 1 :=
  sq_step (.ax φ) (fun _ _ => rfl)
    (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
      AC0ModPCircuit.depth.listMaxDepth, hd])
    (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
      AC0ModPCircuit.size.listSumSize]; omega)

private theorem sq_struct {m n D W k : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {S T : AC0ModPSequent m n}
    (hS : SqDerives hm cnf avail D W S k)
    (hL : ∀ φ ∈ S.lhs, φ ∈ T.lhs) (hR : ∀ ψ ∈ S.rhs, ψ ∈ T.rhs)
    (hd : T.depth ≤ D) (hw : T.size ≤ W) :
    SqDerives hm cnf avail D W T (k + 1) :=
  sq_bind hS fun pre _ ha => by
    obtain ⟨idx, hidx⟩ := mem_iff_exists_get'.mp (ha S List.mem_cons_self)
    refine ⟨[.struct idx T.lhs T.rhs], ?_, Nat.le_refl 1, ?_, ?_⟩
    · simp only [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hidx, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hL, hR⟩
    · intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨hd, hw⟩
    · simp [ac0ModPRun, AC0ModPFregeStep.sequent]

private theorem sq_cut {m n D W k₁ k₂ : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {φ : AC0ModPFormula m n}
    {l r : List (AC0ModPFormula m n)}
    (h1 : SqDerives hm cnf avail D W ⟨l, φ :: r⟩ k₁)
    (h2 : SqDerives hm cnf avail D W ⟨φ :: l, r⟩ k₂)
    (hd : (AC0ModPSequent.mk l r).depth ≤ D) (hw : (AC0ModPSequent.mk l r).size ≤ W) :
    SqDerives hm cnf avail D W ⟨l, r⟩ (k₁ + k₂ + 1) := by
  rw [Nat.add_assoc]
  refine sq_bind h1 (sq_bind (fun pre hp ha => h2 pre hp (fun S hS => ha S (List.mem_cons_of_mem _ hS))) ?_)
  intro pre _ ha
  obtain ⟨i, hi⟩ := mem_iff_exists_get'.mp (ha ⟨l, φ :: r⟩ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨j, hj⟩ := mem_iff_exists_get'.mp (ha ⟨φ :: l, r⟩ List.mem_cons_self)
  refine ⟨[.cut i j φ l r], ?_, Nat.le_refl 1, ?_, ?_⟩
  · simp [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hi, hj]
  · intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨hd, hw⟩
  · simp [ac0ModPRun, AC0ModPFregeStep.sequent]

private theorem sq_andL {m n D W k : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} (idx : Nat) (fs l r : List (AC0ModPFormula m n))
    (hidx : idx < fs.length)
    (h : SqDerives hm cnf avail D W ⟨fs.getD idx (.const true) :: l, r⟩ k)
    (hd : (AC0ModPSequent.mk (.bigAnd fs :: l) r).depth ≤ D)
    (hw : (AC0ModPSequent.mk (.bigAnd fs :: l) r).size ≤ W) :
    SqDerives hm cnf avail D W ⟨.bigAnd fs :: l, r⟩ (k + 1) :=
  sq_bind h fun pre _ ha => by
    obtain ⟨i, hi⟩ := mem_iff_exists_get'.mp (ha _ List.mem_cons_self)
    refine ⟨[.andL i idx fs l r], ?_, Nat.le_refl 1, ?_, ?_⟩
    · simp [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hi, hidx]
    · intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨hd, hw⟩
    · simp [ac0ModPRun, AC0ModPFregeStep.sequent]

private theorem sq_andR2 {m n D W k₁ k₂ : Nat} {hm : 0 < m} {cnf : CNF n}
    {avail : List (AC0ModPSequent m n)} {a b : AC0ModPFormula m n}
    {l r : List (AC0ModPFormula m n)}
    (h1 : SqDerives hm cnf avail D W ⟨l, a :: r⟩ k₁)
    (h2 : SqDerives hm cnf avail D W ⟨l, b :: r⟩ k₂)
    (hd : (AC0ModPSequent.mk l (.bigAnd [a, b] :: r)).depth ≤ D)
    (hw : (AC0ModPSequent.mk l (.bigAnd [a, b] :: r)).size ≤ W) :
    SqDerives hm cnf avail D W ⟨l, .bigAnd [a, b] :: r⟩ (k₁ + k₂ + 1) := by
  rw [Nat.add_assoc]
  refine sq_bind h1 (sq_bind (fun pre hp ha => h2 pre hp (fun S hS => ha S (List.mem_cons_of_mem _ hS))) ?_)
  intro pre _ ha
  obtain ⟨i, hi⟩ := mem_iff_exists_get'.mp (ha ⟨l, a :: r⟩ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨j, hj⟩ := mem_iff_exists_get'.mp (ha ⟨l, b :: r⟩ List.mem_cons_self)
  refine ⟨[.andR [i, j] [a, b] l r], ?_, Nat.le_refl 1, ?_, ?_⟩
  · simp [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hi, hj]
  · intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨hd, hw⟩
  · simp [ac0ModPRun, AC0ModPFregeStep.sequent]

/-- Helper: exact value of `(prevMod hp r).val`. -/
private theorem prevMod_val_eq {p : Nat} (hp : 0 < p) (r : Fin p) :
    (prevMod hp r).val = if r.val = 0 then p - 1 else r.val - 1 := by
  dsimp only [prevMod]
  split_ifs with h0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp Nat.zero_lt_one)]
  · have h1 : r.val + p - 1 = (r.val - 1) + p := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r.isLt; omega)]

/-- Helper: `prevMod` arithmetic on base-`m` digits of `r : Fin (m * m)`. -/
private theorem sq_prevMod_digits {m : Nat} (hm : 0 < m) (r : Fin (m * m)) :
    (r.val % m ≠ 0 →
      (sqLo hm (prevMod (Nat.mul_pos hm hm) r)).val = (prevMod hm (sqLo hm r)).val ∧
      (sqHi hm (prevMod (Nat.mul_pos hm hm) r)).val = (sqHi hm r).val ∧
      sqLo hm (prevMod (Nat.mul_pos hm hm) r) ≠ maxResidue hm) ∧
    (r.val % m = 0 →
      sqLo hm (prevMod (Nat.mul_pos hm hm) r) = maxResidue hm ∧
      sqHi hm (prevMod (Nat.mul_pos hm hm) r) = prevMod hm (sqHi hm r) ∧
      sqLo hm r = ⟨0, hm⟩) := by
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  constructor
  · intro hne
    have hpos : 0 < r.val := by
      by_contra h0; have : r.val = 0 := by omega
      rw [this, Nat.zero_mod] at hne; exact hne rfl
    have hprev : (prevMod hmm r).val = r.val - 1 := by
      rw [prevMod_val_eq hmm r]; simp [Nat.ne_of_gt hpos]
    have hlo_pos : 0 < r.val % m := Nat.pos_of_ne_zero hne
    have hdiv_mod : r.val = m * (r.val / m) + r.val % m := (Nat.div_add_mod r.val m).symm
    have hprev_eq : r.val - 1 = m * (r.val / m) + (r.val % m - 1) := by omega
    have hmod_lt : r.val % m - 1 < m := by have := Nat.mod_lt r.val hm; omega
    have hlo_prev : (r.val - 1) % m = r.val % m - 1 := by
      rw [hprev_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    have hhi_prev : (r.val - 1) / m = r.val / m := by
      rw [hprev_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [prevMod_val_eq hm (sqLo hm r)]
      simp only [sqLo, hprev, hlo_prev, hne, ↓reduceIte]
    · dsimp only [sqHi]; rw [hprev, hhi_prev]
    · intro heq
      have hv := congrArg Fin.val heq
      dsimp only [sqLo, maxResidue] at hv
      rw [hprev, hlo_prev] at hv
      have := Nat.mod_lt r.val hm
      omega
  · intro h0
    have hdiv_mod : r.val = m * (r.val / m) := by
      have := Nat.div_add_mod r.val m; omega
    by_cases hr0 : r.val = 0
    · have hprev : (prevMod hmm r).val = m * m - 1 := by
        rw [prevMod_val_eq hmm r]; simp [hr0]
      have hdecomp : m * m - 1 = m * (m - 1) + (m - 1) := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.mul_succ, Nat.succ_mul]
      have hlo_prev : (m * m - 1) % m = m - 1 := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hm Nat.zero_lt_one)]
      have hhi_prev : (m * m - 1) / m = m - 1 := by
        rw [hdecomp, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.sub_lt hm Nat.zero_lt_one),
          Nat.add_zero]
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      · dsimp only [sqLo, maxResidue]; rw [hprev, hlo_prev]
      · rw [prevMod_val_eq hm (sqHi hm r)]
        simp only [sqHi, hprev, hhi_prev, hr0, Nat.zero_div, ↓reduceIte]
      · dsimp only [sqLo]; rw [h0]
    · have hqpos : 0 < r.val / m := by
        by_contra hq0
        have hq' : r.val / m = 0 := Nat.eq_zero_of_not_pos hq0
        rw [hq', Nat.mul_zero] at hdiv_mod; exact hr0 hdiv_mod
      have hprev : (prevMod hmm r).val = r.val - 1 := by
        rw [prevMod_val_eq hmm r]; simp [hr0]
      have hdecomp : r.val - 1 = m * (r.val / m - 1) + (m - 1) := by
        have hq : r.val / m = (r.val / m - 1) + 1 := by omega
        have hdm2 : r.val = m * (r.val / m - 1) + m := by
          calc r.val = m * (r.val / m) := hdiv_mod
            _ = m * ((r.val / m - 1) + 1) := by rw [← hq]
            _ = m * (r.val / m - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have hlo_prev : (r.val - 1) % m = m - 1 := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hm Nat.zero_lt_one)]
      have hhi_prev : (r.val - 1) / m = r.val / m - 1 := by
        rw [hdecomp, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.sub_lt hm Nat.zero_lt_one),
          Nat.add_zero]
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      · dsimp only [sqLo, maxResidue]; rw [hprev, hlo_prev]
      · rw [prevMod_val_eq hm (sqHi hm r)]
        have hqne : r.val / m ≠ 0 := by omega
        simp only [sqHi, hprev, hhi_prev, hqne, ↓reduceIte]
      · dsimp only [sqLo]; rw [h0]

/-- Uniform size/depth helper for `trSqGate` components. -/
private theorem trSqGate_sub_bounds {m n D W : Nat} (hm : 0 < m)
    (r : Fin (m * m)) (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D)
    (_hW : 4 * (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 + 16 ≤ W) :
    (AC0ModPCircuit.modPGate (sqLo hm r) fs).depth ≤ D ∧
    (AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm fs)).depth ≤ D ∧
    (trSqGate hm r fs).depth ≤ D ∧
    (AC0ModPCircuit.modPGate (sqLo hm r) fs).size ≤ (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 ∧
    (AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm fs)).size ≤
      (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 ∧
    (trSqGate hm r fs).size ≤ (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 := by
  have hd_gate := trSqGate_depth_le hm r fs
  have hs_gate := trSqGate_size_le hm r fs
  have h1 : (AC0ModPCircuit.modPGate (sqLo hm r) fs).depth ≤ (trSqGate hm r fs).depth := by
    dsimp only [trSqGate, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]; omega
  have h2 : (AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm fs)).depth ≤
      (trSqGate hm r fs).depth := by
    dsimp only [trSqGate, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]; omega
  have hs1 : (AC0ModPCircuit.modPGate (sqLo hm r) fs).size ≤ (trSqGate hm r fs).size := by
    dsimp only [trSqGate, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]; omega
  have hs2 : (AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm fs)).size ≤
      (trSqGate hm r fs).size := by
    dsimp only [trSqGate, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]; omega
  exact ⟨by omega, by omega, by omega, Nat.le_trans hs1 hs_gate, Nat.le_trans hs2 hs_gate, hs_gate⟩


/-- Helper: sequent depth bound from pointwise formula depth bounds. -/
private theorem sq_seq_depth_le {m n D : Nat} (l r : List (AC0ModPFormula m n))
    (hl : ∀ φ ∈ l, φ.depth ≤ D) (hr : ∀ ψ ∈ r, ψ.depth ≤ D) :
    (AC0ModPSequent.mk l r).depth ≤ D :=
  max_le (AC0ModPCircuit.listMaxDepth_le D l hl) (AC0ModPCircuit.listMaxDepth_le D r hr)

/-- Helper: list sum-size bound from pointwise formula size bounds. -/
private theorem sq_listSumSize_le {m n S : Nat} :
    ∀ l : List (AC0ModPFormula m n), (∀ φ ∈ l, φ.size ≤ S) →
      AC0ModPCircuit.size.listSumSize l ≤ l.length * S
  | [], _ => by simp [AC0ModPCircuit.size.listSumSize]
  | φ :: l, h => by
      dsimp only [AC0ModPCircuit.size.listSumSize, List.length_cons]
      have h1 := h φ List.mem_cons_self
      have h2 := sq_listSumSize_le l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Helper: sequent size bound from pointwise formula size bounds. -/
private theorem sq_seq_size_le {m n S W : Nat} (l r : List (AC0ModPFormula m n))
    (hl : ∀ φ ∈ l, φ.size ≤ S) (hr : ∀ ψ ∈ r, ψ.size ≤ S)
    (hcard : (l.length + r.length) * S + 1 ≤ W) :
    (AC0ModPSequent.mk l r).size ≤ W := by
  dsimp only [AC0ModPSequent.size]
  have h1 := sq_listSumSize_le l hl
  have h2 := sq_listSumSize_le r hr
  rw [Nat.add_mul] at hcard; omega

/-- Local `AC⁰[m]`-Frege derivation of `modPEmptyTrue` for `trSqGate`. -/
private theorem sq_modPEmptyTrue {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (hD : 4 ≤ D) (hW : 32 ≤ W) :
    SqDerives hm cnf avail D W ⟨[], [trSqGate hm ⟨0, Nat.mul_pos hm hm⟩ []]⟩ 3 := by
  have hlo : sqLo hm ⟨0, Nat.mul_pos hm hm⟩ = ⟨0, hm⟩ := Fin.ext (Nat.zero_mod m)
  have hhi : sqHi hm ⟨0, Nat.mul_pos hm hm⟩ = ⟨0, hm⟩ := Fin.ext (Nat.zero_div m)
  have h1 : SqDerives hm cnf avail D W ⟨[], [.modPGate (sqLo hm ⟨0, Nat.mul_pos hm hm⟩) []]⟩ 1 := by
    rw [hlo]
    exact sq_step .modPEmptyTrue (fun _ _ => rfl)
      (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth,
        AC0ModPCircuit.depth.listMaxDepth]; omega)
      (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
        AC0ModPCircuit.size.listSumSize]; omega)
  have h2 : SqDerives hm cnf avail D W
      ⟨[], [.modPGate (sqHi hm ⟨0, Nat.mul_pos hm hm⟩) (sqCarryList hm [])]⟩ 1 := by
    rw [hhi]; dsimp only [sqCarryList]
    exact sq_step .modPEmptyTrue (fun _ _ => rfl)
      (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth,
        AC0ModPCircuit.depth.listMaxDepth]; omega)
      (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
        AC0ModPCircuit.size.listSumSize]; omega)
  exact sq_andR2 h1 h2
    (by simp [trSqGate, AC0ModPSequent.depth, AC0ModPCircuit.depth,
      AC0ModPCircuit.depth.listMaxDepth, sqCarryList]; omega)
    (by simp [trSqGate, AC0ModPSequent.size, AC0ModPCircuit.size,
      AC0ModPCircuit.size.listSumSize, sqCarryList]; omega)

/-- Local `AC⁰[m]`-Frege derivation of `modPEmptyFalse` for `trSqGate`. -/
private theorem sq_modPEmptyFalse {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (r : Fin (m * m)) (hr : r.val ≠ 0)
    (hD : 4 ≤ D) (hW : 32 ≤ W) :
    SqDerives hm cnf avail D W ⟨[trSqGate hm r []], []⟩ 2 := by
  by_cases hlo : r.val % m ≠ 0
  · have h1 : SqDerives hm cnf avail D W ⟨[.modPGate (sqLo hm r) []], []⟩ 1 :=
      sq_step (.modPEmptyFalse (sqLo hm r)) (fun _ _ => by simp [AC0ModPFregeStep.isValid, sqLo, hlo])
        (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth,
          AC0ModPCircuit.depth.listMaxDepth]; omega)
        (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
          AC0ModPCircuit.size.listSumSize]; omega)
    exact sq_andL 0 [.modPGate (sqLo hm r) [], .modPGate (sqHi hm r) (sqCarryList hm [])] [] []
      (Nat.zero_lt_succ 1) h1
      (by simp [trSqGate, AC0ModPSequent.depth, AC0ModPCircuit.depth,
        AC0ModPCircuit.depth.listMaxDepth, sqCarryList]; omega)
      (by simp [trSqGate, AC0ModPSequent.size, AC0ModPCircuit.size,
        AC0ModPCircuit.size.listSumSize, sqCarryList]; omega)
  · have hhi : r.val / m ≠ 0 := by
      have hdm := Nat.div_add_mod r.val m
      by_contra hq0; rw [hq0, Nat.mul_zero] at hdm; omega
    have h1 : SqDerives hm cnf avail D W ⟨[.modPGate (sqHi hm r) (sqCarryList hm [])], []⟩ 1 := by
      dsimp only [sqCarryList]
      exact sq_step (.modPEmptyFalse (sqHi hm r))
        (fun _ _ => by simp [AC0ModPFregeStep.isValid, sqHi, hhi])
        (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth,
          AC0ModPCircuit.depth.listMaxDepth]; omega)
        (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
          AC0ModPCircuit.size.listSumSize]; omega)
    exact sq_andL 1 [.modPGate (sqLo hm r) [], .modPGate (sqHi hm r) (sqCarryList hm [])] [] []
      (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) h1
      (by simp [trSqGate, AC0ModPSequent.depth, AC0ModPCircuit.depth,
        AC0ModPCircuit.depth.listMaxDepth, sqCarryList]; omega)
      (by simp [trSqGate, AC0ModPSequent.size, AC0ModPCircuit.size,
        AC0ModPCircuit.size.listSumSize, sqCarryList]; omega)

/-- Local `AC⁰[m]`-Frege derivation of `modPUnique` for `trSqGate`. -/
private theorem sq_modPUnique {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (r₁ r₂ : Fin (m * m)) (hne : r₁ ≠ r₂)
    (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D)
    (hW : 4 * (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 + 16 ≤ W) :
    SqDerives hm cnf avail D W ⟨[trSqGate hm r₁ fs, trSqGate hm r₂ fs], []⟩ 5 := by
  have hb1 := trSqGate_sub_bounds hm r₁ fs hD hW
  have hb2 := trSqGate_sub_bounds hm r₂ fs hD hW
  set S := (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2
  set L1 := AC0ModPCircuit.modPGate (sqLo hm r₁) fs
  set H1 := AC0ModPCircuit.modPGate (sqHi hm r₁) (sqCarryList hm fs)
  set L2 := AC0ModPCircuit.modPGate (sqLo hm r₂) fs
  set H2 := AC0ModPCircuit.modPGate (sqHi hm r₂) (sqCarryList hm fs)
  set G1 := trSqGate hm r₁ fs
  set G2 := trSqGate hm r₂ fs
  have hmem2 : ∀ {a b : AC0ModPFormula m n} {B : Nat}, a.depth ≤ B → b.depth ≤ B →
      ∀ φ ∈ [a, b], φ.depth ≤ B := fun ha hb φ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact ha
    · rw [List.mem_singleton.mp hφ']; exact hb
  have hmem2s : ∀ {a b : AC0ModPFormula m n} {B : Nat}, a.size ≤ B → b.size ≤ B →
      ∀ φ ∈ [a, b], φ.size ≤ B := fun ha hb φ hφ => by
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact ha
    · rw [List.mem_singleton.mp hφ']; exact hb
  have hnilD : ∀ φ ∈ ([] : List (AC0ModPFormula m n)), φ.depth ≤ D := fun _ h => by cases h
  have hnilS : ∀ φ ∈ ([] : List (AC0ModPFormula m n)), φ.size ≤ S := fun _ h => by cases h
  by_cases hlo : sqLo hm r₁ ≠ sqLo hm r₂
  · have hstep : SqDerives hm cnf avail D W ⟨[L1, L2], []⟩ 1 :=
      sq_step (.modPUnique (sqLo hm r₁) (sqLo hm r₂) fs)
        (fun _ _ => by simp [AC0ModPFregeStep.isValid, hlo])
        (sq_seq_depth_le _ _ (hmem2 hb1.1 hb2.1) hnilD)
        (sq_seq_size_le _ _ (hmem2s hb1.2.2.2.1 hb2.2.2.2.1) hnilS (by simp; omega))
    have hL1 := sq_andL 0 [L1, H1] [L2] [] (Nat.zero_lt_succ 1) hstep
      (sq_seq_depth_le _ _ (hmem2 hb1.2.2.1 hb2.1) hnilD)
      (sq_seq_size_le _ _ (hmem2s hb1.2.2.2.2.2 hb2.2.2.2.1) hnilS (by simp; omega))
    have hsw : SqDerives hm cnf avail D W ⟨[L2, G1], []⟩ 3 :=
      sq_struct hL1
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (sq_seq_depth_le _ _ (hmem2 hb2.1 hb1.2.2.1) hnilD)
        (sq_seq_size_le _ _ (hmem2s hb2.2.2.2.1 hb1.2.2.2.2.2) hnilS (by simp; omega))
    have hL2 := sq_andL 0 [L2, H2] [G1] [] (Nat.zero_lt_succ 1) hsw
      (sq_seq_depth_le _ _ (hmem2 hb2.2.2.1 hb1.2.2.1) hnilD)
      (sq_seq_size_le _ _ (hmem2s hb2.2.2.2.2.2 hb1.2.2.2.2.2) hnilS (by simp; omega))
    exact sq_struct hL2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (sq_seq_depth_le _ _ (hmem2 hb1.2.2.1 hb2.2.2.1) hnilD)
      (sq_seq_size_le _ _ (hmem2s hb1.2.2.2.2.2 hb2.2.2.2.2.2) hnilS (by simp; omega))
  · have hhi : sqHi hm r₁ ≠ sqHi hm r₂ := by
      intro heq; apply hne; apply Fin.ext
      have h1 := Nat.div_add_mod r₁.val m
      have h2 := Nat.div_add_mod r₂.val m
      have hlo_eq : r₁.val % m = r₂.val % m := congrArg Fin.val (Classical.not_not.mp hlo)
      have hhi_eq : r₁.val / m = r₂.val / m := congrArg Fin.val heq
      rw [hhi_eq, hlo_eq] at h1; omega
    have hstep : SqDerives hm cnf avail D W ⟨[H1, H2], []⟩ 1 :=
      sq_step (.modPUnique (sqHi hm r₁) (sqHi hm r₂) (sqCarryList hm fs))
        (fun _ _ => by simp [AC0ModPFregeStep.isValid, hhi])
        (sq_seq_depth_le _ _ (hmem2 hb1.2.1 hb2.2.1) hnilD)
        (sq_seq_size_le _ _ (hmem2s hb1.2.2.2.2.1 hb2.2.2.2.2.1) hnilS (by simp; omega))
    have hL1 := sq_andL 1 [L1, H1] [H2] [] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hstep
      (sq_seq_depth_le _ _ (hmem2 hb1.2.2.1 hb2.2.1) hnilD)
      (sq_seq_size_le _ _ (hmem2s hb1.2.2.2.2.2 hb2.2.2.2.2.1) hnilS (by simp; omega))
    have hsw : SqDerives hm cnf avail D W ⟨[H2, G1], []⟩ 3 :=
      sq_struct hL1
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (sq_seq_depth_le _ _ (hmem2 hb2.2.1 hb1.2.2.1) hnilD)
        (sq_seq_size_le _ _ (hmem2s hb2.2.2.2.2.1 hb1.2.2.2.2.2) hnilS (by simp; omega))
    have hL2 := sq_andL 1 [L2, H2] [G1] [] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hsw
      (sq_seq_depth_le _ _ (hmem2 hb2.2.2.1 hb1.2.2.1) hnilD)
      (sq_seq_size_le _ _ (hmem2s hb2.2.2.2.2.2 hb1.2.2.2.2.2) hnilS (by simp; omega))
    exact sq_struct hL2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (sq_seq_depth_le _ _ (hmem2 hb1.2.2.1 hb2.2.2.1) hnilD)
      (sq_seq_size_le _ _ (hmem2s hb1.2.2.2.2.2 hb2.2.2.2.2.2) hnilS (by simp; omega))

/-- Head carry formula `f ∧ MOD_{m, m-1}(fs)` for `sqCarryList hm (f :: fs)`. -/
private def sqCarryHead {m n : Nat} (hm : 0 < m) (f : AC0ModPFormula m n)
    (fs : List (AC0ModPFormula m n)) : AC0ModPFormula m n :=
  .bigAnd [f, .modPGate (maxResidue hm) fs]

private theorem sq_carryHead_bounds {m n D W : Nat} (hm : 0 < m)
    (f : AC0ModPFormula m n) (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ D)
    (_hW : 6 * (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 + 16 ≤ W) :
    f.depth ≤ D ∧
    (AC0ModPCircuit.modPGate (maxResidue hm) fs).depth ≤ D ∧
    (sqCarryHead hm f fs).depth ≤ D ∧
    f.size ≤ (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 ∧
    (AC0ModPCircuit.modPGate (maxResidue hm) fs).size ≤
      (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 ∧
    (sqCarryHead hm f fs).size ≤ (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 := by
  have hd_f : f.depth ≤ AC0ModPCircuit.depth.listMaxDepth (f :: fs) := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth]; exact Nat.le_max_left _ _
  have hd_fs : AC0ModPCircuit.depth.listMaxDepth fs ≤ AC0ModPCircuit.depth.listMaxDepth (f :: fs) := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth]; exact Nat.le_max_right _ _
  have hd_ch : (sqCarryHead hm f fs).depth ≤ 2 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) := by
    dsimp only [sqCarryHead, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]; omega
  set S0 := AC0ModPCircuit.size.listSumSize (f :: fs)
  have hs_f : f.size ≤ S0 := by dsimp only [S0, AC0ModPCircuit.size.listSumSize]; omega
  have hs_fs : AC0ModPCircuit.size.listSumSize fs ≤ S0 := by
    dsimp only [S0, AC0ModPCircuit.size.listSumSize]; omega
  have hs_ch : (sqCarryHead hm f fs).size ≤ S0 + 2 := by
    dsimp only [sqCarryHead, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize, S0]; omega
  have hsq : S0 + 2 ≤ (S0 + 3) ^ 2 := by
    have : (S0 + 3) ^ 2 = S0 * S0 + 6 * S0 + 9 := by ring
    omega
  refine ⟨by omega, ?_, by omega, by omega, ?_, by omega⟩
  · dsimp only [AC0ModPCircuit.depth]; omega
  · dsimp only [AC0ModPCircuit.size]; omega

/-- Local `AC⁰[m]`-Frege derivation of `modPStepFalseIn` for `trSqGate` (`≤ 12` steps). -/
private theorem sq_modPStepFalseIn {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (r : Fin (m * m)) (f : AC0ModPFormula m n)
    (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ D)
    (hW : 6 * (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 + 16 ≤ W) :
    SqDerives hm cnf avail D W ⟨[trSqGate hm r fs], [f, trSqGate hm r (f :: fs)]⟩ 12 := by
  have hd_fs : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hD; omega
  have hle_fs : AC0ModPCircuit.size.listSumSize fs ≤ AC0ModPCircuit.size.listSumSize (f :: fs) := by
    dsimp only [AC0ModPCircuit.size.listSumSize]; omega
  set S := (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2
  have hS_fs : (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 ≤ S :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hle_fs 3) 2
  have hW_S : 6 * S + 16 ≤ W := hW
  have h46 : 4 * S ≤ 6 * S := Nat.mul_le_mul_right S (by decide)
  have hb_fs := trSqGate_sub_bounds hm r fs hd_fs
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 4 hS_fs) h46) 16) hW_S)
  have hb_ffs := trSqGate_sub_bounds hm r (f :: fs) hD (by change 4 * S + 16 ≤ W; omega)
  have hb_ch := sq_carryHead_bounds hm f fs hD hW
  let L0 := AC0ModPCircuit.modPGate (sqLo hm r) fs
  let H0 := AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm fs)
  let L1 := AC0ModPCircuit.modPGate (sqLo hm r) (f :: fs)
  let H1 := AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm (f :: fs))
  let C := sqCarryHead hm f fs
  let G0 := trSqGate hm r fs
  let G1 := trSqGate hm r (f :: fs)
  have hok : ∀ {φ : AC0ModPFormula m n},
      φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f →
      φ.depth ≤ D ∧ φ.size ≤ S := by
    rintro φ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hb_fs.1, Nat.le_trans hb_fs.2.2.2.1 hS_fs⟩
    · exact ⟨hb_fs.2.1, Nat.le_trans hb_fs.2.2.2.2.1 hS_fs⟩
    · exact ⟨hb_ffs.1, hb_ffs.2.2.2.1⟩
    · exact ⟨hb_ffs.2.1, hb_ffs.2.2.2.2.1⟩
    · exact ⟨hb_ch.2.2.1, hb_ch.2.2.2.2.2⟩
    · exact ⟨hb_fs.2.2.1, Nat.le_trans hb_fs.2.2.2.2.2 hS_fs⟩
    · exact ⟨hb_ffs.2.2.1, hb_ffs.2.2.2.2.2⟩
    · exact ⟨hb_ch.1, hb_ch.2.2.2.1⟩
  have hbd : ∀ {l r : List (AC0ModPFormula m n)},
      l.length + r.length ≤ 5 →
      (∀ φ ∈ l, φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f) →
      (∀ ψ ∈ r, ψ = L0 ∨ ψ = H0 ∨ ψ = L1 ∨ ψ = H1 ∨ ψ = C ∨ ψ = G0 ∨ ψ = G1 ∨ ψ = f) →
      (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hlen hl hr =>
    ⟨sq_seq_depth_le l r (fun φ h => (hok (hl φ h)).1) (fun ψ h => (hok (hr ψ h)).1),
     sq_seq_size_le l r (fun φ h => (hok (hl φ h)).2) (fun ψ h => (hok (hr ψ h)).2)
       (by have := Nat.mul_le_mul_right S hlen; omega)⟩
  have hL_raw : SqDerives hm cnf avail D W ⟨[L0], [f, L1]⟩ 1 :=
    sq_step (.modPStepFalseIn (sqLo hm r) f fs) (fun _ _ => rfl)
      (hbd (by simp) (by simp [L0]) (by simp [L1])).1
      (hbd (by simp) (by simp [L0]) (by simp [L1])).2
  have hL_G0 : SqDerives hm cnf avail D W ⟨[G0], [L1, f]⟩ 3 :=
    sq_struct (sq_andL 0 [L0, H0] [] [f, L1] (Nat.zero_lt_succ 1) hL_raw
      (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [L1])).1
      (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [L1])).2)
      (fun φ hφ => hφ)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hψ']; exact List.mem_cons_self)
      (hbd (by simp) (by simp [G0]) (by simp [L1])).1
      (hbd (by simp) (by simp [G0]) (by simp [L1])).2
  have hH_raw : SqDerives hm cnf avail D W ⟨[H0], [C, H1]⟩ 1 :=
    sq_step (.modPStepFalseIn (sqHi hm r) C (sqCarryList hm fs)) (fun _ _ => rfl)
      (hbd (by simp) (by simp [H0]) (by simp [C, H1, sqCarryList, sqCarryHead])).1
      (hbd (by simp) (by simp [H0]) (by simp [C, H1, sqCarryList, sqCarryHead])).2
  have hH_w : SqDerives hm cnf avail D W ⟨[H0], [C, H1, f]⟩ 2 :=
    sq_struct hH_raw (fun φ hφ => hφ)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hψ']; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (hbd (by simp) (by simp [H0]) (by simp [C, H1])).1
      (hbd (by simp) (by simp [H0]) (by simp [C, H1])).2
  have hC_f : SqDerives hm cnf avail D W ⟨[C], [f]⟩ 2 :=
    sq_andL 0 [f, .modPGate (maxResidue hm) fs] [] [f] (Nat.zero_lt_succ 1)
      (sq_ax f hb_ch.1 (by have := hb_ch.2.2.2.1; omega))
      (hbd (by simp) (by simp [C, sqCarryHead]) (by simp)).1
      (hbd (by simp) (by simp [C, sqCarryHead]) (by simp)).2
  have hC_w : SqDerives hm cnf avail D W ⟨[C, H0], [H1, f]⟩ 3 :=
    sq_struct hC_f
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (hbd (by simp) (by simp [C, H0]) (by simp [H1])).1
      (hbd (by simp) (by simp [C, H0]) (by simp [H1])).2
  have hH_cut : SqDerives hm cnf avail D W ⟨[H0], [H1, f]⟩ 6 :=
    sq_cut hH_w hC_w
      (hbd (by simp) (by simp [H0]) (by simp [H1])).1
      (hbd (by simp) (by simp [H0]) (by simp [H1])).2
  have hH_G0 : SqDerives hm cnf avail D W ⟨[G0], [H1, f]⟩ 7 :=
    sq_andL 1 [L0, H0] [] [H1, f] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hH_cut
      (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [H1])).1
      (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [H1])).2
  have hComb : SqDerives hm cnf avail D W ⟨[G0], [G1, f]⟩ 11 :=
    sq_andR2 hL_G0 hH_G0
      (hbd (by simp) (by simp [G0]) (by simp [G1, trSqGate, L1, H1])).1
      (hbd (by simp) (by simp [G0]) (by simp [G1, trSqGate, L1, H1])).2
  exact sq_struct hComb (fun φ hφ => hφ)
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hψ']; exact List.mem_cons_self)
    (hbd (by simp) (by simp [G0]) (by simp [G1])).1
    (hbd (by simp) (by simp [G0]) (by simp [G1])).2

/-- Local `AC⁰[m]`-Frege derivation of `modPStepFalseOut` for `trSqGate` (`≤ 12` steps). -/
private theorem sq_modPStepFalseOut {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (r : Fin (m * m)) (f : AC0ModPFormula m n)
    (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ D)
    (hW : 6 * (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 + 16 ≤ W) :
    SqDerives hm cnf avail D W ⟨[trSqGate hm r (f :: fs)], [f, trSqGate hm r fs]⟩ 12 := by
  have hd_fs : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hD; omega
  have hle_fs : AC0ModPCircuit.size.listSumSize fs ≤ AC0ModPCircuit.size.listSumSize (f :: fs) := by
    dsimp only [AC0ModPCircuit.size.listSumSize]; omega
  set S := (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2
  have hS_fs : (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 ≤ S :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hle_fs 3) 2
  have hW_S : 6 * S + 16 ≤ W := hW
  have h46 : 4 * S ≤ 6 * S := Nat.mul_le_mul_right S (by decide)
  have hb_fs := trSqGate_sub_bounds hm r fs hd_fs
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 4 hS_fs) h46) 16) hW_S)
  have hb_ffs := trSqGate_sub_bounds hm r (f :: fs) hD (by change 4 * S + 16 ≤ W; omega)
  have hb_ch := sq_carryHead_bounds hm f fs hD hW
  let L0 := AC0ModPCircuit.modPGate (sqLo hm r) fs
  let H0 := AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm fs)
  let L1 := AC0ModPCircuit.modPGate (sqLo hm r) (f :: fs)
  let H1 := AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm (f :: fs))
  let C := sqCarryHead hm f fs
  let G0 := trSqGate hm r fs
  let G1 := trSqGate hm r (f :: fs)
  have hok : ∀ {φ : AC0ModPFormula m n},
      φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f →
      φ.depth ≤ D ∧ φ.size ≤ S := by
    rintro φ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hb_fs.1, Nat.le_trans hb_fs.2.2.2.1 hS_fs⟩
    · exact ⟨hb_fs.2.1, Nat.le_trans hb_fs.2.2.2.2.1 hS_fs⟩
    · exact ⟨hb_ffs.1, hb_ffs.2.2.2.1⟩
    · exact ⟨hb_ffs.2.1, hb_ffs.2.2.2.2.1⟩
    · exact ⟨hb_ch.2.2.1, hb_ch.2.2.2.2.2⟩
    · exact ⟨hb_fs.2.2.1, Nat.le_trans hb_fs.2.2.2.2.2 hS_fs⟩
    · exact ⟨hb_ffs.2.2.1, hb_ffs.2.2.2.2.2⟩
    · exact ⟨hb_ch.1, hb_ch.2.2.2.1⟩
  have hbd : ∀ {l r : List (AC0ModPFormula m n)},
      l.length + r.length ≤ 5 →
      (∀ φ ∈ l, φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f) →
      (∀ ψ ∈ r, ψ = L0 ∨ ψ = H0 ∨ ψ = L1 ∨ ψ = H1 ∨ ψ = C ∨ ψ = G0 ∨ ψ = G1 ∨ ψ = f) →
      (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hlen hl hr =>
    ⟨sq_seq_depth_le l r (fun φ h => (hok (hl φ h)).1) (fun ψ h => (hok (hr ψ h)).1),
     sq_seq_size_le l r (fun φ h => (hok (hl φ h)).2) (fun ψ h => (hok (hr ψ h)).2)
       (by have := Nat.mul_le_mul_right S hlen; omega)⟩
  have hL_raw : SqDerives hm cnf avail D W ⟨[L1], [f, L0]⟩ 1 :=
    sq_step (.modPStepFalseOut (sqLo hm r) f fs) (fun _ _ => rfl)
      (hbd (by simp) (by simp [L1]) (by simp [L0])).1
      (hbd (by simp) (by simp [L1]) (by simp [L0])).2
  have hL_G1 : SqDerives hm cnf avail D W ⟨[G1], [L0, f]⟩ 3 :=
    sq_struct (sq_andL 0 [L1, H1] [] [f, L0] (Nat.zero_lt_succ 1) hL_raw
      (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [L0])).1
      (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [L0])).2)
      (fun φ hφ => hφ)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hψ']; exact List.mem_cons_self)
      (hbd (by simp) (by simp [G1]) (by simp [L0])).1
      (hbd (by simp) (by simp [G1]) (by simp [L0])).2
  have hH_raw : SqDerives hm cnf avail D W ⟨[H1], [C, H0]⟩ 1 :=
    sq_step (.modPStepFalseOut (sqHi hm r) C (sqCarryList hm fs)) (fun _ _ => rfl)
      (hbd (by simp) (by simp [H1, sqCarryList, sqCarryHead, C]) (by simp [C, H0])).1
      (hbd (by simp) (by simp [H1, sqCarryList, sqCarryHead, C]) (by simp [C, H0])).2
  have hH_w : SqDerives hm cnf avail D W ⟨[H1], [C, H0, f]⟩ 2 :=
    sq_struct hH_raw (fun φ hφ => hφ)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact List.mem_cons_self
        · rw [List.mem_singleton.mp hψ']; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (hbd (by simp) (by simp [H1]) (by simp [C, H0])).1
      (hbd (by simp) (by simp [H1]) (by simp [C, H0])).2
  have hC_f : SqDerives hm cnf avail D W ⟨[C], [f]⟩ 2 :=
    sq_andL 0 [f, .modPGate (maxResidue hm) fs] [] [f] (Nat.zero_lt_succ 1)
      (sq_ax f hb_ch.1 (by have := hb_ch.2.2.2.1; omega))
      (hbd (by simp) (by simp [C, sqCarryHead]) (by simp)).1
      (hbd (by simp) (by simp [C, sqCarryHead]) (by simp)).2
  have hC_w : SqDerives hm cnf avail D W ⟨[C, H1], [H0, f]⟩ 3 :=
    sq_struct hC_f
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (hbd (by simp) (by simp [C, H1]) (by simp [H0])).1
      (hbd (by simp) (by simp [C, H1]) (by simp [H0])).2
  have hH_cut : SqDerives hm cnf avail D W ⟨[H1], [H0, f]⟩ 6 :=
    sq_cut hH_w hC_w
      (hbd (by simp) (by simp [H1]) (by simp [H0])).1
      (hbd (by simp) (by simp [H1]) (by simp [H0])).2
  have hH_G1 : SqDerives hm cnf avail D W ⟨[G1], [H0, f]⟩ 7 :=
    sq_andL 1 [L1, H1] [] [H0, f] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hH_cut
      (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [H0])).1
      (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [H0])).2
  have hComb : SqDerives hm cnf avail D W ⟨[G1], [G0, f]⟩ 11 :=
    sq_andR2 hL_G1 hH_G1
      (hbd (by simp) (by simp [G1]) (by simp [G0, trSqGate, L0, H0])).1
      (hbd (by simp) (by simp [G1]) (by simp [G0, trSqGate, L0, H0])).2
  exact sq_struct hComb (fun φ hφ => hφ)
    (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.mp hψ']; exact List.mem_cons_self)
    (hbd (by simp) (by simp [G1]) (by simp [G0])).1
    (hbd (by simp) (by simp [G1]) (by simp [G0])).2

/-- Local `AC⁰[m]`-Frege derivation of `modPStepTrueIn` for `trSqGate` (`≤ 20` steps). -/
private theorem sq_modPStepTrueIn {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (r : Fin (m * m)) (f : AC0ModPFormula m n)
    (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ D)
    (hW : 6 * (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 + 16 ≤ W) :
    SqDerives hm cnf avail D W
      ⟨[f, trSqGate hm (prevMod (Nat.mul_pos hm hm) r) fs], [trSqGate hm r (f :: fs)]⟩ 20 := by
  have hd_fs : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hD; omega
  have hle_fs : AC0ModPCircuit.size.listSumSize fs ≤ AC0ModPCircuit.size.listSumSize (f :: fs) := by
    dsimp only [AC0ModPCircuit.size.listSumSize]; omega
  set S := (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2
  have hS_fs : (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 ≤ S :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hle_fs 3) 2
  set rP := prevMod (Nat.mul_pos hm hm) r
  have hW_S : 6 * S + 16 ≤ W := hW
  have h46 : 4 * S ≤ 6 * S := Nat.mul_le_mul_right S (by decide)
  have hb_fs := trSqGate_sub_bounds hm rP fs hd_fs
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 4 hS_fs) h46) 16) hW_S)
  have hb_ffs := trSqGate_sub_bounds hm r (f :: fs) hD (by change 4 * S + 16 ≤ W; omega)
  have hb_ch := sq_carryHead_bounds hm f fs hD hW
  let L0 := AC0ModPCircuit.modPGate (sqLo hm rP) fs
  let H0 := AC0ModPCircuit.modPGate (sqHi hm rP) (sqCarryList hm fs)
  let L1 := AC0ModPCircuit.modPGate (sqLo hm r) (f :: fs)
  let H1 := AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm (f :: fs))
  let Mmax := AC0ModPCircuit.modPGate (maxResidue hm) fs
  let C := sqCarryHead hm f fs
  let G0 := trSqGate hm rP fs
  let G1 := trSqGate hm r (f :: fs)
  have hok : ∀ {φ : AC0ModPFormula m n},
      φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = Mmax ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f →
      φ.depth ≤ D ∧ φ.size ≤ S := by
    rintro φ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hb_fs.1, Nat.le_trans hb_fs.2.2.2.1 hS_fs⟩
    · exact ⟨hb_fs.2.1, Nat.le_trans hb_fs.2.2.2.2.1 hS_fs⟩
    · exact ⟨hb_ffs.1, hb_ffs.2.2.2.1⟩
    · exact ⟨hb_ffs.2.1, hb_ffs.2.2.2.2.1⟩
    · exact ⟨hb_ch.2.1, hb_ch.2.2.2.2.1⟩
    · exact ⟨hb_ch.2.2.1, hb_ch.2.2.2.2.2⟩
    · exact ⟨hb_fs.2.2.1, Nat.le_trans hb_fs.2.2.2.2.2 hS_fs⟩
    · exact ⟨hb_ffs.2.2.1, hb_ffs.2.2.2.2.2⟩
    · exact ⟨hb_ch.1, hb_ch.2.2.2.1⟩
  have hbd : ∀ {l r : List (AC0ModPFormula m n)},
      l.length + r.length ≤ 5 →
      (∀ φ ∈ l, φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = Mmax ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f) →
      (∀ ψ ∈ r, ψ = L0 ∨ ψ = H0 ∨ ψ = L1 ∨ ψ = H1 ∨ ψ = Mmax ∨ ψ = C ∨ ψ = G0 ∨ ψ = G1 ∨ ψ = f) →
      (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hlen hl hr =>
    ⟨sq_seq_depth_le l r (fun φ h => (hok (hl φ h)).1) (fun ψ h => (hok (hr ψ h)).1),
     sq_seq_size_le l r (fun φ h => (hok (hl φ h)).2) (fun ψ h => (hok (hr ψ h)).2)
       (by have := Nat.mul_le_mul_right S hlen; omega)⟩
  have hdig := sq_prevMod_digits hm r
  have hprev_lo : prevMod hm (sqLo hm r) = sqLo hm rP := by
    by_cases hmod : r.val % m = 0
    · rcases hdig.2 hmod with ⟨hL0_eq, _, hL1_eq⟩
      rw [hL1_eq, hL0_eq]; apply Fin.ext
      rw [prevMod_val_eq hm ⟨0, hm⟩]; simp [maxResidue]
    · exact (Fin.ext (hdig.1 hmod).1).symm
  have hL_step : SqDerives hm cnf avail D W ⟨[f, L0], [L1]⟩ 1 := by
    have hst := sq_step (hm := hm) (cnf := cnf) (avail := avail) (D := D) (W := W)
      (.modPStepTrueIn (sqLo hm r) f fs) (fun _ _ => rfl)
      (by simp only [AC0ModPFregeStep.sequent, hprev_lo]
          exact (hbd (by simp) (by simp [L0]) (by simp [L1])).1)
      (by simp only [AC0ModPFregeStep.sequent, hprev_lo]
          exact (hbd (by simp) (by simp [L0]) (by simp [L1])).2)
    simpa [AC0ModPFregeStep.sequent, hprev_lo, L0, L1] using hst
  have hL_G0 : SqDerives hm cnf avail D W ⟨[f, G0], [L1]⟩ 4 :=
    sq_struct (sq_andL 0 [L0, H0] [f] [L1] (Nat.zero_lt_succ 1)
      (sq_struct hL_step
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun ψ hψ => hψ)
        (hbd (by simp) (by simp [L0]) (by simp [L1])).1
        (hbd (by simp) (by simp [L0]) (by simp [L1])).2)
      (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [L1])).1
      (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [L1])).2)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
      (fun ψ hψ => hψ)
      (hbd (by simp) (by simp [G0]) (by simp [L1])).1
      (hbd (by simp) (by simp [G0]) (by simp [L1])).2
  by_cases hmod : r.val % m = 0
  · rcases hdig.2 hmod with ⟨hL0_eq, hH0_eq, _⟩
    have h_f : SqDerives hm cnf avail D W ⟨[f, G0], [f, H1]⟩ 2 :=
      sq_struct (sq_ax f hb_ch.1 (by have := hb_ch.2.2.2.1; omega))
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
        (hbd (by simp) (by simp [G0]) (by simp [H1])).1
        (hbd (by simp) (by simp [G0]) (by simp [H1])).2
    have h_M : SqDerives hm cnf avail D W ⟨[f, G0], [Mmax, H1]⟩ 3 := by
      have hax : SqDerives hm cnf avail D W ⟨[L0], [Mmax]⟩ 1 := by
        dsimp only [L0, Mmax]; rw [hL0_eq]; exact sq_ax _ hb_ch.2.1 (by have := hb_ch.2.2.2.2.1; omega)
      exact sq_struct (sq_andL 0 [L0, H0] [] [Mmax] (Nat.zero_lt_succ 1) hax
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [Mmax])).1
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [Mmax])).2)
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
        (hbd (by simp) (by simp [G0]) (by simp [Mmax, H1])).1
        (hbd (by simp) (by simp [G0]) (by simp [Mmax, H1])).2
    have h_C : SqDerives hm cnf avail D W ⟨[f, G0], [C, H1]⟩ 6 :=
      sq_andR2 h_f h_M
        (hbd (by simp) (by simp [G0]) (by simp [C, sqCarryHead, Mmax, H1])).1
        (hbd (by simp) (by simp [G0]) (by simp [C, sqCarryHead, Mmax, H1])).2
    have hH_step : SqDerives hm cnf avail D W ⟨[C, H0], [H1]⟩ 1 := by
      have hst := sq_step (hm := hm) (cnf := cnf) (avail := avail) (D := D) (W := W)
        (.modPStepTrueIn (sqHi hm r) C (sqCarryList hm fs)) (fun _ _ => rfl)
        (by
          have hseq : (AC0ModPFregeStep.modPStepTrueIn (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[C, H0], [H1]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, rP, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [C, H0]) (by simp [H1])).1)
        (by
          have hseq : (AC0ModPFregeStep.modPStepTrueIn (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[C, H0], [H1]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, rP, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [C, H0]) (by simp [H1])).2)
      have hseq : (AC0ModPFregeStep.modPStepTrueIn (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
          ⟨[C, H0], [H1]⟩ := by
        simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, rP, hH0_eq]
      rwa [hseq] at hst
    have hH_C : SqDerives hm cnf avail D W ⟨[C, f, G0], [H1]⟩ 4 :=
      sq_struct (sq_andL 1 [L0, H0] [C] [H1] (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
        (sq_struct hH_step
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
          (fun ψ hψ => hψ)
          (hbd (by simp) (by simp [H0, C]) (by simp [H1])).1
          (hbd (by simp) (by simp [H0, C]) (by simp [H1])).2)
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0, C]) (by simp [H1])).1
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0, C]) (by simp [H1])).2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun ψ hψ => hψ)
        (hbd (by simp) (by simp [C, G0]) (by simp [H1])).1
        (hbd (by simp) (by simp [C, G0]) (by simp [H1])).2
    have hH_G0 : SqDerives hm cnf avail D W ⟨[f, G0], [H1]⟩ 11 :=
      sq_cut h_C hH_C
        (hbd (by simp) (by simp [G0]) (by simp [H1])).1
        (hbd (by simp) (by simp [G0]) (by simp [H1])).2
    exact sq_mono_k (sq_andR2 hL_G0 hH_G0
      (hbd (by simp) (by simp [G0]) (by simp [G1, trSqGate, L1, H1])).1
      (hbd (by simp) (by simp [G0]) (by simp [G1, trSqGate, L1, H1])).2) (by omega)
  · rcases hdig.1 hmod with ⟨_, hH0_val, hL0_ne⟩
    have hH0_eq : sqHi hm rP = sqHi hm r := Fin.ext hH0_val
    have hH_step : SqDerives hm cnf avail D W ⟨[H0], [C, H1]⟩ 1 := by
      have hst := sq_step (hm := hm) (cnf := cnf) (avail := avail) (D := D) (W := W)
        (.modPStepFalseIn (sqHi hm r) C (sqCarryList hm fs)) (fun _ _ => rfl)
        (by
          have hseq : (AC0ModPFregeStep.modPStepFalseIn (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[H0], [C, H1]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [H0]) (by simp [C, H1])).1)
        (by
          have hseq : (AC0ModPFregeStep.modPStepFalseIn (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[H0], [C, H1]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [H0]) (by simp [C, H1])).2)
      have hseq : (AC0ModPFregeStep.modPStepFalseIn (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
          ⟨[H0], [C, H1]⟩ := by
        simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, hH0_eq]
      rwa [hseq] at hst
    have hH_w : SqDerives hm cnf avail D W ⟨[f, G0], [C, H1]⟩ 3 :=
      sq_struct (sq_andL 1 [L0, H0] [] [C, H1] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hH_step
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [C, H1])).1
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0]) (by simp [C, H1])).2)
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun ψ hψ => hψ)
        (hbd (by simp) (by simp [G0]) (by simp [C, H1])).1
        (hbd (by simp) (by simp [G0]) (by simp [C, H1])).2
    have hU : SqDerives hm cnf avail D W ⟨[L0, Mmax], []⟩ 1 :=
      sq_step (.modPUnique (sqLo hm rP) (maxResidue hm) fs)
        (fun _ _ => by simp [AC0ModPFregeStep.isValid, rP, hL0_ne])
        (hbd (by simp) (by simp [L0, Mmax]) (by simp)).1
        (hbd (by simp) (by simp [L0, Mmax]) (by simp)).2
    have hU_G0 : SqDerives hm cnf avail D W ⟨[Mmax, G0], []⟩ 3 :=
      sq_struct (sq_andL 0 [L0, H0] [Mmax] [] (Nat.zero_lt_succ 1) hU
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0, Mmax]) (by simp)).1
        (hbd (by simp) (by simp [G0, trSqGate, L0, H0, Mmax]) (by simp)).2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (hbd (by simp) (by simp [Mmax, G0]) (by simp)).1
        (hbd (by simp) (by simp [Mmax, G0]) (by simp)).2
    have hU_C : SqDerives hm cnf avail D W ⟨[C, f, G0], [H1]⟩ 5 :=
      sq_struct (sq_andL 1 [f, Mmax] [G0] [] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hU_G0
        (hbd (by simp) (by simp [C, sqCarryHead, Mmax, G0]) (by simp)).1
        (hbd (by simp) (by simp [C, sqCarryHead, Mmax, G0]) (by simp)).2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => by cases h)
        (hbd (by simp) (by simp [C, G0]) (by simp [H1])).1
        (hbd (by simp) (by simp [C, G0]) (by simp [H1])).2
    have hH_G0 : SqDerives hm cnf avail D W ⟨[f, G0], [H1]⟩ 9 :=
      sq_cut hH_w hU_C
        (hbd (by simp) (by simp [G0]) (by simp [H1])).1
        (hbd (by simp) (by simp [G0]) (by simp [H1])).2
    exact sq_mono_k (sq_andR2 hL_G0 hH_G0
      (hbd (by simp) (by simp [G0]) (by simp [G1, trSqGate, L1, H1])).1
      (hbd (by simp) (by simp [G0]) (by simp [G1, trSqGate, L1, H1])).2) (by omega)

/-- Local `AC⁰[m]`-Frege derivation of `modPStepTrueOut` for `trSqGate` (`≤ 26` steps). -/
private theorem sq_modPStepTrueOut {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (r : Fin (m * m)) (f : AC0ModPFormula m n)
    (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ D)
    (hW : 6 * (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2 + 16 ≤ W) :
    SqDerives hm cnf avail D W
      ⟨[f, trSqGate hm r (f :: fs)], [trSqGate hm (prevMod (Nat.mul_pos hm hm) r) fs]⟩ 26 := by
  have hd_fs : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hD; omega
  have hle_fs : AC0ModPCircuit.size.listSumSize fs ≤ AC0ModPCircuit.size.listSumSize (f :: fs) := by
    dsimp only [AC0ModPCircuit.size.listSumSize]; omega
  set S := (AC0ModPCircuit.size.listSumSize (f :: fs) + 3) ^ 2
  have hS_fs : (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 ≤ S :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hle_fs 3) 2
  set rP := prevMod (Nat.mul_pos hm hm) r
  have hW_S : 6 * S + 16 ≤ W := hW
  have h46 : 4 * S ≤ 6 * S := Nat.mul_le_mul_right S (by decide)
  have hb_fs := trSqGate_sub_bounds hm rP fs hd_fs
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 4 hS_fs) h46) 16) hW_S)
  have hb_ffs := trSqGate_sub_bounds hm r (f :: fs) hD (by change 4 * S + 16 ≤ W; omega)
  have hb_ch := sq_carryHead_bounds hm f fs hD hW
  let L0 := AC0ModPCircuit.modPGate (sqLo hm rP) fs
  let H0 := AC0ModPCircuit.modPGate (sqHi hm rP) (sqCarryList hm fs)
  let L1 := AC0ModPCircuit.modPGate (sqLo hm r) (f :: fs)
  let H1 := AC0ModPCircuit.modPGate (sqHi hm r) (sqCarryList hm (f :: fs))
  let Mmax := AC0ModPCircuit.modPGate (maxResidue hm) fs
  let C := sqCarryHead hm f fs
  let G0 := trSqGate hm rP fs
  let G1 := trSqGate hm r (f :: fs)
  have hok : ∀ {φ : AC0ModPFormula m n},
      φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = Mmax ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f →
      φ.depth ≤ D ∧ φ.size ≤ S := by
    rintro φ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨hb_fs.1, Nat.le_trans hb_fs.2.2.2.1 hS_fs⟩
    · exact ⟨hb_fs.2.1, Nat.le_trans hb_fs.2.2.2.2.1 hS_fs⟩
    · exact ⟨hb_ffs.1, hb_ffs.2.2.2.1⟩
    · exact ⟨hb_ffs.2.1, hb_ffs.2.2.2.2.1⟩
    · exact ⟨hb_ch.2.1, hb_ch.2.2.2.2.1⟩
    · exact ⟨hb_ch.2.2.1, hb_ch.2.2.2.2.2⟩
    · exact ⟨hb_fs.2.2.1, Nat.le_trans hb_fs.2.2.2.2.2 hS_fs⟩
    · exact ⟨hb_ffs.2.2.1, hb_ffs.2.2.2.2.2⟩
    · exact ⟨hb_ch.1, hb_ch.2.2.2.1⟩
  have hbd : ∀ {l r : List (AC0ModPFormula m n)},
      l.length + r.length ≤ 5 →
      (∀ φ ∈ l, φ = L0 ∨ φ = H0 ∨ φ = L1 ∨ φ = H1 ∨ φ = Mmax ∨ φ = C ∨ φ = G0 ∨ φ = G1 ∨ φ = f) →
      (∀ ψ ∈ r, ψ = L0 ∨ ψ = H0 ∨ ψ = L1 ∨ ψ = H1 ∨ ψ = Mmax ∨ ψ = C ∨ ψ = G0 ∨ ψ = G1 ∨ ψ = f) →
      (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hlen hl hr =>
    ⟨sq_seq_depth_le l r (fun φ h => (hok (hl φ h)).1) (fun ψ h => (hok (hr ψ h)).1),
     sq_seq_size_le l r (fun φ h => (hok (hl φ h)).2) (fun ψ h => (hok (hr ψ h)).2)
       (by have := Nat.mul_le_mul_right S hlen; omega)⟩
  have hdig := sq_prevMod_digits hm r
  have hprev_lo : prevMod hm (sqLo hm r) = sqLo hm rP := by
    by_cases hmod : r.val % m = 0
    · rcases hdig.2 hmod with ⟨hL0_eq, _, hL1_eq⟩
      rw [hL1_eq, hL0_eq]; apply Fin.ext
      rw [prevMod_val_eq hm ⟨0, hm⟩]; simp [maxResidue]
    · exact (Fin.ext (hdig.1 hmod).1).symm
  have hL_G1 : SqDerives hm cnf avail D W ⟨[f, G1], [L0]⟩ 4 := by
    have hL_step : SqDerives hm cnf avail D W ⟨[f, L1], [L0]⟩ 1 := by
      have hst := sq_step (hm := hm) (cnf := cnf) (avail := avail) (D := D) (W := W)
        (.modPStepTrueOut (sqLo hm r) f fs) (fun _ _ => rfl)
        (by simp only [AC0ModPFregeStep.sequent, hprev_lo]
            exact (hbd (by simp) (by simp [L1]) (by simp [L0])).1)
        (by simp only [AC0ModPFregeStep.sequent, hprev_lo]
            exact (hbd (by simp) (by simp [L1]) (by simp [L0])).2)
      simpa [AC0ModPFregeStep.sequent, hprev_lo, L0, L1] using hst
    exact sq_struct (sq_andL 0 [L1, H1] [f] [L0] (Nat.zero_lt_succ 1)
      (sq_struct hL_step
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun ψ hψ => hψ)
        (hbd (by simp) (by simp [L1]) (by simp [L0])).1
        (hbd (by simp) (by simp [L1]) (by simp [L0])).2)
      (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [L0])).1
      (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [L0])).2)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hφ'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
      (fun ψ hψ => hψ)
      (hbd (by simp) (by simp [G1]) (by simp [L0])).1
      (hbd (by simp) (by simp [G1]) (by simp [L0])).2
  by_cases hmod : r.val % m = 0
  · rcases hdig.2 hmod with ⟨hL0_eq, hH0_eq, _⟩
    have h_f : SqDerives hm cnf avail D W ⟨[f, G1], [f, H0]⟩ 2 :=
      sq_struct (sq_ax f hb_ch.1 (by have := hb_ch.2.2.2.1; omega))
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
        (hbd (by simp) (by simp [G1]) (by simp [H0])).1
        (hbd (by simp) (by simp [G1]) (by simp [H0])).2
    have h_M : SqDerives hm cnf avail D W ⟨[f, G1], [Mmax, H0]⟩ 5 := by
      have hL_w : SqDerives hm cnf avail D W ⟨[f, G1], [L0, H0]⟩ 5 :=
        sq_struct hL_G1 (fun φ hφ => hφ)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
          (hbd (by simp) (by simp [G1]) (by simp [L0, H0])).1
          (hbd (by simp) (by simp [G1]) (by simp [L0, H0])).2
      simpa [L0, Mmax, rP, hL0_eq] using hL_w
    have h_C : SqDerives hm cnf avail D W ⟨[f, G1], [C, H0]⟩ 8 :=
      sq_andR2 h_f h_M
        (hbd (by simp) (by simp [G1]) (by simp [C, sqCarryHead, Mmax, H0])).1
        (hbd (by simp) (by simp [G1]) (by simp [C, sqCarryHead, Mmax, H0])).2
    have hH_step : SqDerives hm cnf avail D W ⟨[C, H1], [H0]⟩ 1 := by
      have hst := sq_step (hm := hm) (cnf := cnf) (avail := avail) (D := D) (W := W)
        (.modPStepTrueOut (sqHi hm r) C (sqCarryList hm fs)) (fun _ _ => rfl)
        (by
          have hseq : (AC0ModPFregeStep.modPStepTrueOut (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[C, H1], [H0]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, rP, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [C, H1]) (by simp [H0])).1)
        (by
          have hseq : (AC0ModPFregeStep.modPStepTrueOut (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[C, H1], [H0]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, rP, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [C, H1]) (by simp [H0])).2)
      have hseq : (AC0ModPFregeStep.modPStepTrueOut (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
          ⟨[C, H1], [H0]⟩ := by
        simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, rP, hH0_eq]
      rwa [hseq] at hst
    have hH_C : SqDerives hm cnf avail D W ⟨[C, f, G1], [H0]⟩ 4 :=
      sq_struct (sq_andL 1 [L1, H1] [C] [H0] (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
        (sq_struct hH_step
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
          (fun ψ hψ => hψ)
          (hbd (by simp) (by simp [H1, C]) (by simp [H0])).1
          (hbd (by simp) (by simp [H1, C]) (by simp [H0])).2)
        (hbd (by simp) (by simp [G1, trSqGate, L1, H1, C]) (by simp [H0])).1
        (hbd (by simp) (by simp [G1, trSqGate, L1, H1, C]) (by simp [H0])).2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun ψ hψ => hψ)
        (hbd (by simp) (by simp [C, G1]) (by simp [H0])).1
        (hbd (by simp) (by simp [C, G1]) (by simp [H0])).2
    have hH_G1 : SqDerives hm cnf avail D W ⟨[f, G1], [H0]⟩ 13 :=
      sq_cut h_C hH_C
        (hbd (by simp) (by simp [G1]) (by simp [H0])).1
        (hbd (by simp) (by simp [G1]) (by simp [H0])).2
    exact sq_mono_k (sq_andR2 hL_G1 hH_G1
      (hbd (by simp) (by simp [G1]) (by simp [G0, trSqGate, L0, H0])).1
      (hbd (by simp) (by simp [G1]) (by simp [G0, trSqGate, L0, H0])).2) (by omega)
  · rcases hdig.1 hmod with ⟨_, hH0_val, hL0_ne⟩
    have hH0_eq : sqHi hm rP = sqHi hm r := Fin.ext hH0_val
    have hH_step : SqDerives hm cnf avail D W ⟨[H1], [C, H0]⟩ 1 := by
      have hst := sq_step (hm := hm) (cnf := cnf) (avail := avail) (D := D) (W := W)
        (.modPStepFalseOut (sqHi hm r) C (sqCarryList hm fs)) (fun _ _ => rfl)
        (by
          have hseq : (AC0ModPFregeStep.modPStepFalseOut (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[H1], [C, H0]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [H1]) (by simp [C, H0])).1)
        (by
          have hseq : (AC0ModPFregeStep.modPStepFalseOut (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
              ⟨[H1], [C, H0]⟩ := by
            simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, hH0_eq]
          rw [hseq]; exact (hbd (by simp) (by simp [H1]) (by simp [C, H0])).2)
      have hseq : (AC0ModPFregeStep.modPStepFalseOut (sqHi hm r) C (sqCarryList hm fs)).sequent hm =
          ⟨[H1], [C, H0]⟩ := by
        simp only [AC0ModPFregeStep.sequent, H0, H1, C, sqCarryList, sqCarryHead, hH0_eq]
      rwa [hseq] at hst
    have hH_w : SqDerives hm cnf avail D W ⟨[f, G1], [C, H0]⟩ 3 :=
      sq_struct (sq_andL 1 [L1, H1] [] [C, H0] (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hH_step
        (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [C, H0])).1
        (hbd (by simp) (by simp [G1, trSqGate, L1, H1]) (by simp [C, H0])).2)
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun ψ hψ => hψ)
        (hbd (by simp) (by simp [G1]) (by simp [C, H0])).1
        (hbd (by simp) (by simp [G1]) (by simp [C, H0])).2
    have hL_w : SqDerives hm cnf avail D W ⟨[C, f, G1], [L0, H0]⟩ 5 :=
      sq_struct hL_G1
        (fun φ hφ => List.mem_cons_of_mem _ hφ)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
        (hbd (by simp) (by simp [C, G1]) (by simp [L0, H0])).1
        (hbd (by simp) (by simp [C, G1]) (by simp [L0, H0])).2
    have hU : SqDerives hm cnf avail D W ⟨[L0, Mmax], []⟩ 1 :=
      sq_step (.modPUnique (sqLo hm rP) (maxResidue hm) fs)
        (fun _ _ => by simp [AC0ModPFregeStep.isValid, rP, hL0_ne])
        (hbd (by simp) (by simp [L0, Mmax]) (by simp)).1
        (hbd (by simp) (by simp [L0, Mmax]) (by simp)).2
    have hU_C : SqDerives hm cnf avail D W ⟨[L0, C, f, G1], [H0]⟩ 4 :=
      sq_struct (sq_andL 1 [f, Mmax] [L0] [] (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
        (sq_struct hU
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (hbd (by simp) (by simp [Mmax, L0]) (by simp)).1
          (hbd (by simp) (by simp [Mmax, L0]) (by simp)).2)
        (hbd (by simp) (by simp [C, sqCarryHead, Mmax, L0]) (by simp)).1
        (hbd (by simp) (by simp [C, sqCarryHead, Mmax, L0]) (by simp)).2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (hbd (by simp) (by simp [L0, C, G1]) (by simp [H0])).1
        (hbd (by simp) (by simp [L0, C, G1]) (by simp [H0])).2
    have hC_bot : SqDerives hm cnf avail D W ⟨[C, f, G1], [H0]⟩ 10 :=
      sq_cut hL_w hU_C
        (hbd (by simp) (by simp [C, G1]) (by simp [H0])).1
        (hbd (by simp) (by simp [C, G1]) (by simp [H0])).2
    have hH_G1 : SqDerives hm cnf avail D W ⟨[f, G1], [H0]⟩ 14 :=
      sq_cut hH_w hC_bot
        (hbd (by simp) (by simp [G1]) (by simp [H0])).1
        (hbd (by simp) (by simp [G1]) (by simp [H0])).2
    exact sq_mono_k (sq_andR2 hL_G1 hH_G1
      (hbd (by simp) (by simp [G1]) (by simp [G0, trSqGate, L0, H0])).1
      (hbd (by simp) (by simp [G1]) (by simp [G0, trSqGate, L0, H0])).2) (by omega)

/-- Pair `(a, b) : Fin m × Fin m` encoded as `a + b * m : Fin (m * m)`. -/
private def sqPair {m : Nat} (a b : Fin m) : Fin (m * m) :=
  ⟨a.val + b.val * m, by
    have hb1 : b.val + 1 ≤ m := b.isLt
    have hm1 : (b.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m hb1
    rw [Nat.add_mul, Nat.one_mul] at hm1; omega⟩

private theorem sqLo_sqPair {m : Nat} (hm : 0 < m) (a b : Fin m) :
    sqLo hm (sqPair a b) = a := Fin.ext (by
  dsimp only [sqLo, sqPair]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt])

private theorem sqHi_sqPair {m : Nat} (hm : 0 < m) (a b : Fin m) :
    sqHi hm (sqPair a b) = b := Fin.ext (by
  dsimp only [sqHi, sqPair]; rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.isLt, Nat.zero_add])

/-- Helper: eliminate each residue `b ∈ bs` from `MOD_{m, a}(fs) ⊢ bs.map(MOD_b(carries)) ++ acc`
into `trSqGate` conjunctions (`≤ 10 * bs.length` steps when the premise is in `avail`). -/
private theorem sq_exhaust_row {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (fs : List (AC0ModPFormula m n)) (a : Fin m)
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D)
    (hW : (m * m + 6) * (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 + 16 ≤ W) :
    ∀ (bs : List (Fin m)) (acc : List (AC0ModPFormula m n))
      (avail : List (AC0ModPSequent m n)),
      (∀ φ ∈ acc, φ.depth ≤ D ∧ φ.size ≤ (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2) →
      acc.length + bs.length + 4 ≤ m * m + 6 →
      ⟨[.modPGate a fs], (bs.map fun b => .modPGate b (sqCarryList hm fs)) ++ acc⟩ ∈ avail →
      SqDerives hm cnf avail D W
        ⟨[.modPGate a fs], (bs.map fun b => trSqGate hm (sqPair a b) fs) ++ acc⟩
        (10 * bs.length)
  | [], acc, avail, _, _, hav => by simpa using sq_of_avail hav
  | b :: bs, acc, avail, hacc, hlen, hav => by
      set S := (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2
      have hW4 : 4 * S + 16 ≤ W := by
        have : 4 ≤ m * m + 6 := by omega
        have := Nat.mul_le_mul_right S this; omega
      have hrb := trSqGate_sub_bounds hm (sqPair a b) fs hD hW4
      set A := AC0ModPCircuit.modPGate a fs
      set B := AC0ModPCircuit.modPGate b (sqCarryList hm fs)
      set AB := trSqGate hm (sqPair a b) fs
      have hAd : A.depth ≤ D := by simpa [A, sqLo_sqPair hm a b] using hrb.1
      have hBd : B.depth ≤ D := by simpa [B, sqHi_sqPair hm a b] using hrb.2.1
      have hABd : AB.depth ≤ D := hrb.2.2.1
      have hAs : A.size ≤ S := by simpa [A, sqLo_sqPair hm a b] using hrb.2.2.2.1
      have hBs : B.size ≤ S := by simpa [B, sqHi_sqPair hm a b] using hrb.2.2.2.2.1
      have hABs : AB.size ≤ S := hrb.2.2.2.2.2
      have hAB_eq : AB = .bigAnd [A, B] := by
        dsimp only [AB, trSqGate, A, B]; rw [sqLo_sqPair hm a b, sqHi_sqPair hm a b]
      have hbs_bound : ∀ φ ∈ (bs.map fun c => AC0ModPCircuit.modPGate c (sqCarryList hm fs)),
          φ.depth ≤ D ∧ φ.size ≤ S := fun φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        have hrc := trSqGate_sub_bounds hm (sqPair a c) fs hD hW4
        exact ⟨by simpa [sqHi_sqPair hm a c] using hrc.2.1,
               by simpa [sqHi_sqPair hm a c] using hrc.2.2.2.2.1⟩
      have htr_bound : ∀ φ ∈ (bs.map fun c => trSqGate hm (sqPair a c) fs),
          φ.depth ≤ D ∧ φ.size ≤ S := fun φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        have hrc := trSqGate_sub_bounds hm (sqPair a c) fs hD hW4
        exact ⟨hrc.2.2.1, hrc.2.2.2.2.2⟩
      set Rtail := (bs.map fun c => AC0ModPCircuit.modPGate c (sqCarryList hm fs)) ++ acc
      have hRtail : ∀ φ ∈ Rtail, φ.depth ≤ D ∧ φ.size ≤ S := fun φ hφ => by
        rcases List.mem_append.mp hφ with h1 | h2
        · exact hbs_bound φ h1
        · exact hacc φ h2
      have hRtail_len : Rtail.length = bs.length + acc.length := by
        dsimp only [Rtail]; rw [List.length_append, List.length_map]
      have hlen' : acc.length + bs.length + 5 ≤ m * m + 6 := by
        rw [List.length_cons] at hlen; omega
      have hbd : ∀ {l r : List (AC0ModPFormula m n)},
          l.length + r.length ≤ m * m + 6 →
          (∀ φ ∈ l, φ.depth ≤ D ∧ φ.size ≤ S) →
          (∀ ψ ∈ r, ψ.depth ≤ D ∧ ψ.size ≤ S) →
          (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hcl hl hr =>
        ⟨sq_seq_depth_le l r (fun φ h => (hl φ h).1) (fun ψ h => (hr ψ h).1),
         sq_seq_size_le l r (fun φ h => (hl φ h).2) (fun ψ h => (hr ψ h).2)
           (by have := Nat.mul_le_mul_right S hcl; omega)⟩
      -- Derive [B, A] ⊢ [AB] in 5 steps
      have hAB_deriv : SqDerives hm cnf avail D W ⟨[B, A], [AB]⟩ 5 := by
        have h1 : SqDerives hm cnf avail D W ⟨[B, A], [A]⟩ 2 :=
          sq_struct (sq_ax A hAd (by omega))
            (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (fun ψ hψ => hψ)
            (hbd (by simp only [List.length_cons, List.length_nil]; omega)
              (by simp [hBd, hBs, hAd, hAs]) (by simp [hAd, hAs])).1
            (hbd (by simp only [List.length_cons, List.length_nil]; omega)
              (by simp [hBd, hBs, hAd, hAs]) (by simp [hAd, hAs])).2
        have h2 : SqDerives hm cnf avail D W ⟨[B, A], [B]⟩ 2 :=
          sq_struct (sq_ax B hBd (by omega))
            (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
            (fun ψ hψ => hψ)
            (hbd (by simp only [List.length_cons, List.length_nil]; omega)
              (by simp [hBd, hBs, hAd, hAs]) (by simp [hBd, hBs])).1
            (hbd (by simp only [List.length_cons, List.length_nil]; omega)
              (by simp [hBd, hBs, hAd, hAs]) (by simp [hBd, hBs])).2
        rw [hAB_eq]
        exact sq_andR2 h1 h2
          (hbd (by simp only [List.length_cons, List.length_nil]; omega) (by simp [hBd, hBs, hAd, hAs])
            (by rw [← hAB_eq]; simp [hABd, hABs])).1
          (hbd (by simp only [List.length_cons, List.length_nil]; omega) (by simp [hBd, hBs, hAd, hAs])
            (by rw [← hAB_eq]; simp [hABd, hABs])).2
      have h1_w : SqDerives hm cnf avail D W ⟨[A], B :: (Rtail ++ [AB])⟩ 1 :=
        sq_struct (sq_of_avail hav) (fun φ hφ => hφ)
          (fun ψ hψ => by
            dsimp only [List.map_cons, List.cons_append] at hψ
            rcases List.mem_cons.mp hψ with rfl | hψ'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hψ'))
          (hbd (by simp [hRtail_len]; omega) (by simp [hAd, hAs])
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact ⟨hBd, hBs⟩
              · rcases List.mem_append.mp h1 with h2 | h3
                · exact hRtail ψ h2
                · rw [List.mem_singleton.mp h3]; exact ⟨hABd, hABs⟩)).1
          (hbd (by simp [hRtail_len]; omega) (by simp [hAd, hAs])
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact ⟨hBd, hBs⟩
              · rcases List.mem_append.mp h1 with h2 | h3
                · exact hRtail ψ h2
                · rw [List.mem_singleton.mp h3]; exact ⟨hABd, hABs⟩)).2
      have h2_w : SqDerives hm cnf avail D W ⟨[B, A], Rtail ++ [AB]⟩ 6 :=
        sq_struct hAB_deriv (fun φ hφ => hφ)
          (fun ψ hψ => by
            rw [List.mem_singleton.mp hψ]; exact List.mem_append_right _ List.mem_cons_self)
          (hbd (by simp [hRtail_len]; omega) (by simp [hBd, hBs, hAd, hAs])
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h2 | h3
              · exact hRtail ψ h2
              · rw [List.mem_singleton.mp h3]; exact ⟨hABd, hABs⟩)).1
          (hbd (by simp [hRtail_len]; omega) (by simp [hBd, hBs, hAd, hAs])
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h2 | h3
              · exact hRtail ψ h2
              · rw [List.mem_singleton.mp h3]; exact ⟨hABd, hABs⟩)).2
      have hcut : SqDerives hm cnf avail D W ⟨[A], Rtail ++ [AB]⟩ 8 :=
        sq_cut h1_w h2_w
          (hbd (by simp [hRtail_len]; omega) (by simp [hAd, hAs])
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h2 | h3
              · exact hRtail ψ h2
              · rw [List.mem_singleton.mp h3]; exact ⟨hABd, hABs⟩)).1
          (hbd (by simp [hRtail_len]; omega) (by simp [hAd, hAs])
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h2 | h3
              · exact hRtail ψ h2
              · rw [List.mem_singleton.mp h3]; exact ⟨hABd, hABs⟩)).2
      have hrec := sq_exhaust_row hm cnf fs a hD hW bs (acc ++ [AB])
        (⟨[A], Rtail ++ [AB]⟩ :: avail)
        (fun φ hφ => by
          rcases List.mem_append.mp hφ with h1 | h2
          · exact hacc φ h1
          · rw [List.mem_singleton.mp h2]; exact ⟨hABd, hABs⟩)
        (by simp; omega)
        (by
          have heq : (bs.map fun c => AC0ModPCircuit.modPGate c (sqCarryList hm fs)) ++ (acc ++ [AB]) =
              Rtail ++ [AB] := by dsimp only [Rtail]; rw [List.append_assoc]
          rw [heq]; exact List.mem_cons_self)
      have hcomb := sq_bind hcut hrec
      have hfin : SqDerives hm cnf avail D W
          ⟨[A], ((b :: bs).map fun c => trSqGate hm (sqPair a c) fs) ++ acc⟩ (8 + 10 * bs.length + 1) :=
        sq_struct hcomb (fun φ hφ => hφ)
          (fun ψ hψ => by
            dsimp only [List.map_cons, List.cons_append]
            rcases List.mem_append.mp hψ with h1 | h2
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
            · rcases List.mem_append.mp h2 with h3 | h4
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ h3)
              · rw [List.mem_singleton.mp h4]; exact List.mem_cons_self)
          (hbd (by simp; omega) (by simp [hAd, hAs])
            (fun ψ hψ => by
              simp only [List.map_cons, List.cons_append] at hψ
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact ⟨hABd, hABs⟩
              · rcases List.mem_append.mp h1 with h2 | h3
                · exact htr_bound ψ h2
                · exact hacc ψ h3)).1
          (hbd (by simp; omega) (by simp [hAd, hAs])
            (fun ψ hψ => by
              simp only [List.map_cons, List.cons_append] at hψ
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact ⟨hABd, hABs⟩
              · rcases List.mem_append.mp h1 with h2 | h3
                · exact htr_bound ψ h2
                · exact hacc ψ h3)).2
      exact sq_mono_k hfin (by simp only [List.length_cons]; omega)

/-- Helper: cut every `a ∈ xs` out of `⊢ xs.map(MOD_a(fs)) ++ allG` using `sq_exhaust_row`. -/
private theorem sq_exhaust_cols {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D)
    (hW : (2 * m * m + 8) * (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 + 16 ≤ W) :
    ∀ (xs : List (Fin m)) (avail : List (AC0ModPSequent m n)),
      xs.length ≤ m →
      ⟨[], (xs.map fun a => .modPGate a fs) ++
        (List.finRange (m * m)).map fun r => trSqGate hm r fs⟩ ∈ avail →
      SqDerives hm cnf avail D W
        ⟨[], (List.finRange (m * m)).map fun r => trSqGate hm r fs⟩
        (xs.length * (10 * m + 5))
  | [], avail, _, hav => by
      simp only [List.length_nil, Nat.zero_mul]
      exact sq_of_avail (by simpa using hav)
  | a :: xs, avail, hlen, hav => by
      set S := (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2
      set allG := (List.finRange (m * m)).map fun r => trSqGate hm r fs
      have hallG_len : allG.length = m * m := by dsimp only [allG]; rw [List.length_map, List.length_finRange]
      have hW_row : (m * m + 6) * S + 16 ≤ W := by
        have h1 : 2 * m * m = m * m + m * m := by ring
        have h2 : m * m + 6 ≤ 2 * m * m + 8 := by omega
        have := Nat.mul_le_mul_right S h2; omega
      have hW4 : 4 * S + 16 ≤ W := by
        have : 4 ≤ 2 * m * m + 8 := by omega
        have := Nat.mul_le_mul_right S this; omega
      have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
      have h2mm : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
      have hallG_bd : ∀ φ ∈ allG, φ.depth ≤ D ∧ φ.size ≤ S := fun φ hφ => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hφ
        have hr := trSqGate_sub_bounds hm r fs hD hW4
        exact ⟨hr.2.2.1, hr.2.2.2.2.2⟩
      have hxs_bd : ∀ (l : List (Fin m)), ∀ φ ∈ (l.map fun c => AC0ModPCircuit.modPGate c fs),
          φ.depth ≤ D ∧ φ.size ≤ S := fun l φ hφ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
        have hc := trSqGate_sub_bounds hm (sqPair c ⟨0, hm⟩) fs hD hW4
        exact ⟨by simpa [sqLo_sqPair hm c ⟨0, hm⟩] using hc.1,
               by simpa [sqLo_sqPair hm c ⟨0, hm⟩] using hc.2.2.2.1⟩
      have hbd : ∀ {l r : List (AC0ModPFormula m n)},
          l.length + r.length ≤ 2 * m * m + 8 →
          (∀ φ ∈ l, φ.depth ≤ D ∧ φ.size ≤ S) →
          (∀ ψ ∈ r, ψ.depth ≤ D ∧ ψ.size ≤ S) →
          (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hcl hl hr =>
        ⟨sq_seq_depth_le l r (fun φ h => (hl φ h).1) (fun ψ h => (hr ψ h).1),
         sq_seq_size_le l r (fun φ h => (hl φ h).2) (fun ψ h => (hr ψ h).2)
           (by have := Nat.mul_le_mul_right S hcl; omega)⟩
      set A := AC0ModPCircuit.modPGate a fs
      have hAbd : A.depth ≤ D ∧ A.size ≤ S := hxs_bd [a] A List.mem_cons_self
      -- Step 1: derive [A] ⊢ (List.finRange m).map (MOD_b carries) in 2 steps
      have hex_c : SqDerives hm cnf avail D W
          ⟨[], (List.finRange m).map fun b => .modPGate b (sqCarryList hm fs)⟩ 1 :=
        sq_step (.modPExhaust (sqCarryList hm fs)) (fun _ _ => rfl)
          (hbd (by simp; omega) (by simp) (fun ψ hψ => by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hψ
            have hb := trSqGate_sub_bounds hm (sqPair a b) fs hD hW4
            exact ⟨by simpa [sqHi_sqPair hm a b] using hb.2.1,
                   by simpa [sqHi_sqPair hm a b] using hb.2.2.2.2.1⟩)).1
          (hbd (by simp; omega) (by simp) (fun ψ hψ => by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hψ
            have hb := trSqGate_sub_bounds hm (sqPair a b) fs hD hW4
            exact ⟨by simpa [sqHi_sqPair hm a b] using hb.2.1,
                   by simpa [sqHi_sqPair hm a b] using hb.2.2.2.2.1⟩)).2
      have hrow_in : SqDerives hm cnf avail D W
          ⟨[A], ((List.finRange m).map fun b => .modPGate b (sqCarryList hm fs)) ++ []⟩ 2 :=
        sq_struct hex_c (fun _ h => by cases h) (fun ψ hψ => by simpa using hψ)
          (hbd (by simp; omega) (by simp [hAbd.1, hAbd.2]) (fun ψ hψ => by
            rw [List.append_nil] at hψ
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hψ
            have hb := trSqGate_sub_bounds hm (sqPair a b) fs hD hW4
            exact ⟨by simpa [sqHi_sqPair hm a b] using hb.2.1,
                   by simpa [sqHi_sqPair hm a b] using hb.2.2.2.2.1⟩)).1
          (hbd (by simp; omega) (by simp [hAbd.1, hAbd.2]) (fun ψ hψ => by
            rw [List.append_nil] at hψ
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hψ
            have hb := trSqGate_sub_bounds hm (sqPair a b) fs hD hW4
            exact ⟨by simpa [sqHi_sqPair hm a b] using hb.2.1,
                   by simpa [sqHi_sqPair hm a b] using hb.2.2.2.2.1⟩)).2
      have hrow_out : SqDerives hm cnf avail D W
          ⟨[A], ((List.finRange m).map fun b => trSqGate hm (sqPair a b) fs) ++ []⟩ (2 + 10 * m) := by
        have hr := sq_bind hrow_in (sq_exhaust_row hm cnf fs a hD hW_row (List.finRange m) []
          _ (fun _ h => by cases h) (by simp; omega) List.mem_cons_self)
        simpa [List.length_finRange] using hr
      -- Weaken [A] ⊢ row_a to [A] ⊢ (xs.map (MOD_c fs)) ++ allG (1 step)
      have hrow_w : SqDerives hm cnf avail D W
          ⟨[A], (xs.map fun c => .modPGate c fs) ++ allG⟩ (2 + 10 * m + 1) :=
        sq_struct hrow_out (fun φ hφ => hφ)
          (fun ψ hψ => by
            rw [List.append_nil] at hψ
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hψ
            exact List.mem_append_right _ (List.mem_map.mpr ⟨sqPair a b, List.mem_finRange _, rfl⟩))
          (hbd (by simp [hallG_len]; rw [List.length_cons] at hlen; omega)
            (by simp [hAbd.1, hAbd.2])
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h1 | h2
              · exact hxs_bd xs ψ h1
              · exact hallG_bd ψ h2)).1
          (hbd (by simp [hallG_len]; rw [List.length_cons] at hlen; omega)
            (by simp [hAbd.1, hAbd.2])
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h1 | h2
              · exact hxs_bd xs ψ h1
              · exact hallG_bd ψ h2)).2
      -- Cut A against hav : [] ⊢ A :: ((xs.map (MOD_c fs)) ++ allG) (1 step)
      have hcut_a : SqDerives hm cnf avail D W
          ⟨[], (xs.map fun c => .modPGate c fs) ++ allG⟩ (0 + (2 + 10 * m + 1) + 1) :=
        sq_cut (sq_of_avail (by simpa [List.map_cons, List.cons_append] using hav)) hrow_w
          (hbd (by simp [hallG_len]; rw [List.length_cons] at hlen; omega) (by simp)
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h1 | h2
              · exact hxs_bd xs ψ h1
              · exact hallG_bd ψ h2)).1
          (hbd (by simp [hallG_len]; rw [List.length_cons] at hlen; omega) (by simp)
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h1 | h2
              · exact hxs_bd xs ψ h1
              · exact hallG_bd ψ h2)).2
      have hrec := sq_exhaust_cols hm cnf fs hD hW xs
        (⟨[], (xs.map fun c => .modPGate c fs) ++ allG⟩ :: avail)
        (by rw [List.length_cons] at hlen; omega) List.mem_cons_self
      have hcomb := sq_bind hcut_a hrec
      exact sq_mono_k hcomb (by simp [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

/-- Local `AC⁰[m]`-Frege derivation of `modPExhaust` for `trSqGate` (`≤ 10 * m * m + 5 * m + 4`). -/
private theorem sq_modPExhaust {m n D W : Nat} (hm : 0 < m) (cnf : CNF n)
    (avail : List (AC0ModPSequent m n)) (fs : List (AC0ModPFormula m n))
    (hD : 4 + AC0ModPCircuit.depth.listMaxDepth fs ≤ D)
    (hW : (2 * m * m + 8) * (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2 + 16 ≤ W) :
    SqDerives hm cnf avail D W
      ⟨[], (List.finRange (m * m)).map fun r => trSqGate hm r fs⟩
      (10 * m * m + 5 * m + 4) := by
  set S := (AC0ModPCircuit.size.listSumSize fs + 3) ^ 2
  set allG := (List.finRange (m * m)).map fun r => trSqGate hm r fs
  have hW4 : 4 * S + 16 ≤ W := by
    have : 4 ≤ 2 * m * m + 8 := by omega
    have := Nat.mul_le_mul_right S this; omega
  have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
  have h2mm : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
  have hxs_bd : ∀ φ ∈ ((List.finRange m).map fun c => AC0ModPCircuit.modPGate c fs),
      φ.depth ≤ D ∧ φ.size ≤ S := fun φ hφ => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    have hc := trSqGate_sub_bounds hm (sqPair c ⟨0, hm⟩) fs hD hW4
    exact ⟨by simpa [sqLo_sqPair hm c ⟨0, hm⟩] using hc.1,
           by simpa [sqLo_sqPair hm c ⟨0, hm⟩] using hc.2.2.2.1⟩
  have hallG_bd : ∀ φ ∈ allG, φ.depth ≤ D ∧ φ.size ≤ S := fun φ hφ => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hφ
    have hr := trSqGate_sub_bounds hm r fs hD hW4
    exact ⟨hr.2.2.1, hr.2.2.2.2.2⟩
  have hbd : ∀ {l r : List (AC0ModPFormula m n)},
      l.length + r.length ≤ 2 * m * m + 8 →
      (∀ φ ∈ l, φ.depth ≤ D ∧ φ.size ≤ S) →
      (∀ ψ ∈ r, ψ.depth ≤ D ∧ ψ.size ≤ S) →
      (AC0ModPSequent.mk l r).depth ≤ D ∧ (AC0ModPSequent.mk l r).size ≤ W := fun {l r} hcl hl hr =>
    ⟨sq_seq_depth_le l r (fun φ h => (hl φ h).1) (fun ψ h => (hr ψ h).1),
     sq_seq_size_le l r (fun φ h => (hl φ h).2) (fun ψ h => (hr ψ h).2)
       (by have := Nat.mul_le_mul_right S hcl; omega)⟩
  have hex_a : SqDerives hm cnf avail D W
      ⟨[], (List.finRange m).map fun a => .modPGate a fs⟩ 1 :=
    sq_step (.modPExhaust fs) (fun _ _ => rfl)
      (hbd (by simp; omega) (by simp) hxs_bd).1
      (hbd (by simp; omega) (by simp) hxs_bd).2
  have hstart : SqDerives hm cnf avail D W
      ⟨[], ((List.finRange m).map fun a => .modPGate a fs) ++ allG⟩ 2 :=
    sq_struct hex_a (fun _ h => by cases h) (fun ψ hψ => List.mem_append_left _ hψ)
      (hbd (by simp [allG]; omega) (by simp) (fun ψ hψ => by
        rcases List.mem_append.mp hψ with h1 | h2
        · exact hxs_bd ψ h1
        · exact hallG_bd ψ h2)).1
      (hbd (by simp [allG]; omega) (by simp) (fun ψ hψ => by
        rcases List.mem_append.mp hψ with h1 | h2
        · exact hxs_bd ψ h1
        · exact hallG_bd ψ h2)).2
  have hfin := sq_bind hstart (sq_exhaust_cols hm cnf fs hD hW (List.finRange m) _
    (by simp) List.mem_cons_self)
  refine sq_mono_k hfin ?_
  rw [List.length_finRange]; have : m * (10 * m + 5) = 10 * m * m + 5 * m := by ring
  omega

/-- Helper: compile a single `AC0ModPFregeStep (m * m) n` into `SqDerives` in `AC⁰[m]`-Frege. -/
private theorem sim_sq_step {m n d M : Nat} (hm : 0 < m) (cnf : CNF n)
    (prev : List (AC0ModPSequent (m * m) n)) (s : AC0ModPFregeStep (m * m) n)
    (hval : s.isValid (Nat.mul_pos hm hm) cnf prev = true)
    (hd : (s.sequent (Nat.mul_pos hm hm)).depth ≤ d)
    (hsz : (trSqSeq hm (s.sequent (Nat.mul_pos hm hm))).size ≤ M) :
    SqDerives hm cnf (prev.map (trSqSeq hm)) (4 * d + 4) ((2 * m * m + 8) * (M + 3) ^ 2 + 16)
      (trSqSeq hm (s.sequent (Nat.mul_pos hm hm))) (10 * m * m + 5 * m + 40) := by
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  set D := 4 * d + 4
  set W := (2 * m * m + 8) * (M + 3) ^ 2 + 16
  have hW_M : M ≤ W := by
    have hsq : (M + 3) ^ 2 = M * M + 6 * M + 9 := by ring
    have h1 : M ≤ (M + 3) ^ 2 := by omega
    have h2 : 1 ≤ 2 * m * m + 8 := by omega
    have h3 : (M + 3) ^ 2 ≤ (2 * m * m + 8) * (M + 3) ^ 2 := Nat.le_mul_of_pos_left _ h2
    dsimp only [W]; omega
  have hD_tr : (trSqSeq hm (s.sequent hmm)).depth ≤ D := by
    have := trSqSeq_depth_le hm (s.sequent hmm); omega
  have hW_tr : (trSqSeq hm (s.sequent hmm)).size ≤ W := Nat.le_trans hsz hW_M
  cases s with
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hval
      have hseq : trSqSeq hm ((AC0ModPFregeStep.hyp c).sequent hmm) =
          (AC0ModPFregeStep.hyp c).sequent hm := by
        simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula_clause hm c]
      rw [hseq]
      exact sq_mono_k (sq_step (.hyp c) (fun _ _ => decide_eq_true hc)
        (by rw [← hseq]; exact hD_tr) (by rw [← hseq]; exact hW_tr)) (by omega)
  | ax φ =>
      have hseq : trSqSeq hm ((AC0ModPFregeStep.ax φ).sequent hmm) =
          (AC0ModPFregeStep.ax (trSqFormula hm φ)).sequent hm := rfl
      rw [hseq]
      exact sq_mono_k (sq_step (.ax (trSqFormula hm φ)) (fun _ _ => rfl)
        (by rw [← hseq]; exact hD_tr) (by rw [← hseq]; exact hW_tr)) (by omega)
  | constFalseL =>
      have hseq : trSqSeq hm ((@AC0ModPFregeStep.constFalseL (m * m) n).sequent hmm) =
          (@AC0ModPFregeStep.constFalseL m n).sequent hm := rfl
      rw [hseq]
      exact sq_mono_k (sq_step .constFalseL (fun _ _ => rfl)
        (by rw [← hseq]; exact hD_tr) (by rw [← hseq]; exact hW_tr)) (by omega)
  | constTrueR =>
      have hseq : trSqSeq hm ((@AC0ModPFregeStep.constTrueR (m * m) n).sequent hmm) =
          (@AC0ModPFregeStep.constTrueR m n).sequent hm := rfl
      rw [hseq]
      exact sq_mono_k (sq_step .constTrueR (fun _ _ => rfl)
        (by rw [← hseq]; exact hD_tr) (by rw [← hseq]; exact hW_tr)) (by omega)
  | struct idx l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      cases hget : ac0ModPGet prev idx with
      | none => rw [hget] at hval; cases hval
      | some S0 =>
          rw [hget] at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hS0_mem : trSqSeq hm S0 ∈ prev.map (trSqSeq hm) :=
            List.mem_map.mpr ⟨S0, mem_iff_exists_get'.mpr ⟨idx, hget⟩, rfl⟩
          exact sq_mono_k (sq_struct (sq_of_avail hS0_mem)
            (fun φ hφ => by
              obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
              exact List.mem_map.mpr ⟨φ₀, hval.1 φ₀ hφ₀, rfl⟩)
            (fun ψ hψ => by
              obtain ⟨ψ₀, hψ₀, rfl⟩ := List.mem_map.mp hψ
              exact List.mem_map.mpr ⟨ψ₀, hval.2 ψ₀ hψ₀, rfl⟩)
            hD_tr hW_tr) (by omega)
  | cut i j φ l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      cases hi : ac0ModPGet prev i with
      | none => rw [hi] at hval; cases hval
      | some S1 =>
          cases hj : ac0ModPGet prev j with
          | none => rw [hi, hj] at hval; cases hval
          | some S2 =>
              rw [hi, hj] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              have hS1 : trSqSeq hm S1 = ⟨l.map (trSqFormula hm), trSqFormula hm φ :: r.map (trSqFormula hm)⟩ := by
                cases S1; dsimp only at hval; rcases hval with ⟨⟨⟨h1, _⟩, h3⟩, _⟩
                subst h1; subst h3; rfl
              have hS2 : trSqSeq hm S2 = ⟨trSqFormula hm φ :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ := by
                cases S2; dsimp only at hval; rcases hval with ⟨⟨⟨_, h2⟩, _⟩, h4⟩
                subst h2; subst h4; rfl
              have hm1 : ⟨l.map (trSqFormula hm), trSqFormula hm φ :: r.map (trSqFormula hm)⟩ ∈
                  prev.map (trSqSeq hm) := hS1 ▸ List.mem_map.mpr ⟨S1, mem_iff_exists_get'.mpr ⟨i, hi⟩, rfl⟩
              have hm2 : ⟨trSqFormula hm φ :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ ∈
                  prev.map (trSqSeq hm) := hS2 ▸ List.mem_map.mpr ⟨S2, mem_iff_exists_get'.mpr ⟨j, hj⟩, rfl⟩
              exact sq_mono_k (sq_cut (sq_of_avail hm1) (sq_of_avail hm2) hD_tr hW_tr) (by omega)
  | negL i φ l r =>
      have hi : ac0ModPGet prev i = some ⟨l, φ :: r⟩ := of_decide_eq_true hval
      have hm1 : (⟨l.map (trSqFormula hm), trSqFormula hm φ :: r.map (trSqFormula hm)⟩ :
          AC0ModPSequent m n) ∈ prev.map (trSqSeq hm) :=
        List.mem_map.mpr ⟨⟨l, φ :: r⟩, mem_iff_exists_get'.mpr ⟨i, hi⟩, rfl⟩
      intro pre _ ha
      obtain ⟨i', hi'⟩ := mem_iff_exists_get'.mp (ha _ hm1)
      refine ⟨[.negL i' (trSqFormula hm φ) (l.map (trSqFormula hm)) (r.map (trSqFormula hm))],
        by simp [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hi'], by simp only [List.length_singleton]; omega,
        fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hD_tr, hW_tr⟩,
        by simp [ac0ModPRun, AC0ModPFregeStep.sequent, trSqSeq, trSqFormula]⟩
  | negR i φ l r =>
      have hi : ac0ModPGet prev i = some ⟨φ :: l, r⟩ := of_decide_eq_true hval
      have hm1 : (⟨trSqFormula hm φ :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ :
          AC0ModPSequent m n) ∈ prev.map (trSqSeq hm) :=
        List.mem_map.mpr ⟨⟨φ :: l, r⟩, mem_iff_exists_get'.mpr ⟨i, hi⟩, rfl⟩
      intro pre _ ha
      obtain ⟨i', hi'⟩ := mem_iff_exists_get'.mp (ha _ hm1)
      refine ⟨[.negR i' (trSqFormula hm φ) (l.map (trSqFormula hm)) (r.map (trSqFormula hm))],
        by simp [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hi'], by simp only [List.length_singleton]; omega,
        fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hD_tr, hW_tr⟩,
        by simp [ac0ModPRun, AC0ModPFregeStep.sequent, trSqSeq, trSqFormula]⟩
  | andL i k fs l r =>
      simp only [AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hk : k < (fs.map (trSqFormula hm)).length := by rw [List.length_map]; exact hval.1
      have hgetD : (fs.map (trSqFormula hm)).getD k (.const true) =
          trSqFormula hm (fs.getD k (.const true)) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hval.1,
          List.getElem_map]; rfl
      have hm1 : (⟨(fs.map (trSqFormula hm)).getD k (.const true) :: l.map (trSqFormula hm),
          r.map (trSqFormula hm)⟩ : AC0ModPSequent m n) ∈ prev.map (trSqSeq hm) := by
        rw [hgetD]
        exact List.mem_map.mpr ⟨⟨fs.getD k (.const true) :: l, r⟩,
          mem_iff_exists_get'.mpr ⟨i, hval.2⟩, rfl⟩
      have hseq : trSqSeq hm ((AC0ModPFregeStep.andL i k fs l r).sequent hmm) =
          ⟨.bigAnd (fs.map (trSqFormula hm)) :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ := by
        simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
      rw [hseq]
      exact sq_mono_k (sq_andL k (fs.map (trSqFormula hm)) (l.map (trSqFormula hm))
        (r.map (trSqFormula hm)) hk (sq_of_avail hm1)
        (by rw [← hseq]; exact hD_tr) (by rw [← hseq]; exact hW_tr)) (by omega)
  | orR i k fs l r =>
      simp only [AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hk : k < (fs.map (trSqFormula hm)).length := by rw [List.length_map]; exact hval.1
      have hgetD : (fs.map (trSqFormula hm)).getD k (.const false) =
          trSqFormula hm (fs.getD k (.const false)) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hval.1,
          List.getElem_map]; rfl
      have hm1 : (⟨l.map (trSqFormula hm),
          (fs.map (trSqFormula hm)).getD k (.const false) :: r.map (trSqFormula hm)⟩ :
          AC0ModPSequent m n) ∈ prev.map (trSqSeq hm) := by
        rw [hgetD]
        exact List.mem_map.mpr ⟨⟨l, fs.getD k (.const false) :: r⟩,
          mem_iff_exists_get'.mpr ⟨i, hval.2⟩, rfl⟩
      intro pre _ ha
      obtain ⟨i', hi'⟩ := mem_iff_exists_get'.mp (ha _ hm1)
      have hseq : trSqSeq hm ((AC0ModPFregeStep.orR i k fs l r).sequent hmm) =
          ⟨l.map (trSqFormula hm), .bigOr (fs.map (trSqFormula hm)) :: r.map (trSqFormula hm)⟩ := by
        simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
      have hD' : (AC0ModPSequent.mk (l.map (trSqFormula hm))
          (.bigOr (fs.map (trSqFormula hm)) :: r.map (trSqFormula hm))).depth ≤ D := hseq ▸ hD_tr
      have hW' : (AC0ModPSequent.mk (l.map (trSqFormula hm))
          (.bigOr (fs.map (trSqFormula hm)) :: r.map (trSqFormula hm))).size ≤ W := hseq ▸ hW_tr
      refine ⟨[.orR i' k (fs.map (trSqFormula hm)) (l.map (trSqFormula hm)) (r.map (trSqFormula hm))],
        by simp only [ac0ModPStepsValid, AC0ModPFregeStep.isValid, Bool.and_true,
             Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk, hi'⟩,
        by simp only [List.length_singleton]; omega,
        fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hD', hW'⟩,
        by rw [hseq]; simp [ac0ModPRun, AC0ModPFregeStep.sequent]⟩
  | andR ks fs l r =>
      simp only [AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      intro pre _ ha
      have hex_ks : ∀ (ls : List (Nat × AC0ModPFormula (m * m) n)),
          (∀ p ∈ ls, ac0ModPGet prev p.1 = some ⟨l, p.2 :: r⟩) →
          ∃ ks' : List Nat, ks'.length = ls.length ∧
            ∀ q ∈ ks'.zip (ls.map fun p => trSqFormula hm p.2),
              ac0ModPGet pre q.1 = some ⟨l.map (trSqFormula hm), q.2 :: r.map (trSqFormula hm)⟩ := by
        intro ls; induction ls with
        | nil => intro _; exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons p ps ih =>
            intro hp
            have hp0 := hp p List.mem_cons_self
            have hm0 : (⟨l.map (trSqFormula hm), trSqFormula hm p.2 :: r.map (trSqFormula hm)⟩ :
                AC0ModPSequent m n) ∈ prev.map (trSqSeq hm) :=
              List.mem_map.mpr ⟨⟨l, p.2 :: r⟩, mem_iff_exists_get'.mpr ⟨p.1, hp0⟩, rfl⟩
            obtain ⟨k', hk'⟩ := mem_iff_exists_get'.mp (ha _ hm0)
            obtain ⟨ks', hlen', hzip'⟩ := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
            refine ⟨k' :: ks', by simp [hlen'], fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hk'
            · exact hzip' q hq'
      obtain ⟨ks', hlen', hzip'⟩ := hex_ks (ks.zip fs) hval.2
      have hmap_zip : (ks.zip fs).map (fun p => trSqFormula hm p.2) = fs.map (trSqFormula hm) := by
        have h1 : (ks.zip fs).map Prod.snd = fs := List.map_snd_zip (le_of_eq hval.1.symm)
        calc (ks.zip fs).map (fun p => trSqFormula hm p.2)
              = ((ks.zip fs).map Prod.snd).map (trSqFormula hm) := by rw [List.map_map]; rfl
          _ = fs.map (trSqFormula hm) := by rw [h1]
      rw [hmap_zip] at hzip'
      have hlen_eq : ks'.length = (fs.map (trSqFormula hm)).length := by
        rw [hlen', List.length_zip, hval.1, Nat.min_self, List.length_map]
      have hseq : trSqSeq hm ((AC0ModPFregeStep.andR ks fs l r).sequent hmm) =
          ⟨l.map (trSqFormula hm), .bigAnd (fs.map (trSqFormula hm)) :: r.map (trSqFormula hm)⟩ := by
        simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
      have hD' : (AC0ModPSequent.mk (l.map (trSqFormula hm))
          (.bigAnd (fs.map (trSqFormula hm)) :: r.map (trSqFormula hm))).depth ≤ D := hseq ▸ hD_tr
      have hW' : (AC0ModPSequent.mk (l.map (trSqFormula hm))
          (.bigAnd (fs.map (trSqFormula hm)) :: r.map (trSqFormula hm))).size ≤ W := hseq ▸ hW_tr
      refine ⟨[.andR ks' (fs.map (trSqFormula hm)) (l.map (trSqFormula hm)) (r.map (trSqFormula hm))],
        ?_, by simp only [List.length_singleton]; omega,
        fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hD', hW'⟩,
        by rw [hseq]; simp [ac0ModPRun, AC0ModPFregeStep.sequent]⟩
      simp only [ac0ModPStepsValid, AC0ModPFregeStep.isValid, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true]
      exact ⟨hlen_eq, fun q hq => hzip' q hq⟩
  | orL ks fs l r =>
      simp only [AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      intro pre _ ha
      have hex_ks : ∀ (ls : List (Nat × AC0ModPFormula (m * m) n)),
          (∀ p ∈ ls, ac0ModPGet prev p.1 = some ⟨p.2 :: l, r⟩) →
          ∃ ks' : List Nat, ks'.length = ls.length ∧
            ∀ q ∈ ks'.zip (ls.map fun p => trSqFormula hm p.2),
              ac0ModPGet pre q.1 = some ⟨q.2 :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ := by
        intro ls; induction ls with
        | nil => intro _; exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons p ps ih =>
            intro hp
            have hp0 := hp p List.mem_cons_self
            have hm0 : (⟨trSqFormula hm p.2 :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ :
                AC0ModPSequent m n) ∈ prev.map (trSqSeq hm) :=
              List.mem_map.mpr ⟨⟨p.2 :: l, r⟩, mem_iff_exists_get'.mpr ⟨p.1, hp0⟩, rfl⟩
            obtain ⟨k', hk'⟩ := mem_iff_exists_get'.mp (ha _ hm0)
            obtain ⟨ks', hlen', hzip'⟩ := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
            refine ⟨k' :: ks', by simp [hlen'], fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hk'
            · exact hzip' q hq'
      obtain ⟨ks', hlen', hzip'⟩ := hex_ks (ks.zip fs) hval.2
      have hmap_zip : (ks.zip fs).map (fun p => trSqFormula hm p.2) = fs.map (trSqFormula hm) := by
        have h1 : (ks.zip fs).map Prod.snd = fs := List.map_snd_zip (le_of_eq hval.1.symm)
        calc (ks.zip fs).map (fun p => trSqFormula hm p.2)
              = ((ks.zip fs).map Prod.snd).map (trSqFormula hm) := by rw [List.map_map]; rfl
          _ = fs.map (trSqFormula hm) := by rw [h1]
      rw [hmap_zip] at hzip'
      have hlen_eq : ks'.length = (fs.map (trSqFormula hm)).length := by
        rw [hlen', List.length_zip, hval.1, Nat.min_self, List.length_map]
      have hseq : trSqSeq hm ((AC0ModPFregeStep.orL ks fs l r).sequent hmm) =
          ⟨.bigOr (fs.map (trSqFormula hm)) :: l.map (trSqFormula hm), r.map (trSqFormula hm)⟩ := by
        simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
      have hD' : (AC0ModPSequent.mk (.bigOr (fs.map (trSqFormula hm)) :: l.map (trSqFormula hm))
          (r.map (trSqFormula hm))).depth ≤ D := hseq ▸ hD_tr
      have hW' : (AC0ModPSequent.mk (.bigOr (fs.map (trSqFormula hm)) :: l.map (trSqFormula hm))
          (r.map (trSqFormula hm))).size ≤ W := hseq ▸ hW_tr
      refine ⟨[.orL ks' (fs.map (trSqFormula hm)) (l.map (trSqFormula hm)) (r.map (trSqFormula hm))],
        ?_, by simp only [List.length_singleton]; omega,
        fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hD', hW'⟩,
        by rw [hseq]; simp [ac0ModPRun, AC0ModPFregeStep.sequent]⟩
      simp only [ac0ModPStepsValid, AC0ModPFregeStep.isValid, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true]
      exact ⟨hlen_eq, fun q hq => hzip' q hq⟩
  | modPEmptyTrue =>
      have hseq : trSqSeq hm ((@AC0ModPFregeStep.modPEmptyTrue (m * m) n).sequent hmm) =
          ⟨[], [trSqGate hm ⟨0, hmm⟩ []]⟩ := rfl
      have hW32 : 32 ≤ W := by
        have h1 : 8 ≤ 2 * m * m + 8 := Nat.le_add_left 8 _
        have h2 : 9 ≤ (M + 3) ^ 2 := by nlinarith
        have h3 : 72 ≤ (2 * m * m + 8) * (M + 3) ^ 2 := Nat.mul_le_mul h1 h2
        dsimp only [W]; omega
      rw [hseq]
      exact sq_mono_k (sq_modPEmptyTrue hm cnf _ (by omega) hW32) (by omega)
  | modPEmptyFalse r =>
      have hr : r.val ≠ 0 := of_decide_eq_true hval
      have hseq : trSqSeq hm ((@AC0ModPFregeStep.modPEmptyFalse (m * m) n r).sequent hmm) =
          ⟨[trSqGate hm r []], []⟩ := rfl
      have hW32 : 32 ≤ W := by
        have h1 : 8 ≤ 2 * m * m + 8 := Nat.le_add_left 8 _
        have h2 : 9 ≤ (M + 3) ^ 2 := by nlinarith
        have h3 : 72 ≤ (2 * m * m + 8) * (M + 3) ^ 2 := Nat.mul_le_mul h1 h2
        dsimp only [W]; omega
      rw [hseq]
      exact sq_mono_k (sq_modPEmptyFalse hm cnf _ r hr (by omega) hW32) (by omega)
  | modPStepTrueIn r f fs | modPStepTrueOut r f fs | modPStepFalseIn r f fs | modPStepFalseOut r f fs =>
      have hD_f : 4 + AC0ModPCircuit.depth.listMaxDepth (trSqFormula hm f :: fs.map (trSqFormula hm)) ≤ D := by
        have h1 : AC0ModPCircuit.depth.listMaxDepth (trSqFormula hm f :: fs.map (trSqFormula hm)) ≤
            4 * AC0ModPCircuit.depth.listMaxDepth (f :: fs) := by
          simpa [trSqFormulaList_eq_map] using trSqFormula_maxDepth_le hm (f :: fs)
        have h2 : 1 + AC0ModPCircuit.depth.listMaxDepth (f :: fs) ≤ d := by
          first
          | (have hle := mem_le_listMaxDepth (l := [AC0ModPCircuit.modPGate r (f :: fs)]) List.mem_cons_self
             dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth] at hd hle; omega)
          | (have hle := mem_le_listMaxDepth (l := [f, AC0ModPCircuit.modPGate r (f :: fs)])
               (List.mem_cons_of_mem _ List.mem_cons_self)
             dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth] at hd hle; omega)
        omega
      have hS_f : AC0ModPCircuit.size.listSumSize (trSqFormula hm f :: fs.map (trSqFormula hm)) ≤ M := by
        simp only [trSqSeq, AC0ModPFregeStep.sequent, List.map_cons, List.map_nil, trSqFormula,
          trSqFormulaList_eq_map, AC0ModPSequent.size, trSqGate, AC0ModPCircuit.size,
          AC0ModPCircuit.size.listSumSize] at hsz
        dsimp only [AC0ModPCircuit.size.listSumSize]; omega
      have hW_f : 6 * (AC0ModPCircuit.size.listSumSize (trSqFormula hm f :: fs.map (trSqFormula hm)) + 3) ^ 2 +
          16 ≤ W := by
        have hp := Nat.pow_le_pow_left (Nat.add_le_add_right hS_f 3) 2
        have := Nat.mul_le_mul (show 6 ≤ 2 * m * m + 8 by omega) hp; dsimp only [W]; omega
      first
      | (have hseq : trSqSeq hm ((AC0ModPFregeStep.modPStepTrueIn r f fs).sequent hmm) =
            ⟨[trSqFormula hm f, trSqGate hm (prevMod hmm r) (fs.map (trSqFormula hm))],
              [trSqGate hm r (trSqFormula hm f :: fs.map (trSqFormula hm))]⟩ := by
          simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
         rw [hseq]; exact sq_mono_k (sq_modPStepTrueIn hm cnf _ r _ _ hD_f hW_f) (by omega))
      | (have hseq : trSqSeq hm ((AC0ModPFregeStep.modPStepTrueOut r f fs).sequent hmm) =
            ⟨[trSqFormula hm f, trSqGate hm r (trSqFormula hm f :: fs.map (trSqFormula hm))],
              [trSqGate hm (prevMod hmm r) (fs.map (trSqFormula hm))]⟩ := by
          simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
         rw [hseq]; exact sq_mono_k (sq_modPStepTrueOut hm cnf _ r _ _ hD_f hW_f) (by omega))
      | (have hseq : trSqSeq hm ((AC0ModPFregeStep.modPStepFalseIn r f fs).sequent hmm) =
            ⟨[trSqGate hm r (fs.map (trSqFormula hm))],
              [trSqFormula hm f, trSqGate hm r (trSqFormula hm f :: fs.map (trSqFormula hm))]⟩ := by
          simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
         rw [hseq]; exact sq_mono_k (sq_modPStepFalseIn hm cnf _ r _ _ hD_f hW_f) (by omega))
      | (have hseq : trSqSeq hm ((AC0ModPFregeStep.modPStepFalseOut r f fs).sequent hmm) =
            ⟨[trSqGate hm r (trSqFormula hm f :: fs.map (trSqFormula hm))],
              [trSqFormula hm f, trSqGate hm r (fs.map (trSqFormula hm))]⟩ := by
          simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map]
         rw [hseq]; exact sq_mono_k (sq_modPStepFalseOut hm cnf _ r _ _ hD_f hW_f) (by omega))
  | modPUnique r₁ r₂ fs =>
      have hne : r₁ ≠ r₂ := of_decide_eq_true hval
      set fs' := fs.map (trSqFormula hm)
      have hd_in : 4 + AC0ModPCircuit.depth.listMaxDepth fs' ≤ D := by
        have h1 : AC0ModPCircuit.depth.listMaxDepth fs' ≤ 4 * AC0ModPCircuit.depth.listMaxDepth fs := by
          simpa [trSqFormulaList_eq_map, fs'] using trSqFormula_maxDepth_le hm fs
        have h2 : 1 + AC0ModPCircuit.depth.listMaxDepth fs ≤ d := by
          have hmL : AC0ModPCircuit.modPGate r₁ fs ∈
              ((AC0ModPFregeStep.modPUnique r₁ r₂ fs).sequent hmm).lhs := List.mem_cons_self
          have hle := mem_le_listMaxDepth hmL
          dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth] at hd hle; omega
        omega
      have hS_in : AC0ModPCircuit.size.listSumSize fs' ≤ M := by
        simp only [trSqSeq, AC0ModPFregeStep.sequent, List.map_cons, List.map_nil, trSqFormula,
          trSqFormulaList_eq_map, AC0ModPSequent.size, trSqGate, AC0ModPCircuit.size,
          AC0ModPCircuit.size.listSumSize] at hsz
        dsimp only [fs']; omega
      have hW_in : 4 * (AC0ModPCircuit.size.listSumSize fs' + 3) ^ 2 + 16 ≤ W := by
        have hp := Nat.pow_le_pow_left (Nat.add_le_add_right hS_in 3) 2
        have hm1 : 4 ≤ 2 * m * m + 8 := by omega
        have := Nat.mul_le_mul hm1 hp; dsimp only [W]; omega
      have hseq : trSqSeq hm ((AC0ModPFregeStep.modPUnique r₁ r₂ fs).sequent hmm) =
          ⟨[trSqGate hm r₁ fs', trSqGate hm r₂ fs'], []⟩ := by
        simp [trSqSeq, AC0ModPFregeStep.sequent, trSqFormula, trSqFormulaList_eq_map, fs']
      rw [hseq]
      exact sq_mono_k (sq_modPUnique hm cnf _ r₁ r₂ hne fs' hd_in hW_in) (by omega)
  | modPExhaust fs =>
      set fs' := fs.map (trSqFormula hm)
      have hd_in : 4 + AC0ModPCircuit.depth.listMaxDepth fs' ≤ D := by
        have h1 : AC0ModPCircuit.depth.listMaxDepth fs' ≤ 4 * AC0ModPCircuit.depth.listMaxDepth fs := by
          simpa [trSqFormulaList_eq_map, fs'] using trSqFormula_maxDepth_le hm fs
        have h2 : 1 + AC0ModPCircuit.depth.listMaxDepth fs ≤ d := by
          have hmem : AC0ModPCircuit.modPGate ⟨0, hmm⟩ fs ∈
              (List.finRange (m * m)).map fun r => AC0ModPCircuit.modPGate r fs :=
            List.mem_map.mpr ⟨⟨0, hmm⟩, List.mem_finRange _, rfl⟩
          have hle := mem_le_listMaxDepth hmem
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth] at hd hle
          omega
        omega
      have hS_in : AC0ModPCircuit.size.listSumSize fs' ≤ M := by
        have hmem : trSqGate hm ⟨0, hmm⟩ fs' ∈
            ((List.finRange (m * m)).map fun r => AC0ModPCircuit.modPGate r fs).map (trSqFormula hm) := by
          refine List.mem_map.mpr ⟨.modPGate ⟨0, hmm⟩ fs,
            List.mem_map.mpr ⟨⟨0, hmm⟩, List.mem_finRange _, rfl⟩, ?_⟩
          simp [trSqFormula, trSqFormulaList_eq_map, fs']
        have hle_sum : ∀ (l : List (AC0ModPFormula m n)) (x : AC0ModPFormula m n),
            x ∈ l → x.size ≤ AC0ModPCircuit.size.listSumSize l := by
          intro l x hx; induction l with
          | nil => cases hx
          | cons a as iha =>
              dsimp only [AC0ModPCircuit.size.listSumSize]
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · have := iha hx'; omega
        have h1 := hle_sum _ _ hmem
        dsimp only [trSqSeq, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          trSqGate, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize] at hsz h1
        omega
      have hW_in : (2 * m * m + 8) * (AC0ModPCircuit.size.listSumSize fs' + 3) ^ 2 + 16 ≤ W :=
        Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hS_in 3) 2)) 16
      have hseq : trSqSeq hm ((AC0ModPFregeStep.modPExhaust fs).sequent hmm) =
          ⟨[], (List.finRange (m * m)).map fun r => trSqGate hm r fs'⟩ := by
        dsimp only [trSqSeq, AC0ModPFregeStep.sequent]
        rw [List.map_nil, List.map_map]
        congr 1; refine List.map_congr_left fun r _ => ?_
        simp [Function.comp_apply, trSqFormula, trSqFormulaList_eq_map, fs']
      rw [hseq]
      exact sq_mono_k (sq_modPExhaust hm cnf _ fs' hd_in hW_in) (by omega)

/-- Multi-step compilation of a full `AC⁰[m²]`-Frege trace into `AC⁰[m]`-Frege. -/
private theorem sim_sq_trace {m n d M : Nat} (hm : 0 < m) (cnf : CNF n) :
    ∀ (ss : List (AC0ModPFregeStep (m * m) n)) (prev : List (AC0ModPSequent (m * m) n)),
      ac0ModPStepsValid (Nat.mul_pos hm hm) cnf prev ss = true →
      (∀ s ∈ ss, (s.sequent (Nat.mul_pos hm hm)).depth ≤ d ∧
        (trSqSeq hm (s.sequent (Nat.mul_pos hm hm))).size ≤ M) →
      ∀ pre : List (AC0ModPSequent m n),
        (∀ S ∈ pre, S.depth ≤ 4 * d + 4) →
        (∀ S ∈ prev.map (trSqSeq hm), S ∈ pre) →
        ∃ ext : List (AC0ModPFregeStep m n),
          ac0ModPStepsValid hm cnf pre ext = true ∧
          ext.length ≤ ss.length * (10 * m * m + 5 * m + 40) ∧
          (∀ s ∈ ext, (s.sequent hm).depth ≤ 4 * d + 4 ∧
            (s.sequent hm).size ≤ (2 * m * m + 8) * (M + 3) ^ 2 + 16) ∧
          ∀ T ∈ ss.map (fun s => trSqSeq hm (s.sequent (Nat.mul_pos hm hm))),
            T ∈ ac0ModPRun hm pre ext
  | [], _, _, _, pre, _, _ =>
      ⟨[], rfl, by simp, (fun _ h => by cases h), fun _ h => by cases h⟩
  | s :: ss, prev, hval, hds, pre, hpreD, hav => by
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
      have hs := hds s List.mem_cons_self
      have h1 := sim_sq_step hm cnf prev s hval.1 hs.1 hs.2
      obtain ⟨e1, hv1, hl1, hs1, hm1⟩ := h1 pre hpreD hav
      have hpre1D : ∀ S ∈ ac0ModPRun hm pre e1, S.depth ≤ 4 * d + 4 := fun S hS => by
        rw [ac0ModPRun_eq_append_map'] at hS
        rcases List.mem_append.mp hS with hL | hR
        · exact hpreD S hL
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hR; exact (hs1 t ht).1
      have hav1 : ∀ S ∈ (prev ++ [s.sequent (Nat.mul_pos hm hm)]).map (trSqSeq hm),
          S ∈ ac0ModPRun hm pre e1 := fun S hS => by
        rw [List.map_append, List.map_singleton] at hS
        rcases List.mem_append.mp hS with hL | hR
        · rw [ac0ModPRun_eq_append_map']; exact List.mem_append_left _ (hav S hL)
        · rw [List.mem_singleton.mp hR]; exact hm1
      obtain ⟨e2, hv2, hl2, hs2, hm2⟩ := sim_sq_trace hm cnf ss
        (prev ++ [s.sequent (Nat.mul_pos hm hm)]) hval.2
        (fun t ht => hds t (List.mem_cons_of_mem _ ht))
        (ac0ModPRun hm pre e1) hpre1D hav1
      refine ⟨e1 ++ e2, by rw [ac0ModPStepsValid_append', hv1, hv2]; rfl, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hs1 t h
        · exact hs2 t h
      · intro T hT
        rw [ac0ModPRun_append]
        rcases List.mem_cons.mp hT with rfl | hT'
        · rw [ac0ModPRun_eq_append_map']; exact List.mem_append_left _ hm1
        · exact hm2 T hT'

/-- Convert a `SqDerives` proof of `⟨[], []⟩` into an `AC0ModPFregeRefutation`. -/
private theorem sqDerives_toRefutation {m n D W k : Nat} {hm : 0 < m} {cnf : CNF n}
    (h : SqDerives hm cnf [] D W ⟨[], []⟩ k) (hW1 : 1 ≤ W) :
    ∃ π : AC0ModPFregeRefutation m hm cnf D, π.symbolSize ≤ (k + 1) * W + 1 := by
  obtain ⟨ext, hv, hl, hs, hmem⟩ := h [] (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨idx, hidx⟩ := mem_iff_exists_get'.mp hmem
  let steps := ext ++ [.struct idx [] []]
  have hval_all : ac0ModPStepsValid hm cnf [] steps = true := by
    rw [ac0ModPStepsValid_append', hv]
    simp [ac0ModPStepsValid, AC0ModPFregeStep.isValid, hidx]
  have hdep_all : (ac0ModPRun hm [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ D := by
    have haux : ∀ (l : List (AC0ModPSequent m n)) (acc : Nat),
        acc ≤ D → (∀ S ∈ l, S.depth ≤ D) → l.foldl (fun a S => max a S.depth) acc ≤ D := by
      intro l; induction l with
      | nil => intro acc hacc _; exact hacc
      | cons S Ss ih =>
          intro acc hacc hall
          exact ih (max acc S.depth) (max_le hacc (hall S List.mem_cons_self))
            (fun T hT => hall T (List.mem_cons_of_mem _ hT))
    refine haux _ 0 (Nat.zero_le D) fun S hS => ?_
    rw [ac0ModPRun_eq_append_map', List.nil_append] at hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
    rcases List.mem_append.mp ht with h1 | h2
    · exact (hs t h1).1
    · rw [List.mem_singleton.mp h2]
      simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
  have hlast : (ac0ModPRun hm [] steps).getD (steps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [ac0ModPRun_eq_append_map', List.nil_append]
    have hlen : steps.length = ext.length + 1 := by dsimp only [steps]; simp
    rw [List.getD_eq_getElem?_getD, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by rw [List.length_map, hlen]; omega),
      Option.getD_some, List.getElem_map]
    simp [steps, AC0ModPFregeStep.sequent]
  let π : AC0ModPFregeRefutation m hm cnf D :=
    { steps := steps
      valid := hval_all
      nonempty := by dsimp only [steps]; simp
      last_eq := hlast
      depth_le := hdep_all }
  refine ⟨π, ?_⟩
  have hsum : ∀ (l : List (AC0ModPSequent m n)) (acc : Nat),
      (∀ S ∈ l, S.size ≤ W) → l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * W := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons S Ss ih =>
        intro acc hall
        have h1 := ih (acc + S.size) fun T hT => hall T (List.mem_cons_of_mem _ hT)
        have h2 := hall S List.mem_cons_self
        simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  have hallW : ∀ S ∈ ac0ModPRun hm [] steps, S.size ≤ W := fun S hS => by
    rw [ac0ModPRun_eq_append_map', List.nil_append] at hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
    rcases List.mem_append.mp ht with h1 | h2
    · exact (hs t h1).2
    · rw [List.mem_singleton.mp h2]
      dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
      exact hW1
  have hsym := hsum (ac0ModPRun hm [] steps) 0 hallW
  rw [Nat.zero_add, ac0ModPRun_length, List.length_nil, Nat.zero_add] at hsym
  have hsteps_le : steps.length ≤ k + 1 := by dsimp only [steps]; simp; omega
  dsimp only [AC0ModPFregeDerivation.symbolSize, π]
  exact Nat.add_le_add_right (Nat.le_trans hsym (Nat.mul_le_mul_right W hsteps_le)) 1

/-- Sequent size bound for `trSqSeq hm`: `(trSqSeq hm S).size ≤ (6 * S.size) ^ (2 ^ S.depth) + 1`. -/
private theorem trSqSeq_size_le {m n : Nat} (hm : 0 < m) (S : AC0ModPSequent (m * m) n) :
    (trSqSeq hm S).size ≤ (6 * S.size) ^ (2 ^ S.depth) + 1 := by
  dsimp only [trSqSeq, AC0ModPSequent.size, AC0ModPSequent.depth]
  rw [← trSqFormulaList_eq_map, ← trSqFormulaList_eq_map]
  have hL := trSqFormula_sumSize_le hm S.lhs
  have hR := trSqFormula_sumSize_le hm S.rhs
  set D := max (AC0ModPCircuit.depth.listMaxDepth S.lhs) (AC0ModPCircuit.depth.listMaxDepth S.rhs)
  have hK : 1 ≤ 2 ^ D := Nat.pow_pos (by decide : 0 < 2)
  have hpL : (6 * AC0ModPCircuit.size.listSumSize S.lhs) ^
      (2 ^ AC0ModPCircuit.depth.listMaxDepth S.lhs) ≤
      (6 * AC0ModPCircuit.size.listSumSize S.lhs) ^ (2 ^ D) := by
    cases h0 : AC0ModPCircuit.size.listSumSize S.lhs with
    | zero => simp [Nat.zero_pow (Nat.pow_pos (by decide : 0 < 2))]
    | succ s =>
        exact Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_left _ _))
  have hpR : (6 * AC0ModPCircuit.size.listSumSize S.rhs) ^
      (2 ^ AC0ModPCircuit.depth.listMaxDepth S.rhs) ≤
      (6 * AC0ModPCircuit.size.listSumSize S.rhs) ^ (2 ^ D) := by
    cases h0 : AC0ModPCircuit.size.listSumSize S.rhs with
    | zero => simp [Nat.zero_pow (Nat.pow_pos (by decide : 0 < 2))]
    | succ s =>
        exact Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_right _ _))
  have hadd := add_pow_le_sum_pow
    (a := 6 * AC0ModPCircuit.size.listSumSize S.lhs)
    (b := 6 * AC0ModPCircuit.size.listSumSize S.rhs) hK
  have hle : 6 * AC0ModPCircuit.size.listSumSize S.lhs + 6 * AC0ModPCircuit.size.listSumSize S.rhs ≤
      6 * (AC0ModPCircuit.size.listSumSize S.lhs + AC0ModPCircuit.size.listSumSize S.rhs + 1) := by
    omega
  have hp := Nat.pow_le_pow_left hle (2 ^ D)
  omega

/-- **Squaring `p`-Simulation (`ac0ModM_p_simulates_sq`):**
for every modulus `m ≥ 1` and depth `d`, `AC⁰[m]`-Frege at depth `4 * d + 4` polynomially
`p`-simulates `AC⁰[m²]`-Frege at depth `d` unconditionally. -/
theorem ac0ModM_p_simulates_sq (m d : Nat) (hm : 0 < m) :
    PSimulates (ac0ModPFregeSystem m (4 * d + 4) hm)
      (ac0ModPFregeSystem (m * m) d (Nat.mul_pos hm hm)) := by
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  let B := 10 * m * m + 5 * m + 40
  let E := 2 * 2 ^ d + 1
  let C := (B + 1) * ((2 * m * m + 8) * (6 ^ (2 ^ d) + 4) ^ 2 + 16) + 2
  refine ⟨C, E, fun {n cnf} (π : AC0ModPFregeRefutation (m * m) hmm cnf d) => ?_⟩
  let M := (6 * π.symbolSize) ^ (2 ^ d) + 1
  have hfold_max : ∀ (l : List (AC0ModPSequent (m * m) n)) (init : Nat) (x : AC0ModPSequent (m * m) n),
      x ∈ l → x.depth ≤ l.foldl (fun acc y => max acc y.depth) init := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons a l ih =>
        intro init x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hge : ∀ (ys : List (AC0ModPSequent (m * m) n)) (acc : Nat),
              acc ≤ ys.foldl (fun b y => max b y.depth) acc := by
            intro ys; induction ys with
            | nil => intro acc; exact Nat.le_refl acc
            | cons y ys ihy => intro acc; exact Nat.le_trans (Nat.le_max_left acc y.depth) (ihy _)
          exact Nat.le_trans (Nat.le_max_right init x.depth) (hge l _)
        · exact ih (max init a.depth) x hx'
  have hfold_sum : ∀ (l : List (AC0ModPSequent (m * m) n)) (init : Nat) (x : AC0ModPSequent (m * m) n),
      x ∈ l → x.size ≤ l.foldl (fun acc y => acc + y.size) init := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons a l ih =>
        intro init x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hge : ∀ (ys : List (AC0ModPSequent (m * m) n)) (acc : Nat),
              acc ≤ ys.foldl (fun b y => b + y.size) acc := by
            intro ys; induction ys with
            | nil => intro acc; exact Nat.le_refl acc
            | cons y ys ihy => intro acc; exact Nat.le_trans (Nat.le_add_right acc y.size) (ihy _)
          exact Nat.le_trans (Nat.le_add_left x.size init) (hge l _)
        · exact ih (init + a.size) x hx'
  have hlen_sum : ∀ (l : List (AC0ModPSequent (m * m) n)) (init : Nat),
      init + l.length ≤ l.foldl (fun acc y => acc + y.size) init := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a l ih =>
        intro init; simp only [List.foldl_cons, List.length_cons]
        have ha : 1 ≤ a.size := by dsimp only [AC0ModPSequent.size]; omega
        have := ih (init + a.size); omega
  have hds : ∀ s ∈ π.steps,
      (s.sequent hmm).depth ≤ d ∧ (trSqSeq hm (s.sequent hmm)).size ≤ M := by
    intro s hs
    have hmem : s.sequent hmm ∈ ac0ModPRun hmm [] π.steps := by
      rw [ac0ModPRun_eq_append_map', List.nil_append]; exact List.mem_map_of_mem hs
    have hd_s : (s.sequent hmm).depth ≤ d := Nat.le_trans (hfold_max _ 0 _ hmem) π.depth_le
    have hsz_s : (s.sequent hmm).size ≤ π.symbolSize := by
      have := hfold_sum _ 0 _ hmem; dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
    have h1 := trSqSeq_size_le hm (s.sequent hmm)
    have h2 : (6 * (s.sequent hmm).size) ^ (2 ^ (s.sequent hmm).depth) ≤ (6 * π.symbolSize) ^ (2 ^ d) := by
      calc (6 * (s.sequent hmm).size) ^ (2 ^ (s.sequent hmm).depth)
            ≤ (6 * π.symbolSize) ^ (2 ^ (s.sequent hmm).depth) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 hsz_s) _
        _ ≤ (6 * π.symbolSize) ^ (2 ^ d) :=
              Nat.pow_le_pow_right (by dsimp only [AC0ModPFregeDerivation.symbolSize]; omega)
                (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd_s)
    exact ⟨hd_s, by dsimp only [M]; omega⟩
  have htr := sim_sq_trace hm cnf π.steps [] π.valid hds
  have hnil_mem : (⟨[], []⟩ : AC0ModPSequent m n) ∈
      π.steps.map (fun s => trSqSeq hm (s.sequent hmm)) := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ac0ModPRun hmm [] π.steps).length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hlast : (⟨[], []⟩ : AC0ModPSequent (m * m) n) ∈ ac0ModPRun hmm [] π.steps := by
      have h := π.last_eq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
      have hm' := List.getElem_mem hlt; rwa [h] at hm'
    rw [ac0ModPRun_eq_append_map', List.nil_append] at hlast
    obtain ⟨s, hs_mem, hs_eq⟩ := List.mem_map.mp hlast
    exact List.mem_map.mpr ⟨s, hs_mem, by rw [hs_eq]; rfl⟩
  have href : SqDerives hm cnf [] (4 * d + 4) ((2 * m * m + 8) * (M + 3) ^ 2 + 16)
      ⟨[], []⟩ (π.steps.length * B) := fun pre hpre _ => by
    obtain ⟨ext, hv, hl, hs, hm'⟩ := htr pre hpre (fun _ h => by cases h)
    exact ⟨ext, hv, hl, hs, hm' _ hnil_mem⟩
  obtain ⟨π', hπ'⟩ := sqDerives_toRefutation href (by omega)
  refine ⟨π', ?_⟩
  have hlen_le : π.steps.length ≤ π.symbolSize := by
    have h1 := hlen_sum (ac0ModPRun hmm [] π.steps) 0
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at h1
    dsimp only [AC0ModPFregeDerivation.symbolSize]; omega
  set Z := π.symbolSize + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hK1 : 1 ≤ 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
  have hZpow : 1 ≤ Z ^ (2 ^ d) := Nat.pow_pos hZ1
  have hM_le : M + 3 ≤ (6 ^ (2 ^ d) + 4) * Z ^ (2 ^ d) := by
    have h1 : (6 * π.symbolSize) ^ (2 ^ d) ≤ 6 ^ (2 ^ d) * Z ^ (2 ^ d) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by dsimp only [Z]; omega) _
    have h2 : 4 ≤ 4 * Z ^ (2 ^ d) := Nat.le_mul_of_pos_right 4 hZpow
    rw [Nat.add_mul]; dsimp only [M]; omega
  have hW_le : (2 * m * m + 8) * (M + 3) ^ 2 + 16 ≤
      ((2 * m * m + 8) * (6 ^ (2 ^ d) + 4) ^ 2 + 16) * Z ^ (2 * 2 ^ d) := by
    have hsq : (M + 3) ^ 2 ≤ (6 ^ (2 ^ d) + 4) ^ 2 * Z ^ (2 * 2 ^ d) := by
      calc (M + 3) ^ 2
            ≤ ((6 ^ (2 ^ d) + 4) * Z ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left hM_le 2
        _ = (6 ^ (2 ^ d) + 4) ^ 2 * (Z ^ (2 ^ d)) ^ 2 := Nat.mul_pow _ _ 2
        _ = (6 ^ (2 ^ d) + 4) ^ 2 * Z ^ (2 * 2 ^ d) := by rw [← pow_mul, Nat.mul_comm (2 ^ d) 2]
    have hZ2 : 1 ≤ Z ^ (2 * 2 ^ d) := Nat.pow_pos hZ1
    have h16 : 16 ≤ 16 * Z ^ (2 * 2 ^ d) := Nat.le_mul_of_pos_right 16 hZ2
    have hmul_le : (2 * m * m + 8) * (M + 3) ^ 2 ≤
        (2 * m * m + 8) * (6 ^ (2 ^ d) + 4) ^ 2 * Z ^ (2 * 2 ^ d) := by
      calc (2 * m * m + 8) * (M + 3) ^ 2
            ≤ (2 * m * m + 8) * ((6 ^ (2 ^ d) + 4) ^ 2 * Z ^ (2 * 2 ^ d)) :=
              Nat.mul_le_mul_left _ hsq
        _ = (2 * m * m + 8) * (6 ^ (2 ^ d) + 4) ^ 2 * Z ^ (2 * 2 ^ d) := (Nat.mul_assoc _ _ _).symm
    conv_rhs => rw [Nat.add_mul]
    exact Nat.add_le_add hmul_le h16
  have hsteps_Z : π.steps.length * B + 1 ≤ (B + 1) * Z := by
    have h1 : π.steps.length * B ≤ B * Z := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left B (by dsimp only [Z]; omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hprod := Nat.mul_le_mul hsteps_Z hW_le
  have hZmul : Z * Z ^ (2 * 2 ^ d) = Z ^ E := by
    dsimp only [E]; rw [pow_succ']
  set A := (2 * m * m + 8) * (6 ^ (2 ^ d) + 4) ^ 2 + 16
  have hrew : (B + 1) * Z * (A * Z ^ (2 * 2 ^ d)) = (B + 1) * A * Z ^ E := by
    rw [← hZmul]
    calc (B + 1) * Z * (A * Z ^ (2 * 2 ^ d))
          = (B + 1) * (Z * (A * Z ^ (2 * 2 ^ d))) := Nat.mul_assoc _ _ _
      _ = (B + 1) * ((Z * A) * Z ^ (2 * 2 ^ d)) := by rw [← Nat.mul_assoc Z A]
      _ = (B + 1) * ((A * Z) * Z ^ (2 * 2 ^ d)) := by rw [Nat.mul_comm Z A]
      _ = (B + 1) * (A * (Z * Z ^ (2 * 2 ^ d))) := by rw [Nat.mul_assoc A Z]
      _ = (B + 1) * A * (Z * Z ^ (2 * 2 ^ d)) := (Nat.mul_assoc _ _ _).symm
  rw [hrew] at hprod
  have hZE : 1 ≤ Z ^ E := Nat.pow_pos hZ1
  have hC_eq : C = (B + 1) * A + 2 := rfl
  have hfin : (π.steps.length * B + 1) * ((2 * m * m + 8) * (M + 3) ^ 2 + 16) + 1 ≤ C * Z ^ E := by
    conv_rhs => rw [hC_eq, Nat.add_mul]
    have h2Z : 1 ≤ 2 * Z ^ E := by omega
    exact Nat.add_le_add hprod h2Z
  exact Nat.le_trans hπ' hfin

/-- Congruence of `ac0ModPFregeSystem` under equality of moduli. -/
private theorem ac0ModPFregeSystem_congr {m₁ m₂ d : Nat} (h : m₁ = m₂)
    (h1 : 0 < m₁) (h2 : 0 < m₂) :
    ac0ModPFregeSystem m₁ d h1 = ac0ModPFregeSystem m₂ d h2 := by
  subst h; rfl

/-- Depth schedule `sqDepth t d` for `t` iterations of squaring `d ↦ 4 * d + 4`. -/
def sqDepth : Nat → Nat → Nat
  | 0, d => d
  | t + 1, d => sqDepth t (4 * d + 4)

/-- Reflexivity of `PSimulates`. -/
theorem psimulates_refl (S : CNFProofSystem) : PSimulates S S :=
  ⟨1, 1, fun π => ⟨π, by simp; omega⟩⟩

/-- **Iterated-Squaring `p`-Simulation (`ac0ModM_p_simulates_pow2`):**
for every `m ≥ 1`, `t : Nat`, and depth `d`, `AC⁰[m]`-Frege at depth `sqDepth t d` polynomially
`p`-simulates `AC⁰[m^(2^t)]`-Frege at depth `d`. -/
theorem ac0ModM_p_simulates_pow2 (m : Nat) (hm : 0 < m) :
    ∀ (t d : Nat),
      PSimulates (ac0ModPFregeSystem m (sqDepth t d) hm)
        (ac0ModPFregeSystem (m ^ (2 ^ t)) d (Nat.pow_pos hm))
  | 0, d => by
      dsimp only [sqDepth]
      rw [ac0ModPFregeSystem_congr (by simp : m ^ (2 ^ 0) = m) (Nat.pow_pos hm) hm]
      exact psimulates_refl _
  | t + 1, d => by
      dsimp only [sqDepth]
      have hpow_eq : m ^ (2 ^ (t + 1)) = m ^ (2 ^ t) * m ^ (2 ^ t) := by
        rw [pow_succ, Nat.mul_two, pow_add]
      have hstep := ac0ModM_p_simulates_sq (m ^ (2 ^ t)) d (Nat.pow_pos hm)
      have hih := ac0ModM_p_simulates_pow2 m hm t (4 * d + 4)
      have htrans := psimulates_trans hih hstep
      rw [ac0ModPFregeSystem_congr hpow_eq (Nat.pow_pos hm)
        (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos hm))]
      exact htrans

/-- **Arbitrary-Exponent Power Collapse (`ac0ModM_p_simulates_pow`):**
for every `m ≥ 1`, `k ≥ 1`, and depth `d`, `AC⁰[m]`-Frege at depth `sqDepth k (2 * d)`
polynomially `p`-simulates `AC⁰[m^k]`-Frege at depth `d`. -/
theorem ac0ModM_p_simulates_pow (m k d : Nat) (hm : 0 < m) (_hk : 1 ≤ k) :
    PSimulates (ac0ModPFregeSystem m (sqDepth k (2 * d)) hm)
      (ac0ModPFregeSystem (m ^ k) d (Nat.pow_pos hm)) := by
  have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hdvd : m ^ k ∣ m ^ (2 ^ k) := Nat.pow_dvd_pow m hle
  have hdiv := ac0ModM_p_simulates_divisor d (Nat.pow_pos hm) (Nat.pow_pos hm) hdvd
  exact psimulates_trans (ac0ModM_p_simulates_pow2 m hm k (2 * d)) hdiv

/-- **Prime-Power Proof-System Equivalence (`ac0ModPk_p_equiv_ac0ModP`):**
for every `m ≥ 1` (in particular every prime `p`), every `k ≥ 1`, and every depth `d`,
`AC⁰[m^k]-Frege` and `AC⁰[m]-Frege` polynomially `p`-simulate each other at constant depth. -/
theorem ac0ModPk_p_equiv_ac0ModP (m k d : Nat) (hm : 0 < m) (hk : 1 ≤ k) :
    PSimulates (ac0ModPFregeSystem m (sqDepth k (2 * d)) hm)
      (ac0ModPFregeSystem (m ^ k) d (Nat.pow_pos hm)) ∧
    PSimulates (ac0ModPFregeSystem (m ^ k) (2 * d) (Nat.pow_pos hm))
      (ac0ModPFregeSystem m d hm) :=
  ⟨ac0ModM_p_simulates_pow m k d hm hk,
   ac0ModM_p_simulates_divisor d hm (Nat.pow_pos hm) (dvd_pow_self m (by omega))⟩

/-- **Squarefree-Radical Proof-System Equivalence (`ac0ModM_p_equiv_ac0ModRad`):**
for every `m ≥ 1` and every depth `d`, `AC⁰[m]-Frege` and `AC⁰[sqfreeRad m]-Frege` polynomially
`p`-simulate each other at constant depth (`AC⁰[m] ≡_p AC⁰[rad(m)]`). -/
theorem ac0ModM_p_equiv_ac0ModRad (m d : Nat) (hm : 0 < m) :
    PSimulates (ac0ModPFregeSystem (sqfreeRad m) (sqDepth (Nat.log 2 m + 1) (4 * d)) (sqfreeRad_pos m))
      (ac0ModPFregeSystem m d hm) ∧
    PSimulates (ac0ModPFregeSystem m (2 * d) hm)
      (ac0ModPFregeSystem (sqfreeRad m) d (sqfreeRad_pos m)) := by
  have hrad_pos := sqfreeRad_pos m
  have hdvd_pow := dvd_sqfreeRad_pow hm
  have h1 := ac0ModM_p_simulates_divisor d hm (Nat.pow_pos hrad_pos) hdvd_pow
  have h2 := ac0ModM_p_simulates_pow (sqfreeRad m) (Nat.log 2 m + 1) (2 * d) hrad_pos (by omega)
  have hmul : 2 * (2 * d) = 4 * d := by ring
  rw [hmul] at h2
  exact ⟨psimulates_trans h2 h1, ac0ModM_p_simulates_divisor d hrad_pos hm (sqfreeRad_dvd hm)⟩

/-- **Prime-Power Counting Principle Reduction (`count_pk_reduces_to_count_p`):**
for every prime `p`, exponent `k ≥ 1`, and `UniformCountSpec (p ^ k)` `S` with vertex degrees `≤ Δ`
and `¬ (p ^ k ∣ S.numV)` (even when `p ∣ S.numV`!), `countCNF S` admits a constant-depth
`AC⁰[p]`-Frege refutation of polynomial size in `S.numV`, `S.numE`, and `Δ`. -/
theorem count_pk_reduces_to_count_p (p k : Nat) [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ C e : Nat, ∀ {Δ : Nat} (S : UniformCountSpec (p ^ k)),
      (∀ v : Fin S.numV, (S.inc v).length ≤ Δ) →
      ¬ (p ^ k ∣ S.numV) →
      ∃ π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos (countCNF S) (sqDepth k 2),
        π.symbolSize ≤
          C * (S.numV * (500 * (p ^ k) * (p ^ k) * (Δ + 12) ^ 3) +
            6000 * (p ^ k) ^ 3 * (p ^ k * S.numE + S.numV * Δ + S.numV + p ^ k + 12) ^ 4 +
            cnfSize (countCNF S) + S.numE + 2) ^ e := by
  have hp : p.Prime := Fact.out
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  obtain ⟨C, e, hsim⟩ := ac0ModM_p_simulates_pow p k 1 hp.pos hk
  refine ⟨C, e, fun {Δ} S hdeg hndiv => ?_⟩
  obtain ⟨πpk, hπpk⟩ := countCNF_ac0ModPFrege_poly_refutation (p := p ^ k) (m := p ^ k) (d := 1)
    hpk2 (Nat.le_refl 1) (dvd_refl _) S hdeg hndiv
  obtain ⟨πp, hπp⟩ := hsim πpk
  refine ⟨πp, Nat.le_trans hπp (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ?_ e))⟩
  dsimp only [ac0ModPFregeSystem] at hπp ⊢
  omega

/-- **Composite-Modulus CRT Counting Decomposition (`count_composite_crt_equiv_primes`):**
for every composite modulus `m ≥ 2` and `UniformCountSpec m` `S`:
1. `¬ (m ∣ S.numV)` holds iff some prime factor `p ∈ m.primeFactors` satisfies
   `¬ (p ^ (m.factorization p) ∣ S.numV)`;
2. Whenever `¬ (m ∣ S.numV)` and vertex degrees are `≤ Δ`, there exists a single prime factor
   `p ∈ m.primeFactors` such that `AC⁰[p]`-Frege (and hence `AC⁰[sqfreeRad m]`-Frege) refutes
   `countCNF S` in constant depth (`sqDepth (m.factorization p) 2`, resp. `2 * sqDepth ...`). -/
theorem count_composite_crt_equiv_primes {m : Nat} (hm : 2 ≤ m) :
    (∀ N : Nat, ¬ (m ∣ N) ↔ ∃ p ∈ m.primeFactors, ¬ (p ^ (m.factorization p) ∣ N)) ∧
    (∀ {Δ : Nat} (S : UniformCountSpec m),
      (∀ v : Fin S.numV, (S.inc v).length ≤ Δ) →
      ¬ (m ∣ S.numV) →
      ∃ (p : Nat) (hp : p ∈ m.primeFactors),
        Nonempty (AC0ModPFregeRefutation p (Nat.prime_of_mem_primeFactors hp).pos
          (countCNF S) (sqDepth (m.factorization p) 2)) ∧
        Nonempty (AC0ModPFregeRefutation (sqfreeRad m) (sqfreeRad_pos m)
          (countCNF S) (2 * sqDepth (m.factorization p) 2))) := by
  have hm0 : 0 < m := by omega
  have hiff : ∀ N : Nat, ¬ (m ∣ N) ↔ ∃ p ∈ m.primeFactors, ¬ (p ^ (m.factorization p) ∣ N) := by
    intro N
    have h0 := mod_eq_iff_forall_prime_pow hm0 N 0
    simp only [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero] at h0
    rw [h0]; push Not; rfl
  refine ⟨hiff, fun {Δ} S hdeg hndiv => ?_⟩
  obtain ⟨p, hp_mem, hp_ndiv⟩ := (hiff S.numV).mp hndiv
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hfac_pos : 1 ≤ m.factorization p := by
    have hne : m.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp_mem
    omega
  have hpe2 : 2 ≤ p ^ (m.factorization p) := by
    calc 2 ≤ p := hp_prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m.factorization p) := Nat.pow_le_pow_right hp_prime.pos hfac_pos
  have hpe_dvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  obtain ⟨πpe, _⟩ := countCNF_ac0ModPFrege_poly_refutation (p := p ^ (m.factorization p)) (m := m)
    (d := 1) hpe2 (Nat.le_refl 1) hpe_dvd S hdeg hp_ndiv
  obtain ⟨_, _, hsim1⟩ := ac0ModM_p_simulates_pow p (m.factorization p) 1 hp_prime.pos hfac_pos
  obtain ⟨πp, _⟩ := hsim1 πpe
  obtain ⟨_, _, hsim2⟩ := ac0ModM_p_simulates_divisor (sqDepth (m.factorization p) 2)
    hp_prime.pos (sqfreeRad_pos m) (dvd_sqfreeRad_of_mem_primeFactors hp_mem)
  obtain ⟨πrad, _⟩ := hsim2 πp
  exact ⟨p, hp_mem, ⟨πp⟩, ⟨πrad⟩⟩

/-! ## Section 4: Bounded-Arithmetic `Σ^B_0[m]` Squaring, Prime-Power, & Radical Translations -/

/-- Semantic-preserving squaring translation `Σ^B_0[m²] → Σ^B_0[m]`: replaces each
`modP_zero x b φ` (mod `m * m`) using fresh variables `x', j > max(b, x, φ')` by
`modP_zero x' b φ'_{x'} ∧ modP_zero x' b (φ'_{x'} ∧ #{j < b | x' < j ∧ φ'_j} ≡ m - 1 (mod m))`. -/
def sigmaB0ModSqToMod (m : Nat) : SigmaB0ModPForm (m * m) → SigmaB0ModPForm m
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .mem t X => .mem t X
  | .const b => .const b
  | .neg φ => .neg (sigmaB0ModSqToMod m φ)
  | .and φ ψ => .and (sigmaB0ModSqToMod m φ) (sigmaB0ModSqToMod m ψ)
  | .or φ ψ => .or (sigmaB0ModSqToMod m φ) (sigmaB0ModSqToMod m ψ)
  | .bAll x b φ => .bAll x b (sigmaB0ModSqToMod m φ)
  | .bEx x b φ => .bEx x b (sigmaB0ModSqToMod m φ)
  | .modP_zero x b φ =>
      let φ' := sigmaB0ModSqToMod m φ
      let x' := max b.maxVar (max x φ'.maxVar) + 1
      let j := x' + 1
      let φx := φ'.substNum x (.var x')
      let φj := φ'.substNum x (.var j)
      let carry := .and φx (modP_res m (m - 1) j b (.and (.lt (.var x') (.var j)) φj))
      .and (.modP_zero x' b φx) (.modP_zero x' b carry)

/-- Helper: updating a variable strictly above `t.maxVar` does not change `NumTerm.eval`. -/
private theorem numTerm_eval_update_above (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (z v : Nat) (hz : t.maxVar < z) :
    t.eval (updateEnv ρ z v) σ = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  have h1 := NumTerm.evalLen_mapVar id ρ (updateEnv ρ z v) (fun X => (σ X).length) t (fun y hy => by
    have hne : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hne])
  have hid : ∀ u : NumTerm, u.mapVar id = u := by
    intro u; induction u with
    | zero | one | var _ | len _ => rfl
    | add a b iha ihb => dsimp only [NumTerm.mapVar]; rw [iha, ihb]
    | mul a b iha ihb => dsimp only [NumTerm.mapVar]; rw [iha, ihb]
  rw [hid] at h1; exact h1

/-- Helper: updating a variable strictly above `φ.maxVar` does not change `satSigmaB0ModP`. -/
private theorem satSigmaB0ModP_update_above' {p : Nat} (σ : Nat → Word) (φ : SigmaB0ModPForm p)
    (ρ : Nat → Nat) (z v : Nat) (hz : φ.maxVar < z) :
    satSigmaB0ModP (updateEnv ρ z v) σ φ = satSigmaB0ModP ρ σ φ :=
  satSigmaB0ModP_congr_env σ φ (updateEnv ρ z v) ρ fun _ hy =>
    updateEnv_ne ρ v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz))

/-- Suffix count equality: `#{v < B | i < v ∧ P v}` equals `countTrue` of `((List.range B).map P).drop (i + 1)`. -/
private theorem countP_range_gt_eq_drop (P : Nat → Bool) (B : Nat) :
    ∀ i : Nat,
      (List.range B).countP (fun v => decide (i < v) && P v) =
        countTrue (((List.range B).map P).drop (i + 1)) := by
  induction B with
  | zero => intro i; simp [countTrue]
  | succ B ih =>
      intro i
      rw [List.range_succ, List.countP_append, List.countP_singleton, List.map_append,
        List.map_singleton]
      have hlen : ((List.range B).map P).length = B := by rw [List.length_map, List.length_range]
      by_cases hi : i < B
      · have hdrop : (((List.range B).map P) ++ [P B]).drop (i + 1) =
            ((List.range B).map P).drop (i + 1) ++ [P B] :=
          List.drop_append_of_le_length (by omega)
        rw [hdrop, ih i]
        dsimp only [countTrue]
        rw [List.countP_append, List.countP_singleton, decide_eq_true hi, Bool.true_and]; rfl
      · have hdrop : (((List.range B).map P) ++ [P B]).drop (i + 1) = [] := by
          rw [List.drop_eq_nil_iff, List.length_append, List.length_singleton, hlen]; omega
        have hgt0 : (List.range B).countP (fun v => decide (i < v) && P v) = 0 := by
          refine List.countP_eq_zero.mpr fun v hv => ?_
          have hv' : v < B := List.mem_range.mp hv
          rw [decide_eq_false (by omega), Bool.false_and]; decide
        rw [hdrop, hgt0, decide_eq_false hi, Bool.false_and]
        simp [countTrue]

/-- Exact carry-count identity over `List.range B`. -/
private theorem countP_range_carry_eq_div {m : Nat} (hm : 0 < m) (P : Nat → Bool) (B : Nat) :
    (List.range B).countP (fun i =>
      P i && decide (((List.range B).countP fun v => decide (i < v) && P v) % m = m - 1)) =
      (List.range B).countP P / m := by
  have haux : ∀ (l : List Bool),
      (List.range l.length).countP (fun i =>
        l.getD i false && decide (countTrue (l.drop (i + 1)) % m = m - 1)) =
      countTrue (carryBools m l) := by
    intro l; induction l with
    | nil => simp [carryBools, countTrue]
    | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
        have htail : (List.range bs.length).countP
            ((fun i => (b :: bs).getD i false &&
                decide (countTrue ((b :: bs).drop (i + 1)) % m = m - 1)) ∘ Nat.succ) =
            (List.range bs.length).countP
              (fun i => bs.getD i false && decide (countTrue (bs.drop (i + 1)) % m = m - 1)) :=
          List.countP_congr fun i _ => by rfl
        rw [htail, ih]
        dsimp only [carryBools, countTrue]
        rw [List.countP_cons]; simp only [id]; rfl
  have h1 := haux ((List.range B).map P)
  rw [List.length_map, List.length_range, countTrue_carryBools_eq_div hm] at h1
  have hcnt : countTrue ((List.range B).map P) = (List.range B).countP P := by
    dsimp only [countTrue]; rw [List.countP_map]; rfl
  rw [hcnt] at h1; rw [← h1]
  refine List.countP_congr fun i hi => ?_
  have hi' : i < B := List.mem_range.mp hi
  have hget : ((List.range B).map P).getD i false = P i := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hi'),
      Option.getD_some, List.getElem_map, List.getElem_range]
  rw [hget, countP_range_gt_eq_drop P B i]

/-- **Exact Semantic Preservation of `Σ^B_0[m²] → Σ^B_0[m]` (`satSigmaB0ModP_sqToMod`):**
for every `m > 0` and every `φ : SigmaB0ModPForm (m * m)`, `sigmaB0ModSqToMod m φ` has the exact
same truth value as `φ` under every two-sorted assignment `(ρ, σ)`. -/
theorem satSigmaB0ModP_sqToMod {m : Nat} (hm : 0 < m) (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm (m * m)) (ρ : Nat → Nat),
      satSigmaB0ModP ρ σ (sigmaB0ModSqToMod m φ) = satSigmaB0ModP ρ σ φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [sigmaB0ModSqToMod, satSigmaB0ModP]; rw [satSigmaB0ModP_sqToMod hm σ φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [sigmaB0ModSqToMod, satSigmaB0ModP]
      rw [satSigmaB0ModP_sqToMod hm σ φ ρ, satSigmaB0ModP_sqToMod hm σ ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [sigmaB0ModSqToMod, satSigmaB0ModP]
      rw [satSigmaB0ModP_sqToMod hm σ φ ρ, satSigmaB0ModP_sqToMod hm σ ψ ρ]
  | .bAll x b φ, ρ => by
      dsimp only [sigmaB0ModSqToMod, satSigmaB0ModP]
      congr 1; funext i; exact satSigmaB0ModP_sqToMod hm σ φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [sigmaB0ModSqToMod, satSigmaB0ModP]
      congr 1; funext i; exact satSigmaB0ModP_sqToMod hm σ φ (updateEnv ρ x i)
  | .modP_zero x b φ, ρ => by
      let φ' := sigmaB0ModSqToMod m φ
      let x' := max b.maxVar (max x φ'.maxVar) + 1
      let j := x' + 1
      have hx'b : b.maxVar < x' := by dsimp only [x']; omega
      have hjb : b.maxVar < j := by dsimp only [j, x']; omega
      have hx'φ : φ'.maxVar < x' := by dsimp only [x']; omega
      have hjφ : φ'.maxVar < j := by dsimp only [j, x']; omega
      have hx'ne : x ≠ x' := by dsimp only [x']; omega
      have hjne : x ≠ j := by dsimp only [j, x']; omega
      have hx'j : x' ≠ j := by dsimp only [j]; omega
      dsimp only [sigmaB0ModSqToMod, satSigmaB0ModP]
      set B := b.eval ρ σ
      set P : Nat → Bool := fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ
      have hφx : ∀ i, satSigmaB0ModP (updateEnv ρ x' i) σ (φ'.substNum x (.var x')) = P i := fun i => by
        rw [satSigmaB0ModP_substNum]
        have hev : (NumTerm.var x').eval (updateEnv ρ x' i) σ = i := by simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
        rw [hev]
        have hcongr : satSigmaB0ModP (updateEnv (updateEnv ρ x' i) x i) σ φ' =
            satSigmaB0ModP (updateEnv ρ x i) σ φ' :=
          satSigmaB0ModP_congr_env σ φ' _ _ fun y hy => by
            have hyx' : y ≠ x' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hx'φ)
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · simp [updateEnv, hyx, hyx']
        rw [hcongr, satSigmaB0ModP_sqToMod hm σ φ (updateEnv ρ x i)]
      have hcnt_lo : ((List.range B).countP fun i =>
          satSigmaB0ModP (updateEnv ρ x' i) σ (φ'.substNum x (.var x'))) =
          (List.range B).countP P := List.countP_congr fun i _ => by rw [hφx i]
      have hcnt_hi : ((List.range B).countP fun i =>
          satSigmaB0ModP (updateEnv ρ x' i) σ
            (.and (φ'.substNum x (.var x'))
              (modP_res m (m - 1) j b (.and (.lt (.var x') (.var j)) (φ'.substNum x (.var j)))))) =
          (List.range B).countP P / m := by
        rw [← countP_range_carry_eq_div hm P B]
        refine List.countP_congr fun i _ => ?_
        dsimp only [satSigmaB0ModP]
        rw [hφx i]
        have hbx : ∀ v, b.eval (updateEnv (updateEnv ρ x' i) j v) σ =
            b.eval (updateEnv ρ x' i) σ := fun v =>
          numTerm_eval_update_above b (updateEnv ρ x' i) σ j v hjb
        rw [satSigmaB0ModP_modP_res hm (m - 1) j b _ (updateEnv ρ x' i) σ hbx,
          numTerm_eval_update_above b ρ σ x' i hx'b,
          Nat.mod_eq_of_lt (Nat.sub_lt hm Nat.zero_lt_one)]
        have hinner : ((List.range B).countP fun v =>
            satSigmaB0ModP (updateEnv (updateEnv ρ x' i) j v) σ
              (.and (.lt (.var x') (.var j)) (φ'.substNum x (.var j)))) =
            (List.range B).countP (fun v => decide (i < v) && P v) := by
          refine List.countP_congr fun v _ => ?_
          dsimp only [satSigmaB0ModP]
          have hlt : (NumTerm.var x').eval (updateEnv (updateEnv ρ x' i) j v) σ = i ∧
              (NumTerm.var j).eval (updateEnv (updateEnv ρ x' i) j v) σ = v := by
            simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hx'j]
          rw [hlt.1, hlt.2, satSigmaB0ModP_substNum, hlt.2]
          have hcongr : satSigmaB0ModP (updateEnv (updateEnv (updateEnv ρ x' i) j v) x v) σ φ' =
              satSigmaB0ModP (updateEnv ρ x v) σ φ' :=
            satSigmaB0ModP_congr_env σ φ' _ _ fun y hy => by
              have hyx' : y ≠ x' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hx'φ)
              have hyj : y ≠ j := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hjφ)
              by_cases hyx : y = x
              · subst hyx; simp [updateEnv]
              · simp [updateEnv, hyx, hyx', hyj]
          rw [hcongr, satSigmaB0ModP_sqToMod hm σ φ (updateEnv ρ x v)]
        rw [hinner]
      have hlo_dec : decide (((List.range B).countP fun i =>
          satSigmaB0ModP (updateEnv ρ x' i) σ (φ'.substNum x (.var x'))) % m = 0) =
          decide ((List.range B).countP P % m = 0) := by rw [hcnt_lo]
      have hhi_dec : decide (((List.range B).countP fun i =>
          satSigmaB0ModP (updateEnv ρ x' i) σ
            (.and (φ'.substNum x (.var x'))
              (modP_res m (m - 1) j b (.and (.lt (.var x') (.var j)) (φ'.substNum x (.var j)))))) % m = 0) =
          decide (((List.range B).countP P / m) % m = 0) := by rw [hcnt_hi]
      change (decide (((List.range B).countP fun i =>
          satSigmaB0ModP (updateEnv ρ x' i) σ (φ'.substNum x (.var x'))) % m = 0) &&
          decide (((List.range B).countP fun i =>
          satSigmaB0ModP (updateEnv ρ x' i) σ
            (.and (φ'.substNum x (.var x'))
              (modP_res m (m - 1) j b (.and (.lt (.var x') (.var j)) (φ'.substNum x (.var j)))))) % m = 0)) =
        decide ((List.range B).countP P % (m * m) = 0)
      rw [hlo_dec, hhi_dec]
      have hdecomp := nat_mod_mul_decomp ((List.range B).countP P) m m hm hm
      by_cases h0 : (List.range B).countP P % (m * m) = 0
      · rw [decide_eq_true h0]
        rw [h0] at hdecomp
        have hlo0 : (List.range B).countP P % m = 0 := by omega
        have hhi0 : ((List.range B).countP P / m) % m = 0 := by
          have hmul : m * (((List.range B).countP P / m) % m) = 0 := by omega
          exact (Nat.mul_eq_zero.mp hmul).resolve_left (by omega)
        rw [decide_eq_true hlo0, decide_eq_true hhi0]; rfl
      · rw [decide_eq_false h0]
        by_contra htrue
        have hboth := Bool.and_eq_true _ _ |>.mp (Bool.eq_true_of_not_eq_false htrue)
        have hlo0 := of_decide_eq_true hboth.1
        have hhi0 := of_decide_eq_true hboth.2
        rw [hlo0, hhi0, Nat.mul_zero, Nat.add_zero] at hdecomp
        exact h0 hdecomp

/-- Cast a `SigmaB0ModPForm` across an equality of moduli. -/
def castSigmaB0ModP {m₁ m₂ : Nat} (h : m₁ = m₂) (φ : SigmaB0ModPForm m₁) : SigmaB0ModPForm m₂ :=
  h ▸ φ

/-- `castSigmaB0ModP` preserves `satSigmaB0ModP` identically. -/
theorem satSigmaB0ModP_cast {m₁ m₂ : Nat} (h : m₁ = m₂) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ : SigmaB0ModPForm m₁) :
    satSigmaB0ModP ρ σ (castSigmaB0ModP h φ) = satSigmaB0ModP ρ σ φ := by
  subst h; rfl

/-- Iterated squaring translation `Σ^B_0[m^(2^t)] → Σ^B_0[m]`. -/
def sigmaB0ModPow2ToMod (m : Nat) : (t : Nat) → SigmaB0ModPForm (m ^ (2 ^ t)) → SigmaB0ModPForm m
  | 0, φ => castSigmaB0ModP (by simp) φ
  | t + 1, φ =>
      sigmaB0ModPow2ToMod m t
        (sigmaB0ModSqToMod (m ^ (2 ^ t))
          (castSigmaB0ModP (by rw [pow_succ, Nat.mul_two, pow_add]) φ))

/-- Exact semantic preservation of `sigmaB0ModPow2ToMod`. -/
theorem satSigmaB0ModP_pow2ToMod {m : Nat} (hm : 0 < m) (σ : Nat → Word) :
    ∀ (t : Nat) (φ : SigmaB0ModPForm (m ^ (2 ^ t))) (ρ : Nat → Nat),
      satSigmaB0ModP ρ σ (sigmaB0ModPow2ToMod m t φ) = satSigmaB0ModP ρ σ φ
  | 0, φ, ρ => satSigmaB0ModP_cast _ ρ σ φ
  | t + 1, φ, ρ => by
      dsimp only [sigmaB0ModPow2ToMod]
      rw [satSigmaB0ModP_pow2ToMod hm σ t _ ρ,
        satSigmaB0ModP_sqToMod (Nat.pow_pos hm) σ _ ρ,
        satSigmaB0ModP_cast]

/-- Exact semantic translation `Σ^B_0[m^k] → Σ^B_0[m]` for every `m > 0, k ≥ 1`. -/
def sigmaB0ModPowToMod (m k : Nat) (φ : SigmaB0ModPForm (m ^ k)) : SigmaB0ModPForm m :=
  let q := m ^ (2 ^ k - k)
  have hmul : m ^ k * q = m ^ (2 ^ k) := by
    dsimp only [q]; rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt Nat.lt_two_pow_self)]
  sigmaB0ModPow2ToMod m k (castSigmaB0ModP hmul (sigmaB0ModKToModM (m ^ k) q φ))

/-- Exact semantic preservation of `sigmaB0ModPowToMod`. -/
theorem satSigmaB0ModP_powToMod {m k : Nat} (hm : 0 < m) (σ : Nat → Word)
    (φ : SigmaB0ModPForm (m ^ k)) (ρ : Nat → Nat) :
    satSigmaB0ModP ρ σ (sigmaB0ModPowToMod m k φ) = satSigmaB0ModP ρ σ φ := by
  dsimp only [sigmaB0ModPowToMod]
  rw [satSigmaB0ModP_pow2ToMod hm σ k _ ρ, satSigmaB0ModP_cast,
    satSigmaB0ModP_sigmaB0ModKToModM (Nat.pow_pos hm) (Nat.pow_pos hm) σ φ ρ]

/-- Exact semantic translation `Σ^B_0[m] → Σ^B_0[sqfreeRad m]` for `m > 0`. -/
def sigmaB0ModMToRad {m : Nat} (hm : 0 < m) (φ : SigmaB0ModPForm m) :
    SigmaB0ModPForm (sqfreeRad m) :=
  let k := Nat.log 2 m + 1
  let q := (sqfreeRad m) ^ k / m
  have hmul : m * q = (sqfreeRad m) ^ k := Nat.mul_div_cancel' (dvd_sqfreeRad_pow hm)
  sigmaB0ModPowToMod (sqfreeRad m) k (castSigmaB0ModP hmul (sigmaB0ModKToModM m q φ))

/-- Exact semantic preservation of `sigmaB0ModMToRad`. -/
theorem satSigmaB0ModP_modMToRad {m : Nat} (hm : 0 < m) (σ : Nat → Word)
    (φ : SigmaB0ModPForm m) (ρ : Nat → Nat) :
    satSigmaB0ModP ρ σ (sigmaB0ModMToRad hm φ) = satSigmaB0ModP ρ σ φ := by
  have hq : 0 < (sqfreeRad m) ^ (Nat.log 2 m + 1) / m :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pow_pos (sqfreeRad_pos m)) (dvd_sqfreeRad_pow hm)) hm
  dsimp only [sigmaB0ModMToRad]
  rw [satSigmaB0ModP_powToMod (sqfreeRad_pos m) σ _ ρ, satSigmaB0ModP_cast,
    satSigmaB0ModP_sigmaB0ModKToModM hm hq σ φ ρ]

/-- Exact semantic translation `Σ^B_0[sqfreeRad m] → Σ^B_0[m]` for `m > 0`. -/
def sigmaB0RadToModM {m : Nat} (hm : 0 < m) (φ : SigmaB0ModPForm (sqfreeRad m)) :
    SigmaB0ModPForm m :=
  let q := m / sqfreeRad m
  have hmul : sqfreeRad m * q = m := Nat.mul_div_cancel' (sqfreeRad_dvd hm)
  castSigmaB0ModP hmul (sigmaB0ModKToModM (sqfreeRad m) q φ)

/-- Exact semantic preservation of `sigmaB0RadToModM`. -/
theorem satSigmaB0ModP_radToModM {m : Nat} (hm : 0 < m) (σ : Nat → Word)
    (φ : SigmaB0ModPForm (sqfreeRad m)) (ρ : Nat → Nat) :
    satSigmaB0ModP ρ σ (sigmaB0RadToModM hm φ) = satSigmaB0ModP ρ σ φ := by
  have hq : 0 < m / sqfreeRad m := Nat.div_pos (Nat.le_of_dvd hm (sqfreeRad_dvd hm)) (sqfreeRad_pos m)
  dsimp only [sigmaB0RadToModM]
  rw [satSigmaB0ModP_cast, satSigmaB0ModP_sigmaB0ModKToModM (sqfreeRad_pos m) hq σ φ ρ]

end PNP.BKZModularCountingAxiomsCore
