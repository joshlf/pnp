/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Constructive Quadratic Extensions, Euler's Criterion, Cipolla's Algorithm, Hensel Lifting, and CRT Roots

This module develops the elementary constructive number theory underlying modular square-root
extraction modulo odd primes, prime powers, and factored composite integers, following Cipolla
(1903), Lehmer (1969), Rabin (1979), and Jeřábek (*Integer Factoring and Modular Square Roots*,
*J. Comput. Syst. Sci.* 82(2):380–394, 2016):

1. **Quadratic Extension Algebra `QuadExt p a` (`Section 1`):**
   - Defines `QuadExt p a` representing `(ZMod p)[√a]` with explicit ring operations, conjugation,
     multiplicative norm `x² - a y²`, and repeated-squaring exponentiation `quadPow` using
     `≤ 2 * (Nat.log2 e + 1)` extension multiplications.
   - Proves the Frobenius identity `(t + ω)^p = (t, a^((p - 1)/2))` in `QuadExt p a` for every
     odd prime `p`.
2. **Euler's Criterion & Exact Quadratic Non-Residue Counting (`Section 2`):**
   - Proves constructively that in `ZMod p` (`p` odd prime), exactly `(p - 1) / 2` nonzero
     elements are quadratic residues and `(p - 1) / 2` are non-residues
     (`card_quadResidues_zmod_prime`, `card_quadNonResidues_zmod_prime`).
   - Proves Euler's criterion (`euler_criterion_zmod_prime`): for `c ≠ 0` in `ZMod p`,
     `c^((p - 1)/2) = 1 ↔ IsSquare c` and `c^((p - 1)/2) = -1 ↔ ¬ IsSquare c`.
   - Proves via the explicit rational bijection `t ↦ (t - s)/(t + s)` that for every nonzero
     quadratic residue `c = s²`, exactly `(p - 1) / 2` seeds `t ∈ ZMod p` make `t² - c` a
     quadratic non-residue (`card_cipolla_good_seeds`), yielding exact single-seed density
     `(p - 1) / (2 p) ≥ 1 / 3` and 2-seed density strictly exceeding `1 / 2` for every odd
     prime `p ≥ 3` (`cipolla_two_seed_density_ge_half`).
3. **Cipolla's Modular Square-Root Algorithm (`Section 3`):**
   - Defines `cipollaSqrt p c t` via `quadPow` and proves `cipolla_sqrt_correct`: whenever `c` is
     a quadratic residue and `t² - c` is a quadratic non-residue, `(t + ω)^((p + 1)/2)` has zero
     imaginary part and its real part `r` satisfies `r² = c` in `ZMod p`.
4. **Quadratic-Convergence Hensel Lifting & CRT Assembly (`Section 4`):**
   - Proves Newton–Hensel precision doubling `p^k → p^(2k)` (`henselStepOdd_spec`) and
     `O(log k)`-step lifting `hensel_lift_mod_prime_pow` for odd primes `p ∤ c`.
   - Proves dyadic lifting modulo `2^k` for `c ≡ 1 [MOD 8]` (`hensel_lift_mod_two_pow`).
   - Proves constructive Chinese Remainder Theorem assembly (`crt_sqrt_from_factorization`)
     recovering a square root modulo any product `∏ p_i^(e_i)` of pairwise coprime prime powers.
-/

namespace PNP.QuadraticResiduesAndCipollaCore

/-! ## Section 1: Constructive Quadratic Extension Algebra `QuadExt p a` -/

/-- Element `(re, im)` of the quadratic extension `(ZMod p)[ω] / (ω² - a)`. -/
@[ext]
structure QuadExt (p : Nat) (a : ZMod p) where
  -- Base-ring coordinate in `ZMod p`.
  re : ZMod p
  -- `√a` coordinate in `ZMod p`.
  im : ZMod p
  deriving DecidableEq

namespace QuadExt

variable {p : Nat} {a : ZMod p}

/-- Embeds a scalar `x : ZMod p` into `QuadExt p a` as `(x, 0)`. -/
def ofBase (x : ZMod p) : QuadExt p a := ⟨x, 0⟩

/-- The adjoined square root `ω = (0, 1)` satisfying `ω² = ofBase a`. -/
def omega : QuadExt p a := ⟨0, 1⟩

/-- Zero element `(0, 0)` of `QuadExt p a`. -/
def zero : QuadExt p a := ⟨0, 0⟩

/-- Multiplicative identity `(1, 0)` of `QuadExt p a`. -/
def one : QuadExt p a := ⟨1, 0⟩

/-- Addition in `QuadExt p a`. -/
def add (z w : QuadExt p a) : QuadExt p a := ⟨z.re + w.re, z.im + w.im⟩

/-- Negation in `QuadExt p a`. -/
def neg (z : QuadExt p a) : QuadExt p a := ⟨-z.re, -z.im⟩

/-- Subtraction in `QuadExt p a`. -/
def sub (z w : QuadExt p a) : QuadExt p a := ⟨z.re - w.re, z.im - w.im⟩

/-- Multiplication `(x₁ + y₁ ω)(x₂ + y₂ ω) = (x₁ x₂ + a y₁ y₂) + (x₁ y₂ + y₁ x₂) ω`. -/
def mul (z w : QuadExt p a) : QuadExt p a :=
  ⟨z.re * w.re + a * z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Galois conjugation `(x, y) ↦ (x, -y)`. -/
def conj (z : QuadExt p a) : QuadExt p a := ⟨z.re, -z.im⟩

/-- Algebraic norm `N(x + y ω) = x² - a y²` in `ZMod p`. -/
def norm (z : QuadExt p a) : ZMod p := z.re ^ 2 - a * z.im ^ 2

instance : Zero (QuadExt p a) := ⟨zero⟩
instance : One (QuadExt p a) := ⟨one⟩
instance : Add (QuadExt p a) := ⟨add⟩
instance : Neg (QuadExt p a) := ⟨neg⟩
instance : Sub (QuadExt p a) := ⟨sub⟩
instance : Mul (QuadExt p a) := ⟨mul⟩

/-- Natural-number scalar multiplication in `QuadExt p a`. -/
def nsmul (n : Nat) (z : QuadExt p a) : QuadExt p a := ⟨n • z.re, n • z.im⟩

/-- Integer scalar multiplication in `QuadExt p a`. -/
def zsmul (n : Int) (z : QuadExt p a) : QuadExt p a := ⟨n • z.re, n • z.im⟩

/-- Natural-number cast into `QuadExt p a`. -/
def natCast (n : Nat) : QuadExt p a := ⟨n, 0⟩

/-- Integer cast into `QuadExt p a`. -/
def intCast (n : Int) : QuadExt p a := ⟨n, 0⟩

/-- Real coordinate of `0 : QuadExt p a`. -/
@[simp] theorem zero_re : (0 : QuadExt p a).re = 0 := rfl
/-- Imaginary coordinate of `0 : QuadExt p a`. -/
@[simp] theorem zero_im : (0 : QuadExt p a).im = 0 := rfl
/-- Real coordinate of `1 : QuadExt p a`. -/
@[simp] theorem one_re : (1 : QuadExt p a).re = 1 := rfl
/-- Imaginary coordinate of `1 : QuadExt p a`. -/
@[simp] theorem one_im : (1 : QuadExt p a).im = 0 := rfl
/-- Real coordinate of `z + w`. -/
@[simp] theorem add_re (z w : QuadExt p a) : (z + w).re = z.re + w.re := rfl
/-- Imaginary coordinate of `z + w`. -/
@[simp] theorem add_im (z w : QuadExt p a) : (z + w).im = z.im + w.im := rfl
/-- Real coordinate of `-z`. -/
@[simp] theorem neg_re (z : QuadExt p a) : (-z).re = -z.re := rfl
/-- Imaginary coordinate of `-z`. -/
@[simp] theorem neg_im (z : QuadExt p a) : (-z).im = -z.im := rfl
/-- Real coordinate of `z - w`. -/
@[simp] theorem sub_re (z w : QuadExt p a) : (z - w).re = z.re - w.re := rfl
/-- Imaginary coordinate of `z - w`. -/
@[simp] theorem sub_im (z w : QuadExt p a) : (z - w).im = z.im - w.im := rfl
/-- Real coordinate of `z * w`. -/
@[simp] theorem mul_re (z w : QuadExt p a) :
    (z * w).re = z.re * w.re + a * z.im * w.im := rfl
/-- Imaginary coordinate of `z * w`. -/
@[simp] theorem mul_im (z w : QuadExt p a) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl
/-- Real coordinate of `ofBase x`. -/
@[simp] theorem ofBase_re (x : ZMod p) : (ofBase (a := a) x).re = x := rfl
/-- Imaginary coordinate of `ofBase x`. -/
@[simp] theorem ofBase_im (x : ZMod p) : (ofBase (a := a) x).im = 0 := rfl
/-- Real coordinate of `omega`. -/
@[simp] theorem omega_re : (omega (a := a)).re = 0 := rfl
/-- Imaginary coordinate of `omega`. -/
@[simp] theorem omega_im : (omega (a := a)).im = 1 := rfl
/-- Real coordinate of `z.conj`. -/
@[simp] theorem conj_re (z : QuadExt p a) : z.conj.re = z.re := rfl
/-- Imaginary coordinate of `z.conj`. -/
@[simp] theorem conj_im (z : QuadExt p a) : z.conj.im = -z.im := rfl

instance : CommRing (QuadExt p a) where
  add := add
  add_assoc := fun x y z => by ext <;> exact add_assoc _ _ _
  zero := zero
  zero_add := fun x => by ext <;> exact zero_add _
  add_zero := fun x => by ext <;> exact add_zero _
  nsmul := nsmulRec
  add_comm := fun x y => by ext <;> exact add_comm _ _
  neg := neg
  sub := sub
  sub_eq_add_neg := fun x y => by ext <;> exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel := fun x => by ext <;> exact neg_add_cancel _
  mul := mul
  mul_assoc := fun x y z => by ext <;> dsimp [mul] <;> ring
  one := one
  one_mul := fun x => by ext <;> dsimp [mul, one] <;> ring
  mul_one := fun x => by ext <;> dsimp [mul, one] <;> ring
  left_distrib := fun x y z => by ext <;> dsimp [mul, add] <;> ring
  right_distrib := fun x y z => by ext <;> dsimp [mul, add] <;> ring
  zero_mul := fun x => by ext <;> dsimp [mul, zero] <;> ring
  mul_zero := fun x => by ext <;> dsimp [mul, zero] <;> ring
  mul_comm := fun x y => by ext <;> dsimp [mul] <;> ring
  natCast := natCast
  natCast_zero := by ext <;> simp [natCast]
  natCast_succ := fun n => by ext <;> simp [natCast]
  intCast := intCast
  intCast_ofNat := fun n => by
    ext
    · change ((Int.ofNat n : Int) : ZMod p) = (n : ZMod p)
      exact Int.cast_natCast n
    · rfl
  intCast_negSucc := fun n => by
    ext
    · change (Int.negSucc n : ZMod p) = -((n + 1 : Nat) : ZMod p)
      rw [Int.cast_negSucc]
    · change (0 : ZMod p) = -0
      simp

/-- Characteristic of `QuadExt p a` equals `p`. -/
instance instCharP : CharP (QuadExt p a) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : ((n : QuadExt p a).re) = 0 := congrArg QuadExt.re h
      change (n : ZMod p) = 0 at hre
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro h
      ext
      · change (n : ZMod p) = 0
        exact (ZMod.natCast_eq_zero_iff n p).mpr h
      · rfl

/-- The scalar embedding preserves multiplication. -/
theorem ofBase_mul (x y : ZMod p) :
    ofBase (a := a) (x * y) = ofBase x * ofBase y := by
  ext <;> simp

/-- The scalar embedding preserves powers. -/
theorem ofBase_pow (x : ZMod p) :
    ∀ k : Nat, (ofBase (a := a) x) ^ k = ofBase (x ^ k)
  | 0 => by ext <;> simp
  | k + 1 => by
      rw [pow_succ, pow_succ, ofBase_pow x k, ← ofBase_mul]

/-- The defining quadratic relation `ω² = ofBase a`. -/
theorem omega_sq : (omega (a := a)) ^ 2 = ofBase a := by
  ext <;> simp [pow_two]

/-- Even powers of `ω` lie in the base ring: `ω^(2k) = ofBase (a^k)`. -/
theorem omega_pow_two_mul (k : Nat) :
    (omega (a := a)) ^ (2 * k) = ofBase (a ^ k) := by
  rw [pow_mul, omega_sq, ofBase_pow]

/-- Multiplication of `z` by its conjugate equals `ofBase (norm z)`. -/
theorem mul_conj_eq_ofBase_norm (z : QuadExt p a) :
    z * z.conj = ofBase z.norm := by
  ext <;> simp [norm] <;> ring

/-- The algebraic norm is multiplicative. -/
theorem norm_mul (z w : QuadExt p a) : (z * w).norm = z.norm * w.norm := by
  simp [norm]; ring

/-- Conjugation preserves multiplication. -/
theorem conj_mul (z w : QuadExt p a) : (z * w).conj = z.conj * w.conj := by
  ext
  · simp
  · simp [add_comm]

/-- Binary repeated-squaring exponentiation in `QuadExt p a`. -/
def quadPow (z : QuadExt p a) : Nat → QuadExt p a
  | 0 => 1
  | n + 1 =>
      let h := quadPow z ((n + 1) / 2)
      let sq := h * h
      if (n + 1) % 2 = 0 then sq else sq * z
termination_by n => n

/-- Exact count of `QuadExt` multiplications performed by `quadPow z e`. -/
def quadPowOps : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let prev := quadPowOps ((n + 1) / 2)
      if (n + 1) % 2 = 0 then prev + 1 else prev + 2
termination_by n => n

/-- Repeated-squaring exponentiation agrees with `z ^ e`. -/
theorem quadPow_eq_pow (z : QuadExt p a) (e : Nat) : quadPow z e = z ^ e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp [quadPow]
    | succ n =>
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      rw [quadPow]
      rw [ih ((n + 1) / 2) hlt]
      have hdiv : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 := Nat.div_add_mod (n + 1) 2
      split_ifs with hmod
      · rw [hmod, Nat.add_zero] at hdiv
        rw [← pow_add, ← two_mul, hdiv]
      · have hmod1 : (n + 1) % 2 = 1 := by omega
        rw [hmod1] at hdiv
        rw [← pow_add, ← two_mul, ← pow_succ, hdiv]

/-- Repeated squaring uses `O(log e)` multiplications: at most `2 * (Nat.log2 e + 1)`. -/
theorem quadPowOps_le (e : Nat) : quadPowOps e ≤ 2 * (Nat.log2 e + 1) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp [quadPowOps]
    | succ n =>
      by_cases h1 : n = 0
      · subst h1; simp [quadPowOps, Nat.log2]
      · have hge2 : 2 ≤ n + 1 := by omega
        have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
        have hih := ih ((n + 1) / 2) hlt
        have hlog : Nat.log2 (n + 1) = Nat.log2 ((n + 1) / 2) + 1 := by
          rw [Nat.log2_def]
          simp [hge2]
        rw [quadPowOps]
        rw [hlog]
        split_ifs <;> omega

/-- **Frobenius formula in `QuadExt p a`:** for an odd prime `p`,
`(t + ω)^p = (t, a^((p - 1) / 2))`. -/
theorem frobenius_linear [hp : Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) :
    (⟨t, 1⟩ : QuadExt p a) ^ p = ⟨t, a ^ ((p - 1) / 2)⟩ := by
  have hdecomp : (⟨t, 1⟩ : QuadExt p a) = ofBase t + omega := by ext <;> simp
  rw [hdecomp, add_pow_char, ofBase_pow, ZMod.pow_card]
  have hodd : p % 2 = 1 := by
    have := hp.out.eq_two_or_odd
    rcases this with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hpow : (omega (a := a)) ^ p = (omega (a := a)) ^ (2 * ((p - 1) / 2) + 1) :=
    congrArg ((omega (a := a)) ^ ·) hp_eq
  rw [hpow, pow_succ, omega_pow_two_mul]
  ext <;> simp

end QuadExt

/-! ## Section 2: Euler's Criterion and Exact Quadratic Non-Residue Counting -/

section EulerAndCipolla

variable {p : Nat}

/-- The nonzero elements `(ZMod p) \ {0}` as a `Finset`. -/
def nonzeroZMod (p : Nat) [NeZero p] : Finset (ZMod p) := Finset.univ.erase 0

/-- The nonzero quadratic residues in `ZMod p`. -/
def quadResidues (p : Nat) [NeZero p] : Finset (ZMod p) :=
  (nonzeroZMod p).filter fun c => ∃ r : ZMod p, r ^ 2 = c

/-- The quadratic non-residues in `ZMod p` (automatically nonzero since `0 = 0²`). -/
def quadNonResidues (p : Nat) [NeZero p] : Finset (ZMod p) :=
  (nonzeroZMod p).filter fun c => ¬ ∃ r : ZMod p, r ^ 2 = c

/-- Membership in `nonzeroZMod p` is equivalent to being nonzero. -/
@[simp] theorem mem_nonzeroZMod {p : Nat} [NeZero p] {x : ZMod p} :
    x ∈ nonzeroZMod p ↔ x ≠ 0 := by
  simp [nonzeroZMod]

/-- Membership in `quadResidues p`. -/
theorem mem_quadResidues {p : Nat} [NeZero p] {c : ZMod p} :
    c ∈ quadResidues p ↔ c ≠ 0 ∧ IsSquare c := by
  simp only [quadResidues, Finset.mem_filter, mem_nonzeroZMod, IsSquare, pow_two]
  constructor
  · rintro ⟨hc, r, hr⟩; exact ⟨hc, r, hr.symm⟩
  · rintro ⟨hc, r, hr⟩; exact ⟨hc, r, hr.symm⟩

/-- Membership in `quadNonResidues p`. -/
theorem mem_quadNonResidues {p : Nat} [NeZero p] {c : ZMod p} :
    c ∈ quadNonResidues p ↔ c ≠ 0 ∧ ¬ IsSquare c := by
  simp only [quadNonResidues, Finset.mem_filter, mem_nonzeroZMod, IsSquare, pow_two]
  constructor
  · rintro ⟨hc, hns⟩; exact ⟨hc, fun ⟨r, hr⟩ => hns ⟨r, hr.symm⟩⟩
  · rintro ⟨hc, hns⟩; exact ⟨hc, fun ⟨r, hr⟩ => hns ⟨r, hr.symm⟩⟩

/-- In `ZMod p` for an odd prime `p`, `2 ≠ 0`. -/
theorem two_ne_zero_zmod [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  exact hp2 (by omega)

/-- In `ZMod p` (`p` odd prime), no nonzero element equals its own negation. -/
theorem neg_ne_self_of_ne_zero [hp : Fact p.Prime] (hp2 : p ≠ 2) {r : ZMod p} (hr : r ≠ 0) :
    -r ≠ r := by
  intro h
  have h2 : (2 : ZMod p) * r = 0 := by
    calc (2 : ZMod p) * r = r + r := by ring
      _ = (-r) + r := by rw [h]
      _ = 0 := by ring
  rcases mul_eq_zero.mp h2 with h2z | hrz
  · exact two_ne_zero_zmod hp2 h2z
  · exact hr hrz

/-- In a field `ZMod p`, `x² = r²` implies `x = r ∨ x = -r`. -/
theorem eq_or_eq_neg_of_sq_eq_sq [Fact p.Prime] {x r : ZMod p} (h : x ^ 2 = r ^ 2) :
    x = r ∨ x = -r := by
  have h0 : (x - r) * (x + r) = 0 := by
    calc (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- The cardinality of `nonzeroZMod p` is `p - 1`. -/
theorem card_nonzeroZMod [hp : Fact p.Prime] : (nonzeroZMod p).card = p - 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [nonzeroZMod, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]

/-- Every nonzero square `c ∈ quadResidues p` has exactly `2` square roots in `nonzeroZMod p`. -/
theorem card_sq_fiber_eq_two [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ∈ quadResidues p) :
    ((nonzeroZMod p).filter fun x => x ^ 2 = c).card = 2 := by
  rw [mem_quadResidues] at hc
  obtain ⟨hc0, r, hr⟩ := hc
  have hr2 : r ^ 2 = c := by rw [pow_two]; exact hr.symm
  have hr0 : r ≠ 0 := by
    intro h; rw [h, zero_pow (by decide)] at hr2; exact hc0 hr2.symm
  have hset : ((nonzeroZMod p).filter fun x => x ^ 2 = c) = ({r, -r} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, mem_nonzeroZMod, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hx⟩
      exact eq_or_eq_neg_of_sq_eq_sq (hx.trans hr2.symm)
    · rintro (rfl | rfl)
      · exact ⟨hr0, hr2⟩
      · exact ⟨neg_ne_zero.mpr hr0, by rw [neg_sq]; exact hr2⟩
  rw [hset, Finset.card_pair (Ne.symm (neg_ne_self_of_ne_zero hp2 hr0))]

/-- Exact count of nonzero quadratic residues in `ZMod p`: `(p - 1) / 2`. -/
theorem card_quadResidues_zmod_prime [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (quadResidues p).card = (p - 1) / 2 := by
  have hmap : ∀ x ∈ nonzeroZMod p, x ^ 2 ∈ quadResidues p := by
    intro x hx
    rw [mem_nonzeroZMod] at hx
    rw [mem_quadResidues]
    exact ⟨pow_ne_zero 2 hx, ⟨x, by rw [pow_two]⟩⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  have hconst :
      ∑ c ∈ quadResidues p, ((nonzeroZMod p).filter fun x => x ^ 2 = c).card =
        ∑ _c ∈ quadResidues p, 2 :=
    Finset.sum_congr rfl fun c hc => card_sq_fiber_eq_two hp2 hc
  rw [hconst, Finset.sum_const, smul_eq_mul, card_nonzeroZMod] at hsum
  omega

/-- **Exact count of quadratic non-residues in `ZMod p` (`card_quadNonResidues_zmod_prime`):**
among `{1, ..., p - 1}`, exactly `(p - 1) / 2` elements are quadratic non-residues. -/
theorem card_quadNonResidues_zmod_prime [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (quadNonResidues p).card = (p - 1) / 2 := by
  have hpart : (quadResidues p).card + (quadNonResidues p).card = (nonzeroZMod p).card := by
    simpa [quadResidues, quadNonResidues] using
      Finset.card_filter_add_card_filter_not (s := nonzeroZMod p)
        (p := fun c : ZMod p => ∃ r : ZMod p, r ^ 2 = c)
  rw [card_quadResidues_zmod_prime hp2, card_nonzeroZMod] at hpart
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  omega

/-- For every nonzero `c : ZMod p` (`p` odd prime), `c^((p - 1) / 2)` is either `1` or `-1`. -/
theorem euler_pow_eq_one_or_neg_one [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) : c ^ ((p - 1) / 2) = 1 ∨ c ^ ((p - 1) / 2) = -1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have h2 : ((p - 1) / 2) * 2 = p - 1 := by omega
  have hsq : (c ^ ((p - 1) / 2)) ^ 2 = (1 : ZMod p) ^ 2 := by
    rw [← pow_mul, h2, ZMod.pow_card_sub_one_eq_one hc, one_pow]
  exact eq_or_eq_neg_of_sq_eq_sq hsq

/-- Every nonzero quadratic residue satisfies `c^((p - 1) / 2) = 1`. -/
theorem euler_pow_eq_one_of_isSquare [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) (hsq : IsSquare c) : c ^ ((p - 1) / 2) = 1 := by
  obtain ⟨r, rfl⟩ := hsq
  have hr0 : r ≠ 0 := fun h => hc (by simp [h])
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have h2 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [← pow_two, ← pow_mul, h2, ZMod.pow_card_sub_one_eq_one hr0]

/-- **Euler's Criterion (`euler_criterion_zmod_prime`):** for an odd prime `p` and `c ≠ 0` in
`ZMod p`, `c^((p - 1)/2) = 1` iff `c` is a quadratic residue, and `c^((p - 1)/2) = -1` iff `c` is
a quadratic non-residue. -/
theorem euler_criterion_zmod_prime [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) :
    (c ^ ((p - 1) / 2) = 1 ↔ IsSquare c) ∧
    (c ^ ((p - 1) / 2) = -1 ↔ ¬ IsSquare c) := by
  have hpos : 0 < (p - 1) / 2 := by
    have hge : 3 ≤ p := by
      have := hp.out.two_le; omega
    omega
  -- The polynomial `X^((p-1)/2) - 1` has at most `(p-1)/2` roots in the field `ZMod p`.
  let f : Polynomial (ZMod p) := Polynomial.X ^ ((p - 1) / 2) - 1
  have hdeg : f.natDegree = (p - 1) / 2 := by
    have h1 : (Polynomial.X ^ ((p - 1) / 2) : Polynomial (ZMod p)).natDegree = (p - 1) / 2 :=
      Polynomial.natDegree_X_pow _
    have h2 : (1 : Polynomial (ZMod p)).natDegree = 0 := Polynomial.natDegree_one
    have hlt : (1 : Polynomial (ZMod p)).natDegree <
        (Polynomial.X ^ ((p - 1) / 2) : Polynomial (ZMod p)).natDegree := by omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  let rootSet : Finset (ZMod p) := (nonzeroZMod p).filter fun x => x ^ ((p - 1) / 2) = 1
  have hsub_qr : quadResidues p ⊆ rootSet := by
    intro x hx
    rw [mem_quadResidues] at hx
    simp only [rootSet, Finset.mem_filter, mem_nonzeroZMod]
    exact ⟨hx.1, euler_pow_eq_one_of_isSquare hp2 hx.1 hx.2⟩
  have hsub_roots : rootSet.val ⊆ f.roots := by
    intro x hx
    have hxm : x ∈ rootSet := hx
    simp only [rootSet, Finset.mem_filter, mem_nonzeroZMod] at hxm
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, hxm.2]
  have hcard_le : rootSet.card ≤ (p - 1) / 2 := by
    calc rootSet.card = rootSet.val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card
          ((Multiset.le_iff_subset rootSet.nodup).mpr hsub_roots)
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = (p - 1) / 2 := hdeg
  have hcard_eq : (quadResidues p).card = rootSet.card := by
    have hle := Finset.card_le_card hsub_qr
    rw [card_quadResidues_zmod_prime hp2] at hle ⊢
    omega
  have heq_set : quadResidues p = rootSet :=
    Finset.eq_of_subset_of_card_le hsub_qr (le_of_eq hcard_eq.symm)
  have h1iff : c ^ ((p - 1) / 2) = 1 ↔ IsSquare c := by
    constructor
    · intro hpow
      have hmem : c ∈ rootSet := by
        simp only [rootSet, Finset.mem_filter, mem_nonzeroZMod]
        exact ⟨hc, hpow⟩
      rw [← heq_set, mem_quadResidues] at hmem
      exact hmem.2
    · exact euler_pow_eq_one_of_isSquare hp2 hc
  have hneg_ne : (-1 : ZMod p) ≠ 1 := neg_ne_self_of_ne_zero hp2 one_ne_zero
  refine ⟨h1iff, ?_⟩
  constructor
  · intro hm1 hsq
    have h1 := h1iff.mpr hsq
    exact hneg_ne (hm1.symm.trans h1)
  · intro hnsq
    rcases euler_pow_eq_one_or_neg_one hp2 hc with h1 | hm1
    · exact absurd (h1iff.mp h1) hnsq
    · exact hm1

/-- The set of Cipolla seeds `t ∈ ZMod p` for which `t² - c` is a quadratic non-residue. -/
def cipollaGoodSeeds (p : Nat) [NeZero p] (c : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter fun t => t ^ 2 - c ∈ quadNonResidues p

/-- **Exact Cipolla Seed Count (`card_cipolla_good_seeds`):** for an odd prime `p` and any
nonzero quadratic residue `c ∈ ZMod p`, **exact** `(p - 1) / 2` elements `t ∈ ZMod p` make
`t² - c` a quadratic non-residue. -/
theorem card_cipolla_good_seeds [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) (hsq : IsSquare c) :
    (cipollaGoodSeeds p c).card = (p - 1) / 2 := by
  obtain ⟨s, rfl⟩ := hsq
  have hs0 : s ≠ 0 := fun h => hc (by simp [h])
  have h2s : (2 : ZMod p) * s ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp2) hs0
  -- Explicit bijection `t ↦ (t - s) * (t + s)⁻¹` from `cipollaGoodSeeds p (s * s)` to
  -- `quadNonResidues p`, with inverse `u ↦ s * (1 + u) * (1 - u)⁻¹`.
  have hcard : (cipollaGoodSeeds p (s * s)).card = (quadNonResidues p).card := by
    refine Finset.card_bij (fun t _ => (t - s) * (t + s)⁻¹) ?_ ?_ ?_
    · -- Maps into `quadNonResidues p`
      intro t ht
      simp only [cipollaGoodSeeds, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_quadNonResidues] at ht ⊢
      have hts : t + s ≠ 0 := by
        intro h0
        have hdiff : t ^ 2 - s * s = (t - s) * (t + s) := by ring
        rw [hdiff, h0, mul_zero] at ht
        exact ht.1 rfl
      have htms : t - s ≠ 0 := by
        intro h0
        have hdiff : t ^ 2 - s * s = (t - s) * (t + s) := by ring
        rw [hdiff, h0, zero_mul] at ht
        exact ht.1 rfl
      refine ⟨mul_ne_zero htms (inv_ne_zero hts), ?_⟩
      rintro ⟨v, hv⟩
      apply ht.2
      refine ⟨v * (t + s), ?_⟩
      calc t ^ 2 - s * s = (t - s) * (t + s) := by ring
        _ = ((t - s) * (t + s)⁻¹) * (t + s) * (t + s) := by
            rw [mul_assoc (t - s), inv_mul_cancel₀ hts, mul_one]
        _ = (v * v) * (t + s) * (t + s) := by rw [hv]
        _ = (v * (t + s)) * (v * (t + s)) := by ring
    · -- Injective on `cipollaGoodSeeds`
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [cipollaGoodSeeds, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_quadNonResidues] at ht₁ ht₂
      have hts₁ : t₁ + s ≠ 0 := by
        intro h0
        have : t₁ ^ 2 - s * s = (t₁ - s) * (t₁ + s) := by ring
        rw [this, h0, mul_zero] at ht₁; exact ht₁.1 rfl
      have hts₂ : t₂ + s ≠ 0 := by
        intro h0
        have : t₂ ^ 2 - s * s = (t₂ - s) * (t₂ + s) := by ring
        rw [this, h0, mul_zero] at ht₂; exact ht₂.1 rfl
      have hcross : (t₁ - s) * (t₂ + s) = (t₂ - s) * (t₁ + s) := by
        have h1 := congrArg (fun x => x * (t₁ + s) * (t₂ + s)) heq
        rw [mul_assoc (t₁ - s), inv_mul_cancel₀ hts₁, mul_one] at h1
        rw [mul_right_comm ((t₂ - s) * (t₂ + s)⁻¹), mul_assoc (t₂ - s),
          inv_mul_cancel₀ hts₂, mul_one] at h1
        exact h1
      have hdiff : (2 : ZMod p) * s * (t₁ - t₂) = 0 := by
        calc (2 : ZMod p) * s * (t₁ - t₂)
            = (t₁ - s) * (t₂ + s) - (t₂ - s) * (t₁ + s) := by ring
          _ = 0 := sub_eq_zero.mpr hcross
      rcases mul_eq_zero.mp hdiff with h0 | ht
      · exact absurd h0 h2s
      · exact sub_eq_zero.mp ht
    · -- Surjective onto `quadNonResidues p`
      intro u hu
      rw [mem_quadNonResidues] at hu
      have hu1 : 1 - u ≠ 0 := by
        intro h0
        have heq1 : u = 1 := (sub_eq_zero.mp h0).symm
        exact hu.2 ⟨1, by simp [heq1]⟩
      let t : ZMod p := s * (1 + u) * (1 - u)⁻¹
      have hts : t + s = (2 : ZMod p) * s * (1 - u)⁻¹ := by
        dsimp only [t]
        have h1 : s = s * (1 - u) * (1 - u)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hu1, mul_one]
        conv_lhs => rhs; rw [h1]
        ring
      have htms : t - s = (2 : ZMod p) * s * u * (1 - u)⁻¹ := by
        dsimp only [t]
        have h1 : s = s * (1 - u) * (1 - u)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hu1, mul_one]
        conv_lhs => rhs; rw [h1]
        ring
      have hts_ne : t + s ≠ 0 := by
        rw [hts]; exact mul_ne_zero h2s (inv_ne_zero hu1)
      have hrat : (t - s) * (t + s)⁻¹ = u := by
        rw [htms, hts]
        have hinv : ((2 : ZMod p) * s * (1 - u)⁻¹)⁻¹ = (1 - u) * ((2 : ZMod p) * s)⁻¹ := by
          rw [mul_inv, inv_inv, mul_comm]
        rw [hinv]
        calc (2 : ZMod p) * s * u * (1 - u)⁻¹ * ((1 - u) * ((2 : ZMod p) * s)⁻¹)
            = ((2 : ZMod p) * s * ((2 : ZMod p) * s)⁻¹) * ((1 - u)⁻¹ * (1 - u)) * u := by ring
          _ = 1 * 1 * u := by rw [mul_inv_cancel₀ h2s, inv_mul_cancel₀ hu1]
          _ = u := by ring
      have hmem : t ∈ cipollaGoodSeeds p (s * s) := by
        simp only [cipollaGoodSeeds, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_quadNonResidues]
        have hprod : t ^ 2 - s * s = u * ((t + s) * (t + s)) := by
          calc t ^ 2 - s * s = (t - s) * (t + s) := by ring
            _ = ((t - s) * (t + s)⁻¹) * ((t + s) * (t + s)) := by
                rw [mul_assoc, ← mul_assoc (t + s)⁻¹, inv_mul_cancel₀ hts_ne, one_mul]
            _ = u * ((t + s) * (t + s)) := by rw [hrat]
        rw [hprod]
        refine ⟨mul_ne_zero hu.1 (mul_ne_zero hts_ne hts_ne), ?_⟩
        rintro ⟨v, hv⟩
        apply hu.2
        refine ⟨v * (t + s)⁻¹, ?_⟩
        calc u = u * ((t + s) * (t + s)) * ((t + s)⁻¹ * (t + s)⁻¹) := by
              calc u = u * ((t + s) * (t + s)⁻¹) * ((t + s) * (t + s)⁻¹) := by
                    rw [mul_inv_cancel₀ hts_ne, mul_one, mul_one]
                _ = u * ((t + s) * (t + s)) * ((t + s)⁻¹ * (t + s)⁻¹) := by ring
          _ = (v * v) * ((t + s)⁻¹ * (t + s)⁻¹) := by rw [hv]
          _ = (v * (t + s)⁻¹) * (v * (t + s)⁻¹) := by ring
      exact ⟨t, hmem, hrat⟩
  rw [hcard, card_quadNonResidues_zmod_prime hp2]

/-- Single-seed Cipolla success density is at least `1 / 3` for every odd prime `p ≥ 3`:
`3 * |cipollaGoodSeeds p c| ≥ p`. -/
theorem cipolla_single_seed_density_ge_third [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) (hsq : IsSquare c) :
    p ≤ 3 * (cipollaGoodSeeds p c).card := by
  rw [card_cipolla_good_seeds hp2 hc hsq]
  have hge3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  omega

/-- Pairs `(t₁, t₂) ∈ ZMod p × ZMod p` where at least one coordinate is a good Cipolla seed. -/
def cipollaGoodSeedPairs (p : Nat) [NeZero p] (c : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun pair =>
    pair.1 ∈ cipollaGoodSeeds p c ∨ pair.2 ∈ cipollaGoodSeeds p c

/-- **Two-seed Cipolla density exceeds `1 / 2` (`cipolla_two_seed_density_ge_half`):**
for every odd prime `p ≥ 3` and every nonzero quadratic residue `c : ZMod p`, at least half of
all pairs `(t₁, t₂) ∈ ZMod p × ZMod p` contain a valid Cipolla non-residue seed. -/
theorem cipolla_two_seed_density_ge_half [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p}
    (hc : c ≠ 0) (hsq : IsSquare c) :
    p * p ≤ 2 * (cipollaGoodSeedPairs p c).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let bad : Finset (ZMod p) := Finset.univ \ cipollaGoodSeeds p c
  have hbad_card : bad.card = (p + 1) / 2 := by
    have h := Finset.card_sdiff (s := cipollaGoodSeeds p c) (t := Finset.univ)
    rw [Finset.inter_univ, Finset.card_univ, ZMod.card, card_cipolla_good_seeds hp2 hc hsq] at h
    have hodd : p % 2 = 1 := by
      rcases hp.out.eq_two_or_odd with rfl | h0
      · exact absurd rfl hp2
      · exact h0
    dsimp only [bad]
    omega
  have hcompl : (cipollaGoodSeedPairs p c)ᶜ = bad ×ˢ bad := by
    ext ⟨t₁, t₂⟩
    simp [cipollaGoodSeedPairs, bad, not_or]
  have htot : (cipollaGoodSeedPairs p c).card + (bad ×ˢ bad).card = p * p := by
    rw [← hcompl, Finset.card_add_card_compl, Fintype.card_prod, ZMod.card]
  rw [Finset.card_product, hbad_card] at htot
  have hge3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h0
    · exact absurd rfl hp2
    · exact h0
  have hhalf_sq : 2 * ((p + 1) / 2 * ((p + 1) / 2)) ≤ p * p := by
    have hk : ∃ k : Nat, p = 2 * k + 1 ∧ 1 ≤ k := ⟨(p - 1) / 2, by omega, by omega⟩
    obtain ⟨k, rfl, hk1⟩ := hk
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    nlinarith
  omega

/-! ## Section 3: Cipolla's Algorithm and Correctness -/

/-- Cipolla's candidate square root of `c` in `ZMod p` using seed `t : ZMod p`, computed via
`O(log p)` repeated squarings in `QuadExt p (t² - c)`. -/
def cipollaSqrt (p : Nat) (c t : ZMod p) : ZMod p :=
  (QuadExt.quadPow (⟨t, 1⟩ : QuadExt p (t ^ 2 - c)) ((p + 1) / 2)).re

/-- **Cipolla's Theorem (`cipolla_sqrt_correct`):** if `p` is an odd prime, `c : ZMod p` is a
quadratic residue, and `t² - c` is a quadratic non-residue (`(t² - c)^((p-1)/2) = -1`), then
`(t + ω)^((p + 1)/2)` in `QuadExt p (t² - c)` has zero imaginary part and its real part
`r = cipollaSqrt p c t` satisfies `r² = c` in `ZMod p`. -/
theorem cipolla_sqrt_correct [hp : Fact p.Prime] (hp2 : p ≠ 2) {c t : ZMod p}
    (hsq : IsSquare c) (hnr : t ^ 2 - c ∈ quadNonResidues p) :
    (QuadExt.quadPow (⟨t, 1⟩ : QuadExt p (t ^ 2 - c)) ((p + 1) / 2)).im = 0 ∧
    (cipollaSqrt p c t) ^ 2 = c := by
  set a : ZMod p := t ^ 2 - c
  set z : QuadExt p a := QuadExt.quadPow (⟨t, 1⟩ : QuadExt p a) ((p + 1) / 2)
  have hz_pow : z = (⟨t, 1⟩ : QuadExt p a) ^ ((p + 1) / 2) :=
    QuadExt.quadPow_eq_pow _ _
  have ha_mem := mem_quadNonResidues.mp hnr
  have ha_euler : a ^ ((p - 1) / 2) = -1 :=
    (euler_criterion_zmod_prime hp2 ha_mem.1).2.mpr ha_mem.2
  have hfrob : (⟨t, 1⟩ : QuadExt p a) ^ p = ⟨t, -1⟩ := by
    rw [QuadExt.frobenius_linear hp2 t, ha_euler]
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with rfl | h0
    · exact absurd rfl hp2
    · exact h0
  have h2half : ((p + 1) / 2) * 2 = p + 1 := by omega
  have hz_sq : z ^ 2 = QuadExt.ofBase c := by
    rw [hz_pow, ← pow_mul, h2half, pow_succ, hfrob]
    ext
    · simp only [QuadExt.mul_re, QuadExt.ofBase_re, a]; ring
    · simp only [QuadExt.mul_im, QuadExt.ofBase_im]; ring
  have hre_eq : z.re ^ 2 + a * z.im ^ 2 = c := by
    have h := congrArg QuadExt.re hz_sq
    simp only [pow_two, QuadExt.mul_re, QuadExt.ofBase_re] at h
    calc z.re ^ 2 + a * z.im ^ 2 = z.re * z.re + a * z.im * z.im := by ring
      _ = c := h
  have him_eq : (2 : ZMod p) * z.re * z.im = 0 := by
    have h := congrArg QuadExt.im hz_sq
    simp only [pow_two, QuadExt.mul_im, QuadExt.ofBase_im] at h
    calc (2 : ZMod p) * z.re * z.im = z.re * z.im + z.im * z.re := by ring
      _ = 0 := h
  have hmul0 : z.re * z.im = 0 := by
    have h' : (2 : ZMod p) * (z.re * z.im) = 0 := by rw [← mul_assoc]; exact him_eq
    rcases mul_eq_zero.mp h' with h2z | hri
    · exact absurd h2z (two_ne_zero_zmod hp2)
    · exact hri
  have him0 : z.im = 0 := by
    by_contra him_ne
    have hre0 : z.re = 0 := (mul_eq_zero.mp hmul0).resolve_right him_ne
    rw [hre0, zero_pow (by decide), zero_add] at hre_eq
    obtain ⟨u, rfl⟩ := hsq
    apply ha_mem.2
    refine ⟨u * z.im⁻¹, ?_⟩
    calc a = (a * z.im ^ 2) * (z.im⁻¹) ^ 2 := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ him_ne, one_pow, mul_one]
      _ = (u * u) * (z.im⁻¹) ^ 2 := by rw [hre_eq]
      _ = (u * z.im⁻¹) * (u * z.im⁻¹) := by ring
  refine ⟨him0, ?_⟩
  show z.re ^ 2 = c
  rw [him0, zero_pow (by decide), mul_zero, add_zero] at hre_eq
  exact hre_eq

/-- Euler-criterion variant of Cipolla's theorem: `a^((p - 1)/2) = -1` directly certifies
`(cipollaSqrt p c t)² = c`. -/
theorem cipolla_sqrt_correct_of_euler [hp : Fact p.Prime] (hp2 : p ≠ 2) {c t : ZMod p}
    (hsq : IsSquare c) (ha_ne : t ^ 2 - c ≠ 0)
    (heuler : (t ^ 2 - c) ^ ((p - 1) / 2) = -1) :
    (cipollaSqrt p c t) ^ 2 = c := by
  have hnr : t ^ 2 - c ∈ quadNonResidues p :=
    mem_quadNonResidues.mpr ⟨ha_ne, (euler_criterion_zmod_prime hp2 ha_ne).2.mp heuler⟩
  exact (cipolla_sqrt_correct hp2 hsq hnr).2

end EulerAndCipolla

/-! ## Section 4: Hensel Lifting (Odd Primes and `p = 2`) and CRT Assembly -/

/-- One quadratic-convergence Newton–Hensel lifting step modulo an odd prime power: given
`r² ≡ c [MOD p^k]` with `Nat.Coprime (2 * r) (p^k)`, returns `r' < p^(2k)` satisfying
`r'² ≡ c [MOD p^(2k)]`. -/
def henselStepOdd (p k c r : Nat) : Nat :=
  let m := p ^ k
  let m2 := p ^ (2 * k)
  let u := Nat.gcdA (2 * r) m
  let r' : Int := (r : Int) - ((r : Int) ^ 2 - (c : Int)) * u
  Int.toNat (r' % (m2 : Int))

/-- Helper: integer divisibility `(m : Int) ∣ (a : Int) - (b : Int)` implies `a ≡ b [MOD m]`. -/
theorem modEq_of_int_dvd_sub {a b m : Nat} (h : (m : Int) ∣ (a : Int) - (b : Int)) :
    a ≡ b [MOD m] := by
  rw [← Int.natCast_modEq_iff]
  exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using h.neg_right)

/-- Helper: `a ≡ b [MOD m]` implies `(m : Int) ∣ (a : Int) - (b : Int)`. -/
theorem int_dvd_sub_of_modEq {a b m : Nat} (h : a ≡ b [MOD m]) :
    (m : Int) ∣ (a : Int) - (b : Int) := by
  have h' := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
  simpa [neg_sub] using h'.neg_right

/-- **Quadratic-convergence Hensel step (`henselStepOdd_spec`):**
if `p` is an odd prime, `p ∤ c`, `k ≥ 1`, and `r² ≡ c [MOD p^k]`, then `henselStepOdd p k c r`
satisfies `r'² ≡ c [MOD p^(2k)]` and `r' < p^(2k)`. -/
theorem henselStepOdd_spec {p k c r : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hndvd : ¬ p ∣ c) (hmod : r ^ 2 ≡ c [MOD p ^ k]) :
    (henselStepOdd p k c r) ^ 2 ≡ c [MOD p ^ (2 * k)] ∧
    henselStepOdd p k c r < p ^ (2 * k) := by
  have hm_pos : 0 < p ^ k := pow_pos hp.pos k
  have hm2_pos : 0 < p ^ (2 * k) := pow_pos hp.pos (2 * k)
  have hr_ndvd : ¬ p ∣ r := by
    intro hpr
    have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hmod_p : r ^ 2 ≡ c [MOD p] := hmod.of_dvd hp_dvd_pk
    have hr2_0 : r ^ 2 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hpr (by decide))
    have hc0 : c % p = 0 := Eq.trans hmod_p.symm hr2_0
    exact hndvd (Nat.dvd_of_mod_eq_zero hc0)
  have hcop2 : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (by decide) h
      have hge := hp.two_le
      exact hp2 (by omega)
  have hcop_r : Nat.Coprime r p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr hr_ndvd
  have hcop : Nat.Coprime (2 * r) (p ^ k) := (hcop2.mul_left hcop_r).pow_right k
  set m : Nat := p ^ k
  set m2 : Nat := p ^ (2 * k)
  set u : Int := Nat.gcdA (2 * r) m
  set r' : Int := (r : Int) - ((r : Int) ^ 2 - (c : Int)) * u
  have hbez : ((2 * r : Nat) : Int) * u + (m : Int) * Nat.gcdB (2 * r) m = 1 := by
    have h := Nat.gcd_eq_gcd_ab (2 * r) m
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  have hdvd_inv : (m : Int) ∣ 1 - 2 * (r : Int) * u := by
    refine ⟨Nat.gcdB (2 * r) m, ?_⟩
    push_cast at hbez
    linarith
  have hdvd_res : (m : Int) ∣ (r : Int) ^ 2 - (c : Int) := by
    simpa [Nat.cast_pow] using int_dvd_sub_of_modEq hmod
  have hm2_eq : (m2 : Int) = (m : Int) * (m : Int) := by
    dsimp only [m2, m]
    rw [two_mul, pow_add, Nat.cast_mul]
  have hdvd_next : (m2 : Int) ∣ r' ^ 2 - (c : Int) := by
    have hid :
        r' ^ 2 - (c : Int) =
          ((r : Int) ^ 2 - (c : Int)) * (1 - 2 * (r : Int) * u) +
            u ^ 2 * (((r : Int) ^ 2 - (c : Int)) * ((r : Int) ^ 2 - (c : Int))) := by
      dsimp only [r']; ring
    rw [hid, hm2_eq]
    refine dvd_add (mul_dvd_mul hdvd_res hdvd_inv) ?_
    exact dvd_mul_of_dvd_right (mul_dvd_mul hdvd_res hdvd_res) (u ^ 2)
  have hnn : 0 ≤ r' % (m2 : Int) := Int.emod_nonneg r' (Int.ofNat_ne_zero.mpr hm2_pos.ne')
  have hlt : r' % (m2 : Int) < (m2 : Int) :=
    Int.emod_lt_of_pos r' (Int.natCast_pos.mpr hm2_pos)
  have hcast : ((henselStepOdd p k c r : Nat) : Int) = r' % (m2 : Int) :=
    Int.toNat_of_nonneg hnn
  have hlt_nat : henselStepOdd p k c r < m2 := by
    exact Int.ofNat_lt.mp (by rw [hcast]; exact hlt)
  have hdvd_mod : (m2 : Int) ∣ ((henselStepOdd p k c r : Nat) : Int) - r' := by
    rw [hcast]
    refine ⟨-(r' / (m2 : Int)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod r' (m2 : Int)
    linarith
  have hdvd_sq : (m2 : Int) ∣ ((henselStepOdd p k c r : Nat) : Int) ^ 2 - (c : Int) := by
    have hsplit :
        ((henselStepOdd p k c r : Nat) : Int) ^ 2 - (c : Int) =
          (((henselStepOdd p k c r : Nat) : Int) - r') *
            (((henselStepOdd p k c r : Nat) : Int) + r') + (r' ^ 2 - (c : Int)) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left hdvd_mod _) hdvd_next
  refine ⟨modEq_of_int_dvd_sub ?_, hlt_nat⟩
  simpa [Nat.cast_pow] using hdvd_sq

/-- Iterated Newton–Hensel doubling: performs `s` steps starting from precision `p^1`, reaching
precision `p^(2^s)`. -/
def henselLiftOddSteps (p c r₀ : Nat) : Nat → Nat
  | 0 => r₀ % p
  | s + 1 => henselStepOdd p (2 ^ s) c (henselLiftOddSteps p c r₀ s)

/-- After `s` Newton–Hensel steps, `henselLiftOddSteps p c r₀ s` is a square root of `c` modulo
`p^(2^s)`. -/
theorem henselLiftOddSteps_spec {p c r₀ : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ∣ c)
    (hmod : r₀ ^ 2 ≡ c [MOD p]) :
    ∀ s : Nat, (henselLiftOddSteps p c r₀ s) ^ 2 ≡ c [MOD p ^ (2 ^ s)]
  | 0 => by
      simpa [henselLiftOddSteps] using
        (Nat.ModEq.pow 2 (Nat.mod_modEq r₀ p)).trans hmod
  | s + 1 => by
      have ih := henselLiftOddSteps_spec hp hp2 hndvd hmod s
      have hk : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hstep := (henselStepOdd_spec hp hp2 hk hndvd ih).1
      have hexp : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ, mul_comm]
      simpa [henselLiftOddSteps, hexp] using hstep

/-- Constructive odd-prime Hensel lift modulo `p^k` using `Nat.log2 k + 1` Newton doubling
steps. -/
def henselLiftOdd (p k c r₀ : Nat) : Nat :=
  henselLiftOddSteps p c r₀ (Nat.log2 k + 1) % p ^ k

/-- **Hensel Lifting Theorem for Odd Primes (`hensel_lift_mod_prime_pow`):**
given `r₀² ≡ c [MOD p]` (`p` odd prime, `p ∤ c`), `henselLiftOdd p k c r₀` uses `Nat.log2 k + 1`
Newton steps to produce `r < p^k` with `r² ≡ c [MOD p^k]`. -/
theorem hensel_lift_mod_prime_pow {p k c r₀ : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ c) (hmod : r₀ ^ 2 ≡ c [MOD p]) :
    (henselLiftOdd p k c r₀) ^ 2 ≡ c [MOD p ^ k] ∧
    henselLiftOdd p k c r₀ < p ^ k := by
  have hk_le : k ≤ 2 ^ (Nat.log2 k + 1) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · exact le_of_lt (Nat.lt_log2_self (n := k))
  have hdvd : p ^ k ∣ p ^ (2 ^ (Nat.log2 k + 1)) := Nat.pow_dvd_pow p hk_le
  have hbig := henselLiftOddSteps_spec hp hp2 hndvd hmod (Nat.log2 k + 1)
  have hmod_k : (henselLiftOddSteps p c r₀ (Nat.log2 k + 1)) ^ 2 ≡ c [MOD p ^ k] :=
    hbig.of_dvd hdvd
  refine ⟨(Nat.ModEq.pow 2 (Nat.mod_modEq _ (p ^ k))).trans hmod_k,
    Nat.mod_lt _ (pow_pos hp.pos k)⟩

/-- Constructive dyadic Hensel lifting modulo `2^k` for `c ≡ 1 [MOD 8]`. -/
def henselLiftTwo (c : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | k + 4 =>
      let r := henselLiftTwo c (k + 3)
      if r ^ 2 % 2 ^ (k + 4) = c % 2 ^ (k + 4) then r
      else (r + 2 ^ (k + 2)) % 2 ^ (k + 4)

/-- **Dyadic Hensel Lifting Theorem (`hensel_lift_mod_two_pow`):**
for every `c ≡ 1 [MOD 8]` and every `k ≥ 1`, `henselLiftTwo c k` is an odd integer `< 2^k`
whose square is congruent to `c` modulo `2^k`. -/
theorem hensel_lift_mod_two_pow {c : Nat} (hc8 : c ≡ 1 [MOD 8]) :
    ∀ k : Nat, 1 ≤ k →
      (henselLiftTwo c k) ^ 2 ≡ c [MOD 2 ^ k] ∧
      henselLiftTwo c k % 2 = 1 ∧
      henselLiftTwo c k < 2 ^ k
  | 0, hk => by omega
  | 1, _ => by
      have hc2 : c ≡ 1 [MOD 2] := hc8.of_dvd (by decide)
      refine ⟨by simpa [henselLiftTwo] using hc2.symm, by simp [henselLiftTwo],
        by simp [henselLiftTwo]⟩
  | 2, _ => by
      have hc4 : c ≡ 1 [MOD 4] := hc8.of_dvd (by decide)
      refine ⟨by simpa [henselLiftTwo] using hc4.symm, by simp [henselLiftTwo],
        by simp [henselLiftTwo]⟩
  | 3, _ => by
      refine ⟨by simpa [henselLiftTwo] using hc8.symm, by simp [henselLiftTwo],
        by simp [henselLiftTwo]⟩
  | k + 4, _ => by
      have ih := hensel_lift_mod_two_pow hc8 (k + 3) (by omega)
      set r := henselLiftTwo c (k + 3)
      have hr_mod : r ^ 2 ≡ c [MOD 2 ^ (k + 3)] := ih.1
      have hr_odd : r % 2 = 1 := ih.2.1
      have hr_lt : r < 2 ^ (k + 3) := ih.2.2
      have hlt4 : r < 2 ^ (k + 4) := lt_trans hr_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      rw [henselLiftTwo]
      split_ifs with hgood
      · exact ⟨hgood, hr_odd, hlt4⟩
      · have hpos4 : 0 < 2 ^ (k + 4) := pow_pos (by decide) (k + 4)
        have hstep_mod : (r + 2 ^ (k + 2)) ^ 2 ≡ c [MOD 2 ^ (k + 4)] := by
          -- Write `r² - c = q * 2^(k+3)` in `ℤ`; `q` must be odd because `r² ≢ c [MOD 2^(k+4)]`.
          obtain ⟨q, hq⟩ := int_dvd_sub_of_modEq hr_mod
          have hq_odd : ¬ (2 : Int) ∣ q := by
            rintro ⟨q', rfl⟩
            apply hgood
            have hmod4 : r ^ 2 ≡ c [MOD 2 ^ (k + 4)] := by
              refine modEq_of_int_dvd_sub ⟨q', ?_⟩
              have hexp : (2 ^ (k + 4) : Nat) = 2 ^ (k + 3) * 2 := by rw [pow_succ]
              rw [hexp, Nat.cast_mul, Nat.cast_ofNat]
              linarith [hq]
            exact hmod4
          have hodd_r : ∃ r0 : Int, (r : Int) = 2 * r0 + 1 := ⟨(r / 2 : Nat), by omega⟩
          have hodd_q : ∃ q0 : Int, q = 2 * q0 + 1 := by
            have hrem : q % 2 = 1 := by
              have h01 := Int.emod_two_eq_zero_or_one q
              rcases h01 with h0 | h1
              · exact absurd (Int.dvd_of_emod_eq_zero h0) hq_odd
              · exact h1
            exact ⟨q / 2, by omega⟩
          obtain ⟨r0, hr0⟩ := hodd_r
          obtain ⟨q0, hq0⟩ := hodd_q
          refine modEq_of_int_dvd_sub ?_
          have hpow1 : (2 ^ (k + 4) : Int) ∣ (2 ^ (k + 2) : Int) ^ 2 := by
            have heq : (2 ^ (k + 2) : Int) ^ 2 = (2 ^ (k + 4) : Int) * (2 ^ k : Int) := by
              rw [← pow_mul, ← pow_add]
              congr 1; omega
            exact ⟨2 ^ k, heq⟩
          have hpow2 :
              (((r + 2 ^ (k + 2) : Nat) : Int) ^ 2 - (c : Int)) =
                ((2 ^ (k + 4) : Nat) : Int) * (q0 + r0 + 1) + (2 ^ (k + 2) : Int) ^ 2 := by
            have h23 : (2 : Int) * (2 : Int) ^ (k + 2) = (2 : Int) ^ (k + 3) := by ring
            have h24 : (2 : Int) * (2 : Int) ^ (k + 3) = (2 : Int) ^ (k + 4) := by ring
            push_cast at hq ⊢
            have hsq_r : (r : Int) ^ 2 = (c : Int) + (2 : Int) ^ (k + 3) * q := by linarith
            calc ((r : Int) + (2 : Int) ^ (k + 2)) ^ 2 - (c : Int)
                = ((r : Int) ^ 2 - (c : Int)) + 2 * (r : Int) * (2 : Int) ^ (k + 2) +
                    ((2 : Int) ^ (k + 2)) ^ 2 := by ring
              _ = (2 : Int) ^ (k + 3) * q + (2 * (2 : Int) ^ (k + 2)) * (r : Int) +
                    ((2 : Int) ^ (k + 2)) ^ 2 := by rw [hsq_r]; ring
              _ = (2 : Int) ^ (k + 3) * (q + (r : Int)) + ((2 : Int) ^ (k + 2)) ^ 2 := by
                    rw [h23]; ring
              _ = (2 * (2 : Int) ^ (k + 3)) * (q0 + r0 + 1) + ((2 : Int) ^ (k + 2)) ^ 2 := by
                    rw [hr0, hq0]; ring
              _ = (2 : Int) ^ (k + 4) * (q0 + r0 + 1) + ((2 : Int) ^ (k + 2)) ^ 2 := by
                    rw [h24]
          rw [Nat.cast_pow, Nat.cast_pow]
          rw [hpow2]
          exact dvd_add (dvd_mul_right _ _) (by simpa using hpow1)
        refine ⟨(Nat.ModEq.pow 2 (Nat.mod_modEq _ _)).trans hstep_mod, ?_, Nat.mod_lt _ hpos4⟩
        have h2dvd : 2 ∣ 2 ^ (k + 4) := dvd_pow_self 2 (by omega)
        have h2k2 : 2 ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2k2, hr_odd]

/-- Product of moduli in a list of `(modulus, residue)` pairs. -/
def crtModProd (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map Prod.fst).prod

/-- Pairwise coprimality predicate on a list of `(modulus, residue)` pairs. -/
def PairwiseCoprimeMods (pairs : List (Nat × Nat)) : Prop :=
  (pairs.map Prod.fst).Pairwise Nat.Coprime

/-- Constructive iterated Chinese Remainder Theorem assembly from a list of `(modulus, root)`
pairs. -/
def crtAssemble : List (Nat × Nat) → Nat
  | [] => 0
  | (m, r) :: rest =>
      let M := crtModProd rest
      let R := crtAssemble rest
      if h : Nat.Coprime m M then
        (Nat.chineseRemainder h r R).1
      else 0

/-- Helper: coprimality of `m` with every element of `ms` implies coprimality with `ms.prod`. -/
theorem coprime_prod_of_forall {m : Nat} :
    ∀ ms : List Nat, (∀ x ∈ ms, Nat.Coprime m x) → Nat.Coprime m ms.prod
  | [], _ => Nat.coprime_one_right m
  | x :: xs, h => by
      rw [List.prod_cons]
      exact (h x List.mem_cons_self).mul_right
        (coprime_prod_of_forall xs fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **CRT Square-Root Assembly (`crt_sqrt_from_factorization`):**
given any list `pairs` of pairwise coprime moduli `m_i` with local square roots `r_i² ≡ c [MOD m_i]`,
`crtAssemble pairs` produces `r` satisfying `r² ≡ c [MOD ∏ m_i]` and `r ≡ r_i [MOD m_i]` for
every `(m_i, r_i) ∈ pairs`. -/
theorem crt_sqrt_from_factorization {c : Nat} :
    ∀ (pairs : List (Nat × Nat)),
      PairwiseCoprimeMods pairs →
      (∀ p ∈ pairs, p.2 ^ 2 ≡ c [MOD p.1]) →
      (crtAssemble pairs) ^ 2 ≡ c [MOD crtModProd pairs] ∧
      ∀ p ∈ pairs, crtAssemble pairs ≡ p.2 [MOD p.1]
  | [], _, _ => by
      refine ⟨?_, fun _ h => absurd h (List.not_mem_nil)⟩
      simp [crtModProd, Nat.modEq_one]
  | (m, r) :: rest, hpw, hroots => by
      have hpw' : (m :: rest.map Prod.fst).Pairwise Nat.Coprime := hpw
      rw [List.pairwise_cons] at hpw'
      have hcop : Nat.Coprime m (crtModProd rest) :=
        coprime_prod_of_forall (rest.map Prod.fst) hpw'.1
      have ih := crt_sqrt_from_factorization rest hpw'.2
        fun p hp => hroots p (List.mem_cons_of_mem _ hp)
      have hroot_m : r ^ 2 ≡ c [MOD m] := hroots (m, r) List.mem_cons_self
      have hasm : crtAssemble ((m, r) :: rest) =
          (Nat.chineseRemainder hcop r (crtAssemble rest)).1 := by
        simp only [crtAssemble]
        split_ifs
        rfl
      rw [hasm]
      have hcr := (Nat.chineseRemainder hcop r (crtAssemble rest)).2
      have hmod_m : (Nat.chineseRemainder hcop r (crtAssemble rest)).1 ^ 2 ≡ c [MOD m] :=
        (Nat.ModEq.pow 2 hcr.1).trans hroot_m
      have hmod_rest :
          (Nat.chineseRemainder hcop r (crtAssemble rest)).1 ^ 2 ≡ c [MOD crtModProd rest] :=
        (Nat.ModEq.pow 2 hcr.2).trans ih.1
      have hmod_all :
          (Nat.chineseRemainder hcop r (crtAssemble rest)).1 ^ 2 ≡
            c [MOD m * crtModProd rest] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_m, hmod_rest⟩
      refine ⟨by simpa [crtModProd] using hmod_all, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hcr.1
      · have hp_dvd : p.1 ∣ crtModProd rest :=
          List.dvd_prod (List.mem_map.mpr ⟨p, hmem, rfl⟩)
        exact (hcr.2.of_dvd hp_dvd).trans (ih.2 p hmem)

/-- Prime-power factorization list `[(p₁, e₁), ..., (p_k, e_k)]` yields pairwise coprime moduli
`p_i ^ e_i` whenever the primes `p_i` are pairwise distinct. -/
theorem pairwiseCoprime_primePowers :
    ∀ facs : List (Nat × Nat),
      (∀ p ∈ facs, p.1.Prime) →
      (facs.map Prod.fst).Nodup →
      PairwiseCoprimeMods (facs.map fun pe => (pe.1 ^ pe.2, 0))
  | [], _, _ => by simp [PairwiseCoprimeMods]
  | (p, e) :: rest, hprime, hnodup => by
      simp only [PairwiseCoprimeMods, List.map_cons, List.map_map, Function.comp_def]
      rw [List.pairwise_cons]
      have hnodup' : p ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
        List.nodup_cons.mp hnodup
      have hp : p.Prime := hprime (p, e) List.mem_cons_self
      constructor
      · intro m hm
        rcases List.mem_map.mp hm with ⟨⟨q, f⟩, hqmem, rfl⟩
        have hq : q.Prime := hprime (q, f) (List.mem_cons_of_mem _ hqmem)
        have hne : p ≠ q := fun heq => hnodup'.1 (List.mem_map.mpr ⟨(q, f), hqmem, heq.symm⟩)
        exact ((Nat.coprime_primes hp hq).mpr hne).pow e f
      · simpa [PairwiseCoprimeMods, List.map_map, Function.comp_def] using
          pairwiseCoprime_primePowers rest
            (fun x hx => hprime x (List.mem_cons_of_mem _ hx)) hnodup'.2

/-- End-to-end square-root construction from a prime-power factorization of an odd integer
`n = ∏ p_i^(e_i)` together with one Cipolla non-residue seed `t_i : ZMod p_i` per prime factor. -/
def sqrtFromOddFactorization (c : Nat) (facs : List (Nat × Nat × Nat)) : Nat :=
  crtAssemble (facs.map fun ⟨p, e, t⟩ =>
    let r₀ := (cipollaSqrt p (c : ZMod p) (t : ZMod p)).val
    (p ^ e, henselLiftOdd p e c r₀))

/-- **End-to-End Odd Factorization Square-Root Theorem (`sqrtFromOddFactorization_spec`):**
given distinct odd primes `p_i` with exponents `e_i`, `p_i ∤ c`, `c` a quadratic residue mod `p_i`,
and valid Cipolla seeds `t_i` (`(t_i² - c)` a non-residue mod `p_i`), `sqrtFromOddFactorization`
returns `r` with `r² ≡ c [MOD ∏ p_i^(e_i)]`. -/
theorem sqrtFromOddFactorization_spec {c : Nat} (facs : List (Nat × Nat × Nat))
    (hprime : ∀ x ∈ facs, x.1.Prime ∧ x.1 ≠ 2)
    (hnodup : (facs.map Prod.fst).Nodup)
    (hndvd : ∀ x ∈ facs, ¬ x.1 ∣ c)
    (hqr : ∀ x ∈ facs, IsSquare (c : ZMod x.1))
    (hseed : ∀ x ∈ facs,
      (x.2.2 : ZMod x.1) ^ 2 - (c : ZMod x.1) ≠ 0 ∧
      ¬ IsSquare ((x.2.2 : ZMod x.1) ^ 2 - (c : ZMod x.1))) :
    (sqrtFromOddFactorization c facs) ^ 2 ≡
      c [MOD (facs.map fun x => x.1 ^ x.2.1).prod] := by
  let pairs := facs.map fun ⟨p, e, t⟩ =>
    let r₀ := (cipollaSqrt p (c : ZMod p) (t : ZMod p)).val
    (p ^ e, henselLiftOdd p e c r₀)
  have hmods : pairs.map Prod.fst = facs.map fun x => x.1 ^ x.2.1 := by
    simp [pairs, Function.comp_def]
  have hpw : PairwiseCoprimeMods pairs := by
    have hpe : PairwiseCoprimeMods
        ((facs.map fun x => (x.1, x.2.1)).map fun pe => (pe.1 ^ pe.2, 0)) := by
      refine pairwiseCoprime_primePowers _ ?_ ?_
      · intro pe hpe
        rcases List.mem_map.mp hpe with ⟨x, hx, rfl⟩
        exact (hprime x hx).1
      · simpa [Function.comp_def] using hnodup
    simpa [PairwiseCoprimeMods, pairs, Function.comp_def] using hpe
  have hroots : ∀ q ∈ pairs, q.2 ^ 2 ≡ c [MOD q.1] := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨⟨p, e, t⟩, hx, rfl⟩
    obtain ⟨hp, hp2⟩ := hprime (p, e, t) hx
    have : Fact p.Prime := ⟨hp⟩
    have hnr : (t : ZMod p) ^ 2 - (c : ZMod p) ∈ quadNonResidues p :=
      mem_quadNonResidues.mpr (hseed (p, e, t) hx)
    have hcip := (cipolla_sqrt_correct hp2 (hqr _ hx) hnr).2
    have hr0_mod : ((cipollaSqrt p (c : ZMod p) (t : ZMod p)).val) ^ 2 ≡ c [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hcip
    exact (hensel_lift_mod_prime_pow hp hp2 (hndvd _ hx) hr0_mod).1
  have hcrt := (crt_sqrt_from_factorization pairs hpw hroots).1
  simpa [sqrtFromOddFactorization, crtModProd, hmods] using hcrt

end PNP.QuadraticResiduesAndCipollaCore
