/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smol93ExactModAndMajDegreeCore
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Beck–Li (2013) One-Sided Error Immunity Core: Composite Reduction, `MOD_q` `⌈n/2⌉`, & Symmetrization

This module formalizes Sections 2–4 of Chris Beck and Yuan Li, *"Represent MOD function by low degree
polynomial with unbounded one-sided error"*, `arXiv:1304.0713v1`
(`https://doi.org/10.48550/arXiv.1304.0713`), anchored directly on the Boolean-cube polynomial algebra
in `PNP.Smol93HilbertDimensionCore` and `PNP.Smol93ExactModAndMajDegreeCore`:

1. **Boolean Ideals, One-Sided Immunity, & Weak Mod-`m` Representation (`Section 1`):**
   - Defines the polynomial ideal `InBoolIdeal F f g` (`∀ x, f x = false → g x = 0`), proves
     Observation 3.2 (`g ∈ ⟨f⟩ ↔ g = g · f`), and defines one-sided immunity bounds
     (`HasImmunityGe`, `HasImmunityLe`, `HasExactImmunity`) and integer multilinear weak mod-`m`
     representation (`IntMLPoly`, `WeakRepModM`).
   - Proves **Lemma 2.1 (`bl13_lem2_1_composite_mod_reduction`)**: a Boolean function admits a weak
     mod-`m` multilinear representation of degree `≤ d` (`m ≥ 2`) if and only if it admits a weak
     mod-`p` representation of degree `≤ d` for some prime divisor `p ∣ m` (equivalently,
     `weak-deg_m(f) = min_{p ∣ m} weak-deg_p(f)`).
2. **Root-of-Unity Coordinate Bases & `Theorem 3.4` (`Section 2`):**
   - Establishes invertibility and degree preservation of affine Boolean coordinate bases
     `y_i = 1 + a · x_i` (`a ≠ 0`), proves Observation 3.3 (`f ∈ ⟨χ_q⟩ → f = f · ∏ y'_i`), and
     proves **Theorem 3.4 (`bl13_thm3_4_modQ_immunity`)**: over every field `F` where `q ≥ 2` has a
     divisor `r ≥ 2` with `(r : F) ≠ 0` (in particular every `𝔽_p` with `p ∤ q`, including composite
     `q`!), every nonzero polynomial in `⟨χ_q⟩` has degree at least `⌈n/2⌉ = (n + 1) / 2`.
   - Proves the composite weak mod-`m` corollary (`bl13_thm3_4_composite_modm_immunity`), the tight
     `2q ∣ n` witness `∏_{i < n/2} (x_{2i} - x_{2i+1})` (fixing the paper's `i = 0` and
     `q ∤ |x|` typographical slips), and the `⌈n/2⌉` immunity upper bound for `¬χ_q` over `F`
     (descending from the root-of-unity extension via an `F`-linear functional).
3. **Characteristic-Free Pair-Antisymmetric Symmetrization (`Section 3`):**
   - Proves **Lemma 4.1 (`bl13_lem4_1_symmetrization`)** and **Corollary 4.2
     (`bl13_cor4_2_symmetrization_iff`)** over arbitrary fields of arbitrary characteristic (including
     characteristic `2`): the minimum degree of a nonzero polynomial in a symmetric ideal `⟨f⟩` is
     attained by `g'(x_{2ℓ}, ..., x_{n-1}) · ∏_{i < ℓ} (x_{2i} - x_{2i+1})` with `g'` symmetric in
     `⟨f|_{ρ_ℓ}⟩`.
-/

set_option autoImplicit false

namespace PNP.BL13ModQIdealImmunityCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore

/-! ## Section 1: Boolean Ideals, One-Sided Immunity, & Lemma 2.1 (Composite Modulus) -/

/-- Membership in the ideal `⟨f⟩` of `FuncSpace F n`: `g` vanishes on every zero input of `f`. -/
def InBoolIdeal (F : Type*) [Semiring F] {n : Nat} (f : Cube n → Bool) (g : FuncSpace F n) : Prop :=
  ∀ x : Cube n, f x = false → g x = 0

/-- Field-valued indicator function associated to a Boolean function `f : Cube n → Bool`. -/
def boolFunToField (F : Type*) [Semiring F] {n : Nat} (f : Cube n → Bool) : FuncSpace F n :=
  fun x => boolToField F (f x)

/-- **Observation 3.2 (Beck–Li 2013):** `g ∈ ⟨f⟩` iff `g = g · f` iff `∃ h, g = h · f`. -/
theorem bl13_obs3_2_ideal_iff (F : Type*) [Ring F] {n : Nat}
    (f : Cube n → Bool) (g : FuncSpace F n) :
    (InBoolIdeal F f g ↔ g = g * boolFunToField F f) ∧
    (InBoolIdeal F f g ↔ ∃ h : FuncSpace F n, g = h * boolFunToField F f) := by
  have h1 : InBoolIdeal F f g ↔ g = g * boolFunToField F f := by
    constructor
    · intro h
      funext x
      change g x = g x * boolToField F (f x)
      cases hfx : f x
      · rw [h x hfx, boolToField_false, mul_zero]
      · rw [boolToField_true, mul_one]
    · intro h x hfx
      have hx := congrFun h x
      change g x = g x * boolToField F (f x) at hx
      rw [hfx, boolToField_false, mul_zero] at hx
      exact hx
  have h2 : InBoolIdeal F f g ↔ ∃ h : FuncSpace F n, g = h * boolFunToField F f := by
    constructor
    · intro hg
      exact ⟨g, h1.mp hg⟩
    · rintro ⟨h, rfl⟩ x hfx
      change h x * boolToField F (f x) = 0
      rw [hfx, boolToField_false, mul_zero]
  exact ⟨h1, h2⟩

/-- Pointwise field homomorphism preserves ideal membership `InBoolIdeal`. -/
theorem inBoolIdeal_comp_ringHom {F K : Type*} [Semiring F] [Semiring K] (φ : F →+* K)
    {n : Nat} {f : Cube n → Bool} {g : FuncSpace F n} (hg : InBoolIdeal F f g) :
    InBoolIdeal K f (fun x => φ (g x)) := by
  intro x hfx
  dsimp only
  rw [hg x hfx, map_zero]

/-- `InBoolIdeal F f` is closed under subtraction. -/
theorem inBoolIdeal_sub {F : Type*} [Ring F] {n : Nat} {f : Cube n → Bool}
    {g₁ g₂ : FuncSpace F n} (h₁ : InBoolIdeal F f g₁) (h₂ : InBoolIdeal F f g₂) :
    InBoolIdeal F f (g₁ - g₂) := by
  intro x hfx
  change g₁ x - g₂ x = 0
  rw [h₁ x hfx, h₂ x hfx, sub_zero]

/-- Lower bound `imm_F(f) ≥ d`: every polynomial in `⟨f⟩` of degree `< d` is identically `0`. -/
def HasImmunityGe (F : Type*) [Field F] {n : Nat} (f : Cube n → Bool) (d : Nat) : Prop :=
  ∀ k < d, ∀ g : FuncSpace F n, g ∈ PolyLe F n k → InBoolIdeal F f g → g = 0

/-- Upper bound `imm_F(f) ≤ d`: there exists a nonzero polynomial in `⟨f⟩` of degree `≤ d`. -/
def HasImmunityLe (F : Type*) [Field F] {n : Nat} (f : Cube n → Bool) (d : Nat) : Prop :=
  ∃ g : FuncSpace F n, g ∈ PolyLe F n d ∧ InBoolIdeal F f g ∧ g ≠ 0

/-- Exact immunity `imm_F(f) = d`: both `imm_F(f) ≥ d` and `imm_F(f) ≤ d`. -/
def HasExactImmunity (F : Type*) [Field F] {n : Nat} (f : Cube n → Bool) (d : Nat) : Prop :=
  HasImmunityGe F f d ∧ HasImmunityLe F f d

/-- Multilinear integer polynomial represented by its monomial coefficient map `Finset (Fin n) → ℤ`. -/
abbrev IntMLPoly (n : Nat) := Finset (Fin n) → Int

/-- Evaluate an integer multilinear polynomial on a Boolean input `x : Cube n`. -/
def IntMLPoly.eval {n : Nat} (g : IntMLPoly n) (x : Cube n) : Int :=
  ∑ T : Finset (Fin n), g T * (if ∀ i ∈ T, x i = true then 1 else 0)

/-- Degree bound `deg(g) ≤ d` for an integer multilinear polynomial. -/
def IntMLPoly.degLe {n : Nat} (g : IntMLPoly n) (d : Nat) : Prop :=
  ∀ T : Finset (Fin n), d < T.card → g T = 0

/-- Weak mod-`m` representation (Green 2000; Beck–Li 2013 §2): `g` is nonzero modulo `m` on `{0, 1}^n`
and vanishes modulo `m` on every input with `f x = false`. -/
def WeakRepModM (m : Nat) {n : Nat} (f : Cube n → Bool) (g : IntMLPoly n) : Prop :=
  (∃ x : Cube n, ¬ ((m : Int) ∣ g.eval x)) ∧
  (∀ x : Cube n, f x = false → ((m : Int) ∣ g.eval x))

/-- Existence of a weak mod-`m` representation of `f` of degree at most `d`. -/
def HasWeakRepModMLe (m : Nat) {n : Nat} (f : Cube n → Bool) (d : Nat) : Prop :=
  ∃ g : IntMLPoly n, g.degLe d ∧ WeakRepModM m f g

private theorem intMLPoly_eval_indicatorVec {n : Nat} (g : IntMLPoly n) (T : Finset (Fin n)) :
    g.eval (indicatorVec T) = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ T), g U := by
  dsimp only [IntMLPoly.eval]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U _
  have hiff : (∀ i ∈ U, indicatorVec T i = true) ↔ U ⊆ T := by
    simp [indicatorVec, Finset.subset_iff]
  by_cases hsub : U ⊆ T
  · simp only [hsub, hiff, ↓reduceIte, mul_one]
  · simp only [hsub, hiff, ↓reduceIte, mul_zero]

private theorem intMLPoly_coeffs_dvd_of_eval_dvd {n : Nat} (m : Int) (g : IntMLPoly n)
    (hvan : ∀ x : Cube n, m ∣ g.eval x) :
    ∀ T : Finset (Fin n), m ∣ g T := by
  intro T
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ k ih =>
    have heval := hvan (indicatorVec T)
    rw [intMLPoly_eval_indicatorVec] at heval
    have hsplit : Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ T) =
        insert T (Finset.univ.filter (fun U : Finset (Fin n) => U ⊂ T)) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.ssubset_iff_subset_ne]
      constructor
      · intro hsub
        by_cases hEq : U = T
        · exact Or.inl hEq
        · exact Or.inr ⟨hsub, hEq⟩
      · rintro (rfl | ⟨hsub, _⟩)
        · exact Finset.Subset.refl _
        · exact hsub
    have hnotmem : T ∉ Finset.univ.filter (fun U : Finset (Fin n) => U ⊂ T) := by simp
    rw [hsplit, Finset.sum_insert hnotmem] at heval
    have hrest : m ∣ ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => U ⊂ T), g U := by
      apply Finset.dvd_sum
      intro U hU
      have hssub : U ⊂ T := (Finset.mem_filter.mp hU).2
      have hlt : U.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hssub
      exact ih U.card hlt U rfl
    exact (dvd_add_left hrest).mp heval

private theorem exists_prime_pow_factor_coprime {m : Nat} (hm : 2 ≤ m) :
    ∃ (p e r : Nat), p.Prime ∧ 1 ≤ e ∧ ¬ p ∣ r ∧ m = p ^ e * r := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ m := Nat.minFac_dvd m
  suffices h : ∀ k : Nat, 1 ≤ k → ∃ e r : Nat, ¬ p ∣ r ∧ k = p ^ e * r by
    obtain ⟨e, r, hnr, hm_eq⟩ := h m (by omega)
    have he : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, one_mul] at hm_eq
      rw [← hm_eq] at hnr
      exact hnr hdvd
    exact ⟨p, e, r, hp, he, hnr, hm_eq⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1
    by_cases hpk : p ∣ k
    · rcases hpk with ⟨k', rfl⟩
      have hk'_pos : 1 ≤ k' := by
        rcases k' with _ | k'
        · simp at hk1
        · omega
      have hlt : k' < p * k' := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨e, r, hnr, heq⟩ := ih k' hlt hk'_pos
      refine ⟨e + 1, r, hnr, ?_⟩
      rw [heq, pow_succ']
      ring
    · exact ⟨0, k, hpk, by simp⟩

private theorem exists_prime_pow_not_dvd_int {m : Nat} (hm : 2 ≤ m) {v : Int}
    (hndvd : ¬ ((m : Int) ∣ v)) :
    ∃ (p e : Nat), p.Prime ∧ 1 ≤ e ∧ p ^ e ∣ m ∧ ¬ (((p ^ e : Nat) : Int) ∣ v) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨p, e, r, hp, he, hnr, hm_eq⟩ := exists_prime_pow_factor_coprime hm
    by_cases hpe : ((p ^ e : Nat) : Int) ∣ v
    · have hr_ndvd : ¬ ((r : Int) ∣ v) := by
        intro hrv
        have hcop_nat : Nat.Coprime (p ^ e) r :=
          (hp.coprime_iff_not_dvd.mpr hnr).pow_left e
        have hcop_int : IsCoprime ((p ^ e : Nat) : Int) (r : Int) :=
          Nat.isCoprime_iff_coprime.mpr hcop_nat
        have hmul : (((p ^ e : Nat) : Int) * (r : Int)) ∣ v :=
          hcop_int.mul_dvd hpe hrv
        have hcast : (m : Int) = ((p ^ e : Nat) : Int) * (r : Int) := by
          rw [hm_eq, Nat.cast_mul]
        rw [← hcast] at hmul
        exact hndvd hmul
      have hr2 : 2 ≤ r := by
        rcases r with _ | _ | r
        · simp at hm_eq; omega
        · exfalso; exact hr_ndvd (by simp)
        · omega
      have hpe2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hr_lt : r < m := by nlinarith
      obtain ⟨p', e', hp', he', hdiv_r, hndvd'⟩ := ih r hr_lt hr2 hr_ndvd
      exact ⟨p', e', hp', he', dvd_trans hdiv_r ⟨p ^ e, by rw [hm_eq, mul_comm]⟩, hndvd'⟩
    · exact ⟨p, e, hp, he, ⟨r, hm_eq⟩, hpe⟩

private theorem prime_pow_weak_descent {p n d : Nat} (hp : p.Prime) (f : Cube n → Bool) :
    ∀ (e : Nat), 1 ≤ e →
      ∀ g : IntMLPoly n, g.degLe d →
        (∃ x : Cube n, ¬ (((p ^ e : Nat) : Int) ∣ g.eval x)) →
        (∀ x : Cube n, f x = false → (((p ^ e : Nat) : Int) ∣ g.eval x)) →
      HasWeakRepModMLe p f d := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro _ g hdeg ⟨x₀, hx₀⟩ hzero
    by_cases hmodp : ∃ x : Cube n, ¬ ((p : Int) ∣ g.eval x)
    · refine ⟨g, hdeg, hmodp, ?_⟩
      intro x hfx
      have h1 : (((p ^ (e + 1) : Nat) : Int)) ∣ g.eval x := hzero x hfx
      have hp_dvd : (p : Int) ∣ ((p ^ (e + 1) : Nat) : Int) := by
        refine ⟨((p ^ e : Nat) : Int), ?_⟩
        rw [pow_succ', Nat.cast_mul]
      exact dvd_trans hp_dvd h1
    · push Not at hmodp
      have he_pos : 1 ≤ e := by
        rcases e with _ | e
        · exfalso
          rw [pow_one] at hx₀
          exact hx₀ (hmodp x₀)
        · omega
      have hcoeff : ∀ T : Finset (Fin n), (p : Int) ∣ g T :=
        intMLPoly_coeffs_dvd_of_eval_dvd (p : Int) g hmodp
      let g' : IntMLPoly n := fun T => g T / (p : Int)
      have hg_eq : ∀ T : Finset (Fin n), g T = (p : Int) * g' T := fun T =>
        (Int.mul_ediv_cancel' (hcoeff T)).symm
      have heval_eq : ∀ x : Cube n, g.eval x = (p : Int) * g'.eval x := by
        intro x
        dsimp only [IntMLPoly.eval]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T _
        rw [hg_eq T, mul_assoc]
      have hdeg' : g'.degLe d := by
        intro T hT
        have h0 := hdeg T hT
        dsimp only [g']
        rw [h0, Int.zero_ediv]
      have hp_ne : (p : Int) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hx₀' : ¬ (((p ^ e : Nat) : Int) ∣ g'.eval x₀) := by
        intro hd
        apply hx₀
        rw [heval_eq x₀]
        rcases hd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hk, pow_succ', Nat.cast_mul, mul_assoc]
      have hzero' : ∀ x : Cube n, f x = false → (((p ^ e : Nat) : Int) ∣ g'.eval x) := by
        intro x hfx
        have h1 := hzero x hfx
        rw [heval_eq x, pow_succ', Nat.cast_mul] at h1
        exact (mul_dvd_mul_iff_left hp_ne).mp h1
      exact ih he_pos g' hdeg' ⟨x₀, hx₀'⟩ hzero'

/-- **Lemma 2.1 (Beck–Li 2013 — Composite Modulus Weak-Degree Reduction):**
For every composite or prime modulus `m ≥ 2`, a Boolean function `f : Cube n → Bool` admits a weak
mod-`m` multilinear polynomial representation of degree `≤ d` if and only if it admits a weak mod-`p`
representation of degree `≤ d` for some prime divisor `p ∣ m`. -/
theorem bl13_lem2_1_composite_mod_reduction {m n d : Nat} (hm : 2 ≤ m) (f : Cube n → Bool) :
    HasWeakRepModMLe m f d ↔ ∃ p : Nat, p.Prime ∧ p ∣ m ∧ HasWeakRepModMLe p f d := by
  constructor
  · rintro ⟨g, hdeg, ⟨x₀, hx₀⟩, hzero⟩
    obtain ⟨p, e, hp, he, hpe_dvd, hx₀_pe⟩ := exists_prime_pow_not_dvd_int hm hx₀
    have hzero_pe : ∀ x : Cube n, f x = false → (((p ^ e : Nat) : Int) ∣ g.eval x) := by
      intro x hfx
      have hcast : (((p ^ e : Nat) : Int)) ∣ (m : Int) := Int.ofNat_dvd.mpr hpe_dvd
      exact dvd_trans hcast (hzero x hfx)
    have hp_dvd_m : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpe_dvd
    exact ⟨p, hp, hp_dvd_m, prime_pow_weak_descent hp f e he g hdeg ⟨x₀, hx₀_pe⟩ hzero_pe⟩
  · rintro ⟨p, hp, hp_dvd, g', hdeg', ⟨x₀, hx₀⟩, hzero'⟩
    rcases hp_dvd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      rcases k with _ | k
      · simp at hk; omega
      · omega
    have hk_ne : (k : Int) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
    let g : IntMLPoly n := fun T => (k : Int) * g' T
    have heval : ∀ x : Cube n, g.eval x = (k : Int) * g'.eval x := by
      intro x
      dsimp only [IntMLPoly.eval, g]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    refine ⟨g, fun T hT => by dsimp [g]; rw [hdeg' T hT, mul_zero], ?_, ?_⟩
    · refine ⟨x₀, ?_⟩
      intro hdvd
      rw [heval x₀, hk, Nat.cast_mul, mul_comm (p : Int) (k : Int)] at hdvd
      exact hx₀ ((mul_dvd_mul_iff_left hk_ne).mp hdvd)
    · intro x hfx
      rw [heval x, hk, Nat.cast_mul, mul_comm (p : Int) (k : Int)]
      exact mul_dvd_mul_left (k : Int) (hzero' x hfx)

/-- Equivalence between prime weak mod-`p` degree `≤ d` and field immunity `HasImmunityLe (ZMod p)`. -/
theorem hasWeakRepModMLe_prime_iff_immunityLe {p n d : Nat} [Fact p.Prime] (f : Cube n → Bool) :
    HasWeakRepModMLe p f d ↔ HasImmunityLe (ZMod p) f d := by
  constructor
  · rintro ⟨g, hdeg, ⟨x₀, hx₀⟩, hzero⟩
    let P : FuncSpace (ZMod p) n := fun x => (g.eval x : ZMod p)
    have hP_eq : P = ∑ T : Finset (Fin n), (g T : ZMod p) • monomialFun (ZMod p) T := by
      funext x
      dsimp only [P, IntMLPoly.eval]
      rw [Finset.sum_apply, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro T _
      simp only [Pi.smul_apply, smul_eq_mul, monomialFun_eq_ite, Int.cast_mul]
      split_ifs <;> simp
    have hP_mem : P ∈ PolyLe (ZMod p) n d := by
      rw [mem_polyLe_iff_exists_coeffs]
      refine ⟨fun T => (g T : ZMod p), ?_, hP_eq⟩
      intro T hT
      dsimp only
      rw [hdeg T (by omega), Int.cast_zero]
    have hP_ideal : InBoolIdeal (ZMod p) f P := by
      intro x hfx
      dsimp only [P]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval x) p).mpr (hzero x hfx)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hx : P x₀ = 0 := congrFun h0 x₀
      exact hx₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval x₀) p).mp hx)
    exact ⟨P, hP_mem, hP_ideal, hP_ne⟩
  · rintro ⟨P, hP_mem, hP_ideal, hP_ne⟩
    rcases (mem_polyLe_iff_exists_coeffs (ZMod p) P).mp hP_mem with ⟨c, hc_out, hP_eq⟩
    let g : IntMLPoly n := fun T => ((c T).val : Int)
    have hcast : ∀ x : Cube n, (g.eval x : ZMod p) = P x := by
      intro x
      rw [hP_eq, Finset.sum_apply]
      dsimp only [IntMLPoly.eval, g]
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro T _
      simp only [Pi.smul_apply, smul_eq_mul, monomialFun_eq_ite, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      split_ifs <;> simp
    have hdeg : g.degLe d := by
      intro T hT
      dsimp only [g]
      rw [hc_out T (by omega), ZMod.val_zero, Nat.cast_zero]
    have hex : ∃ x : Cube n, ¬ ((p : Int) ∣ g.eval x) := by
      have hexP : ∃ x : Cube n, P x ≠ 0 := by
        by_contra h
        push Not at h
        exact hP_ne (funext h)
      rcases hexP with ⟨x₀, hx₀⟩
      refine ⟨x₀, fun hd => hx₀ ?_⟩
      rw [← hcast x₀]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval x₀) p).mpr hd
    have hzero : ∀ x : Cube n, f x = false → ((p : Int) ∣ g.eval x) := by
      intro x hfx
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval x) p).mp
      rw [hcast x]
      exact hP_ideal x hfx
    exact ⟨g, hdeg, hex, hzero⟩

/-! ## Section 2: Root-of-Unity Coordinate Bases & Theorem 3.4 (`imm(χ_q) ≥ ⌈n/2⌉`) -/

/-- Shifted Boolean coordinate `y_i(x) = 1 + a * x_i` in `FuncSpace K n`. -/
def yCoord (K : Type*) [Field K] {n : Nat} (a : K) (i : Fin n) : FuncSpace K n :=
  fun x => 1 + a * boolToField K (x i)

/-- Product monomial `∏_{i ∈ T} y_i` in the shifted coordinate basis `y_i = 1 + a * x_i`. -/
def yMonomial (K : Type*) [Field K] {n : Nat} (a : K) (T : Finset (Fin n)) : FuncSpace K n :=
  ∏ i ∈ T, yCoord K a i

/-- Every shifted monomial `yMonomial K a T` has degree at most `T.card`. -/
theorem yMonomial_mem_polyLe (K : Type*) [Field K] {n : Nat} (a : K) (T : Finset (Fin n)) :
    yMonomial K a T ∈ PolyLe K n T.card := by
  have h := polyLe_prod_mem K T (fun i => yCoord K a i) (fun _ => 1)
    (fun i _ => affine_coord_mem_polyLe K 1 a i)
  simpa [yMonomial] using h

private theorem mul_yCoord_sub_one_mem_span (K : Type*) [Field K] (a : K) {n : Nat}
    {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) {g : FuncSpace K n}
    (hg : g ∈ Submodule.span K
      (Set.range (fun U : {U : Finset (Fin n) // U ⊆ S} => yMonomial K a U.1))) :
    (yCoord K a j - (1 : FuncSpace K n)) * g ∈
      Submodule.span K
        (Set.range (fun U : {U : Finset (Fin n) // U ⊆ insert j S} => yMonomial K a U.1)) := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨U, hUS⟩, rfl⟩
    have hjU : j ∉ U := fun h => hj (hUS h)
    have hmul : (yCoord K a j - (1 : FuncSpace K n)) * yMonomial K a U =
        yMonomial K a (insert j U) - yMonomial K a U := by
      rw [sub_mul, one_mul]
      dsimp only [yMonomial]
      rw [Finset.prod_insert hjU]
    rw [hmul]
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨⟨insert j U, Finset.insert_subset_insert j hUS⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨U, Finset.Subset.trans hUS (Finset.subset_insert j S)⟩, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c f _ ihf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihf

private theorem monomialFun_mem_span_yMonomial_subset (K : Type*) [Field K] {a : K} (ha : a ≠ 0)
    {n : Nat} (S : Finset (Fin n)) :
    monomialFun K S ∈
      Submodule.span K (Set.range (fun U : {U : Finset (Fin n) // U ⊆ S} =>
        yMonomial K a U.1)) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : monomialFun K (∅ : Finset (Fin n)) = yMonomial K a ∅ := by
      rw [monomialFun_empty]; simp [yMonomial]
    rw [h1]
    exact Submodule.subset_span ⟨⟨∅, Finset.Subset.refl _⟩, rfl⟩
  | insert j S hj ih =>
    have hsplit : monomialFun K (insert j S) =
        (a⁻¹ • (yCoord K a j - (1 : FuncSpace K n))) * monomialFun K S := by
      funext x
      change (∏ i ∈ insert j S, boolToField K (x i)) =
        (a⁻¹ * (1 + a * boolToField K (x j) - 1)) * ∏ i ∈ S, boolToField K (x i)
      rw [Finset.prod_insert hj]
      field_simp [ha]
      ring
    rw [hsplit, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (mul_yCoord_sub_one_mem_span K a hj ih)

/-- For `a ≠ 0`, shifted monomials `yMonomial K a T` (`|T| ≤ d`) span `PolyLe K n d`. -/
theorem polyLe_eq_span_yMonomial (K : Type*) [Field K] {a : K} (ha : a ≠ 0) (n d : Nat) :
    PolyLe K n d =
      Submodule.span K (Set.range (fun T : {T : Finset (Fin n) // T.card ≤ d} =>
        yMonomial K a T.1)) := by
  apply le_antisymm
  · rw [PolyLe, Submodule.span_le]
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    have hmem := monomialFun_mem_span_yMonomial_subset K ha T
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨⟨U, hUT⟩, rfl⟩
    exact ⟨⟨U, le_trans (Finset.card_le_card hUT) hT⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    exact polyLe_mono K hT (yMonomial_mem_polyLe K a T)

/-- For `a ≠ 0`, the `2^n` shifted monomials `yMonomial K a T` are linearly independent over `K`. -/
theorem yMonomial_linearIndependent (K : Type*) [Field K] {a : K} (ha : a ≠ 0) (n : Nat) :
    LinearIndependent K (fun T : Finset (Fin n) => yMonomial K a T) := by
  let φ : (Finset (Fin n) → K) →ₗ[K] FuncSpace K n :=
    { toFun := fun c => ∑ T : Finset (Fin n), c T • yMonomial K a T
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective φ := by
    intro f
    have hf : f ∈ Submodule.span K
        (Set.range (fun T : {T : Finset (Fin n) // T.card ≤ n} => yMonomial K a T.1)) := by
      rw [← polyLe_eq_span_yMonomial K ha n n, polyLe_eq_top_of_ge K (le_refl n)]
      trivial
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨T, _⟩, rfl⟩
      refine ⟨fun U => if U = T then 1 else 0, ?_⟩
      change (∑ U : Finset (Fin n), (if U = T then (1 : K) else 0) • yMonomial K a U) =
        yMonomial K a T
      rw [Finset.sum_eq_single T]
      · simp
      · intro U _ hne; simp [hne]
      · simp
    | zero => exact ⟨0, by simp [φ]⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      rcases ih₂ with ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, map_add φ c₁ c₂⟩
    | smul r x _ ih =>
      rcases ih with ⟨c, rfl⟩
      exact ⟨r • c, map_smul φ r c⟩
  have hdim : Module.finrank K (Finset (Fin n) → K) = Module.finrank K (FuncSpace K n) := by
    rw [Module.finrank_pi_fintype, finrank_funcSpace]
    simp [Fintype.card_finset, Fintype.card_fin]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 : c = 0 := hinj (by simpa [φ] using hc)
  intro T
  exact congrFun hc0 T

/-- Every element of `PolyLe K n d` expands in the `yMonomial K a` basis (`a ≠ 0`) with zero
coefficients above degree `d`. -/
theorem mem_polyLe_iff_exists_yCoeffs (K : Type*) [Field K] {a : K} (ha : a ≠ 0)
    {n d : Nat} (P : FuncSpace K n) :
    P ∈ PolyLe K n d ↔
      ∃ c : Finset (Fin n) → K,
        (∀ T : Finset (Fin n), ¬ T.card ≤ d → c T = 0) ∧
        P = ∑ T : Finset (Fin n), c T • yMonomial K a T := by
  rw [polyLe_eq_span_yMonomial K ha n d]
  constructor
  · intro hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨T, hT⟩, rfl⟩
      refine ⟨fun U => if U = T then 1 else 0, ?_, ?_⟩
      · intro U hUd
        have hne : U ≠ T := fun h => hUd (h ▸ hT)
        simp [hne]
      · rw [Finset.sum_eq_single T]
        · simp
        · intro U _ hne; simp [hne]
        · simp
    | zero => exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁, rfl⟩
      rcases ih₂ with ⟨c₂, hc₂, rfl⟩
      refine ⟨fun U => c₁ U + c₂ U, fun U hU => by simp [hc₁ U hU, hc₂ U hU], ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    | smul r x _ ih =>
      rcases ih with ⟨c, hc, rfl⟩
      refine ⟨fun U => r * c U, fun U hU => by simp [hc U hU], ?_⟩
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro U _
      rw [mul_smul]
  · rintro ⟨c, hc, rfl⟩
    apply Submodule.sum_mem
    intro T _
    by_cases hTd : T.card ≤ d
    · exact Submodule.smul_mem _ (c T) (Submodule.subset_span ⟨⟨T, hTd⟩, rfl⟩)
    · rw [hc T hTd, zero_smul]
      exact Submodule.zero_mem _

/-- Inverse coordinate identity: `yCoord K (ω - 1) i * yCoord K (ω⁻¹ - 1) i = 1` for `ω ≠ 0`. -/
theorem yCoord_mul_inv (K : Type*) [Field K] {ω : K} (hω0 : ω ≠ 0) {n : Nat} (i : Fin n) :
    yCoord K (ω - 1) i * yCoord K (ω⁻¹ - 1) i = (1 : FuncSpace K n) := by
  funext x
  change (1 + (ω - 1) * boolToField K (x i)) * (1 + (ω⁻¹ - 1) * boolToField K (x i)) = 1
  cases x i
  · simp
  · simp only [boolToField_true, mul_one, add_sub_cancel]
    exact mul_inv_cancel₀ hω0

/-- Complement-monomial identity: `yMonomial (ω - 1) S * yMonomial (ω⁻¹ - 1) univ = yMonomial (ω⁻¹ - 1) Sᶜ`. -/
theorem yMonomial_mul_inv_univ (K : Type*) [Field K] {ω : K} (hω0 : ω ≠ 0)
    {n : Nat} (S : Finset (Fin n)) :
    yMonomial K (ω - 1) S * yMonomial K (ω⁻¹ - 1) Finset.univ = yMonomial K (ω⁻¹ - 1) Sᶜ := by
  dsimp only [yMonomial]
  have huniv : Finset.univ = S ∪ Sᶜ := (Finset.union_compl S).symm
  rw [huniv, Finset.prod_union disjoint_compl_right, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hones : ∏ i ∈ S, (yCoord K (ω - 1) i * yCoord K (ω⁻¹ - 1) i) = 1 :=
    Finset.prod_eq_one fun i _ => yCoord_mul_inv K hω0 i
  rw [hones, one_mul]

/-- Evaluating the full product `yMonomial K (ω - 1) univ` at `x` yields `ω ^ |x|`. -/
theorem yMonomial_univ_eval (K : Type*) [Field K] (ω : K) {n : Nat} (x : Cube n) :
    yMonomial K (ω - 1) Finset.univ x = ω ^ hammingWeight x := by
  dsimp only [yMonomial, hammingWeight]
  rw [Finset.prod_apply]
  have hsplit : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun i => x i = true) ∪ Finset.univ.filter (fun i => x i ≠ true) := by
    ext i; simp
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => x i = true))
      (Finset.univ.filter (fun i : Fin n => x i ≠ true)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have htrue : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), yCoord K (ω - 1) i x =
      ω ^ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
    have hconst : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), yCoord K (ω - 1) i x =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n => x i = true), ω := by
      apply Finset.prod_congr rfl
      intro i hi
      have hxi := (Finset.mem_filter.mp hi).2
      dsimp only [yCoord]
      rw [hxi, boolToField_true, mul_one, add_sub_cancel]
    rw [hconst, Finset.prod_const]
  have hfalse : ∏ i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ true), yCoord K (ω - 1) i x = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hxi : x i = false := by
      cases hx : x i
      · rfl
      · exfalso; exact (Finset.mem_filter.mp hi).2 hx
    dsimp only [yCoord]
    rw [hxi, boolToField_false, mul_zero, add_zero]
  conv_lhs => rw [hsplit]
  rw [Finset.prod_union hdisj, htrue, hfalse, mul_one]

/-- **Observation 3.3 (Beck–Li 2013):** If `ω^q = 1` and `f ∈ ⟨χ_q⟩`, then
`f = f * ∏_i y'_i` where `y'_i = 1 + (ω⁻¹ - 1) x_i`. -/
theorem bl13_obs3_3_mul_inv_univ (K : Type*) [Field K] {ω : K} {q n : Nat}
    (hωq : ω ^ q = 1) (f : FuncSpace K n) (hf : InBoolIdeal K (modQZeroBool q n) f) :
    f * yMonomial K (ω⁻¹ - 1) Finset.univ = f := by
  funext x
  change f x * yMonomial K (ω⁻¹ - 1) Finset.univ x = f x
  by_cases hdiv : hammingWeight x % q = 0
  · rw [yMonomial_univ_eval]
    rcases Nat.dvd_iff_mod_eq_zero.mpr hdiv with ⟨k, hk⟩
    rw [hk, pow_mul, inv_pow, hωq, inv_one, one_pow, mul_one]
  · have hfalse : modQZeroBool q n x = false := by simp [modQZeroBool, hdiv]
    rw [hf x hfalse, zero_mul]

/-- **Theorem 3.4 (Beck–Li 2013 — Given a Nontrivial `q`-th Root of Unity):**
Over any field `K` with `ω^q = 1`, `ω ≠ 1`, every polynomial `f ∈ ⟨χ_q⟩` of degree `< ⌈n/2⌉`
is identically zero. -/
theorem bl13_thm3_4_modQ_immunity_with_root (K : Type*) [Field K] {ω : K} {q n : Nat}
    (hωq : ω ^ q = 1) (hωne : ω ≠ 1) (hq : 1 ≤ q) :
    HasImmunityGe K (modQZeroBool q n) ((n + 1) / 2) := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hωq
    exact zero_ne_one hωq
  have ha1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hωne
  have ha2 : ω⁻¹ - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hinv
    have : ω = 1 := by
      have h1 := congrArg (fun z => ω * z) hinv
      simpa [mul_inv_cancel₀ hω0] using h1.symm
    exact hωne this
  intro d hd f hf_deg hf_ideal
  rcases (mem_polyLe_iff_exists_yCoeffs K ha1 f).mp hf_deg with ⟨c, hc_out, hf_c⟩
  rcases (mem_polyLe_iff_exists_yCoeffs K ha2 f).mp hf_deg with ⟨b, hb_out, hf_b⟩
  have hmul := bl13_obs3_3_mul_inv_univ K hωq f hf_ideal
  let complEquiv : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  have hf_shift : f = ∑ T : Finset (Fin n), c Tᶜ • yMonomial K (ω⁻¹ - 1) T := by
    rw [← hmul]
    conv_lhs => rw [hf_c]
    rw [Finset.sum_mul]
    have hstep : ∑ S : Finset (Fin n), (c S • yMonomial K (ω - 1) S) *
        yMonomial K (ω⁻¹ - 1) Finset.univ =
        ∑ S : Finset (Fin n), c S • yMonomial K (ω⁻¹ - 1) Sᶜ := by
      apply Finset.sum_congr rfl
      intro S _
      rw [smul_mul_assoc, yMonomial_mul_inv_univ K hω0 S]
    rw [hstep]
    refine Fintype.sum_equiv complEquiv _ _ ?_
    intro S
    change c S • yMonomial K (ω⁻¹ - 1) Sᶜ = c (Sᶜ)ᶜ • yMonomial K (ω⁻¹ - 1) Sᶜ
    rw [compl_compl]
  have hdiff : ∑ T : Finset (Fin n), (c Tᶜ - b T) • yMonomial K (ω⁻¹ - 1) T = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hf_shift, ← hf_b, sub_self]
  have hcoeff_eq : ∀ T : Finset (Fin n), c Tᶜ = b T := by
    have hli := (Fintype.linearIndependent_iff.mp (yMonomial_linearIndependent K ha2 n))
      (fun T => c Tᶜ - b T) hdiff
    intro T
    exact sub_eq_zero.mp (hli T)
  rw [hf_c]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hSd : S.card ≤ d
  · have hSc_gt : ¬ Sᶜ.card ≤ d := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hEq := hcoeff_eq Sᶜ
    rw [compl_compl, hb_out Sᶜ hSc_gt] at hEq
    rw [hEq, zero_smul]
  · rw [hc_out S hSd, zero_smul]

/-- **Theorem 3.4 (Beck–Li 2013 — Universal Field `MOD_q` Immunity `⌈n/2⌉`):**
Over EVERY field `F`, for ANY `q ≥ 2` (prime or composite!) having a divisor `r ∣ q` with `2 ≤ r`
and `(r : F) ≠ 0`, `imm_F(χ_q) ≥ ⌈n/2⌉ = (n + 1) / 2`. -/
theorem bl13_thm3_4_modQ_immunity (F : Type*) [Field F] {q r n : Nat}
    (hq : 2 ≤ q) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0) :
    HasImmunityGe F (modQZeroBool q n) ((n + 1) / 2) := by
  obtain ⟨K, hK, φ, ω, hωr, hωne⟩ := exists_nontrivial_root_of_unity_ext F hr2 hrF
  let _ : Field K := hK
  have hωq : ω ^ q = 1 := by
    rcases hrdvd with ⟨k, rfl⟩
    rw [pow_mul, hωr, one_pow]
  intro d hd f hf_deg hf_ideal
  have hfK_deg : (fun x => φ (f x)) ∈ PolyLe K n d := polyLe_comp_ringHom φ hf_deg
  have hfK_ideal : InBoolIdeal K (modQZeroBool q n) (fun x => φ (f x)) :=
    inBoolIdeal_comp_ringHom φ hf_ideal
  have hfK_zero := bl13_thm3_4_modQ_immunity_with_root K hωq hωne (by omega) d hd _ hfK_deg hfK_ideal
  funext x
  have hx : φ (f x) = 0 := congrFun hfK_zero x
  exact φ.injective (by change φ (f x) = φ 0; rw [hx, map_zero])

/-- Prime-field `ZMod p` specialization of Theorem 3.4 (holds for any prime or composite `q ≥ 2`
having a divisor `r ≥ 2` not divisible by `p`, in particular any `q ≥ 2` coprime to `p`). -/
theorem bl13_thm3_4_modQ_immunity_zmod {p q r n : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hndiv : ¬ p ∣ r) :
    HasImmunityGe (ZMod p) (modQZeroBool q n) ((n + 1) / 2) := by
  have hrF : (r : ZMod p) ≠ 0 := fun h0 => hndiv ((ZMod.natCast_eq_zero_iff r p).mp h0)
  exact bl13_thm3_4_modQ_immunity (ZMod p) hq hr2 hrdvd hrF

/-- Composite-modulus corollary combining Lemma 2.1 and Theorem 3.4: for any modulus `m ≥ 2` coprime
to `q ≥ 2`, every weak mod-`m` multilinear representation of `χ_q` has degree at least `⌈n/2⌉`. -/
theorem bl13_thm3_4_composite_modm_immunity {m q n d : Nat}
    (hm : 2 ≤ m) (hq : 2 ≤ q) (hcop : Nat.Coprime m q)
    (hrep : HasWeakRepModMLe m (modQZeroBool q n) d) :
    (n + 1) / 2 ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, hp_dvd, hrep_p⟩ := (bl13_lem2_1_composite_mod_reduction hm _).mp hrep
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP_deg, hP_ideal, hP_ne⟩ :=
    (hasWeakRepModMLe_prime_iff_immunityLe (p := p) _).mp hrep_p
  have hndiv : ¬ p ∣ q := by
    intro hpq
    have hdvd1 : p ∣ Nat.gcd m q := Nat.dvd_gcd hp_dvd hpq
    rw [hcop.gcd_eq_one] at hdvd1
    exact hp.ne_one (Nat.dvd_one.mp hdvd1)
  exact hP_ne
    (bl13_thm3_4_modQ_immunity_zmod (p := p) hq hq (dvd_refl q) hndiv d hlt P hP_deg hP_ideal)

/-- Pair-difference product `∏_{i < ℓ} (x_{2i} - x_{2i+1})` on `Cube n` (`2 * ℓ ≤ n`). -/
def pairDiffProd (F : Type*) [Field F] {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) : FuncSpace F n :=
  ∏ i : Fin ℓ, fun x =>
    boolToField F (x ⟨2 * i.val, by omega⟩) - boolToField F (x ⟨2 * i.val + 1, by omega⟩)

/-- `pairDiffProd F ℓ hℓ` belongs to `PolyLe F n ℓ`. -/
theorem pairDiffProd_mem_polyLe (F : Type*) [Field F] {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) :
    pairDiffProd F ℓ hℓ ∈ PolyLe F n ℓ := by
  have h := polyLe_prod_mem F (Finset.univ : Finset (Fin ℓ))
    (fun i : Fin ℓ => fun x : Cube n =>
      boolToField F (x ⟨2 * i.val, by omega⟩) - boolToField F (x ⟨2 * i.val + 1, by omega⟩))
    (fun _ => 1)
    (fun i _ => Submodule.sub_mem _
      (coord_mem_polyLe F ⟨2 * i.val, by omega⟩)
      (coord_mem_polyLe F ⟨2 * i.val + 1, by omega⟩))
  simpa [pairDiffProd] using h

private theorem pairDiffProd_eval_ne_zero_iff (F : Type*) [Field F] {n : Nat}
    (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (x : Cube n) :
    pairDiffProd F ℓ hℓ x ≠ 0 ↔
      ∀ i : Fin ℓ, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩ := by
  dsimp only [pairDiffProd]
  rw [Finset.prod_apply, Finset.prod_ne_zero_iff]
  constructor
  · intro h i heq
    have hi := h i (Finset.mem_univ i)
    rw [heq, sub_self] at hi
    exact hi rfl
  · intro h i _
    have hi := h i
    cases hx0 : x ⟨2 * i.val, by omega⟩ <;> cases hx1 : x ⟨2 * i.val + 1, by omega⟩
    · exfalso; exact hi (by rw [hx0, hx1])
    · simp
    · simp
    · exfalso; exact hi (by rw [hx0, hx1])

private theorem hammingWeight_of_all_pairs_ne {n : Nat} (h2 : 2 ∣ n) (x : Cube n)
    (hne : ∀ i : Fin (n / 2), x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) :
    hammingWeight x = n / 2 := by
  dsimp only [hammingWeight]
  rw [Finset.card_filter]
  have hbij : ∑ j : Fin n, (if x j = true then 1 else 0) =
      ∑ i : Fin (n / 2),
        ((if x ⟨2 * i.val, by omega⟩ = true then 1 else 0) +
         (if x ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0)) := by
    let e : Fin (n / 2) × Fin 2 ≃ Fin n :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · dsimp only; omega
          · dsimp only; omega
        right_inv := fun j => by ext; dsimp only; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    rfl
  rw [hbij]
  have hone : ∀ i : Fin (n / 2),
      (if x ⟨2 * i.val, by omega⟩ = true then 1 else 0) +
      (if x ⟨2 * i.val + 1, by omega⟩ = true then 1 else 0) = 1 := by
    intro i
    have hi := hne i
    cases hx0 : x ⟨2 * i.val, by omega⟩ <;> cases hx1 : x ⟨2 * i.val + 1, by omega⟩ <;> simp_all
  simp [hone]

/-- **Tight `2q ∣ n` Witness for Theorem 3.4 (Beck–Li 2013 §3, Repaired):**
When `2q ∣ n`, the degree-`n/2` polynomial `g(x) = ∏_{i < n/2} (x_{2i} - x_{2i+1})` is nonzero,
vanishes on every input with `|x| ≠ n/2` (hence whenever `q ∤ |x|`, fixing the paper's `i = 0` and
`|x| ≡ 0` typos), and certifies exact immunity `imm_F(χ_q) = n / 2 = ⌈n/2⌉`. -/
theorem bl13_thm3_4_tight_witness_2q_dvd (F : Type*) [Field F] {q r n : Nat}
    (hq : 2 ≤ q) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0) (h2qn : 2 * q ∣ n) :
    HasExactImmunity F (modQZeroBool q n) (n / 2) := by
  rcases h2qn with ⟨k, rfl⟩
  have h2n : 2 ∣ 2 * q * k := ⟨q * k, by ring⟩
  have hhalf : 2 * q * k / 2 = q * k := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide)]
  have hqhalf : q ∣ 2 * q * k / 2 := ⟨k, hhalf⟩
  have hceil : (2 * q * k + 1) / 2 = 2 * q * k / 2 := by omega
  have h2le : 2 * (2 * q * k / 2) ≤ 2 * q * k := by omega
  refine ⟨hceil ▸ bl13_thm3_4_modQ_immunity F hq hr2 hrdvd hrF, ?_⟩
  let g := pairDiffProd F (2 * q * k / 2) h2le
  refine ⟨g, pairDiffProd_mem_polyLe F (2 * q * k / 2) h2le, ?_, ?_⟩
  · intro x hfalse
    by_contra hne0
    have hall := (pairDiffProd_eval_ne_zero_iff F (2 * q * k / 2) h2le x).mp hne0
    have hw := hammingWeight_of_all_pairs_ne h2n x hall
    have hdiv : hammingWeight x % q = 0 := Nat.mod_eq_zero_of_dvd (hw ▸ hqhalf)
    simp [modQZeroBool, hdiv] at hfalse
  · intro hg0
    let x_alt : Cube (2 * q * k) := fun j => decide (j.val % 2 = 0)
    have hne0 : g x_alt ≠ 0 := by
      rw [pairDiffProd_eval_ne_zero_iff]
      intro i
      dsimp only [x_alt]
      have h0 : (2 * i.val) % 2 = 0 := by omega
      simp [h0]
    exact hne0 (congrFun hg0 x_alt)

/-- **Upper Bound `imm_F(¬χ_q) ≤ ⌈n/2⌉` via Root-of-Unity Splitting (Beck–Li 2013 §3):**
Over every field `F` where `q ≥ 2` has a divisor `r ≥ 2` with `(r : F) ≠ 0` and `n ≥ 1`,
`∏_{i < n/2} y_i - ∏_{i ≥ n/2} y'_i` (descended from `K` to `F` via an `F`-linear functional)
witnesses `HasImmunityLe F (modQBool q n) ((n + 1) / 2)`. -/
theorem bl13_thm3_4_negModQ_upper_bound (F : Type*) [Field F] {q r n : Nat}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0) :
    HasImmunityLe F (modQBool q n) ((n + 1) / 2) := by
  obtain ⟨K, hK, φ, ω, hωr, hωne⟩ := exists_nontrivial_root_of_unity_ext F hr2 hrF
  let _ : Field K := hK
  let _ : Algebra F K := φ.toAlgebra
  have hωq : ω ^ q = 1 := by
    rcases hrdvd with ⟨k, rfl⟩
    rw [pow_mul, hωr, one_pow]
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hωq
    exact zero_ne_one hωq
  let L : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n / 2)
  let R : Finset (Fin n) := Lᶜ
  have hL_exact : L.card = n / 2 := by
    trans (Finset.univ : Finset (Fin (n / 2))).card
    · symm
      apply Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin n))
      · intro j _; simp [L]
      · intro j₁ _ j₂ _ hEq
        have hv : j₁.val = j₂.val := congrArg (Fin.val : Fin n → Nat) hEq
        exact Fin.ext hv
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · simp
  have hL_card : L.card ≤ (n + 1) / 2 := by omega
  have hR_card : R.card ≤ (n + 1) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hL_exact]
    omega
  let gK : FuncSpace K n := yMonomial K (ω - 1) L - yMonomial K (ω⁻¹ - 1) R
  have hgK_deg : gK ∈ PolyLe K n ((n + 1) / 2) :=
    Submodule.sub_mem _
      (polyLe_mono K hL_card (yMonomial_mem_polyLe K (ω - 1) L))
      (polyLe_mono K hR_card (yMonomial_mem_polyLe K (ω⁻¹ - 1) R))
  have hgK_ideal : InBoolIdeal K (modQBool q n) gK := by
    intro x hfalse
    have hdiv : hammingWeight x % q = 0 := by
      simpa [modQBool] using hfalse
    have huniv : yMonomial K (ω - 1) Finset.univ x = 1 := by
      rw [yMonomial_univ_eval]
      rcases Nat.dvd_iff_mod_eq_zero.mpr hdiv with ⟨k, hk⟩
      rw [hk, pow_mul, hωq, one_pow]
    have hprod_R : yMonomial K (ω - 1) R x * yMonomial K (ω⁻¹ - 1) R x = 1 := by
      dsimp only [yMonomial]
      rw [Finset.prod_apply, Finset.prod_apply, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      exact congrFun (yCoord_mul_inv K hω0 i) x
    have hLR : yMonomial K (ω - 1) L x * yMonomial K (ω - 1) R x = 1 := by
      have hu : Finset.univ = L ∪ R := (Finset.union_compl L).symm
      have hEq : yMonomial K (ω - 1) Finset.univ =
          yMonomial K (ω - 1) L * yMonomial K (ω - 1) R := by
        dsimp only [yMonomial]
        rw [hu, Finset.prod_union disjoint_compl_right]
      rw [hEq] at huniv
      exact huniv
    have hEq_val : yMonomial K (ω - 1) L x = yMonomial K (ω⁻¹ - 1) R x := by
      calc yMonomial K (ω - 1) L x
          = yMonomial K (ω - 1) L x * (yMonomial K (ω - 1) R x * yMonomial K (ω⁻¹ - 1) R x) := by
              rw [hprod_R, mul_one]
        _ = (yMonomial K (ω - 1) L x * yMonomial K (ω - 1) R x) * yMonomial K (ω⁻¹ - 1) R x := by
              ring
        _ = yMonomial K (ω⁻¹ - 1) R x := by rw [hLR, one_mul]
    change yMonomial K (ω - 1) L x - yMonomial K (ω⁻¹ - 1) R x = 0
    exact sub_eq_zero.mpr hEq_val
  let j₀ : Fin n := ⟨n / 2, by omega⟩
  let x₀ : Cube n := indicatorVec {j₀}
  have hgK_x₀ : gK x₀ ≠ 0 := by
    have hj₀_R : j₀ ∈ R := by simp [R, L, j₀]
    have hL_val : yMonomial K (ω - 1) L x₀ = 1 := by
      dsimp only [yMonomial]
      rw [Finset.prod_apply]
      apply Finset.prod_eq_one
      intro i hi
      have hne : i ≠ j₀ := by
        have hlt := (Finset.mem_filter.mp hi).2
        intro hEq; subst hEq; simp [j₀] at hlt
      simp [yCoord, x₀, indicatorVec, hne]
    have hR_val : yMonomial K (ω⁻¹ - 1) R x₀ = ω⁻¹ := by
      dsimp only [yMonomial]
      rw [Finset.prod_apply, Finset.prod_eq_single j₀]
      · simp [yCoord, x₀, indicatorVec]
      · intro i _ hne
        simp [yCoord, x₀, indicatorVec, hne]
      · intro hnot; exact (hnot hj₀_R).elim
    change yMonomial K (ω - 1) L x₀ - yMonomial K (ω⁻¹ - 1) R x₀ ≠ 0
    rw [hL_val, hR_val]
    apply sub_ne_zero.mpr
    intro h1
    have : ω = 1 := by
      have hmul := congrArg (fun z => ω * z) h1
      simpa [mul_inv_cancel₀ hω0] using hmul
    exact hωne this
  let B := Module.Basis.ofVectorSpace F K
  have hex_coord : ∃ idx, B.coord idx (gK x₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrepr : B.repr (gK x₀) = 0 := by
      ext idx
      exact hall idx
    exact hgK_x₀ (B.repr.injective (by rw [hrepr, map_zero]))
  rcases hex_coord with ⟨idx, hidx⟩
  let lam : K →ₗ[F] F := B.coord idx
  let gF : FuncSpace F n := fun x => lam (gK x)
  refine ⟨gF, ?_, ?_, ?_⟩
  · rcases (mem_polyLe_iff_exists_coeffs K gK).mp hgK_deg with ⟨c, hc_out, hgK_eq⟩
    rw [mem_polyLe_iff_exists_coeffs]
    refine ⟨fun T => lam (c T), fun T hT => by dsimp only; rw [hc_out T hT, map_zero], ?_⟩
    funext x
    dsimp only [gF]
    rw [hgK_eq, Finset.sum_apply, Finset.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro T _
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmono : monomialFun K T x = algebraMap F K (monomialFun F T x) :=
      (map_monomialFun φ T x).symm
    rw [hmono, mul_comm (c T), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro x hfalse
    dsimp only [gF]
    rw [hgK_ideal x hfalse, map_zero]
  · intro hg0
    exact hidx (congrFun hg0 x₀)

/-! ## Section 3: Characteristic-Free Symmetrization (`Lemma 4.1` & `Corollary 4.2`) -/

/-- Symmetry of a Boolean function `f : Cube n → Bool` under all coordinate permutations. -/
def IsSymmetricBool {n : Nat} (f : Cube n → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Cube n), f (x ∘ σ) = f x

/-- Symmetry of a field-valued function `g : FuncSpace F n` under all coordinate permutations. -/
def IsSymmetricFun {F : Type*} {n : Nat} (g : FuncSpace F n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Cube n), g (x ∘ σ) = g x

/-- Permute the coordinates of `g : FuncSpace F n` by `σ : Equiv.Perm (Fin n)`. -/
def permFun {F : Type*} {n : Nat} (σ : Equiv.Perm (Fin n)) (g : FuncSpace F n) : FuncSpace F n :=
  fun x => g (x ∘ σ)

/-- Hamming weight is invariant under coordinate permutations. -/
theorem hammingWeight_comp_perm {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Cube n) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  dsimp only [hammingWeight]
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ hEq; exact σ.injective hEq
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2

/-- Any Boolean function depending only on `hammingWeight` is symmetric. -/
theorem isSymmetricBool_of_hammingWeight {n : Nat} (f : Cube n → Bool)
    (h : ∀ x y : Cube n, hammingWeight x = hammingWeight y → f x = f y) :
    IsSymmetricBool f :=
  fun σ x => h (x ∘ σ) x (hammingWeight_comp_perm σ x)

/-- `modQZeroBool q n` (`χ_q`) is symmetric under all coordinate permutations. -/
theorem modQZeroBool_isSymmetric (q n : Nat) : IsSymmetricBool (modQZeroBool q n) :=
  isSymmetricBool_of_hammingWeight _ fun _ _ hw => by simp [modQZeroBool, hw]

/-- `modQBool q n` (`¬χ_q`) is symmetric under all coordinate permutations. -/
theorem modQBool_isSymmetric (q n : Nat) : IsSymmetricBool (modQBool q n) :=
  isSymmetricBool_of_hammingWeight _ fun _ _ hw => by simp [modQBool, hw]

/-- Reindexing coordinates by an equivalence preserves `PolyLe`. -/
theorem polyLe_comp_equiv (F : Type*) [Field F] {m n d : Nat} (e : Fin m ≃ Fin n)
    {g : FuncSpace F m} (hg : g ∈ PolyLe F m d) :
    (fun y : Cube n => g (y ∘ e)) ∈ PolyLe F n d := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨T, hT⟩, rfl⟩
    have hEq : (fun y : Cube n => monomialFun F T (y ∘ e)) = monomialFun F (T.map e.toEmbedding) := by
      funext y
      dsimp only [monomialFun]
      rw [Finset.prod_map]
      rfl
    rw [hEq]
    exact monomialFun_mem_polyLe F (by simpa using hT)
  | zero => exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => exact Submodule.smul_mem _ c ih

/-- Permuting coordinates preserves `PolyLe F n d`. -/
theorem permFun_mem_polyLe (F : Type*) [Field F] {n d : Nat}
    (σ : Equiv.Perm (Fin n)) {g : FuncSpace F n} (hg : g ∈ PolyLe F n d) :
    permFun σ g ∈ PolyLe F n d :=
  polyLe_comp_equiv F σ hg

/-- Permuting coordinates preserves `InBoolIdeal F f` whenever `f` is symmetric. -/
theorem permFun_inBoolIdeal (F : Type*) [Semiring F] {n : Nat}
    {f : Cube n → Bool} (hf : IsSymmetricBool f)
    (σ : Equiv.Perm (Fin n)) {g : FuncSpace F n} (hg : InBoolIdeal F f g) :
    InBoolIdeal F f (permFun σ g) := by
  intro x hfx
  apply hg (x ∘ σ)
  rw [hf σ x, hfx]

/-- Prepend `ℓ` alternating `(true, false)` pairs to `y : Cube (n - 2 * ℓ)`. -/
def prependAltPairs {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (y : Cube (n - 2 * ℓ)) : Cube n :=
  fun i => if h : i.val < 2 * ℓ then decide (i.val % 2 = 0) else y ⟨i.val - 2 * ℓ, by omega⟩

/-- Drop the first `2 * ℓ` coordinates of `x : Cube n`. -/
def dropPairs {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (x : Cube n) : Cube (n - 2 * ℓ) :=
  fun j => x ⟨2 * ℓ + j.val, by omega⟩

/-- Restriction `f|_{ρ_ℓ}` obtained by fixing `x_{2i} = true, x_{2i+1} = false` for `i < ℓ`. -/
def restrictPairs {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (f : Cube n → Bool) :
    Cube (n - 2 * ℓ) → Bool :=
  fun y => f (prependAltPairs ℓ hℓ y)

/-- Lift `g' : FuncSpace F (n - 2 * ℓ)` by multiplying with `∏_{i < ℓ} (x_{2i} - x_{2i+1})`. -/
def liftPairDiff (F : Type*) [Field F] {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    (g' : FuncSpace F (n - 2 * ℓ)) : FuncSpace F n :=
  fun x => g' (dropPairs ℓ hℓ x) * pairDiffProd F ℓ hℓ x

/-- Dropping the first `2 * ℓ` coordinates after `prependAltPairs` recovers `y`. -/
theorem dropPairs_prependAltPairs {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    (y : Cube (n - 2 * ℓ)) :
    dropPairs ℓ hℓ (prependAltPairs ℓ hℓ y) = y := by
  funext j
  dsimp only [dropPairs, prependAltPairs]
  have hge : ¬ (2 * ℓ + j.val < 2 * ℓ) := by omega
  simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- `pairDiffProd` evaluates to `1` on `prependAltPairs ℓ hℓ y`. -/
theorem pairDiffProd_prependAltPairs (F : Type*) [Field F] {n : Nat}
    (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (y : Cube (n - 2 * ℓ)) :
    pairDiffProd F ℓ hℓ (prependAltPairs ℓ hℓ y) = 1 := by
  dsimp only [pairDiffProd]
  rw [Finset.prod_apply]
  apply Finset.prod_eq_one
  intro i _
  dsimp only [prependAltPairs]
  have h0 : 2 * i.val < 2 * ℓ := by omega
  have h1 : 2 * i.val + 1 < 2 * ℓ := by omega
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  simp [h0, h1, hm0]

/-- Evaluating `liftPairDiff F ℓ hℓ g'` at `prependAltPairs ℓ hℓ y` equals `g' y`. -/
theorem liftPairDiff_prependAltPairs (F : Type*) [Field F] {n : Nat}
    (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (g' : FuncSpace F (n - 2 * ℓ)) (y : Cube (n - 2 * ℓ)) :
    liftPairDiff F ℓ hℓ g' (prependAltPairs ℓ hℓ y) = g' y := by
  dsimp only [liftPairDiff]
  rw [dropPairs_prependAltPairs, pairDiffProd_prependAltPairs, mul_one]

/-- Prepending `ℓ` alternating pairs increases Hamming weight by exactly `ℓ`. -/
theorem hammingWeight_prependAltPairs {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    (y : Cube (n - 2 * ℓ)) :
    hammingWeight (prependAltPairs ℓ hℓ y) = ℓ + hammingWeight y := by
  dsimp only [hammingWeight]
  have hsplit : Finset.univ.filter (fun i : Fin n => prependAltPairs ℓ hℓ y i = true) =
      Finset.univ.filter (fun i : Fin n => i.val < 2 * ℓ ∧ prependAltPairs ℓ hℓ y i = true) ∪
      Finset.univ.filter (fun i : Fin n => ¬ i.val < 2 * ℓ ∧ prependAltPairs ℓ hℓ y i = true) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < 2 * ℓ ∧ prependAltPairs ℓ hℓ y i = true))
      (Finset.univ.filter (fun i : Fin n => ¬ i.val < 2 * ℓ ∧ prependAltPairs ℓ hℓ y i = true)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hleft : (Finset.univ.filter (fun i : Fin n =>
      i.val < 2 * ℓ ∧ prependAltPairs ℓ hℓ y i = true)).card = ℓ := by
    trans (Finset.univ : Finset (Fin ℓ)).card
    · symm
      apply Finset.card_bij (fun k _ => (⟨2 * k.val, by omega⟩ : Fin n))
      · intro k _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only; omega
        · dsimp only [prependAltPairs]
          have hlt : 2 * k.val < 2 * ℓ := by omega
          have hmod : (2 * k.val) % 2 = 0 := by omega
          simp [hlt, hmod]
      · intro k₁ _ k₂ _ hEq
        have hv : 2 * k₁.val = 2 * k₂.val := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, hp⟩
        simp only [prependAltPairs, hlt, ↓reduceDIte, decide_eq_true_eq] at hp
        refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · simp
  have hright : (Finset.univ.filter (fun i : Fin n =>
      ¬ i.val < 2 * ℓ ∧ prependAltPairs ℓ hℓ y i = true)).card =
      (Finset.univ.filter (fun j : Fin (n - 2 * ℓ) => y j = true)).card := by
    symm
    apply Finset.card_bij (fun j _ => (⟨2 * ℓ + j.val, by omega⟩ : Fin n))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hge : ¬ (2 * ℓ + j.val < 2 * ℓ) := by omega
      refine ⟨hge, ?_⟩
      simpa [prependAltPairs, hge] using hj
    · intro j₁ _ j₂ _ hEq
      have hv : 2 * ℓ + j₁.val = 2 * ℓ + j₂.val := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hp⟩
      simp only [prependAltPairs, hge, ↓reduceDIte] at hp
      refine ⟨⟨i.val - 2 * ℓ, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hleft, hright]

/-- Restricting a symmetric Boolean function by `ℓ` alternating pairs stays symmetric. -/
theorem restrictPairs_isSymmetric {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    {f : Cube n → Bool} (hf : IsSymmetricBool f) :
    IsSymmetricBool (restrictPairs ℓ hℓ f) := by
  intro σ y
  let τFun : Fin n → Fin n := fun i =>
    if h : i.val < 2 * ℓ then i else ⟨2 * ℓ + (σ ⟨i.val - 2 * ℓ, by omega⟩).val, by omega⟩
  let τInv : Fin n → Fin n := fun i =>
    if h : i.val < 2 * ℓ then i else ⟨2 * ℓ + (σ.symm ⟨i.val - 2 * ℓ, by omega⟩).val, by omega⟩
  let τ : Equiv.Perm (Fin n) :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun i => by
        dsimp only [τFun, τInv]
        by_cases h : i.val < 2 * ℓ
        · simp [h]
        · have hge : ¬ (2 * ℓ + (σ ⟨i.val - 2 * ℓ, by omega⟩).val < 2 * ℓ) := by omega
          simp only [h, ↓reduceDIte, hge]
          apply Fin.ext
          dsimp only
          have hfin : (⟨2 * ℓ + (σ ⟨i.val - 2 * ℓ, by omega⟩).val - 2 * ℓ, by omega⟩ :
              Fin (n - 2 * ℓ)) = σ ⟨i.val - 2 * ℓ, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin, Equiv.symm_apply_apply]
          dsimp only; omega
      right_inv := fun i => by
        dsimp only [τFun, τInv]
        by_cases h : i.val < 2 * ℓ
        · simp [h]
        · have hge : ¬ (2 * ℓ + (σ.symm ⟨i.val - 2 * ℓ, by omega⟩).val < 2 * ℓ) := by omega
          simp only [h, ↓reduceDIte, hge]
          apply Fin.ext
          dsimp only
          have hfin : (⟨2 * ℓ + (σ.symm ⟨i.val - 2 * ℓ, by omega⟩).val - 2 * ℓ, by omega⟩ :
              Fin (n - 2 * ℓ)) = σ.symm ⟨i.val - 2 * ℓ, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin, Equiv.apply_symm_apply]
          dsimp only; omega }
  have hcomp : prependAltPairs ℓ hℓ (y ∘ σ) = prependAltPairs ℓ hℓ y ∘ τ := by
    funext i
    change prependAltPairs ℓ hℓ (y ∘ σ) i = prependAltPairs ℓ hℓ y (τFun i)
    dsimp only [prependAltPairs, Function.comp_apply, τFun]
    by_cases h : i.val < 2 * ℓ
    · simp [h]
    · have hge : ¬ (2 * ℓ + (σ ⟨i.val - 2 * ℓ, by omega⟩).val < 2 * ℓ) := by omega
      simp only [h, ↓reduceDIte, hge]
      congr 1
      apply Fin.ext
      dsimp only; omega
  dsimp only [restrictPairs]
  rw [hcomp, hf τ]

/-- Pulling back `PolyLe F (n - 2 * ℓ) k` along `dropPairs ℓ hℓ` stays in `PolyLe F n k`. -/
theorem polyLe_comp_dropPairs (F : Type*) [Field F] {n k : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    {g' : FuncSpace F (n - 2 * ℓ)} (hg' : g' ∈ PolyLe F (n - 2 * ℓ) k) :
    (fun x : Cube n => g' (dropPairs ℓ hℓ x)) ∈ PolyLe F n k := by
  induction hg' using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨T, hT⟩, rfl⟩
    let emb : Fin (n - 2 * ℓ) ↪ Fin n :=
      ⟨fun j => ⟨2 * ℓ + j.val, by omega⟩, fun j₁ j₂ h => by
        have hv : 2 * ℓ + j₁.val = 2 * ℓ + j₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)⟩
    have hEq : (fun x : Cube n => monomialFun F T (dropPairs ℓ hℓ x)) =
        monomialFun F (T.map emb) := by
      funext x
      dsimp only [monomialFun, dropPairs, emb]
      rw [Finset.prod_map]
      rfl
    rw [hEq]
    exact monomialFun_mem_polyLe F (by simpa using hT)
  | zero => exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => exact Submodule.smul_mem _ c ih

/-- `liftPairDiff F ℓ hℓ g'` belongs to `PolyLe F n (k + ℓ)` whenever `g' ∈ PolyLe F (n - 2 * ℓ) k`. -/
theorem liftPairDiff_mem_polyLe (F : Type*) [Field F] {n k : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    {g' : FuncSpace F (n - 2 * ℓ)} (hg' : g' ∈ PolyLe F (n - 2 * ℓ) k) :
    liftPairDiff F ℓ hℓ g' ∈ PolyLe F n (k + ℓ) :=
  polyLe_mul_mem F (polyLe_comp_dropPairs F ℓ hℓ hg') (pairDiffProd_mem_polyLe F ℓ hℓ)

private def alignPairIdx {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (x : Cube n) (i : Fin n) : Fin n :=
  if h : i.val < 2 * ℓ then
    if x ⟨2 * (i.val / 2), by omega⟩ = true then i
    else if i.val % 2 = 0 then ⟨2 * (i.val / 2) + 1, by omega⟩
    else ⟨2 * (i.val / 2), by omega⟩
  else i

private theorem alignPairIdx_invol {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n) (x : Cube n) (i : Fin n) :
    alignPairIdx ℓ hℓ x (alignPairIdx ℓ hℓ x i) = i := by
  dsimp only [alignPairIdx]
  by_cases h : i.val < 2 * ℓ
  · simp only [h, ↓reduceDIte]
    cases ht : x ⟨2 * (i.val / 2), by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm : i.val % 2 = 0
      · simp only [hm, ↓reduceIte]
        have hlt : 2 * (i.val / 2) + 1 < 2 * ℓ := by omega
        have hfin : (⟨2 * ((2 * (i.val / 2) + 1) / 2), by omega⟩ : Fin n) =
            ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hmod : ¬ (2 * (i.val / 2) + 1) % 2 = 0 := by omega
        simp only [hlt, ↓reduceDIte, hfin, ht, Bool.false_eq_true, ↓reduceIte, hmod]
        exact Fin.ext (by dsimp only; omega)
      · simp only [hm, ↓reduceIte]
        have hlt : 2 * (i.val / 2) < 2 * ℓ := by omega
        have hfin : (⟨2 * ((2 * (i.val / 2)) / 2), by omega⟩ : Fin n) =
            ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hmod : (2 * (i.val / 2)) % 2 = 0 := by omega
        simp only [hlt, ↓reduceDIte, hfin, ht, Bool.false_eq_true, ↓reduceIte, hmod]
        exact Fin.ext (by dsimp only; omega)
    · simp [h, ht]
  · simp [h]

/-- If `f` is symmetric and `g' ∈ ⟨f|_{ρ_ℓ}⟩`, then `liftPairDiff F ℓ hℓ g' ∈ ⟨f⟩`. -/
theorem liftPairDiff_inBoolIdeal (F : Type*) [Field F] {n : Nat} (ℓ : Nat) (hℓ : 2 * ℓ ≤ n)
    {f : Cube n → Bool} (hf : IsSymmetricBool f)
    {g' : FuncSpace F (n - 2 * ℓ)} (hg' : InBoolIdeal F (restrictPairs ℓ hℓ f) g') :
    InBoolIdeal F f (liftPairDiff F ℓ hℓ g') := by
  intro x hfx
  dsimp only [liftPairDiff]
  by_cases hprod0 : pairDiffProd F ℓ hℓ x = 0
  · rw [hprod0, mul_zero]
  · have hne := (pairDiffProd_eval_ne_zero_iff F ℓ hℓ x).mp hprod0
    let σ : Equiv.Perm (Fin n) :=
      ⟨alignPairIdx ℓ hℓ x, alignPairIdx ℓ hℓ x,
        alignPairIdx_invol ℓ hℓ x, alignPairIdx_invol ℓ hℓ x⟩
    have hcomp : x ∘ σ = prependAltPairs ℓ hℓ (dropPairs ℓ hℓ x) := by
      funext i
      change x (alignPairIdx ℓ hℓ x i) = prependAltPairs ℓ hℓ (dropPairs ℓ hℓ x) i
      dsimp only [alignPairIdx, prependAltPairs, dropPairs]
      by_cases h : i.val < 2 * ℓ
      · simp only [h, ↓reduceDIte]
        have hi_ne := hne ⟨i.val / 2, by omega⟩
        cases ht : x ⟨2 * (i.val / 2), by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have htrue1 : x ⟨2 * (i.val / 2) + 1, by omega⟩ = true := by
            cases hx1 : x ⟨2 * (i.val / 2) + 1, by omega⟩
            · exfalso; exact hi_ne (by rw [ht, hx1])
            · rfl
          by_cases hm : i.val % 2 = 0
          · simp [hm, htrue1]
          · simp [hm, ht]
        · simp only [↓reduceIte]
          by_cases hm : i.val % 2 = 0
          · have hfi : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hfi, ht]
            have hmod : (2 * (i.val / 2)) % 2 = 0 := by omega
            simp [hmod]
          · have hfi : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hfalse1 : x ⟨2 * (i.val / 2) + 1, by omega⟩ = false := by
              cases hx1 : x ⟨2 * (i.val / 2) + 1, by omega⟩
              · rfl
              · exfalso; exact hi_ne (by rw [ht, hx1])
            rw [hfi, hfalse1]
            simp
      · simp only [h, ↓reduceDIte]
        congr 1
        exact Fin.ext (by dsimp only; omega)
    have hres_false : restrictPairs ℓ hℓ f (dropPairs ℓ hℓ x) = false := by
      dsimp only [restrictPairs]
      rw [← hcomp, hf σ x, hfx]
    rw [hg' _ hres_false, zero_mul]

private theorem exists_swap_not_fixed {F : Type*} {n : Nat} {g : FuncSpace F n}
    (hnsym : ¬ IsSymmetricFun g) :
    ∃ i j : Fin n, i ≠ j ∧ permFun (Equiv.swap i j) g ≠ g := by
  by_contra hall
  push Not at hall
  apply hnsym
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul τ a b hab ih =>
    intro x
    have h1 : g (x ∘ ⇑(Equiv.swap a b * τ)) = g ((x ∘ ⇑(Equiv.swap a b)) ∘ ⇑τ) := rfl
    rw [h1, ih (x ∘ ⇑(Equiv.swap a b))]
    exact congrFun (hall a b hab) x

private theorem exists_perm_zero_one {n : Nat} {i j : Fin n} (hij : i ≠ j) (hn : 2 ≤ n) :
    ∃ τ : Equiv.Perm (Fin n), τ ⟨0, by omega⟩ = i ∧ τ ⟨1, by omega⟩ = j := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap z0 i
  let j' : Fin n := τ₁.symm j
  have hj'0 : j' ≠ z0 := by
    intro hEq
    have : j = τ₁ z0 := by rw [← hEq, Equiv.apply_symm_apply]
    simp [τ₁] at this
    exact hij this.symm
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap z1 j'
  refine ⟨τ₁ * τ₂, ?_, ?_⟩
  · change τ₁ (τ₂ z0) = i
    have h01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
    have hτ₂0 : τ₂ z0 = z0 := Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm
    rw [hτ₂0]
    simp [τ₁]
  · change τ₁ (τ₂ z1) = j
    have hτ₂1 : τ₂ z1 = j' := Equiv.swap_apply_left z1 j'
    rw [hτ₂1]
    exact Equiv.apply_symm_apply τ₁ j

private theorem swap01_diff_factor (F : Type*) [Field F] {n d : Nat} (hn : 2 ≤ n)
    {g : FuncSpace F n} (hg_deg : g ∈ PolyLe F n d)
    (hdiff_ne : g - permFun (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) g ≠ 0) :
    1 ≤ d ∧ ∃ h : FuncSpace F (n - 2),
      h ∈ PolyLe F (n - 2) (d - 1) ∧
      g - permFun (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) g = liftPairDiff F 1 hn h := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap z0 z1
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  rcases (mem_polyLe_iff_exists_coeffs F g).mp hg_deg with ⟨c, hc_out, hg_eq⟩
  have hd1 : 1 ≤ d := by
    rcases d with _ | d
    · exfalso
      apply hdiff_ne
      funext x
      change g x - g (x ∘ sw) = 0
      rw [hg_eq, Finset.sum_apply, Finset.sum_apply]
      have hterm : ∀ T : Finset (Fin n),
          (c T • monomialFun F T) x = (c T • monomialFun F T) (x ∘ sw) := by
        intro T
        by_cases hT0 : T = ∅
        · subst hT0; simp [monomialFun]
        · have hgt : ¬ T.card ≤ 0 := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
            omega
          rw [hc_out T hgt]; simp
      simp [hterm]
    · omega
  let emb : Fin (n - 2) ↪ Fin n :=
    ⟨fun k => ⟨2 + k.val, by omega⟩, fun k₁ k₂ h => by
      have hv : 2 + k₁.val = 2 + k₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hemb_ne0 : ∀ k : Fin (n - 2), emb k ≠ z0 := fun k h => by
    have hv : 2 + k.val = 0 := congrArg Fin.val h; omega
  have hemb_ne1 : ∀ k : Fin (n - 2), emb k ≠ z1 := fun k h => by
    have hv : 2 + k.val = 1 := congrArg Fin.val h; omega
  have hz0_not_map : ∀ U : Finset (Fin (n - 2)), z0 ∉ U.map emb := fun U hmem => by
    rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
    exact hemb_ne0 k hk
  have hz1_not_map : ∀ U : Finset (Fin (n - 2)), z1 ∉ U.map emb := fun U hmem => by
    rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
    exact hemb_ne1 k hk
  let h : FuncSpace F (n - 2) :=
    ∑ U : Finset (Fin (n - 2)),
      (c (insert z0 (U.map emb)) - c (insert z1 (U.map emb))) • monomialFun F U
  have hh_deg : h ∈ PolyLe F (n - 2) (d - 1) := by
    rw [mem_polyLe_iff_exists_coeffs]
    refine ⟨fun U => c (insert z0 (U.map emb)) - c (insert z1 (U.map emb)), ?_, rfl⟩
    intro U hU
    dsimp only
    have hc0 : ¬ (insert z0 (U.map emb)).card ≤ d := by
      rw [Finset.card_insert_of_notMem (hz0_not_map U), Finset.card_map]; omega
    have hc1 : ¬ (insert z1 (U.map emb)).card ≤ d := by
      rw [Finset.card_insert_of_notMem (hz1_not_map U), Finset.card_map]; omega
    rw [hc_out _ hc0, hc_out _ hc1, sub_zero]
  refine ⟨hd1, h, hh_deg, ?_⟩
  funext x
  change g x - g (x ∘ sw) = h (dropPairs 1 hn x) * pairDiffProd F 1 hn x
  have hpair : pairDiffProd F 1 hn x = boolToField F (x z0) - boolToField F (x z1) := by
    dsimp only [pairDiffProd]
    rw [Finset.prod_apply, Fin.prod_univ_one]
    rfl
  rw [hpair, hg_eq, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have hdrop_mono : ∀ U : Finset (Fin (n - 2)),
      monomialFun F U (dropPairs 1 hn x) = monomialFun F (U.map emb) x := by
    intro U
    dsimp only [monomialFun, dropPairs, emb]
    rw [Finset.prod_map]
    rfl
  have hmono_sw : ∀ T : Finset (Fin n),
      monomialFun F T (x ∘ sw) = monomialFun F (T.map sw.toEmbedding) x := by
    intro T
    dsimp only [monomialFun]
    rw [Finset.prod_map]
    rfl
  have hterm_diff : ∀ T : Finset (Fin n),
      (c T • monomialFun F T) x - (c T • monomialFun F T) (x ∘ sw) =
        c T * (monomialFun F T x - monomialFun F (T.map sw.toEmbedding) x) := by
    intro T
    simp only [Pi.smul_apply, smul_eq_mul, hmono_sw]
    ring
  simp_rw [hterm_diff]
  let S01 : Finset (Finset (Fin n)) := Finset.univ.filter (fun T => z0 ∈ T ∧ z1 ∉ T)
  let S10 : Finset (Finset (Fin n)) := Finset.univ.filter (fun T => z0 ∉ T ∧ z1 ∈ T)
  have hvan_rest : ∀ T : Finset (Fin n), T ∉ S01 ∪ S10 →
      c T * (monomialFun F T x - monomialFun F (T.map sw.toEmbedding) x) = 0 := by
    intro T hT
    have hfix : T.map sw.toEmbedding = T := by
      ext i
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hj0 : j = z0
        · subst hj0
          simp only [sw, Equiv.swap_apply_left]
          by_contra h1
          exact hT (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, h1⟩))
        · by_cases hj1 : j = z1
          · subst hj1
            simp only [sw, Equiv.swap_apply_right]
            by_contra h0
            exact hT (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hj⟩))
          · rwa [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · intro hi
        refine ⟨sw i, ?_, Equiv.swap_apply_self z0 z1 i⟩
        by_cases hi0 : i = z0
        · subst hi0
          simp only [sw, Equiv.swap_apply_left]
          by_contra h1
          exact hT (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, h1⟩))
        · by_cases hi1 : i = z1
          · subst hi1
            simp only [sw, Equiv.swap_apply_right]
            by_contra h0
            exact hT (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hi⟩))
          · rwa [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    rw [hfix, sub_self, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (S01 ∪ S10)) (fun T _ hT => hvan_rest T hT)]
  have hdisj : Disjoint S01 S10 := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  rw [Finset.sum_union hdisj]
  have hmap_emb_sw : ∀ U : Finset (Fin (n - 2)), (U.map emb).map sw.toEmbedding = U.map emb := by
    intro U
    ext i
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, (Equiv.swap_apply_of_ne_of_ne (hemb_ne0 k) (hemb_ne1 k)).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨emb k, ⟨k, hk, rfl⟩, Equiv.swap_apply_of_ne_of_ne (hemb_ne0 k) (hemb_ne1 k)⟩
  have hsum01 : ∑ T ∈ S01, c T * (monomialFun F T x - monomialFun F (T.map sw.toEmbedding) x) =
      ∑ U : Finset (Fin (n - 2)),
        c (insert z0 (U.map emb)) *
          (monomialFun F (U.map emb) x * (boolToField F (x z0) - boolToField F (x z1))) := by
    symm
    apply Finset.sum_bij (fun U _ => insert z0 (U.map emb))
    · intro U _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with hEq | hmap
      · exact hz01 hEq.symm
      · exact hz1_not_map U hmap
    · intro U₁ _ U₂ _ hEq
      ext k
      have hk_iff : emb k ∈ insert z0 (U₁.map emb) ↔ emb k ∈ insert z0 (U₂.map emb) := by rw [hEq]
      simp only [Finset.mem_insert, hemb_ne0 k, false_or, Finset.mem_map, emb.injective.eq_iff,
        exists_eq_right] at hk_iff
      exact hk_iff
    · intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨h0, h1⟩
      let U : Finset (Fin (n - 2)) := Finset.univ.filter (fun k => emb k ∈ T)
      refine ⟨U, Finset.mem_univ _, ?_⟩
      ext i
      simp only [Finset.mem_insert, Finset.mem_map, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact h0
        · exact hk
      · intro hi
        by_cases hi0 : i = z0
        · exact Or.inl hi0
        · right
          have hi1 : i ≠ z1 := fun h => h1 (h ▸ hi)
          have hge2 : 2 ≤ i.val := by
            have hv0 : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
            have hv1 : i.val ≠ 1 := fun hv => hi1 (Fin.ext hv)
            omega
          have hfi : emb ⟨i.val - 2, by omega⟩ = i :=
            Fin.ext (by change 2 + (i.val - 2) = i.val; omega)
          exact ⟨⟨i.val - 2, by omega⟩, hfi.symm ▸ hi, hfi⟩
    · intro U _
      have hmap_sw : (insert z0 (U.map emb)).map sw.toEmbedding = insert z1 (U.map emb) := by
        rw [Finset.map_insert, hmap_emb_sw U]
        simp [sw]
      rw [hmap_sw]
      dsimp only [monomialFun]
      rw [Finset.prod_insert (hz0_not_map U), Finset.prod_insert (hz1_not_map U)]
      ring
  have hsum10 : ∑ T ∈ S10, c T * (monomialFun F T x - monomialFun F (T.map sw.toEmbedding) x) =
      ∑ U : Finset (Fin (n - 2)),
        (-(c (insert z1 (U.map emb)))) *
          (monomialFun F (U.map emb) x * (boolToField F (x z0) - boolToField F (x z1))) := by
    symm
    apply Finset.sum_bij (fun U _ => insert z1 (U.map emb))
    · intro U _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with hEq | hmap
      · exact hz01 hEq
      · exact hz0_not_map U hmap
    · intro U₁ _ U₂ _ hEq
      ext k
      have hk_iff : emb k ∈ insert z1 (U₁.map emb) ↔ emb k ∈ insert z1 (U₂.map emb) := by rw [hEq]
      simp only [Finset.mem_insert, hemb_ne1 k, false_or, Finset.mem_map, emb.injective.eq_iff,
        exists_eq_right] at hk_iff
      exact hk_iff
    · intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨h0, h1⟩
      let U : Finset (Fin (n - 2)) := Finset.univ.filter (fun k => emb k ∈ T)
      refine ⟨U, Finset.mem_univ _, ?_⟩
      ext i
      simp only [Finset.mem_insert, Finset.mem_map, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact h1
        · exact hk
      · intro hi
        by_cases hi1 : i = z1
        · exact Or.inl hi1
        · right
          have hi0 : i ≠ z0 := fun h => h0 (h ▸ hi)
          have hge2 : 2 ≤ i.val := by
            have hv0 : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
            have hv1 : i.val ≠ 1 := fun hv => hi1 (Fin.ext hv)
            omega
          have hfi : emb ⟨i.val - 2, by omega⟩ = i :=
            Fin.ext (by change 2 + (i.val - 2) = i.val; omega)
          exact ⟨⟨i.val - 2, by omega⟩, hfi.symm ▸ hi, hfi⟩
    · intro U _
      have hmap_sw : (insert z1 (U.map emb)).map sw.toEmbedding = insert z0 (U.map emb) := by
        rw [Finset.map_insert, hmap_emb_sw U]
        simp [sw]
      rw [hmap_sw]
      dsimp only [monomialFun]
      rw [Finset.prod_insert (hz1_not_map U), Finset.prod_insert (hz0_not_map U)]
      ring
  rw [hsum01, hsum10, ← Finset.sum_add_distrib]
  dsimp only [h]
  rw [Finset.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U _
  simp only [Pi.smul_apply, smul_eq_mul, hdrop_mono]
  ring

/-- **Lemma 4.1 (Beck–Li 2013 — Arbitrary-Characteristic Pair-Antisymmetric Symmetrization):**
Over EVERY field `F` (including characteristic `2`), if `f : Cube n → Bool` is symmetric and
`g ∈ ⟨f⟩` is nonzero of degree `≤ d`, then there exist `ℓ` (`2 * ℓ ≤ n`, `ℓ ≤ d`) and a nonzero
symmetric polynomial `g' ∈ PolyLe F (n - 2 * ℓ) (d - ℓ)` in `⟨f|_{ρ_ℓ}⟩` such that
`liftPairDiff F ℓ _ g' ∈ PolyLe F n d ∩ ⟨f⟩` and `liftPairDiff F ℓ _ g' ≠ 0`. -/
theorem bl13_lem4_1_symmetrization (F : Type*) [Field F] {n d : Nat}
    {f : Cube n → Bool} (hf : IsSymmetricBool f)
    {g : FuncSpace F n} (hg_deg : g ∈ PolyLe F n d) (hg_ideal : InBoolIdeal F f g)
    (hg_ne : g ≠ 0) :
    ∃ (ℓ : Nat) (hℓn : 2 * ℓ ≤ n), ℓ ≤ d ∧
      ∃ g' : FuncSpace F (n - 2 * ℓ),
        IsSymmetricFun g' ∧
        g' ∈ PolyLe F (n - 2 * ℓ) (d - ℓ) ∧
        InBoolIdeal F (restrictPairs ℓ hℓn f) g' ∧
        g' ≠ 0 ∧
        liftPairDiff F ℓ hℓn g' ∈ PolyLe F n d ∧
        InBoolIdeal F f (liftPairDiff F ℓ hℓn g') ∧
        liftPairDiff F ℓ hℓn g' ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hsym : IsSymmetricFun g
    · refine ⟨0, Nat.zero_le n, Nat.zero_le d, g, hsym, by simpa using hg_deg, ?_, hg_ne, ?_, ?_, ?_⟩
      · intro y hfy
        have hEq : prependAltPairs 0 (Nat.zero_le n) y = y := by
          funext i; simp [prependAltPairs]
        exact hg_ideal y (by simpa [restrictPairs, hEq] using hfy)
      · simpa using liftPairDiff_mem_polyLe F 0 (Nat.zero_le n) hg_deg
      · apply liftPairDiff_inBoolIdeal F 0 (Nat.zero_le n) hf
        intro y hfy
        have hEq : prependAltPairs 0 (Nat.zero_le n) y = y := by
          funext i; simp [prependAltPairs]
        exact hg_ideal y (by simpa [restrictPairs, hEq] using hfy)
      · intro h0
        apply hg_ne
        funext y
        have hEq := congrFun h0 (prependAltPairs 0 (Nat.zero_le n) y)
        rw [liftPairDiff_prependAltPairs] at hEq
        exact hEq
    · obtain ⟨i, j, hij, hswap⟩ := exists_swap_not_fixed hsym
      have hn2 : 2 ≤ n := by
        by_contra hlt
        exact hij (Fin.ext (by omega))
      obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_zero_one hij hn2
      let gτ : FuncSpace F n := permFun τ.symm g
      let sw01 : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hgτ_deg : gτ ∈ PolyLe F n d := permFun_mem_polyLe F τ.symm hg_deg
      have hgτ_ideal : InBoolIdeal F f gτ := permFun_inBoolIdeal F hf τ.symm hg_ideal
      have hdiff_ne : gτ - permFun sw01 gτ ≠ 0 := by
        intro h0
        apply hswap
        funext x
        have hconj : ∀ k : Fin n, τ (sw01 (τ.symm k)) = Equiv.swap i j k := by
          intro k
          by_cases hki : k = i
          · subst hki
            have h0' : τ.symm (τ ⟨0, by omega⟩) = ⟨0, by omega⟩ := Equiv.symm_apply_apply τ _
            rw [← hτ0, h0', Equiv.swap_apply_left, hτ1, Equiv.swap_apply_left]
          · by_cases hkj : k = j
            · subst hkj
              have h1' : τ.symm (τ ⟨1, by omega⟩) = ⟨1, by omega⟩ := Equiv.symm_apply_apply τ _
              rw [← hτ1, h1', Equiv.swap_apply_right, hτ0, Equiv.swap_apply_right]
            · have hne0 : τ.symm k ≠ ⟨0, by omega⟩ := fun h => hki (by rw [← hτ0, ← h, Equiv.apply_symm_apply])
              have hne1 : τ.symm k ≠ ⟨1, by omega⟩ := fun h => hkj (by rw [← hτ1, ← h, Equiv.apply_symm_apply])
              rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.apply_symm_apply,
                Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hy := congrFun h0 (x ∘ τ)
        have hsub : gτ (x ∘ τ) = permFun sw01 gτ (x ∘ τ) := sub_eq_zero.mp hy
        have hlhs : gτ (x ∘ τ) = g x := by
          dsimp only [gτ, permFun]
          congr 1; funext k; simp
        have hrhs : permFun sw01 gτ (x ∘ τ) = g (x ∘ Equiv.swap i j) := by
          dsimp only [gτ, permFun]
          congr 1; funext k
          change x (τ (sw01 (τ.symm k))) = x (Equiv.swap i j k)
          rw [hconj k]
        rw [hlhs, hrhs] at hsub
        exact hsub.symm
      obtain ⟨hd1, h, hh_deg, hh_eq⟩ := swap01_diff_factor F hn2 hgτ_deg hdiff_ne
      have hdiff_ideal : InBoolIdeal F f (gτ - permFun sw01 gτ) :=
        inBoolIdeal_sub hgτ_ideal (permFun_inBoolIdeal F hf sw01 hgτ_ideal)
      have hh_ideal : InBoolIdeal F (restrictPairs 1 hn2 f) h := by
        intro y hfy
        have hval := hdiff_ideal (prependAltPairs 1 hn2 y) hfy
        rw [hh_eq, liftPairDiff_prependAltPairs] at hval
        exact hval
      have hh_ne : h ≠ 0 := by
        intro h0
        apply hdiff_ne
        rw [hh_eq, h0]
        funext x; simp [liftPairDiff]
      have hf1_sym : IsSymmetricBool (restrictPairs 1 hn2 f) :=
        restrictPairs_isSymmetric 1 hn2 hf
      obtain ⟨ℓ', hℓ'n, hℓ'd, g₀, hg₀_sym, hg₀_deg, hg₀_ideal, hg₀_ne, _, _, _⟩ :=
        ih (n - 2) (by omega) hf1_sym hh_deg hh_ideal hh_ne
      have hℓ1n : 2 * (ℓ' + 1) ≤ n := by omega
      have hℓ1d : ℓ' + 1 ≤ d := by omega
      let e : Fin (n - 2 * (ℓ' + 1)) ≃ Fin (n - 2 - 2 * ℓ') :=
        { toFun := fun j => ⟨j.val, by omega⟩
          invFun := fun j => ⟨j.val, by omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let g' : FuncSpace F (n - 2 * (ℓ' + 1)) := fun y => g₀ (y ∘ e.symm)
      have hg'_sym : IsSymmetricFun g' := by
        intro σ y
        let σ₀ : Equiv.Perm (Fin (n - 2 - 2 * ℓ')) := (e.symm.trans σ).trans e
        have hcomp : (y ∘ σ) ∘ e.symm = (y ∘ e.symm) ∘ σ₀ := by
          funext k; rfl
        dsimp only [g']
        rw [hcomp, hg₀_sym σ₀]
      have hg'_deg : g' ∈ PolyLe F (n - 2 * (ℓ' + 1)) (d - (ℓ' + 1)) := by
        have hsub : d - 1 - ℓ' = d - (ℓ' + 1) := by omega
        rw [← hsub]
        exact polyLe_comp_equiv F e.symm hg₀_deg
      have hres_eq : ∀ y : Cube (n - 2 * (ℓ' + 1)),
          restrictPairs ℓ' hℓ'n (restrictPairs 1 hn2 f) (y ∘ e.symm) =
            restrictPairs (ℓ' + 1) hℓ1n f y := by
        intro y
        dsimp only [restrictPairs]
        congr 1
        funext i
        dsimp only [prependAltPairs, Function.comp_apply]
        by_cases h2 : i.val < 2
        · have h2l : i.val < 2 * (ℓ' + 1) := by omega
          simp [h2, h2l]
        · by_cases h2l : i.val < 2 * (ℓ' + 1)
          · have hlt : i.val - 2 < 2 * ℓ' := by omega
            have hmod : (i.val - 2) % 2 = i.val % 2 := by omega
            simp [h2, h2l, hlt, hmod]
          · have hge : ¬ (i.val - 2 < 2 * ℓ') := by omega
            simp only [h2, h2l, hge, ↓reduceDIte]
            congr 1
            apply Fin.ext
            change i.val - 2 * 1 - 2 * ℓ' = i.val - 2 * (ℓ' + 1)
            omega
      have hg'_ideal : InBoolIdeal F (restrictPairs (ℓ' + 1) hℓ1n f) g' := by
        intro y hfy
        apply hg₀_ideal (y ∘ e.symm)
        rw [hres_eq y, hfy]
      have hg'_ne : g' ≠ 0 := by
        intro h0
        apply hg₀_ne
        funext z
        have hz := congrFun h0 (z ∘ e)
        have hcomp : (z ∘ e) ∘ e.symm = z := by funext k; rfl
        dsimp only [g'] at hz
        rwa [hcomp] at hz
      have hlift_deg : liftPairDiff F (ℓ' + 1) hℓ1n g' ∈ PolyLe F n d := by
        have h := liftPairDiff_mem_polyLe F (ℓ' + 1) hℓ1n hg'_deg
        have hd_eq : d - (ℓ' + 1) + (ℓ' + 1) = d := by omega
        rwa [hd_eq] at h
      have hlift_ideal : InBoolIdeal F f (liftPairDiff F (ℓ' + 1) hℓ1n g') :=
        liftPairDiff_inBoolIdeal F (ℓ' + 1) hℓ1n hf hg'_ideal
      have hlift_ne : liftPairDiff F (ℓ' + 1) hℓ1n g' ≠ 0 := by
        intro h0
        apply hg'_ne
        funext y
        have hy := congrFun h0 (prependAltPairs (ℓ' + 1) hℓ1n y)
        rwa [liftPairDiff_prependAltPairs] at hy
      exact ⟨ℓ' + 1, hℓ1n, hℓ1d, g', hg'_sym, hg'_deg, hg'_ideal, hg'_ne,
        hlift_deg, hlift_ideal, hlift_ne⟩

/-- **Corollary 4.2 (Beck–Li 2013 — Exact Symmetrization Reduction for Immunity):**
For any symmetric Boolean function `f : Cube n → Bool` over ANY field `F`, `⟨f⟩` contains a nonzero
polynomial of degree `≤ d` if and only if there exists `ℓ` (`2 * ℓ ≤ n`, `ℓ ≤ d`) such that
`⟨f|_{ρ_ℓ}⟩` contains a nonzero **symmetric** polynomial of degree `≤ d - ℓ`. -/
theorem bl13_cor4_2_symmetrization_iff (F : Type*) [Field F] {n d : Nat}
    {f : Cube n → Bool} (hf : IsSymmetricBool f) :
    HasImmunityLe F f d ↔
      ∃ (ℓ : Nat) (hℓn : 2 * ℓ ≤ n), ℓ ≤ d ∧
        ∃ g' : FuncSpace F (n - 2 * ℓ),
          IsSymmetricFun g' ∧
          g' ∈ PolyLe F (n - 2 * ℓ) (d - ℓ) ∧
          InBoolIdeal F (restrictPairs ℓ hℓn f) g' ∧
          g' ≠ 0 := by
  constructor
  · rintro ⟨g, hg_deg, hg_ideal, hg_ne⟩
    obtain ⟨ℓ, hℓn, hℓd, g', hsym, hdeg', hideal', hne', _, _, _⟩ :=
      bl13_lem4_1_symmetrization F hf hg_deg hg_ideal hg_ne
    exact ⟨ℓ, hℓn, hℓd, g', hsym, hdeg', hideal', hne'⟩
  · rintro ⟨ℓ, hℓn, hℓd, g', _, hdeg', hideal', hne'⟩
    have hlift_deg : liftPairDiff F ℓ hℓn g' ∈ PolyLe F n d := by
      have h := liftPairDiff_mem_polyLe F ℓ hℓn hdeg'
      have hd_eq : d - ℓ + ℓ = d := by omega
      rwa [hd_eq] at h
    have hlift_ideal := liftPairDiff_inBoolIdeal F ℓ hℓn hf hideal'
    have hlift_ne : liftPairDiff F ℓ hℓn g' ≠ 0 := by
      intro h0
      apply hne'
      funext y
      have hy := congrFun h0 (prependAltPairs ℓ hℓn y)
      rwa [liftPairDiff_prependAltPairs] at hy
    exact ⟨liftPairDiff F ℓ hℓn g', hlift_deg, hlift_ideal, hlift_ne⟩

end PNP.BL13ModQIdealImmunityCore
