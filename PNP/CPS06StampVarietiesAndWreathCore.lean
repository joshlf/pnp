/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPT05WireLinearAC0LowerBoundCore
import PNP.FiniteAutomata
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Non-Uniform Stamp Varieties, Stable Semigroups `S(μ)`, Wreath Products, & `DA` / `LDA` (`CPS '06`)

This module formalizes the finite-semigroup and stamp-variety foundations of Chaubard, Pin, and
Straubing (*Theor. Comput. Sci.* 356(1–2):151–167, 2006, `doi:10.1016/j.tcs.2006.01.039`),
Schützenberger (1976), Trotter (1995), Almeida (1996), and Straubing (1994), bridging them directly
to the Barrington–Thérien finite-monoid framework (`PNP.BT88MonoidProgramCore`,
`PNP.BT88AperiodicMonoidAC0Equiv`) and `PNP.FiniteAutomata`:

1. **Finite Semigroups, Universal Idempotent Power `x^ω`, & Local Subsemigroups (`Section 1`):**
   - Defines positive semigroup powers `spow x k = x ^ (k + 1)` and universal finite-semigroup
     idempotent power `idemPow x = spow x (idemExp S - 1)` where `idemExp S = max 1 (card S)!`.
   - Proves idempotence (`idemPow_idem`), uniqueness (`idemPow_unique`), cyclic shift
     (`idemPow_mul_comm_shift`), homomorphism preservation (`idemPow_map`), and fast `O(|S|)`
     computable idempotent search (`findIdemPow`, `findIdemPow_eq_idemPow`).
   - Defines local subsemigroups `LocalSubsemigroup S e = { x : S // e * x = x ∧ x * e = x }`
     (proved equivalent to `e · S · e` for idempotents `e`) and semigroup division
     `SemigroupDiv T S` / `DividesSemigroup T S`.
2. **Schützenberger–Trotter `DA` & `LDA` Pseudovarieties (`Section 2`):**
   - Defines `InDA S` (`(x * y)^ω * x * (x * y)^ω = (x * y)^ω`), `InDAThreeVar S`
     (`(x * y * z)^ω * y * (x * y * z)^ω = (x * y * z)^ω`), `RegularIsIdem S`
     (`∀ x, (∃ y, x * y * x = x) → x * x = x`), `IsAperiodicSemigroup S`, and
     `InLDA S` (`∀ e ∈ E(S), LocalSubsemigroup S e ∈ DA`).
   - Proves the unconditional equivalences `inDA_iff_regularIsIdem` and `inDA_iff_threeVar`,
     `inDA_implies_aperiodic`, `inDA_monoid_implies_aperiodicMonoid`, and pseudovariety closure
     under division and finite direct products (`inDA_of_divides`, `inDA_prod`, `inLDA_of_divides`,
     `inLDA_prod`, `inDA_implies_inLDA`).
   - Constructs the 5-element Brandt semigroup `BrandtB2` and 6-element Brandt monoid
     `BrandtB2Monoid`, proving `aperiodic_brandtB2Monoid` (`B₂¹ ∈ A`), `brandtB2_not_inDA`,
     `brandtB2Monoid_not_inDA` (`B₂¹ ∉ DA`), `u2Elem_inDA` (`U₂ ∈ DA`), and `zmod_not_inDA`
     (`ZMod p ∉ DA` for `p ≥ 2`), unconditionally separating `DA ⊊ A` (`inDA_strict_subset_aperiodic`).
3. **Non-Uniform Stamps, Stable Semigroup `S(μ)`, Neutral-Letter Collapse, & Wreath Products (`Section 3`):**
   - Defines length-preserving monoid stamps `MonoidStamp Σ M`, recognition `StampRecognizes μ L`,
     and neutral-letter stamps `HasNeutralLetter μ` (`∃ a : Σ, μ.gen a = 1`, formalizing the `NL`
     hypothesis of Koucký–Pudlák–Thérien `DA ∩ NL`).
   - Constructs the finite subset-product semigroup `FinsetProd M` and defines the exact stable
     semigroup **`S(μ) = μ(Σ^s)`** (`stableFinset μ`, `StableSemigroup μ`) as the unique idempotent
     power of `μ(Σ¹)` inside `FinsetProd M`.
   - Proves `stableFinset_mul_self` (`S(μ) · S(μ) = S(μ)`), `stableFinset_unique`,
     `hasNeutralLetter_one_mem_stableFinset`, `hasNeutralLetter_reachable_mem_stableFinset`, and
     `hasNeutralLetter_surj_eq_univ` (when `μ` is surjective with a neutral letter, `S(μ) = M`).
   - Defines the sequential wreath product of stamps `stampWreath μTop μBase` over
     `BT88MonoidProgramCore.WreathProd Top Base` and proves `stampWreath_eval` and Boolean/product
     closure of stamp-recognizable languages (`stampRecognizes_compl`, `stampRecognizes_prod`).
   - Connects finite `DFA α (Fin Q)` directly to transformation monoids `TransMonoid Q` and stamps
     `dfaStamp dfa` (`dfaStamp_recognizes_accepts`).
-/

namespace PNP.CPS06StampVarietiesAndWreathCore

open PNP.OracleCircuit (Word)
open PNP.BT88MonoidProgramCore (WreathProd DividesMonoid MonoidDiv)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid U2Elem aperiodic_u2)

/-! ## Section 1: Finite Semigroups, Universal Idempotent Power `x^ω`, & Local Subsemigroups -/

/-- Positive semigroup power `spow x k = x ^ (k + 1)` defined by structural recursion without
requiring a multiplicative identity. -/
def spow {S : Type*} [Semigroup S] (x : S) : Nat → S
  | 0 => x
  | k + 1 => spow x k * x

/-- Additive law for positive semigroup powers: `x^(a+1) * x^(b+1) = x^(a+b+2)`. -/
theorem spow_add {S : Type*} [Semigroup S] (x : S) (a : Nat) :
    ∀ b : Nat, spow x a * spow x b = spow x (a + b + 1)
  | 0 => rfl
  | b + 1 => by
      change spow x a * (spow x b * x) = spow x (a + (b + 1) + 1)
      rw [← mul_assoc, spow_add x a b]
      have h : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [h]; rfl

/-- Left-multiplication step `x * spow x k = spow x (k + 1)`. -/
theorem mul_spow_self {S : Type*} [Semigroup S] (x : S) :
    ∀ k : Nat, x * spow x k = spow x (k + 1)
  | 0 => rfl
  | k + 1 => by
      change x * (spow x k * x) = spow x (k + 1) * x
      rw [← mul_assoc, mul_spow_self x k]

/-- Commutativity of positive powers of the same element. -/
theorem spow_comm {S : Type*} [Semigroup S] (x : S) (a b : Nat) :
    spow x a * spow x b = spow x b * spow x a := by
  rw [spow_add, spow_add, Nat.add_comm a b]

/-- Cyclic shift identity `(x * y)^(k+1) * x = x * (y * x)^(k+1)`. -/
theorem spow_mul_shift {S : Type*} [Semigroup S] (x y : S) :
    ∀ k : Nat, spow (x * y) k * x = x * spow (y * x) k
  | 0 => by simp [spow, mul_assoc]
  | k + 1 => by
      change (spow (x * y) k * (x * y)) * x = x * (spow (y * x) k * (y * x))
      rw [← mul_assoc, spow_mul_shift x y k, mul_assoc, mul_assoc]

/-- Multiplicative law for iterated positive powers: `spow (spow x k) m = spow x ((m+1)*(k+1) - 1)`. -/
theorem spow_mul_exp {S : Type*} [Semigroup S] (x : S) (k : Nat) :
    ∀ m : Nat, spow (spow x k) m = spow x ((m + 1) * (k + 1) - 1)
  | 0 => by simp [spow]
  | m + 1 => by
      change spow (spow x k) m * spow x k = spow x ((m + 2) * (k + 1) - 1)
      rw [spow_mul_exp x k m, spow_add]
      congr 1; have h1 : 1 ≤ (m + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : (m + 2) * (k + 1) = (m + 1) * (k + 1) + (k + 1) := by ring
      omega

/-- Any semigroup homomorphism commutes with `spow`. -/
theorem spow_map {S T : Type*} [Semigroup S] [Semigroup T] (f : S → T)
    (hf : ∀ a b, f (a * b) = f a * f b) (x : S) :
    ∀ k : Nat, f (spow x k) = spow (f x) k
  | 0 => rfl
  | k + 1 => by change f (spow x k * x) = spow (f x) k * f x; rw [hf, spow_map f hf x k]

/-- Positive powers of an idempotent equal the idempotent itself. -/
theorem spow_of_idem {S : Type*} [Semigroup S] {e : S} (he : e * e = e) :
    ∀ k : Nat, spow e k = e
  | 0 => rfl
  | k + 1 => by change spow e k * e = e; rw [spow_of_idem he k, he]

/-- In a monoid, `spow x k = x ^ (k + 1)`. -/
theorem spow_eq_pow {M : Type*} [Monoid M] (x : M) : ∀ k : Nat, spow x k = x ^ (k + 1)
  | 0 => by simp [spow]
  | k + 1 => by change spow x k * x = x ^ (k + 2); rw [spow_eq_pow x k, ← pow_succ]

/-- Universal finite-semigroup idempotent exponent `idemExp S = max 1 (Fintype.card S)!`. -/
def idemExp (S : Type*) [Fintype S] : Nat :=
  max 1 (Fintype.card S).factorial

/-- `idemExp S` is strictly positive for every finite type `S`. -/
theorem idemExp_pos (S : Type*) [Fintype S] : 1 ≤ idemExp S :=
  Nat.le_max_left 1 _

/-- Universal idempotent power `idemPow x = x^ω` in any finite semigroup `S`. -/
def idemPow {S : Type*} [Semigroup S] [Fintype S] (x : S) : S :=
  spow x (idemExp S - 1)

private theorem cps_spow_period {S : Type*} [Semigroup S] {x : S} {i p : Nat}
    (hper : spow x (i + p) = spow x i) : ∀ d : Nat, spow x (i + d + p) = spow x (i + d)
  | 0 => by simpa using hper
  | d + 1 => by
      have h1 : i + (d + 1) + p = (i + d + p) + 1 := by omega
      have h2 : i + (d + 1) = (i + d) + 1 := by omega
      rw [h1, h2]; change spow x (i + d + p) * x = spow x (i + d) * x
      rw [cps_spow_period hper d]

private theorem cps_spow_period_mul {S : Type*} [Semigroup S] {x : S} {i p : Nat}
    (hper : spow x (i + p) = spow x i) (m : Nat) (hm : i ≤ m) :
    ∀ r : Nat, spow x (m + r * p) = spow x m
  | 0 => by simp
  | r + 1 => by
      have h1 : m + (r + 1) * p = i + ((m - i) + r * p) + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : i + ((m - i) + r * p) = m + r * p := by omega
      rw [h1, cps_spow_period hper, h2, cps_spow_period_mul hper m hm r]

/-- **Universal Idempotence (`idemPow_idem`):** for every element `x` of a finite semigroup `S`,
`idemPow x * idemPow x = idemPow x`. -/
theorem idemPow_idem {S : Type*} [Semigroup S] [Fintype S] (x : S) :
    idemPow x * idemPow x = idemPow x := by
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card S + 1) => spow x i.val) hlt
  have hlt_ab : ∃ i j : Nat, i < j ∧ j ≤ Fintype.card S ∧ spow x i = spow x j := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h2
    · exact ⟨a.val, b.val, h1, Nat.le_of_lt_succ b.isLt, heq⟩
    · exact ⟨b.val, a.val, h2, Nat.le_of_lt_succ a.isLt, heq.symm⟩
  obtain ⟨i, j, hij, hjc, hsp⟩ := hlt_ab
  let p := j - i
  have hp_pos : 1 ≤ p := by omega
  have hp_le : p ≤ Fintype.card S := by omega
  have hper : spow x (i + p) = spow x i := by rw [show i + p = j from by omega]; exact hsp.symm
  have hdvd : p ∣ (Fintype.card S).factorial := Nat.dvd_factorial hp_pos hp_le
  have hfac_pos : 1 ≤ (Fintype.card S).factorial := Nat.factorial_pos _
  have hcard_le_fac : Fintype.card S ≤ (Fintype.card S).factorial := Nat.self_le_factorial _
  have hexp_eq : idemExp S = (Fintype.card S).factorial := Nat.max_eq_right hfac_pos
  obtain ⟨q, hq⟩ := hdvd
  have him : i ≤ idemExp S - 1 := by rw [hexp_eq]; omega
  have hqp : idemExp S = q * p := hexp_eq.trans (hq.trans (Nat.mul_comm p q))
  have hpos := idemExp_pos S
  have hadd : (idemExp S - 1) + (idemExp S - 1) + 1 = (idemExp S - 1) + q * p := by rw [← hqp]; omega
  dsimp only [idemPow]; rw [spow_add, hadd, cps_spow_period_mul hper (idemExp S - 1) him q]

/-- **Uniqueness of the Idempotent Power (`idemPow_unique`):** any idempotent occurring among the
positive powers of `x` equals `idemPow x`. -/
theorem idemPow_unique {S : Type*} [Semigroup S] [Fintype S] {x e : S}
    (hk : ∃ k : Nat, spow x k = e) (he : e * e = e) : e = idemPow x := by
  obtain ⟨k, rfl⟩ := hk
  have hpos := idemExp_pos S
  have h1 : spow (spow x k) (idemExp S - 1) = spow x k := spow_of_idem he (idemExp S - 1)
  have h2 : spow (idemPow x) k = idemPow x := spow_of_idem (idemPow_idem x) k
  rw [spow_mul_exp, Nat.sub_add_cancel hpos] at h1
  dsimp only [idemPow] at h2
  rw [spow_mul_exp, Nat.sub_add_cancel hpos, Nat.mul_comm (k + 1) (idemExp S)] at h2
  exact h1.symm.trans h2

/-- An idempotent satisfies `idemPow e = e`. -/
theorem idemPow_of_idem {S : Type*} [Semigroup S] [Fintype S] {e : S} (he : e * e = e) :
    idemPow e = e :=
  (idemPow_unique ⟨0, rfl⟩ he).symm

/-- Cyclic shift for idempotent powers: `(x * y)^ω * x = x * (y * x)^ω`. -/
theorem idemPow_mul_shift {S : Type*} [Semigroup S] [Fintype S] (x y : S) :
    idemPow (x * y) * x = x * idemPow (y * x) :=
  spow_mul_shift x y (idemExp S - 1)

/-- Any semigroup homomorphism commutes with `idemPow`. -/
theorem idemPow_map {S T : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]
    (f : S → T) (hf : ∀ a b, f (a * b) = f a * f b) (x : S) :
    f (idemPow x) = idemPow (f x) := by
  apply idemPow_unique ⟨idemExp S - 1, (spow_map f hf x (idemExp S - 1)).symm⟩
  change f (idemPow x) * f (idemPow x) = f (idemPow x)
  rw [← hf, idemPow_idem]

/-- Computable `O(|S|)` search for the unique idempotent power of `x` (avoids computing `|S|!`). -/
def findIdemPowAux {S : Type*} [Semigroup S] [DecidableEq S] (x : S) : Nat → S → S
  | 0, cur => cur
  | fuel + 1, cur => if cur * cur = cur then cur else findIdemPowAux x fuel (cur * x)

/-- Fast executable idempotent power `findIdemPow x` running in at most `|S| + 1` multiplications. -/
def findIdemPow {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] (x : S) : S :=
  findIdemPowAux x (Fintype.card S) x

private theorem cps_findIdemPowAux_spec {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    (x : S) : ∀ (fuel k : Nat), (∃ d ≤ fuel, spow x (k + d) * spow x (k + d) = spow x (k + d)) →
      findIdemPowAux x fuel (spow x k) = idemPow x
  | 0, k, ⟨d, hd, hid⟩ => by
      have hd0 : d = 0 := by omega
      subst hd0; rw [Nat.add_zero] at hid
      exact idemPow_unique ⟨k, rfl⟩ hid
  | fuel + 1, k, ⟨d, hd, hid⟩ => by
      dsimp only [findIdemPowAux]
      split_ifs with hcur
      · exact idemPow_unique ⟨k, rfl⟩ hcur
      · have hd_pos : 1 ≤ d := by
          by_contra h0; have hd0 : d = 0 := by omega
          subst hd0; rw [Nat.add_zero] at hid; exact hcur hid
        change findIdemPowAux x fuel (spow x (k + 1)) = idemPow x
        exact cps_findIdemPowAux_spec x fuel (k + 1) ⟨d - 1, by omega, by
          have : k + 1 + (d - 1) = k + d := by omega
          rw [this]; exact hid⟩

/-- `findIdemPow x` computes the exact universal idempotent power `idemPow x`. -/
theorem findIdemPow_eq_idemPow {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] (x : S) :
    findIdemPow x = idemPow x := by
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card S + 1) => spow x i.val) hlt
  have hlt_ab : ∃ i j : Nat, i < j ∧ j ≤ Fintype.card S ∧ spow x i = spow x j := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h2
    · exact ⟨a.val, b.val, h1, Nat.le_of_lt_succ b.isLt, heq⟩
    · exact ⟨b.val, a.val, h2, Nat.le_of_lt_succ a.isLt, heq.symm⟩
  obtain ⟨i, j, hij, hjc, hsp⟩ := hlt_ab
  let p := j - i
  have hper : spow x (i + p) = spow x i := by rw [show i + p = j from by omega]; exact hsp.symm
  -- Find a multiple `m * p` in `[i + 1 .. i + p]` (`= [i + 1 .. j]`), so `d = m * p - 1 < j ≤ card S`.
  let m := i / p + 1
  have hm_lo : i + 1 ≤ m * p := by
    have h1 := Nat.lt_div_mul_add (a := i) (b := p) (by omega)
    dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hm_hi : m * p ≤ i + p := by
    have h1 := Nat.div_mul_le_self i p
    dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]; omega
  let d := m * p - 1
  have hd_le : d ≤ Fintype.card S := by dsimp only [d, p] at hm_hi ⊢; omega
  have hid : spow x d * spow x d = spow x d := by
    rw [spow_add, show d + d + 1 = d + m * p from by dsimp only [d]; omega]
    exact cps_spow_period_mul hper d (by dsimp only [d]; omega) m
  exact cps_findIdemPowAux_spec x (Fintype.card S) 0 ⟨d, hd_le, by simpa using hid⟩

/-- Local subsemigroup `e · S · e` of a semigroup `S` at an element `e`, represented cleanly by the
two-sided absorption predicate `e * x = x ∧ x * e = x`. -/
def LocalSubsemigroup (S : Type*) [Semigroup S] (e : S) : Type _ :=
  { x : S // e * x = x ∧ x * e = x }

/-- Semigroup instance on `LocalSubsemigroup S e`. -/
instance {S : Type*} [Semigroup S] (e : S) : Semigroup (LocalSubsemigroup S e) where
  mul a b := ⟨a.1 * b.1, by rw [← mul_assoc, a.2.1], by rw [mul_assoc, b.2.2]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)

/-- DecidableEq instance on `LocalSubsemigroup S e`. -/
instance {S : Type*} [Semigroup S] [DecidableEq S] (e : S) : DecidableEq (LocalSubsemigroup S e) :=
  inferInstanceAs (DecidableEq { x : S // e * x = x ∧ x * e = x })

/-- Fintype instance on `LocalSubsemigroup S e`. -/
instance {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] (e : S) :
    Fintype (LocalSubsemigroup S e) :=
  inferInstanceAs (Fintype { x : S // e * x = x ∧ x * e = x })

/-- For any idempotent `e`, `x ∈ LocalSubsemigroup S e` iff `∃ s : S, x = e * s * e`. -/
theorem localSubsemigroup_iff_sandwich {S : Type*} [Semigroup S] {e : S} (he : e * e = e) (x : S) :
    (e * x = x ∧ x * e = x) ↔ ∃ s : S, x = e * s * e := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x, by rw [h1, h2]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩

/-- Sandwich embedding `s ↦ e * s * e` into `LocalSubsemigroup S e` for an idempotent `e`. -/
def sandwichElem {S : Type*} [Semigroup S] {e : S} (he : e * e = e) (s : S) :
    LocalSubsemigroup S e :=
  ⟨e * s * e, (localSubsemigroup_iff_sandwich he (e * s * e)).mpr ⟨s, rfl⟩⟩

/-- `idemPow` in `LocalSubsemigroup S e` coincides with `idemPow` in the ambient semigroup `S`. -/
theorem idemPow_localSubsemigroup {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    (e : S) (x : LocalSubsemigroup S e) : (idemPow x).1 = idemPow x.1 :=
  idemPow_map (fun a : LocalSubsemigroup S e => a.1) (fun _ _ => rfl) x

/-- Semigroup division witness `T ≺ S`: a subsemigroup `carrier ⊆ S` with a surjective semigroup
homomorphism `hom : {x // carrier x} → T`. -/
structure SemigroupDiv (T S : Type*) [Semigroup T] [Semigroup S] where
  /- Carrier predicate of the subsemigroup of `S`. -/
  carrier : S → Prop
  /- Closure of `carrier` under multiplication. -/
  mul_mem : ∀ {a b : S}, carrier a → carrier b → carrier (a * b)
  /- Homomorphism from the subsemigroup onto `T`. -/
  hom : { x : S // carrier x } → T
  /- Multiplicativity of `hom`. -/
  map_mul : ∀ a b, hom ⟨a.1 * b.1, mul_mem a.2 b.2⟩ = hom a * hom b
  /- Surjectivity of `hom`. -/
  surj : Function.Surjective hom

/-- Semigroup division relation `T ≺ S`. -/
def DividesSemigroup (T S : Type*) [Semigroup T] [Semigroup S] : Prop :=
  Nonempty (SemigroupDiv T S)

/-- Reflexivity of semigroup division. -/
theorem dividesSemigroup_refl (S : Type*) [Semigroup S] : DividesSemigroup S S :=
  ⟨{ carrier := fun _ => True, mul_mem := fun _ _ => trivial, hom := Subtype.val,
     map_mul := fun _ _ => rfl, surj := fun x => ⟨⟨x, trivial⟩, rfl⟩ }⟩

/-- Transitivity of semigroup division. -/
theorem dividesSemigroup_trans {R T S : Type*} [Semigroup R] [Semigroup T] [Semigroup S]
    (h1 : DividesSemigroup R T) (h2 : DividesSemigroup T S) : DividesSemigroup R S := by
  obtain ⟨d1⟩ := h1; obtain ⟨d2⟩ := h2
  refine ⟨{
    carrier := fun s => ∃ hs : d2.carrier s, d1.carrier (d2.hom ⟨s, hs⟩)
    mul_mem := fun ⟨ha, hda⟩ ⟨hb, hdb⟩ =>
      ⟨d2.mul_mem ha hb, by rw [d2.map_mul ⟨_, ha⟩ ⟨_, hb⟩]; exact d1.mul_mem hda hdb⟩
    hom := fun s => d1.hom ⟨d2.hom ⟨s.1, s.2.1⟩, s.2.2⟩
    map_mul := fun a b => by
      have hm_ab : d1.carrier (d2.hom ⟨a.1 * b.1, d2.mul_mem a.2.1 b.2.1⟩) := by
        rw [d2.map_mul ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩]; exact d1.mul_mem a.2.2 b.2.2
      have hsub : (⟨d2.hom ⟨a.1 * b.1, d2.mul_mem a.2.1 b.2.1⟩, hm_ab⟩ : { t : T // d1.carrier t }) =
          ⟨d2.hom ⟨a.1, a.2.1⟩ * d2.hom ⟨b.1, b.2.1⟩, d1.mul_mem a.2.2 b.2.2⟩ :=
        Subtype.ext (d2.map_mul ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩)
      exact (congrArg d1.hom hsub).trans (d1.map_mul ⟨d2.hom ⟨a.1, a.2.1⟩, a.2.2⟩ ⟨d2.hom ⟨b.1, b.2.1⟩, b.2.2⟩)
    surj := fun r => by
      obtain ⟨⟨t, ht⟩, htr⟩ := d1.surj r
      obtain ⟨⟨s, hs⟩, hst⟩ := d2.surj t
      refine ⟨⟨s, hs, hst.symm ▸ ht⟩, ?_⟩
      have hsub : (⟨d2.hom ⟨s, hs⟩, hst.symm ▸ ht⟩ : { u : T // d1.carrier u }) = ⟨t, ht⟩ := Subtype.ext hst
      exact (congrArg d1.hom hsub).trans htr }⟩

/-- Every monoid division `DividesMonoid M N` induces a semigroup division `DividesSemigroup M N`. -/
theorem dividesSemigroup_of_dividesMonoid {M N : Type*} [Monoid M] [Monoid N]
    (h : DividesMonoid M N) : DividesSemigroup M N := by
  obtain ⟨d⟩ := h
  exact ⟨{
    carrier := fun x => x ∈ d.sub
    mul_mem := fun ha hb => d.sub.mul_mem ha hb
    hom := fun x => d.hom x
    map_mul := fun a b => d.hom.map_mul a b
    surj := d.surj }⟩

/-! ## Section 2: Schützenberger–Trotter `DA` & `LDA` Pseudovarieties and `B₂` Separation -/

/-- Finite semigroup membership in the pseudovariety **`DA`** via the canonical 2-variable
pseudoidentity `(x * y)^ω * x * (x * y)^ω = (x * y)^ω`. -/
def InDA (S : Type*) [Semigroup S] [Fintype S] : Prop :=
  ∀ x y : S, idemPow (x * y) * x * idemPow (x * y) = idemPow (x * y)

/-- Equivalent 3-variable pseudoidentity `(x * y * z)^ω * y * (x * y * z)^ω = (x * y * z)^ω` for
**`DA`**. -/
def InDAThreeVar (S : Type*) [Semigroup S] [Fintype S] : Prop :=
  ∀ x y z : S, idemPow (x * y * z) * y * idemPow (x * y * z) = idemPow (x * y * z)

/-- Schützenberger–Trotter regularity criterion for **`DA`**: every regular element is idempotent. -/
def RegularIsIdem (S : Type*) [Semigroup S] : Prop :=
  ∀ x : S, (∃ y : S, x * y * x = x) → x * x = x

/-- Aperiodicity of a finite semigroup: `x^ω * x = x^ω` for all `x : S`. -/
def IsAperiodicSemigroup (S : Type*) [Semigroup S] [Fintype S] : Prop :=
  ∀ x : S, idemPow x * x = idemPow x

/-- Local pseudovariety **`LDA`**: every local subsemigroup `e · S · e` at an idempotent
`e ∈ E(S)` belongs to `DA`. -/
def InLDA (S : Type*) [Semigroup S] [Fintype S] [DecidableEq S] : Prop :=
  ∀ e : S, e * e = e → InDA (LocalSubsemigroup S e)

/-- `RegularIsIdem S` implies `IsAperiodicSemigroup S`. -/
theorem regularIsIdem_implies_aperiodic {S : Type*} [Semigroup S] [Fintype S]
    (hR : RegularIsIdem S) : IsAperiodicSemigroup S := by
  intro x
  have hpos := idemExp_pos S
  let z := idemPow x * x
  have hz_reg : ∃ y : S, z * y * z = z := by
    by_cases h1 : idemExp S = 1
    · refine ⟨idemPow x, ?_⟩
      have hix : idemPow x = x := by dsimp only [idemPow]; rw [h1]; rfl
      have hxx : x * x = x := by simpa [hix] using idemPow_idem x
      dsimp only [z]; rw [hix, hxx, hxx, hxx]
    · have h2 : 2 ≤ idemExp S := by omega
      refine ⟨spow x (idemExp S - 2), ?_⟩
      dsimp only [z, idemPow]
      rw [mul_assoc (spow x (idemExp S - 1)) x, mul_assoc (spow x (idemExp S - 1)) (x * spow x (idemExp S - 2)),
        mul_spow_self x (idemExp S - 2), show idemExp S - 2 + 1 = idemExp S - 1 from by omega]
      change idemPow x * (idemPow x * (idemPow x * x)) = idemPow x * x
      rw [← mul_assoc (idemPow x) (idemPow x), idemPow_idem, ← mul_assoc, idemPow_idem]
  have hz_idem : z * z = z := hR z hz_reg
  have hz_pow : z = spow x (idemExp S) := by
    dsimp only [z, idemPow]
    have : idemExp S = (idemExp S - 1) + 1 := by omega
    conv_rhs => rw [this]
    rfl
  exact idemPow_unique ⟨idemExp S, hz_pow.symm⟩ hz_idem

/-- **Schützenberger–Trotter Equivalence (`inDA_iff_regularIsIdem`):**
A finite semigroup `S` satisfies `(x * y)^ω * x * (x * y)^ω = (x * y)^ω` iff every regular element
of `S` is idempotent. -/
theorem inDA_iff_regularIsIdem {S : Type*} [Semigroup S] [Fintype S] :
    InDA S ↔ RegularIsIdem S := by
  constructor
  · intro hDA x ⟨y, hxyx⟩
    have hxy_id : (x * y) * (x * y) = x * y := by rw [← mul_assoc, hxyx]
    have h1 := hDA x y
    rw [idemPow_of_idem hxy_id] at h1
    have h2 : (x * y) * x * (x * y) * x = (x * y) * x := congrArg (· * x) h1
    rw [hxyx, mul_assoc, hxyx] at h2
    exact h2
  · intro hR x y
    have hAp := regularIsIdem_implies_aperiodic hR
    let e := idemPow (x * y)
    have he_xy : e * (x * y) = e := hAp (x * y)
    let a := e * x
    let b := y * e
    have hab : a * b = e := by
      dsimp only [a, b]; rw [mul_assoc, ← mul_assoc x y e, ← mul_assoc e (x * y) e, he_xy, idemPow_idem]
    have ha_reg : a * b * a = a := by
      rw [hab]; dsimp only [a]; rw [← mul_assoc, idemPow_idem]
    have ha_id : a * a = a := hR a ⟨b, ha_reg⟩
    change a * e = e
    rw [← hab, ← mul_assoc, ha_id]

/-- **3-Variable Equivalence (`inDA_iff_threeVar`):**
`InDA S` is equivalent to `(x * y * z)^ω * y * (x * y * z)^ω = (x * y * z)^ω`. -/
theorem inDA_iff_threeVar {S : Type*} [Semigroup S] [Fintype S] :
    InDA S ↔ InDAThreeVar S := by
  constructor
  · intro hDA x y z
    have hR : RegularIsIdem S := inDA_iff_regularIsIdem.mp hDA
    have hAp := regularIsIdem_implies_aperiodic hR
    let e := idemPow (x * y * z)
    have he_xyz : e * (x * y * z) = e := hAp (x * y * z)
    let u := e * x
    let v := (y * z) * e
    have huv : u * v = e := by
      dsimp only [u, v]
      rw [mul_assoc, ← mul_assoc x (y * z) e, ← mul_assoc x y z, ← mul_assoc e (x * y * z) e, he_xyz, idemPow_idem]
    have hv_reg : v * u * v = v := by
      rw [mul_assoc, huv]; dsimp only [v]; rw [mul_assoc, idemPow_idem]
    have hv_id : v * v = v := hR v ⟨u, hv_reg⟩
    have hev : e * v = e := by rw [← huv, mul_assoc, hv_id]
    let u' := e * y
    let v' := z * e
    have huv' : u' * v' = e := by
      dsimp only [u', v']; rw [mul_assoc, ← mul_assoc y z e]; exact hev
    have hu'_reg : u' * v' * u' = u' := by
      rw [huv']; dsimp only [u']; rw [← mul_assoc, idemPow_idem]
    have hu'_id : u' * u' = u' := hR u' ⟨v', hu'_reg⟩
    change u' * e = e
    rw [← huv', ← mul_assoc, hu'_id]
  · intro h3 x y
    have h := h3 (x * y) x y
    have hsq : idemPow (x * y * x * y) = idemPow (x * y) := by
      have h1 : x * y * x * y = spow (x * y) 1 := by simp [spow, mul_assoc]
      rw [h1]
      have hsp : spow (spow (x * y) 1) (idemExp S - 1) = spow (x * y) (idemExp S * 2 - 1) := by
        rw [spow_mul_exp, Nat.sub_add_cancel (idemExp_pos S)]
      exact idemPow_unique ⟨idemExp S * 2 - 1, hsp.symm⟩ (idemPow_idem (spow (x * y) 1))
    rw [hsq] at h; exact h

/-- Every semigroup in `DA` is aperiodic (`IsAperiodicSemigroup S`). -/
theorem inDA_implies_aperiodic {S : Type*} [Semigroup S] [Fintype S] (hDA : InDA S) :
    IsAperiodicSemigroup S :=
  regularIsIdem_implies_aperiodic (inDA_iff_regularIsIdem.mp hDA)

/-- Every finite monoid in `DA` is aperiodic in the sense of `BT88AperiodicMonoidAC0Equiv.AperiodicMonoid`. -/
theorem inDA_monoid_implies_aperiodicMonoid {M : Type*} [Monoid M] [Fintype M] (hDA : InDA M) :
    AperiodicMonoid M := by
  refine ⟨idemExp M, fun x => ?_⟩
  have h1 := inDA_implies_aperiodic hDA x
  dsimp only [idemPow] at h1
  rw [spow_eq_pow, Nat.sub_add_cancel (idemExp_pos M)] at h1
  rw [pow_succ]; exact h1

/-- **`DA` Division Closure (`inDA_of_divides`):** `T ≺ S` and `S ∈ DA` imply `T ∈ DA`. -/
theorem inDA_of_divides {T S : Type*} [Semigroup T] [Fintype T] [Semigroup S] [Fintype S]
    (hdiv : DividesSemigroup T S) (hS : InDA S) : InDA T := by
  obtain ⟨d⟩ := hdiv
  intro x y
  obtain ⟨a, ha⟩ := d.surj x; obtain ⟨b, hb⟩ := d.surj y
  let ab : { s : S // d.carrier s } := ⟨a.1 * b.1, d.mul_mem a.2 b.2⟩
  have hab : d.hom ab = x * y := by rw [d.map_mul, ha, hb]
  have hmem_ab : ∀ k, d.carrier (spow (a.1 * b.1) k) := fun k => by
    induction k with | zero => exact d.mul_mem a.2 b.2 | succ k ih => exact d.mul_mem ih (d.mul_mem a.2 b.2)
  let eS : { s : S // d.carrier s } := ⟨idemPow (a.1 * b.1), hmem_ab (idemExp S - 1)⟩
  have hpow : d.hom eS = idemPow (x * y) := by
    have hsp : ∀ k, d.hom ⟨spow (a.1 * b.1) k, hmem_ab k⟩ = spow (x * y) k := fun k => by
      induction k with
      | zero => exact hab
      | succ k ih =>
          have heq := d.map_mul ⟨spow (a.1 * b.1) k, hmem_ab k⟩ ab
          rw [ih, hab] at heq; exact heq
    apply idemPow_unique ⟨idemExp S - 1, (hsp (idemExp S - 1)).symm⟩
    rw [← d.map_mul]; exact congrArg d.hom (Subtype.ext (idemPow_idem (a.1 * b.1)))
  have h1 := congrArg d.hom (Subtype.ext (hS a.1 b.1) :
    (⟨eS.1 * a.1 * eS.1, d.mul_mem (d.mul_mem eS.2 a.2) eS.2⟩ : { s : S // d.carrier s }) = eS)
  rw [d.map_mul ⟨eS.1 * a.1, d.mul_mem eS.2 a.2⟩ eS, d.map_mul eS a, hpow, ha] at h1
  exact h1

/-- **`DA` Finite-Product Closure (`inDA_prod`):** `S₁, S₂ ∈ DA` implies `S₁ × S₂ ∈ DA`. -/
theorem inDA_prod {S₁ S₂ : Type*} [Semigroup S₁] [Fintype S₁] [Semigroup S₂] [Fintype S₂]
    (h1 : InDA S₁) (h2 : InDA S₂) : InDA (S₁ × S₂) := by
  intro x y
  have hp1 : (idemPow (x * y)).1 = idemPow (x.1 * y.1) :=
    idemPow_map Prod.fst (fun _ _ => rfl) (x * y)
  have hp2 : (idemPow (x * y)).2 = idemPow (x.2 * y.2) :=
    idemPow_map Prod.snd (fun _ _ => rfl) (x * y)
  exact Prod.ext
    (by change (idemPow (x * y)).1 * x.1 * (idemPow (x * y)).1 = (idemPow (x * y)).1
        rw [hp1]; exact h1 x.1 y.1)
    (by change (idemPow (x * y)).2 * x.2 * (idemPow (x * y)).2 = (idemPow (x * y)).2
        rw [hp2]; exact h2 x.2 y.2)

/-- Every semigroup in `DA` belongs to `LDA`. -/
theorem inDA_implies_inLDA {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] (hDA : InDA S) :
    InLDA S := by
  intro e _ x y
  apply Subtype.ext
  change (idemPow (x * y)).1 * x.1 * (idemPow (x * y)).1 = (idemPow (x * y)).1
  rw [idemPow_localSubsemigroup]; exact hDA x.1 y.1

/-- **`LDA` Finite-Product Closure (`inLDA_prod`):** `S₁, S₂ ∈ LDA` implies `S₁ × S₂ ∈ LDA`. -/
theorem inLDA_prod {S₁ S₂ : Type*} [Semigroup S₁] [Fintype S₁] [DecidableEq S₁]
    [Semigroup S₂] [Fintype S₂] [DecidableEq S₂] (h1 : InLDA S₁) (h2 : InLDA S₂) :
    InLDA (S₁ × S₂) := by
  intro e he
  have he1 : e.1 * e.1 = e.1 := congrArg Prod.fst he
  have he2 : e.2 * e.2 = e.2 := congrArg Prod.snd he
  intro x y
  apply Subtype.ext
  have hp1 : (idemPow (x * y)).1.1 = idemPow (x.1.1 * y.1.1) := by
    rw [idemPow_localSubsemigroup]; exact idemPow_map Prod.fst (fun _ _ => rfl) (x.1 * y.1)
  have hp2 : (idemPow (x * y)).1.2 = idemPow (x.1.2 * y.1.2) := by
    rw [idemPow_localSubsemigroup]; exact idemPow_map Prod.snd (fun _ _ => rfl) (x.1 * y.1)
  let x₁ : LocalSubsemigroup S₁ e.1 := ⟨x.1.1, congrArg Prod.fst x.2.1, congrArg Prod.fst x.2.2⟩
  let y₁ : LocalSubsemigroup S₁ e.1 := ⟨y.1.1, congrArg Prod.fst y.2.1, congrArg Prod.fst y.2.2⟩
  let x₂ : LocalSubsemigroup S₂ e.2 := ⟨x.1.2, congrArg Prod.snd x.2.1, congrArg Prod.snd x.2.2⟩
  let y₂ : LocalSubsemigroup S₂ e.2 := ⟨y.1.2, congrArg Prod.snd y.2.1, congrArg Prod.snd y.2.2⟩
  have hd1 := congrArg Subtype.val (h1 e.1 he1 x₁ y₁)
  have hd2 := congrArg Subtype.val (h2 e.2 he2 x₂ y₂)
  change (idemPow (x₁ * y₁)).1 * x.1.1 * (idemPow (x₁ * y₁)).1 = (idemPow (x₁ * y₁)).1 at hd1
  change (idemPow (x₂ * y₂)).1 * x.1.2 * (idemPow (x₂ * y₂)).1 = (idemPow (x₂ * y₂)).1 at hd2
  rw [idemPow_localSubsemigroup] at hd1 hd2
  exact Prod.ext
    (by change (idemPow (x * y)).1.1 * x.1.1 * (idemPow (x * y)).1.1 = (idemPow (x * y)).1.1
        rw [hp1]; exact hd1)
    (by change (idemPow (x * y)).1.2 * x.1.2 * (idemPow (x * y)).1.2 = (idemPow (x * y)).1.2
        rw [hp2]; exact hd2)

/-- **`LDA` Division Closure (`inLDA_of_divides`):** `T ≺ S` and `S ∈ LDA` imply `T ∈ LDA`. -/
theorem inLDA_of_divides {T S : Type*} [Semigroup T] [Fintype T] [DecidableEq T]
    [Semigroup S] [Fintype S] [DecidableEq S]
    (hdiv : DividesSemigroup T S) (hS : InLDA S) : InLDA T := by
  obtain ⟨d⟩ := hdiv
  intro e he
  obtain ⟨u, hu⟩ := d.surj e
  have hmem_sp : ∀ k, d.carrier (spow u.1 k) := fun k => by
    induction k with | zero => exact u.2 | succ k ih => exact d.mul_mem ih u.2
  let f : S := idemPow u.1
  have hf_mem : d.carrier f := hmem_sp (idemExp S - 1)
  have hf_id : f * f = f := idemPow_idem u.1
  have hf_hom : d.hom ⟨f, hf_mem⟩ = e := by
    have hsp : ∀ k, d.hom ⟨spow u.1 k, hmem_sp k⟩ = e := fun k => by
      induction k with
      | zero => exact hu
      | succ k ih =>
          have h1 := d.map_mul ⟨spow u.1 k, hmem_sp k⟩ u
          rw [ih, hu, he] at h1; exact h1
    exact hsp (idemExp S - 1)
  apply inDA_of_divides (S := LocalSubsemigroup S f) ?_ (hS f hf_id)
  refine ⟨{
    carrier := fun a => d.carrier a.1
    mul_mem := fun ha hb => d.mul_mem ha hb
    hom := fun a => ⟨d.hom ⟨a.1.1, a.2⟩, by
      have h1 := d.map_mul ⟨f, hf_mem⟩ ⟨a.1.1, a.2⟩
      rw [hf_hom] at h1; rw [← h1]; exact congrArg d.hom (Subtype.ext a.1.2.1), by
      have h2 := d.map_mul ⟨a.1.1, a.2⟩ ⟨f, hf_mem⟩
      rw [hf_hom] at h2; rw [← h2]; exact congrArg d.hom (Subtype.ext a.1.2.2)⟩
    map_mul := fun a b => Subtype.ext (d.map_mul ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)
    surj := fun t => by
      obtain ⟨s, hs⟩ := d.surj t.1
      let fsf : LocalSubsemigroup S f := sandwichElem hf_id s.1
      have hfsf_mem : d.carrier fsf.1 := d.mul_mem (d.mul_mem hf_mem s.2) hf_mem
      refine ⟨⟨fsf, hfsf_mem⟩, Subtype.ext ?_⟩
      change d.hom ⟨f * s.1 * f, hfsf_mem⟩ = t.1
      rw [d.map_mul ⟨f * s.1, d.mul_mem hf_mem s.2⟩ ⟨f, hf_mem⟩, d.map_mul ⟨f, hf_mem⟩ s,
        hf_hom, hs, t.2.1, t.2.2] }⟩

/-- The 5-element Brandt semigroup `B₂ = {0, e₁₁, e₁₂, e₂₁, e₂₂}` (matrix units over `2 × 2`). -/
inductive BrandtB2 : Type
  | zero | e11 | e12 | e21 | e22
  deriving DecidableEq, Repr

/-- Multiplication on the 5-element Brandt semigroup `BrandtB2`. -/
def BrandtB2.mul : BrandtB2 → BrandtB2 → BrandtB2
  | .e11, .e11 => .e11 | .e11, .e12 => .e12
  | .e12, .e21 => .e11 | .e12, .e22 => .e12
  | .e21, .e11 => .e21 | .e21, .e12 => .e22
  | .e22, .e21 => .e21 | .e22, .e22 => .e22
  | _, _ => .zero

/-- Semigroup instance on `BrandtB2`. -/
instance : Semigroup BrandtB2 where
  mul := BrandtB2.mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Fintype instance on `BrandtB2`. -/
instance : Fintype BrandtB2 where
  elems := {.zero, .e11, .e12, .e21, .e22}
  complete x := by cases x <;> simp

/-- `BrandtB2` is NOT in `DA` (`e₁₂ · e₂₁ · e₁₂ = e₁₂`, yet `e₁₂ · e₁₂ = 0 ≠ e₁₂`). -/
theorem brandtB2_not_inDA : ¬ InDA BrandtB2 := by
  intro hDA
  have hR := inDA_iff_regularIsIdem.mp hDA
  have h1 := hR BrandtB2.e12 ⟨BrandtB2.e21, rfl⟩
  cases h1

/-- The 6-element Brandt monoid `B₂¹ = {1} ∪ B₂` (`Option BrandtB2`, where `none = 1`). -/
abbrev BrandtB2Monoid := Option BrandtB2

/-- Monoid instance on `BrandtB2Monoid` (`none` is the adjoined identity `1`). -/
instance : Monoid BrandtB2Monoid where
  one := none
  mul
    | none, y => y
    | x, none => x
    | some a, some b => some (a * b)
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg some (mul_assoc _ _ _)

/-- `BrandtB2Monoid` is aperiodic (`x ^ 3 = x ^ 2` for all `x : BrandtB2Monoid`). -/
theorem aperiodic_brandtB2Monoid : AperiodicMonoid BrandtB2Monoid := by
  refine ⟨2, fun x => ?_⟩
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

/-- `BrandtB2Monoid` is NOT in `DA`. -/
theorem brandtB2Monoid_not_inDA : ¬ InDA BrandtB2Monoid := by
  intro hDA
  have hR := inDA_iff_regularIsIdem.mp hDA
  have h1 := hR (some BrandtB2.e12) ⟨some BrandtB2.e21, rfl⟩
  cases h1

/-- `U2Elem` (the 3-element flip-flop monoid from `BT88AperiodicMonoidAC0Equiv`) belongs to `DA`. -/
theorem u2Elem_inDA : InDA U2Elem := by
  rw [inDA_iff_regularIsIdem]
  intro x _; cases x <;> rfl

/-- For every modulus `p ≥ 2`, the cyclic group `Multiplicative (ZMod p)` is NOT in `DA`. -/
theorem zmod_not_inDA (p : Nat) [NeZero p] (hp : 2 ≤ p) : ¬ InDA (Multiplicative (ZMod p)) := by
  intro hDA
  have hR := inDA_iff_regularIsIdem.mp hDA
  let g : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
  have hreg : ∃ y : Multiplicative (ZMod p), g * y * g = g :=
    ⟨Multiplicative.ofAdd (-1 : ZMod p), by
      change Multiplicative.ofAdd ((1 : ZMod p) + (-1 : ZMod p) + 1) = Multiplicative.ofAdd (1 : ZMod p)
      simp⟩
  have hid := hR g hreg
  have h1 : (1 : ZMod p) + 1 = 1 := by
    simpa [g] using congrArg Multiplicative.toAdd hid
  have h0 : (1 : ZMod p) = 0 := add_left_cancel (a := (1 : ZMod p)) (by simpa using h1)
  have hne : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  exact hne h0

/-- **Strict Algebraic Separation `DA ⊊ A` (`inDA_strict_subset_aperiodic`):**
Every finite monoid in `DA` is aperiodic, while `BrandtB2Monoid` is aperiodic yet not in `DA`. -/
theorem inDA_strict_subset_aperiodic :
    (∀ (M : Type) [Monoid M] [Fintype M], InDA M → AperiodicMonoid M) ∧
    (AperiodicMonoid BrandtB2Monoid ∧ ¬ InDA BrandtB2Monoid) :=
  ⟨fun _ _ _ => inDA_monoid_implies_aperiodicMonoid,
   ⟨aperiodic_brandtB2Monoid, brandtB2Monoid_not_inDA⟩⟩

/-! ## Section 3: Non-Uniform Stamps, Stable Semigroup `S(μ)`, `NL` Collapse, & `CPS '06` Wreath Products -/

/-- A monoid stamp `μ : Σ* → M` specified by its letter map `gen : α → M` (extended to words as
a length-preserving monoid homomorphism). -/
structure MonoidStamp (α M : Type*) [Monoid M] where
  /- Image of each alphabet symbol in `M`. -/
  gen : α → M

/-- Monoid homomorphism extension `μ.eval : List α → M` of a `MonoidStamp`. -/
def MonoidStamp.eval {α M : Type*} [Monoid M] (μ : MonoidStamp α M) (w : List α) : M :=
  (w.map μ.gen).prod

/-- Empty word evaluates to `1`. -/
@[simp] theorem MonoidStamp.eval_nil {α M : Type*} [Monoid M] (μ : MonoidStamp α M) :
    μ.eval [] = 1 := rfl

/-- Single-letter evaluation equals `μ.gen a`. -/
@[simp] theorem MonoidStamp.eval_singleton {α M : Type*} [Monoid M] (μ : MonoidStamp α M) (a : α) :
    μ.eval [a] = μ.gen a := by simp [MonoidStamp.eval]

/-- Cons evaluation `μ.eval (a :: w) = μ.gen a * μ.eval w`. -/
@[simp] theorem MonoidStamp.eval_cons {α M : Type*} [Monoid M] (μ : MonoidStamp α M)
    (a : α) (w : List α) : μ.eval (a :: w) = μ.gen a * μ.eval w := by
  simp [MonoidStamp.eval]

/-- Append homomorphism law `μ.eval (u ++ v) = μ.eval u * μ.eval v`. -/
theorem MonoidStamp.eval_append {α M : Type*} [Monoid M] (μ : MonoidStamp α M) (u v : List α) :
    μ.eval (u ++ v) = μ.eval u * μ.eval v := by
  simp [MonoidStamp.eval]

/-- Stamp recognition: `μ` recognizes `L : List α → Bool` via an accepting predicate `F : M → Bool`. -/
def StampRecognizes {α M : Type*} [Monoid M] (μ : MonoidStamp α M) (L : List α → Bool) : Prop :=
  ∃ F : M → Bool, ∀ w : List α, L w = F (μ.eval w)

/-- Surjectivity of a monoid stamp `μ : α* → M`. -/
def MonoidStamp.Surjective {α M : Type*} [Monoid M] (μ : MonoidStamp α M) : Prop :=
  Function.Surjective μ.eval

/-- **Neutral-Letter Condition (`HasNeutralLetter`):** formalizes the `NL` hypothesis of
Koucký–Pudlák–Thérien `DA ∩ NL` (a language/stamp possessing a neutral letter `a` with `μ(a) = 1`,
NOT Nondeterministic Logspace). -/
def HasNeutralLetter {α M : Type*} [Monoid M] (μ : MonoidStamp α M) : Prop :=
  ∃ a : α, μ.gen a = 1

/-- Boolean complement closure of stamp recognition. -/
theorem stampRecognizes_compl {α M : Type*} [Monoid M] {μ : MonoidStamp α M} {L : List α → Bool}
    (h : StampRecognizes μ L) : StampRecognizes μ (fun w => !(L w)) := by
  obtain ⟨F, hF⟩ := h; exact ⟨fun m => !(F m), fun w => by dsimp only; rw [hF w]⟩

/-- Direct-product stamp `(μ₁ × μ₂)(a) = (μ₁(a), μ₂(a))`. -/
def stampProd {α M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (μ₁ : MonoidStamp α M₁) (μ₂ : MonoidStamp α M₂) : MonoidStamp α (M₁ × M₂) :=
  ⟨fun a => (μ₁.gen a, μ₂.gen a)⟩

/-- Direct-product stamp evaluation splits coordinatewise. -/
theorem stampProd_eval {α M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (μ₁ : MonoidStamp α M₁) (μ₂ : MonoidStamp α M₂) (w : List α) :
    (stampProd μ₁ μ₂).eval w = (μ₁.eval w, μ₂.eval w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [MonoidStamp.eval_cons, ih]
      exact Prod.ext (by simp [stampProd]) (by simp [stampProd])

/-- Direct-product Boolean combination closure of stamp recognition (`And`, `Or`, `Xor`, etc.). -/
theorem stampRecognizes_prod {α M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    {μ₁ : MonoidStamp α M₁} {μ₂ : MonoidStamp α M₂} {L₁ L₂ : List α → Bool}
    (op : Bool → Bool → Bool) (h₁ : StampRecognizes μ₁ L₁) (h₂ : StampRecognizes μ₂ L₂) :
    StampRecognizes (stampProd μ₁ μ₂) (fun w => op (L₁ w) (L₂ w)) := by
  obtain ⟨F₁, hF₁⟩ := h₁; obtain ⟨F₂, hF₂⟩ := h₂
  exact ⟨fun p => op (F₁ p.1) (F₂ p.2), fun w => by dsimp only; rw [stampProd_eval, hF₁ w, hF₂ w]⟩

/-- Subset-product finite semigroup wrapper `FinsetProd M` on `Finset M` with pointwise
multiplication `A * B = { a * b | a ∈ A, b ∈ B }`. -/
structure FinsetProd (M : Type*) where
  /- Underlying finite subset of `M`. -/
  carrier : Finset M
  deriving DecidableEq

/-- Fintype instance on `FinsetProd M`. -/
instance {M : Type*} [Fintype M] : Fintype (FinsetProd M) :=
  Fintype.ofEquiv (Finset M)
    { toFun := FinsetProd.mk, invFun := FinsetProd.carrier,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

/-- Pointwise subset multiplication in `FinsetProd M`. -/
def finsetMul {M : Type*} [Mul M] [DecidableEq M] (A B : Finset M) : Finset M :=
  A.biUnion fun a => B.image fun b => a * b

/-- Membership characterization of `finsetMul`. -/
theorem mem_finsetMul {M : Type*} [Mul M] [DecidableEq M] {A B : Finset M} {x : M} :
    x ∈ finsetMul A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp [finsetMul]

/-- Semigroup instance on `FinsetProd M`. -/
instance {M : Type*} [Semigroup M] [DecidableEq M] : Semigroup (FinsetProd M) where
  mul A B := ⟨finsetMul A.carrier B.carrier⟩
  mul_assoc A B C := by
    cases A with | mk A => cases B with | mk B => cases C with | mk C =>
    apply congrArg FinsetProd.mk; apply Finset.ext; intro x
    change x ∈ finsetMul (finsetMul A B) C ↔ x ∈ finsetMul A (finsetMul B C)
    simp only [mem_finsetMul]
    constructor
    · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, v, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩

/-- Letter-image subset `μ(Σ¹) ⊆ M` as an element of `FinsetProd M`. -/
def stampGenFinset {α M : Type*} [Monoid M] [Fintype α] [DecidableEq M]
    (μ : MonoidStamp α M) : FinsetProd M :=
  ⟨Finset.univ.image μ.gen⟩

/-- Exact characterization of positive powers of `stampGenFinset μ`:
`m ∈ (spow (stampGenFinset μ) k).carrier ↔ ∃ w : List α, w.length = k + 1 ∧ μ.eval w = m`. -/
theorem mem_spow_stampGenFinset {α M : Type*} [Monoid M] [Fintype α] [DecidableEq M]
    (μ : MonoidStamp α M) : ∀ (k : Nat) (m : M),
      m ∈ (spow (stampGenFinset μ) k).carrier ↔ ∃ w : List α, w.length = k + 1 ∧ μ.eval w = m
  | 0, m => by
      simp only [spow, stampGenFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨[a], rfl, by simp⟩
      · rintro ⟨w, hlen, rfl⟩
        match w, hlen with
        | [a], _ => exact ⟨a, by simp⟩
  | k + 1, m => by
      change m ∈ finsetMul (spow (stampGenFinset μ) k).carrier (stampGenFinset μ).carrier ↔ _
      rw [mem_finsetMul]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨w, hwlen, rfl⟩ := (mem_spow_stampGenFinset μ k u).mp hu
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨w ++ [a], by simp [hwlen], by simp [MonoidStamp.eval_append]⟩
      · rintro ⟨w, hwlen, rfl⟩
        have hne : w ≠ [] := by intro h; subst h; simp at hwlen
        let p := w.dropLast; let a := w.getLast hne
        have hw : p ++ [a] = w := List.dropLast_append_getLast hne
        have hplen : p.length = k + 1 := by
          have := congrArg List.length hw; simp at this; omega
        refine ⟨μ.eval p, (mem_spow_stampGenFinset μ k _).mpr ⟨p, hplen, rfl⟩,
          μ.gen a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
        rw [← hw, MonoidStamp.eval_append, MonoidStamp.eval_singleton]

/-- **Stable Semigroup Carrier `S(μ) = μ(Σ^s)` (`stableFinset μ`):**
Defined canonically as `(idemPow (stampGenFinset μ)).carrier` in the finite subset-product
semigroup `FinsetProd M`. -/
def stableFinset {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) : Finset M :=
  (idemPow (stampGenFinset μ)).carrier

/-- Stability exponent `s ≥ 1` witnessing `S(μ) = μ(Σ^s)`. -/
def stableExp (M : Type*) [Fintype M] : Nat :=
  idemExp (FinsetProd M)

/-- Exact word-length characterization of `stableFinset μ`:
`m ∈ stableFinset μ ↔ ∃ w : List α, w.length = stableExp M ∧ μ.eval w = m`. -/
theorem mem_stableFinset_iff {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) (m : M) :
    m ∈ stableFinset μ ↔ ∃ w : List α, w.length = stableExp M ∧ μ.eval w = m := by
  dsimp only [stableFinset, idemPow, stableExp]
  rw [mem_spow_stampGenFinset, Nat.sub_add_cancel (idemExp_pos (FinsetProd M))]

/-- Multiplicative stability `S(μ) · S(μ) = S(μ)`. -/
theorem stableFinset_mul_self {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) :
    finsetMul (stableFinset μ) (stableFinset μ) = stableFinset μ :=
  congrArg FinsetProd.carrier (idemPow_idem (stampGenFinset μ))

/-- Uniqueness of the stable semigroup: for ANY `s ≥ 1` with `μ(Σ^s) · μ(Σ^s) = μ(Σ^s)`,
`μ(Σ^s) = stableFinset μ`. -/
theorem stableFinset_unique {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) {s : Nat} (_hs : 1 ≤ s)
    (hid : spow (stampGenFinset μ) (s - 1) * spow (stampGenFinset μ) (s - 1) =
      spow (stampGenFinset μ) (s - 1)) :
    (spow (stampGenFinset μ) (s - 1)).carrier = stableFinset μ :=
  congrArg FinsetProd.carrier (idemPow_unique ⟨s - 1, rfl⟩ hid)

/-- The **stable semigroup `S(μ)`** as a finite subtype `{ m : M // m ∈ stableFinset μ }`. -/
def StableSemigroup {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) : Type _ :=
  { m : M // m ∈ stableFinset μ }

/-- Semigroup instance on `StableSemigroup μ`. -/
instance {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M] (μ : MonoidStamp α M) :
    Semigroup (StableSemigroup μ) where
  mul a b := ⟨a.1 * b.1, by
    have hm : a.1 * b.1 ∈ finsetMul (stableFinset μ) (stableFinset μ) :=
      mem_finsetMul.mpr ⟨a.1, a.2, b.1, b.2, rfl⟩
    rwa [stableFinset_mul_self μ] at hm⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)

/-- DecidableEq instance on `StableSemigroup μ`. -/
instance {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M] (μ : MonoidStamp α M) :
    DecidableEq (StableSemigroup μ) :=
  inferInstanceAs (DecidableEq { m : M // m ∈ stableFinset μ })

/-- Fintype instance on `StableSemigroup μ`. -/
instance {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M] (μ : MonoidStamp α M) :
    Fintype (StableSemigroup μ) :=
  inferInstanceAs (Fintype { m : M // m ∈ stableFinset μ })

/-- Any positive multiple `k * stableExp M` of the stability exponent evaluates into `stableFinset μ`. -/
theorem eval_mul_stableExp_mem {α M : Type*} [Monoid M] [Fintype α] [Fintype M] [DecidableEq M]
    (μ : MonoidStamp α M) (k : Nat) (hk : 1 ≤ k) (w : List α) (hw : w.length = k * stableExp M) :
    μ.eval w ∈ stableFinset μ := by
  have h1 : spow (idemPow (stampGenFinset μ)) (k - 1) = idemPow (stampGenFinset μ) :=
    spow_of_idem (idemPow_idem (stampGenFinset μ)) (k - 1)
  have h2 : spow (idemPow (stampGenFinset μ)) (k - 1) =
      spow (stampGenFinset μ) (k * stableExp M - 1) := by
    dsimp only [idemPow, stableExp]
    rw [spow_mul_exp, Nat.sub_add_cancel hk, Nat.sub_add_cancel (idemExp_pos (FinsetProd M))]
  have hpos : 1 ≤ k * stableExp M := Nat.mul_pos hk (idemExp_pos (FinsetProd M))
  have hmem : μ.eval w ∈ (spow (stampGenFinset μ) (k * stableExp M - 1)).carrier := by
    rw [mem_spow_stampGenFinset, Nat.sub_add_cancel hpos]
    exact ⟨w, hw, rfl⟩
  rw [← h2, h1] at hmem; exact hmem

/-- **Neutral-Letter Identity Inclusion:** if `μ` has a neutral letter `a` (`μ.gen a = 1`), then
`1 ∈ stableFinset μ`. -/
theorem hasNeutralLetter_one_mem_stableFinset {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hNL : HasNeutralLetter μ) :
    (1 : M) ∈ stableFinset μ := by
  obtain ⟨a, ha⟩ := hNL
  rw [mem_stableFinset_iff]
  refine ⟨List.replicate (stableExp M) a, List.length_replicate, ?_⟩
  have hrep : ∀ n : Nat, μ.eval (List.replicate n a) = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ha, ih]
  exact hrep (stableExp M)

/-- **Neutral-Letter Full Reachability:** if `μ` has a neutral letter, then EVERY reachable word
image `μ.eval w` lies inside `stableFinset μ`! -/
theorem hasNeutralLetter_eval_mem_stableFinset {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hNL : HasNeutralLetter μ) (w : List α) :
    μ.eval w ∈ stableFinset μ := by
  obtain ⟨a, ha⟩ := hNL
  let s := stableExp M
  have hs : 1 ≤ s := idemExp_pos (FinsetProd M)
  let k := w.length / s + 1
  have hle : w.length ≤ k * s := by
    have := Nat.lt_div_mul_add (a := w.length) (b := s) (by omega)
    dsimp only [k]; rw [Nat.add_mul, Nat.one_mul]; omega
  let pad := List.replicate (k * s - w.length) a
  have hpad_eval : μ.eval pad = 1 := by
    have hrep : ∀ n : Nat, μ.eval (List.replicate n a) = 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ha, ih]
    exact hrep _
  have hlen : (w ++ pad).length = k * s := by simp [pad]; omega
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hmem := eval_mul_stableExp_mem μ k hk_pos (w ++ pad) hlen
  rw [MonoidStamp.eval_append, hpad_eval, mul_one] at hmem
  exact hmem

/-- **Neutral-Letter Surjective Collapse (`S(μ) = M`):** if `μ` is surjective with a neutral letter,
then every element of `M` lies in `stableFinset μ`. -/
theorem hasNeutralLetter_surj_eq_univ {α M : Type*} [Monoid M] [Fintype α] [Fintype M]
    [DecidableEq M] {μ : MonoidStamp α M} (hsurj : μ.Surjective) (hNL : HasNeutralLetter μ) :
    stableFinset μ = Finset.univ := by
  ext m; simp only [Finset.mem_univ, iff_true]
  obtain ⟨w, rfl⟩ := hsurj m
  exact hasNeutralLetter_eval_mem_stableFinset hNL w

/-- Prefix-state annotation of a word `w` by a top stamp `μTop` starting from state `q : Top`,
producing the sequential transducer stream `(q₀, a₀), (q₀ · μTop(a₀), a₁), ...`. -/
def prefixAnnotate {α Top : Type*} [Monoid Top] (μTop : MonoidStamp α Top) :
    Top → List α → List (Top × α)
  | _, [] => []
  | q, a :: w => (q, a) :: prefixAnnotate μTop (q * μTop.gen a) w

/-- **`CPS '06` Wreath Product of Stamps (`stampWreath`):**
Given `μTop : Σ* → Top` and `μBase : (Top × Σ)* → Base`, builds the sequential cascade stamp
`μBase ∘ μTop : Σ* → WreathProd Top Base`. -/
def stampWreath {α Top Base : Type*} [Monoid Top] [Monoid Base]
    (μTop : MonoidStamp α Top) (μBase : MonoidStamp (Top × α) Base) :
    MonoidStamp α (WreathProd Top Base) :=
  ⟨fun a => ⟨μTop.gen a, fun q => μBase.gen (q, a)⟩⟩

/-- **Exact Wreath-Stamp Evaluation (`stampWreath_eval`):**
Evaluating `stampWreath μTop μBase` on any word `w` computes `(μTop(w), q ↦ μBase(prefixAnnotate μTop q w))`. -/
theorem stampWreath_eval {α Top Base : Type*} [Monoid Top] [Monoid Base]
    (μTop : MonoidStamp α Top) (μBase : MonoidStamp (Top × α) Base) (w : List α) :
    (stampWreath μTop μBase).eval w =
      ⟨μTop.eval w, fun q => μBase.eval (prefixAnnotate μTop q w)⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [MonoidStamp.eval_cons, ih]
      apply WreathProd.ext
      · rfl
      · funext q
        change μBase.gen (q, a) * μBase.eval (prefixAnnotate μTop (q * μTop.gen a) w) =
          μBase.eval ((q, a) :: prefixAnnotate μTop (q * μTop.gen a) w)
        rw [MonoidStamp.eval_cons]

/-- **`CPS '06` Wreath-Product Recognition (`cps06_wreath_recognizes`):**
Any language `L(w) = F(μTop(w), μBase(prefixAnnotate μTop 1 w))` factored through a sequential
prefix transducer is recognized by `stampWreath μTop μBase`. -/
theorem cps06_wreath_recognizes {α Top Base : Type*} [Monoid Top] [Monoid Base]
    (μTop : MonoidStamp α Top) (μBase : MonoidStamp (Top × α) Base)
    (F : Top → Base → Bool) :
    StampRecognizes (stampWreath μTop μBase)
      (fun w => F (μTop.eval w) (μBase.eval (prefixAnnotate μTop 1 w))) :=
  ⟨fun p => F p.top (p.base 1), fun w => by rw [stampWreath_eval]⟩

/-- Transformation monoid `TransMonoid Q` on `Fin Q` with left-to-right composition
`(f * g) q = g (f q)`. -/
@[ext]
structure TransMonoid (Q : Nat) where
  /- State transformation map `Fin Q → Fin Q`. -/
  fn : Fin Q → Fin Q

/-- Monoid instance on `TransMonoid Q` with left-to-right composition `(f * g).fn q = g.fn (f.fn q)`. -/
instance (Q : Nat) : Monoid (TransMonoid Q) where
  one := ⟨id⟩
  mul f g := ⟨fun q => g.fn (f.fn q)⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

/-- DecidableEq instance on `TransMonoid Q`. -/
instance (Q : Nat) : DecidableEq (TransMonoid Q) := fun a b =>
  if h : ∀ q : Fin Q, a.fn q = b.fn q then isTrue (TransMonoid.ext (funext h))
  else isFalse fun heq => h fun q => congrArg (fun t => t.fn q) heq

/-- Fintype instance on `TransMonoid Q`. -/
instance (Q : Nat) : Fintype (TransMonoid Q) :=
  Fintype.ofEquiv (Fin Q → Fin Q)
    { toFun := TransMonoid.mk, invFun := TransMonoid.fn,
      left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

/-- Executable finite-state DFA over alphabet `α` and state set `Fin Q`. -/
structure FinDFA (α : Type) (Q : Nat) where
  /- Transition function `δ : Fin Q → α → Fin Q`. -/
  step : Fin Q → α → Fin Q
  /- Initial state `q₀ : Fin Q`. -/
  start : Fin Q
  /- Accepting state predicate `F : Fin Q → Bool`. -/
  accept : Fin Q → Bool

/-- Runs a `FinDFA` on a word `w : List α` starting from state `q`. -/
def FinDFA.runFrom {α : Type} {Q : Nat} (M : FinDFA α Q) (q : Fin Q) (w : List α) : Fin Q :=
  w.foldl M.step q

/-- Boolean language recognized by a `FinDFA`. -/
def FinDFA.eval {α : Type} {Q : Nat} (M : FinDFA α Q) (w : List α) : Bool :=
  M.accept (M.runFrom M.start w)

/-- Converts a `FinDFA α Q` into a Mathlib `DFA α (Fin Q)`. -/
def FinDFA.toMathlibDFA {α : Type} {Q : Nat} (M : FinDFA α Q) : DFA α (Fin Q) where
  step := M.step
  start := M.start
  accept := { q | M.accept q = true }

/-- `FinDFA.eval` agrees identically with Mathlib's `DFA.accepts`. -/
theorem FinDFA.eval_eq_true_iff_mem_accepts {α : Type} {Q : Nat} (M : FinDFA α Q) (w : List α) :
    M.eval w = true ↔ w ∈ M.toMathlibDFA.accepts := by
  rfl

/-- Canonical transition stamp `dfaStamp M : MonoidStamp α (TransMonoid Q)` of a `FinDFA`. -/
def dfaStamp {α : Type} {Q : Nat} (M : FinDFA α Q) : MonoidStamp α (TransMonoid Q) :=
  ⟨fun a => ⟨fun q => M.step q a⟩⟩

/-- Transition stamp evaluation tracks `FinDFA.runFrom` identically from every starting state `q`. -/
theorem dfaStamp_eval_apply {α : Type} {Q : Nat} (M : FinDFA α Q) (w : List α) :
    ∀ q : Fin Q, ((dfaStamp M).eval w).fn q = M.runFrom q w := by
  induction w with
  | nil => intro _; rfl
  | cons a w ih =>
      intro q
      rw [MonoidStamp.eval_cons]
      change ((dfaStamp M).eval w).fn (M.step q a) = M.runFrom (M.step q a) w
      exact ih (M.step q a)

/-- Every `FinDFA` language is recognized by its canonical transition stamp `dfaStamp M`. -/
theorem dfaStamp_recognizes_eval {α : Type} {Q : Nat} (M : FinDFA α Q) :
    StampRecognizes (dfaStamp M) M.eval :=
  ⟨fun t => M.accept (t.fn M.start), fun w => by simp [FinDFA.eval, dfaStamp_eval_apply]⟩

end PNP.CPS06StampVarietiesAndWreathCore
