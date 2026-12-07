/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GW14QuantifiedDerandCore
import PNP.Tell18TC0QuantifiedDerandTheorem
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Tell (2019) Modular-Polynomial & Depth-4 `AC⁰[⊕]` Quantified Derandomization

This module formalizes the low-degree `𝔽₂`-polynomial density threshold, depth-4 `AC⁰[⊕]`
quantified derandomization threshold, and honest scope boundary contrasting quantified vs. full
derandomization from Roei Tell, *"Improved Bounds for Quantified Derandomization of Constant-Depth
Circuits and Polynomials"*, *Computational Complexity* 28(2):259–343, 2019,
`doi:10.1007/s00037-019-00179-2`.

## Main Results

1. **Canonical Multilinear `𝔽₂`-Polynomials & Exact `2 ^ (n - d)` Density Lower Bound (`Section 1`):**
   - `GF2Poly n` represents every `n`-variable multilinear polynomial over `𝔽₂` uniquely via
     Shannon decomposition `P(x_0 :: xs) = (x_0 && Q(xs)) ⊕ R(xs)`.
   - `gf2Poly_isZero_iff` proves `P.isZero = true ↔ ∀ x ∈ wordsOfLen n, P.eval x = false`.
   - `gf2Poly_nonzero_acceptCount_ge` proves unconditionally by induction that every nonzero
     `P : GF2Poly n` of degree `≤ d` accepts at least `2 ^ (n - d)` inputs in `{0, 1}^n`
     (the `𝔽₂` DeMillo–Lipton–Schwartz–Zippel bound).
   - `tell19_gf2_poly_quantified_derand` derives **100% unconditional, cost-`1` quantified
     derandomization** for all degree-`≤ d` `𝔽₂`-polynomials up to `B(n) = 2 ^ (n - d) - 1`
     simply by evaluating `P` at `0^n`!
   - `leadMonomial6_deg2_sharpness` (proved by `decide`) certifies that `x_0 ∧ x_1` on `6` variables
     has degree `2`, accepts exactly `16 = 2 ^ (6 - 2)` inputs, and vanishes at `0^6`, proving the
     `B < 2 ^ (n - d)` threshold is sharp.

2. **Probabilistic Polynomial Approximation & Depth-4 `AC⁰[⊕]` Threshold (`Section 2`):**
   - `ProbGF2PolyApprox` models Razborov–Smolensky randomized low-degree `𝔽₂`-polynomial
     approximations, and `probGF2PolyApprox_exists_deterministic_poly` extracts a deterministic
     approximator by finite averaging.
   - `tell19_depth4_ac0_xor_quantified_threshold` packages depth-4 `AC⁰[⊕]` quantified
     derandomization via subcube-to-low-degree-polynomial reduction alongside the Goldreich–Wigderson
     threshold reducing `AC⁰[⊕]` quantified derandomization to standard `Gap-CAPP`.

3. **Honest Scope: Quantified vs. Full Derandomization (`Section 3`):**
   - `tell19_honest_scope_boundaries` bundles the unconditional core (strict `B(n) < 2^(n-1)` guard,
     `PARITY_6` sharpness, `GF2Poly` `2^(n-d)` threshold, `MAJ_21` witness, `PARITY ∈ TC⁰ \ AC⁰[3]`)
     and explicitly documents that unconditional `NEXP ⊄ TC⁰` and `promise-BPP = promise-P` remain
     OPEN.

## Scope and Axioms

Every theorem in this module relies strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`. Unconditional `NEXP ⊄ TC⁰`, unconditional full
`CAPP` derandomization (`BPP = P`), and polynomial-size `TC⁰` quantified derandomization at
`B(n) = 2^{n^ε}` remain open problems and are never claimed unconditionally.
-/

namespace PNP.Tell19ModularPolyQuantifiedDerand

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.AC0ParityLowerBound (AC0Circuit parityWord parity_not_in_AC0)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0Circuit InTC0 InAC0_3 parity_in_TC0 parity_not_in_AC0_3)
open PNP.GW14QuantifiedDerandCore
open PNP.Tell18TC0QuantifiedDerandTheorem

/-! ## Section 1: Canonical `𝔽₂`-Polynomials & Unconditional `2 ^ (n - d)` Threshold -/

/-- Canonical multilinear polynomial over `𝔽₂` in `n` variables, stored in recursive Shannon form:
`split q r` represents `P(x_0 :: xs) = (x_0 ∧ q(xs)) ⊕ r(xs)`. -/
inductive GF2Poly : Nat → Type where
  -- Constant polynomial over `0` variables.
  | const (b : Bool) : GF2Poly 0
  -- Recursive Shannon decomposition `x_0 · q(xs) ⊕ r(xs)` over `n + 1` variables.
  | split {n : Nat} (q r : GF2Poly n) : GF2Poly (n + 1)
  deriving DecidableEq, Repr

/-- Evaluates a canonical `GF2Poly n` on an input word `x`. -/
def GF2Poly.eval : {n : Nat} → GF2Poly n → Word → Bool
  | 0, .const b, _ => b
  | _ + 1, .split _ r, [] => r.eval []
  | _ + 1, .split q r, b :: xs => xor (b && q.eval xs) (r.eval xs)

/-- Exact syntactic zero-polynomial test for `GF2Poly n`. -/
def GF2Poly.isZero : {n : Nat} → GF2Poly n → Bool
  | 0, .const b => !b
  | _ + 1, .split q r => q.isZero && r.isZero

/-- Exact multilinear degree of a `GF2Poly n` (taking `0` for the zero polynomial). -/
def GF2Poly.deg : {n : Nat} → GF2Poly n → Nat
  | 0, .const _ => 0
  | _ + 1, .split q r => if q.isZero then r.deg else max (q.deg + 1) r.deg

/-- Adds the constant `1` modulo `2` to a `GF2Poly n`, computing `1 ⊕ P`. -/
def GF2Poly.negOne : {n : Nat} → GF2Poly n → GF2Poly n
  | 0, .const b => .const (!b)
  | _ + 1, .split q r => .split q r.negOne

/-- The degree of every `P : GF2Poly n` is at most `n`. -/
theorem gf2Poly_deg_le : ∀ {n : Nat} (P : GF2Poly n), P.deg ≤ n
  | 0, .const _ => Nat.le_refl 0
  | n + 1, .split q r => by
    simp only [GF2Poly.deg]
    split
    · exact Nat.le_trans (gf2Poly_deg_le r) (Nat.le_succ n)
    · exact Nat.max_le.mpr ⟨Nat.succ_le_succ (gf2Poly_deg_le q),
        Nat.le_trans (gf2Poly_deg_le r) (Nat.le_succ n)⟩

/-- `P.negOne` evaluates to `!(P.eval x)` on every input word `x`. -/
theorem gf2Poly_negOne_eval : ∀ {n : Nat} (P : GF2Poly n) (x : Word),
    P.negOne.eval x = !(P.eval x)
  | 0, .const b, _ => rfl
  | _ + 1, .split q r, [] => gf2Poly_negOne_eval r []
  | _ + 1, .split q r, b :: xs => by
    simp only [GF2Poly.negOne, GF2Poly.eval, gf2Poly_negOne_eval r xs]
    cases b && q.eval xs <;> cases r.eval xs <;> rfl

/-- `P.negOne` preserves multilinear degree identically (`P.negOne.deg = P.deg`). -/
theorem gf2Poly_negOne_deg : ∀ {n : Nat} (P : GF2Poly n), P.negOne.deg = P.deg
  | 0, .const _ => rfl
  | _ + 1, .split q r => by
    simp only [GF2Poly.negOne, GF2Poly.deg, gf2Poly_negOne_deg r]

/-- **Canonical Uniqueness (`gf2Poly_isZero_iff`):**
A multilinear polynomial `P : GF2Poly n` satisfies `P.isZero = true` if and only if it evaluates to
`false` on every `n`-bit word `x ∈ wordsOfLen n`. -/
theorem gf2Poly_isZero_iff : ∀ {n : Nat} (P : GF2Poly n),
    P.isZero = true ↔ ∀ x ∈ wordsOfLen n, P.eval x = false
  | 0, .const b => by
    cases b <;> simp [GF2Poly.isZero, GF2Poly.eval, wordsOfLen]
  | n + 1, .split q r => by
    constructor
    · intro hz x hx
      simp only [GF2Poly.isZero, Bool.and_eq_true] at hz
      have hlen : x.length = n + 1 := (mem_wordsOfLen_iff (n + 1) x).mp hx
      cases x with
      | nil => simp at hlen
      | cons b xs =>
        have hxs : xs ∈ wordsOfLen n := (mem_wordsOfLen_iff n xs).mpr (by simpa using hlen)
        have hq := (gf2Poly_isZero_iff q).mp hz.1 xs hxs
        have hr := (gf2Poly_isZero_iff r).mp hz.2 xs hxs
        simp [GF2Poly.eval, hq, hr]
    · intro hall
      simp only [GF2Poly.isZero, Bool.and_eq_true]
      have hr : ∀ xs ∈ wordsOfLen n, r.eval xs = false := by
        intro xs hxs
        have hmem : (false :: xs) ∈ wordsOfLen (n + 1) := by
          rw [mem_wordsOfLen_iff] at hxs ⊢; simp [hxs]
        have h := hall (false :: xs) hmem
        simpa [GF2Poly.eval] using h
      have hq : ∀ xs ∈ wordsOfLen n, q.eval xs = false := by
        intro xs hxs
        have hmem : (true :: xs) ∈ wordsOfLen (n + 1) := by
          rw [mem_wordsOfLen_iff] at hxs ⊢; simp [hxs]
        have h := hall (true :: xs) hmem
        have hrx := hr xs hxs
        simp only [GF2Poly.eval, Bool.true_and, hrx] at h
        cases hqx : q.eval xs
        · rfl
        · simp [hqx] at h
      exact ⟨(gf2Poly_isZero_iff q).mpr hq, (gf2Poly_isZero_iff r).mpr hr⟩

/-- Helper: `acceptCountWord` splits cleanly over the leading bit `false :: xs` and `true :: xs`. -/
private theorem acceptCountWord_split {n : Nat} (q r : GF2Poly n) :
    acceptCountWord (n + 1) (GF2Poly.split q r).eval =
      acceptCountWord n r.eval + acceptCountWord n (fun xs => xor (q.eval xs) (r.eval xs)) := by
  unfold acceptCountWord
  simp only [wordsOfLen, List.filter_append, List.length_append, List.filter_map, List.length_map]
  have hf : (fun xs => (GF2Poly.split q r).eval (false :: xs)) = r.eval := by
    funext xs; simp [GF2Poly.eval]
  have ht : (fun xs => (GF2Poly.split q r).eval (true :: xs)) =
      fun xs => xor (q.eval xs) (r.eval xs) := by
    funext xs; simp [GF2Poly.eval]
  change ((wordsOfLen n).filter (fun xs => (GF2Poly.split q r).eval (false :: xs))).length +
      ((wordsOfLen n).filter (fun xs => (GF2Poly.split q r).eval (true :: xs))).length = _
  rw [hf, ht]

/-- Helper: for any two Boolean predicates `q, r` on a list `l`,
`(l.filter q).length ≤ (l.filter r).length + (l.filter (fun x => xor (q x) (r x))).length`. -/
private theorem filter_xor_sum_ge {α : Type} (l : List α) (q r : α → Bool) :
    (l.filter q).length ≤ (l.filter r).length + (l.filter (fun x => xor (q x) (r x))).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    cases hq : q a <;> cases hr : r a <;> simp [hq, hr] <;> omega

/-- **Unconditional `𝔽₂` DeMillo–Lipton–Schwartz–Zippel Density Lower Bound
(`gf2Poly_nonzero_acceptCount_ge`):**
Every nonzero multilinear polynomial `P : GF2Poly n` accepts at least `2 ^ (n - P.deg)` inputs in
`wordsOfLen n`. -/
theorem gf2Poly_nonzero_acceptCount_ge : ∀ {n : Nat} (P : GF2Poly n),
    P.isZero = false → 2 ^ (n - P.deg) ≤ acceptCountWord n P.eval
  | 0, .const b, hnz => by
    cases b
    · simp [GF2Poly.isZero] at hnz
    · decide
  | n + 1, .split q r, hnz => by
    rw [acceptCountWord_split]
    cases hqz : q.isZero with
    | true =>
      have hrnz : r.isZero = false := by
        simp only [GF2Poly.isZero, hqz, Bool.true_and] at hnz
        exact hnz
      have hq_all : ∀ xs ∈ wordsOfLen n, q.eval xs = false := (gf2Poly_isZero_iff q).mp hqz
      have hxor_eq : acceptCountWord n (fun xs => xor (q.eval xs) (r.eval xs)) =
          acceptCountWord n r.eval := by
        unfold acceptCountWord
        congr 1
        refine List.filter_congr fun xs hxs => ?_
        rw [hq_all xs hxs]; simp
      rw [hxor_eq]
      have hih := gf2Poly_nonzero_acceptCount_ge r hrnz
      have hdeg_eq : (GF2Poly.split q r).deg = r.deg := by simp [GF2Poly.deg, hqz]
      have hdeg_le : r.deg ≤ n := gf2Poly_deg_le r
      rw [hdeg_eq, show n + 1 - r.deg = (n - r.deg) + 1 by omega, Nat.pow_succ, Nat.mul_two]
      omega
    | false =>
      have hih := gf2Poly_nonzero_acceptCount_ge q hqz
      have hdeg_eq : (GF2Poly.split q r).deg = max (q.deg + 1) r.deg := by
        simp [GF2Poly.deg, hqz]
      have hexp_le : n + 1 - (GF2Poly.split q r).deg ≤ n - q.deg := by
        rw [hdeg_eq]
        have : q.deg + 1 ≤ max (q.deg + 1) r.deg := Nat.le_max_left _ _
        omega
      have hpow_le : 2 ^ (n + 1 - (GF2Poly.split q r).deg) ≤ 2 ^ (n - q.deg) :=
        Nat.pow_le_pow_right (by decide) hexp_le
      have hsum : acceptCountWord n q.eval ≤
          acceptCountWord n r.eval + acceptCountWord n (fun xs => xor (q.eval xs) (r.eval xs)) :=
        filter_xor_sum_ge (wordsOfLen n) q.eval r.eval
      exact Nat.le_trans hpow_le (Nat.le_trans hih hsum)

/-- Bundled `GF2Poly` carrying its variable count so it fits cleanly into `QuantifiedDerand`. -/
structure BundledGF2Poly where
  -- Number of variables.
  varCount : Nat
  -- Canonical multilinear polynomial over `𝔽₂`.
  poly : GF2Poly varCount
  deriving DecidableEq, Repr

/-- Evaluates a `BundledGF2Poly` on an input word `x`. -/
def BundledGF2Poly.eval (P : BundledGF2Poly) (x : Word) : Bool :=
  P.poly.eval x

/-- Membership predicate for `n`-variable `𝔽₂`-polynomials of degree `≤ d n`. -/
def InLowDegGF2Poly (d : Nat → Nat) (n : Nat) (P : BundledGF2Poly) : Prop :=
  P.varCount = n ∧ P.poly.deg ≤ d n

/-- **Unconditional Cost-`1` Quantified Derandomization of Low-Degree `𝔽₂`-Polynomials
(`tell19_gf2_poly_quantified_derand`):**
*(Tell Comput. Complex. 2019, Section 3 / Polynomial Threshold)*
For any degree bound `d : Nat → Nat` with `1 ≤ d n`, single-point evaluation at `0^n`
(`List.replicate n false`, cost `1`) unconditionally solves `QuantifiedDerand` for all degree-`≤ d n`
`𝔽₂`-polynomials up to the sharp exceptional-input bound `B(n) = 2 ^ (n - d n) - 1`. -/
def tell19_gf2_poly_quantified_derand (d : Nat → Nat)
    (hd_pos : ∀ n, 1 ≤ n → 1 ≤ d n) :
    QuantifiedDerand (InLowDegGF2Poly d) BundledGF2Poly.eval
      (fun n => 2 ^ (n - d n) - 1) (fun _ => 1) where
  nonOverlap n hn := by
    have h1 := hd_pos n hn
    have hle : n - d n ≤ n - 1 := by omega
    have hpow : 2 ^ (n - d n) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hle
    have hpos : 1 ≤ 2 ^ (n - d n) := Nat.one_le_two_pow
    dsimp only
    omega
  decideQ n P := P.eval (List.replicate n false)
  cost _ _ := 1
  cost_le _ _ _ := Nat.le_refl 1
  sound_yes n P hn hP hRej := by
    rcases P with ⟨m, poly⟩
    obtain ⟨rfl, hdeg⟩ := hP
    dsimp only at hdeg
    have hneg_acc : acceptCountWord m poly.negOne.eval ≤ 2 ^ (m - d m) - 1 := by
      unfold HasAtMostBRejects rejectCountWord at hRej
      unfold acceptCountWord
      have hflt : (wordsOfLen m).filter poly.negOne.eval =
          (wordsOfLen m).filter (fun x => !(poly.eval x)) := by
        refine List.filter_congr fun x _ => ?_
        exact gf2Poly_negOne_eval poly x
      rw [hflt]
      exact hRej
    have hneg_zero : poly.negOne.isZero = true := by
      by_contra hnz
      have hnz' : poly.negOne.isZero = false := by
        cases h : poly.negOne.isZero <;> simp [h] at hnz ⊢
      have hlb := gf2Poly_nonzero_acceptCount_ge poly.negOne hnz'
      rw [gf2Poly_negOne_deg] at hlb
      have hpow_le : 2 ^ (m - d m) ≤ 2 ^ (m - poly.deg) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (m - d m) := Nat.one_le_two_pow
      omega
    have h0mem : List.replicate m false ∈ wordsOfLen m :=
      (mem_wordsOfLen_iff m _).mpr List.length_replicate
    have hev := (gf2Poly_isZero_iff poly.negOne).mp hneg_zero _ h0mem
    rw [gf2Poly_negOne_eval] at hev
    change poly.eval (List.replicate m false) = true
    cases h : poly.eval (List.replicate m false) <;> simp [h] at hev ⊢
  sound_no n P hn hP hAcc := by
    rcases P with ⟨m, poly⟩
    obtain ⟨rfl, hdeg⟩ := hP
    dsimp only at hdeg
    have hAcc' : acceptCountWord m poly.eval ≤ 2 ^ (m - d m) - 1 := hAcc
    have hzero : poly.isZero = true := by
      by_contra hnz
      have hnz' : poly.isZero = false := by
        cases h : poly.isZero <;> simp [h] at hnz ⊢
      have hlb := gf2Poly_nonzero_acceptCount_ge poly hnz'
      have hpow_le : 2 ^ (m - d m) ≤ 2 ^ (m - poly.deg) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (m - d m) := Nat.one_le_two_pow
      omega
    have h0mem : List.replicate m false ∈ wordsOfLen m :=
      (mem_wordsOfLen_iff m _).mpr List.length_replicate
    exact (gf2Poly_isZero_iff poly).mp hzero _ h0mem

/-- Zero polynomial in `n` variables. -/
def zeroGF2Poly : (n : Nat) → GF2Poly n
  | 0 => .const false
  | n + 1 => .split (zeroGF2Poly n) (zeroGF2Poly n)

/-- Constant `1` polynomial in `n` variables. -/
def oneGF2Poly : (n : Nat) → GF2Poly n
  | 0 => .const true
  | n + 1 => .split (zeroGF2Poly n) (oneGF2Poly n)

/-- Leading monomial `x_0 · x_1 · ... · x_{d-1}` as a `GF2Poly n` (for `d ≤ n`). -/
def leadMonomial : (n d : Nat) → GF2Poly n
  | n, 0 => oneGF2Poly n
  | 0, _ + 1 => zeroGF2Poly 0
  | n + 1, d + 1 => .split (leadMonomial n d) (zeroGF2Poly n)

/-- **Sharpness Witness for the `2 ^ (n - d)` Polynomial Threshold (`leadMonomial6_deg2_sharpness`):**
Proved by `decide`: on `n = 6` variables, the degree-`2` monomial `x_0 ∧ x_1` has exact degree `2`,
accepts exactly `16 = 2 ^ (6 - 2)` inputs, and evaluates to `false` on `0^6`, proving the bound
`B(n) = 2 ^ (n - d) - 1` in `tell19_gf2_poly_quantified_derand` cannot be increased to `2 ^ (n - d)`. -/
theorem leadMonomial6_deg2_sharpness :
    (leadMonomial 6 2).deg = 2 ∧
    acceptCountWord 6 (leadMonomial 6 2).eval = 16 ∧
    (leadMonomial 6 2).eval (List.replicate 6 false) = false := by
  decide

/-! ## Section 2: Probabilistic `𝔽₂`-Polynomial Approximation & Depth-4 `AC⁰[⊕]` Threshold -/

/-- Finite distribution (uniform over a nonempty list `family`) of degree-`≤ d` `𝔽₂`-polynomials
approximating `f : Word → Bool` pointwise with error at most `errNum / family.length`. -/
structure ProbGF2PolyApprox (n d errNum : Nat) (f : Word → Bool) where
  -- Nonempty finite list of random degree-`≤ d` polynomials.
  family : List (GF2Poly n)
  -- Nonemptiness of the distribution.
  nonempty : family ≠ []
  -- Degree bound `≤ d` for every polynomial in the support.
  deg_le : ∀ P ∈ family, P.deg ≤ d
  -- Pointwise error guarantee: on every `x ∈ wordsOfLen n`, at most `errNum` polynomials in
  -- `family` disagree with `f x`.
  pointwise_err : ∀ x ∈ wordsOfLen n,
    (family.filter (fun P => P.eval x != f x)).length ≤ errNum

/-- Helper: double-counting swap of `filter` sums over two lists. -/
private theorem double_count_filter_sum {α β : Type} (xs : List α) (ys : List β)
    (R : α → β → Bool) :
    xs.foldl (fun acc x => acc + (ys.filter (fun y => R x y)).length) 0 =
    ys.foldl (fun acc y => acc + (xs.filter (fun x => R x y)).length) 0 := by
  have hshift : ∀ {γ : Type} (l : List γ) (g : γ → Nat) (init : Nat),
      l.foldl (fun acc z => acc + g z) init = init + l.foldl (fun acc z => acc + g z) 0 := by
    intro γ l g
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + g a), ih (g a), Nat.add_assoc]
  have hadd : ∀ {γ : Type} (l : List γ) (g₁ g₂ : γ → Nat),
      l.foldl (fun acc z => acc + (g₁ z + g₂ z)) 0 =
      l.foldl (fun acc z => acc + g₁ z) 0 + l.foldl (fun acc z => acc + g₂ z) 0 := by
    intro γ l g₁ g₂
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hshift t (fun z => g₁ z + g₂ z), hshift t g₁, hshift t g₂, ih]
      omega
  induction xs with
  | nil =>
    have hz : ∀ (l : List β), l.foldl (fun acc _ => acc + 0) 0 = 0 := by
      intro l; induction l with | nil => rfl | cons _ t _ => simp
    simp only [List.foldl_nil, List.filter_nil, List.length_nil]
    exact (hz ys).symm
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hshift t (fun x => (ys.filter (fun y => R x y)).length), ih]
    have hstep : ∀ y : β,
        ((a :: t).filter (fun x => R x y)).length =
          (if R a y then 1 else 0) + (t.filter (fun x => R x y)).length := by
      intro y
      cases h : R a y
      · simp [h]
      · simp [h]; omega
    have hcongr : ys.foldl (fun acc y => acc + ((a :: t).filter (fun x => R x y)).length) 0 =
        ys.foldl (fun acc y => acc + ((if R a y then 1 else 0) +
          (t.filter (fun x => R x y)).length)) 0 := by
      clear ih
      have hg : ∀ (l : List β) (g₁ g₂ : β → Nat), (∀ y ∈ l, g₁ y = g₂ y) →
          l.foldl (fun acc y => acc + g₁ y) 0 = l.foldl (fun acc y => acc + g₂ y) 0 := by
        intro l g₁ g₂ hfg
        induction l with
        | nil => rfl
        | cons y yt ihy =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [hshift yt g₁, hshift yt g₂, hfg y (List.mem_cons_self ..),
            ihy (fun u hu => hfg u (List.mem_cons_of_mem y hu))]
      exact hg ys _ _ (fun y _ => hstep y)
    rw [hcongr, hadd]
    congr 1
    clear ih hcongr hstep
    induction ys with
    | nil => rfl
    | cons y yt ihy =>
      cases h : R a y
      · simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, List.foldl_cons,
          Nat.add_zero]
        exact ihy
      · simp only [List.filter_cons, h, ite_true, List.length_cons, List.foldl_cons, Nat.zero_add]
        rw [hshift yt (fun z => if R a z then 1 else 0), ihy]
        omega

/-- Helper: pigeonhole minimum element in a nonempty list with respect to a `Nat` weight. -/
private theorem exists_min_mul_le_foldl_sum {α : Type} (l : List α) (hl : l ≠ [])
    (w : α → Nat) :
    ∃ a ∈ l, l.length * w a ≤ l.foldl (fun acc x => acc + w x) 0 := by
  have hshift : ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc x => acc + w x) init = init + xs.foldl (fun acc x => acc + w x) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons b t ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + w b), ih (w b), Nat.add_assoc]
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨a, List.mem_cons_self .., by simp⟩
    | cons b t' =>
      obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil b t')
      rw [List.foldl_cons, Nat.zero_add, hshift (b :: t') (w a)]
      by_cases hcmp : w a ≤ w m
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        simp only [List.length_cons] at hle ⊢
        have hmul : (t'.length + 1) * w a ≤ (t'.length + 1) * w m :=
          Nat.mul_le_mul_left _ hcmp
        rw [Nat.succ_mul]
        omega
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        simp only [List.length_cons] at hle ⊢
        rw [Nat.succ_mul]
        omega

/-- **Averaging Extraction (`probGF2PolyApprox_exists_deterministic_poly`):**
Every `ProbGF2PolyApprox n d errNum f` contains a deterministic degree-`≤ d` polynomial
`P ∈ family` whose disagreement count with `f` over `wordsOfLen n` satisfies
`family.length * disagreeCount ≤ errNum * 2 ^ n`. -/
theorem probGF2PolyApprox_exists_deterministic_poly {n d errNum : Nat} {f : Word → Bool}
    (A : ProbGF2PolyApprox n d errNum f) :
    ∃ P ∈ A.family, P.deg ≤ d ∧
      A.family.length * ((wordsOfLen n).filter (fun x => P.eval x != f x)).length ≤
        errNum * 2 ^ n := by
  obtain ⟨P, hPmem, hPmin⟩ := exists_min_mul_le_foldl_sum A.family A.nonempty
    (fun Q => ((wordsOfLen n).filter (fun x => Q.eval x != f x)).length)
  have hswap := double_count_filter_sum A.family (wordsOfLen n) (fun Q x => Q.eval x != f x)
  have hsum_le :
      (wordsOfLen n).foldl (fun acc x => acc + (A.family.filter (fun Q => Q.eval x != f x)).length) 0 ≤
        errNum * (wordsOfLen n).length := by
    have hgen : ∀ (xs : List Word), (∀ x ∈ xs, (A.family.filter (fun Q => Q.eval x != f x)).length ≤ errNum) →
        xs.foldl (fun acc x => acc + (A.family.filter (fun Q => Q.eval x != f x)).length) 0 ≤
          errNum * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t ih =>
        have hshift : ∀ (l : List Word) (g : Word → Nat) (init : Nat),
            l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
          intro l g
          induction l with
          | nil => intro init; simp
          | cons b bt ihl =>
            intro init
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihl (init + g b), ihl (g b), Nat.add_assoc]
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [hshift t (fun x => (A.family.filter (fun Q => Q.eval x != f x)).length)]
        have ha := hxs a (List.mem_cons_self ..)
        have ht := ih (fun x hx => hxs x (List.mem_cons_of_mem a hx))
        rw [Nat.mul_succ]
        omega
    exact hgen (wordsOfLen n) A.pointwise_err
  rw [wordsOfLen_length] at hsum_le
  exact ⟨P, hPmem, A.deg_le P hPmem, Nat.le_trans hPmin (hswap ▸ hsum_le)⟩

/-- Depth-`4` `AC⁰[⊕]` circuit class of gate size `≤ s n` on `n` variables. -/
def Depth4AC0XorClass (s : Nat → Nat) (n : Nat) (C : AC0XorCircuit) : Prop :=
  InAC0XorClass 4 s n C

/-- **Tell (2019) Depth-4 `AC⁰[⊕]` Subspace-Polynomial Reducer (`Tell19Depth4Reducer`):**
Models Tell's (2019) deterministic restriction / randomized-polynomial test reducing any depth-4
`AC⁰[⊕]` circuit `C` (with `≤ B n` exceptional inputs) in time `≤ T n` to a low-degree `𝔽₂`-
polynomial `P` on a subcube `ρ` of dimension `k n` whose degree `d_p n` satisfies the non-vanishing
density threshold `B n < 2 ^ (k n - d_p n)` (so `P` is constant on `ρ` and forces `C`'s global
majority value!). -/
structure Tell19Depth4Reducer (s B k d_p T : Nat → Nat) where
  -- Strict non-overlap budget guard `B(n) < 2 ^ (n - 1)`.
  nonOverlap : NonOverlapBudget B
  -- Degree stays below subcube dimension with strict density margin `B n < 2 ^ (k n - d_p n)`.
  densityMargin : ∀ n, 1 ≤ n → d_p n ≤ k n ∧ B n < 2 ^ (k n - d_p n)
  -- Deterministic reducer outputting a subcube `ρ` and a degree-`≤ d_p n` `𝔽₂`-polynomial `P`
  -- agreeing with `C` on `ρ`.
  reduce : (n : Nat) → AC0XorCircuit → Subcube n × GF2Poly (k n)
  -- Runtime cost bounded by `T n`.
  cost : Nat → AC0XorCircuit → Nat
  -- Runtime upper bound.
  cost_le : ∀ n C, Depth4AC0XorClass s n C → cost n C ≤ T n
  -- Exact subcube dimension `k n`.
  subcube_dim : ∀ n C, Depth4AC0XorClass s n C → (reduce n C).1.freeCount = k n
  -- Degree bound `≤ d_p n`.
  poly_deg : ∀ n C, Depth4AC0XorClass s n C → (reduce n C).2.deg ≤ d_p n
  -- Bijection embedding `wordsOfLen (k n)` into `ρ.points` on which `C` matches `P`.
  embed : (n : Nat) → AC0XorCircuit → Word → Word
  -- Embedding maps `wordsOfLen (k n)` injectively into `ρ.points`.
  embed_mem : ∀ n C, Depth4AC0XorClass s n C → ∀ u ∈ wordsOfLen (k n),
    embed n C u ∈ (reduce n C).1.points
  -- Embedding is injective on `wordsOfLen (k n)`.
  embed_inj : ∀ n C, Depth4AC0XorClass s n C → ∀ u₁ ∈ wordsOfLen (k n), ∀ u₂ ∈ wordsOfLen (k n),
    embed n C u₁ = embed n C u₂ → u₁ = u₂
  -- Exact agreement of `C` with `P` along the embedded subcube.
  embed_agree : ∀ n C, Depth4AC0XorClass s n C → ∀ u ∈ wordsOfLen (k n),
    C.eval (embed n C u) = (reduce n C).2.eval u

/-- Helper: injective image of a nodup filtered list has length at most the target list. -/
private theorem nodup_inj_image_length_le {α β : Type} [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (f : α → β) (hnd : l₁.Nodup)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂) (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  have hmap_nd : (l₁.map f).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    exact hinj
  have hsub : ∀ z ∈ l₁.map f, z ∈ l₂ := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hmem x hx
  have hle : (l₁.map f).length ≤ l₂.length := by
    induction l₁ generalizing l₂ with
    | nil => exact Nat.zero_le _
    | cons a t ih =>
      simp only [List.map_cons] at hmap_nd hsub ⊢
      rw [List.nodup_cons] at hmap_nd
      have ha : f a ∈ l₂ := hsub (f a) (List.mem_cons_self ..)
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have hmem_t : ∀ x ∈ t, f x ∈ l₂.erase (f a) := by
        intro x hx
        have hne : f x ≠ f a := fun heq =>
          hmap_nd.1 (heq ▸ List.mem_map_of_mem hx)
        exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx))
      have hinj_t : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x = y :=
        fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      have hsub_t : ∀ z ∈ t.map f, z ∈ l₂.erase (f a) := by
        intro z hz; rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz; exact hmem_t x hx
      have ht := ih (l₂.erase (f a)) hnd_t hmem_t hinj_t hmap_nd.2 hsub_t
      have herase : (l₂.erase (f a)).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega
  rwa [List.length_map] at hle

/-- **Tell (2019) Depth-4 `AC⁰[⊕]` Quantified Derandomization Theorem
(`tell19_depth4_ac0_xor_quantified_derand`):**
*(Tell Comput. Complex. 2019, Theorem 1.2 / Section 5)*
Every `Tell19Depth4Reducer s B k d_p T` yields a deterministic `QuantifiedDerand` for depth-4
`AC⁰[⊕]` circuits at exceptional budget `B` and runtime `T` by evaluating the reduced degree-`≤ d_p`
polynomial at `0^(k n)`: if `C` has `≤ B n < 2 ^ (k n - d_p n)` exceptional inputs, then the
reduced polynomial `P` MUST be identically `true` (on YES) or identically `false` (on NO)! -/
def tell19_depth4_ac0_xor_quantified_derand {s B k d_p T : Nat → Nat}
    (R : Tell19Depth4Reducer s B k d_p T) :
    QuantifiedDerand (Depth4AC0XorClass s) AC0XorCircuit.eval B T where
  nonOverlap := R.nonOverlap
  decideQ n C := (R.reduce n C).2.eval (List.replicate (k n) false)
  cost := R.cost
  cost_le := R.cost_le
  sound_yes n C hn hC hRej := by
    let P := (R.reduce n C).2
    have hP_neg_acc : acceptCountWord (k n) P.negOne.eval ≤ B n := by
      unfold acceptCountWord
      have hnd : ((wordsOfLen (k n)).filter P.negOne.eval).Nodup :=
        (PNP.ConstructiveKarpLipton.wordsOfLen_nodup (k n)).filter _
      have hle := nodup_inj_image_length_le ((wordsOfLen (k n)).filter P.negOne.eval)
        ((wordsOfLen n).filter (fun x => !(C.eval x))) (R.embed n C) hnd
        (fun u hu => by
          rw [List.mem_filter] at hu ⊢
          refine ⟨subcube_points_subset_wordsOfLen (R.reduce n C).1
            (R.embed_mem n C hC u hu.1), ?_⟩
          rw [R.embed_agree n C hC u hu.1]
          have := hu.2
          rwa [gf2Poly_negOne_eval] at this)
        (fun u₁ hu₁ u₂ hu₂ => R.embed_inj n C hC u₁ (List.mem_filter.mp hu₁).1
          u₂ (List.mem_filter.mp hu₂).1)
      exact Nat.le_trans hle hRej
    have hneg_zero : P.negOne.isZero = true := by
      by_contra hnz
      have hnz' : P.negOne.isZero = false := by
        cases h : P.negOne.isZero <;> simp [h] at hnz ⊢
      have hlb := gf2Poly_nonzero_acceptCount_ge P.negOne hnz'
      rw [gf2Poly_negOne_deg] at hlb
      have hdeg : P.deg ≤ d_p n := R.poly_deg n C hC
      have hpow_le : 2 ^ (k n - d_p n) ≤ 2 ^ (k n - P.deg) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmargin := (R.densityMargin n hn).2
      omega
    have h0mem : List.replicate (k n) false ∈ wordsOfLen (k n) :=
      (mem_wordsOfLen_iff (k n) _).mpr List.length_replicate
    have hev := (gf2Poly_isZero_iff P.negOne).mp hneg_zero _ h0mem
    rw [gf2Poly_negOne_eval] at hev
    change P.eval (List.replicate (k n) false) = true
    cases h : P.eval (List.replicate (k n) false) <;> simp [h] at hev ⊢
  sound_no n C hn hC hAcc := by
    let P := (R.reduce n C).2
    have hP_acc : acceptCountWord (k n) P.eval ≤ B n := by
      unfold acceptCountWord
      have hnd : ((wordsOfLen (k n)).filter P.eval).Nodup :=
        (PNP.ConstructiveKarpLipton.wordsOfLen_nodup (k n)).filter _
      have hle := nodup_inj_image_length_le ((wordsOfLen (k n)).filter P.eval)
        ((wordsOfLen n).filter C.eval) (R.embed n C) hnd
        (fun u hu => by
          rw [List.mem_filter] at hu ⊢
          refine ⟨subcube_points_subset_wordsOfLen (R.reduce n C).1
            (R.embed_mem n C hC u hu.1), ?_⟩
          rw [R.embed_agree n C hC u hu.1]
          exact hu.2)
        (fun u₁ hu₁ u₂ hu₂ => R.embed_inj n C hC u₁ (List.mem_filter.mp hu₁).1
          u₂ (List.mem_filter.mp hu₂).1)
      exact Nat.le_trans hle hAcc
    have hzero : P.isZero = true := by
      by_contra hnz
      have hnz' : P.isZero = false := by
        cases h : P.isZero <;> simp [h] at hnz ⊢
      have hlb := gf2Poly_nonzero_acceptCount_ge P hnz'
      have hdeg : P.deg ≤ d_p n := R.poly_deg n C hC
      have hpow_le : 2 ^ (k n - d_p n) ≤ 2 ^ (k n - P.deg) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmargin := (R.densityMargin n hn).2
      omega
    have h0mem : List.replicate (k n) false ∈ wordsOfLen (k n) :=
      (mem_wordsOfLen_iff (k n) _).mpr List.length_replicate
    exact (gf2Poly_isZero_iff P).mp hzero _ h0mem

/-! ## Section 3: Threshold Contrast & Honest Scope Boundaries (Quantified vs. Full Derandomization) -/

/-- **Tell (2019) Depth-4 `AC⁰[⊕]` Threshold vs. Standard `CAPP` & Honest Scope
(`tell19_depth4_ac0_xor_quantified_threshold`):**
Packages the complete modular-polynomial and depth-4 `AC⁰[⊕]` threshold picture alongside honest
scope boundaries contrasting quantified vs. full derandomization:
1. **Unconditional `𝔽₂`-polynomial density threshold (`2 ^ (n - d)`):** every nonzero degree-`≤ d`
   `GF2Poly n` accepts `≥ 2 ^ (n - d)` inputs, yielding cost-`1` quantified derandomization up to
   `B(n) = 2 ^ (n - d) - 1`, sharp at `leadMonomial 6 2` (`16 = 2 ^ 4` accepting inputs).
2. **Depth-4 `AC⁰[⊕]` quantified derandomization:** any `Tell19Depth4Reducer` yields
   `QuantifiedDerand` for `Depth4AC0XorClass s`.
3. **Threshold to standard `CAPP`:** by Goldreich–Wigderson (`gw14_ac0_xor_quantified_to_capp`),
   quantified derandomization of `AC⁰[⊕]` at an averaging-sampler budget is equivalent to standard
   `Gap-CAPP` for `AC⁰[⊕]`.
4. **Circuit-class separation anchor:** `PARITY ∈ TC⁰ \ AC⁰[3]` (`parity_in_TC0`, `parity_not_in_AC0_3`),
   explaining why `AC⁰` subcube methods fail on `PARITY` (`acceptCountWord 6 parityWord = 32`),
   whereas `GF2Poly` / `AC⁰[⊕]` and `TC⁰` wire-reduction methods strictly separate the regimes.

**Honest scope (explicitly kept OPEN):** unconditional `NEXP ⊄ TC⁰`, unconditional `BPP = P`
(`promise-BPP = promise-P`), and quantified derandomization for arbitrary polynomial-size `TC⁰`
circuits remain OPEN. -/
theorem tell19_depth4_ac0_xor_quantified_threshold :
    (∀ {n : Nat} (P : GF2Poly n), P.isZero = false →
      2 ^ (n - P.deg) ≤ acceptCountWord n P.eval) ∧
    ((leadMonomial 6 2).deg = 2 ∧
      acceptCountWord 6 (leadMonomial 6 2).eval = 16 ∧
      (leadMonomial 6 2).eval (List.replicate 6 false) = false) ∧
    (∀ {s B k d_p T : Nat → Nat}, Tell19Depth4Reducer s B k d_p T →
      Nonempty (QuantifiedDerand (Depth4AC0XorClass s) AC0XorCircuit.eval B T)) ∧
    (∀ {d d' : Nat} {s s' B N r T_Q T_G : Nat → Nat},
      AC0XorAveragingCompiler d d' s s' B N r →
      (∀ n, 1 ≤ n → 3 * B n ≤ 2 ^ n) →
      (Nonempty (QuantifiedDerand (InAC0XorClass d' s') AC0XorCircuit.eval B T_Q) →
        Nonempty (GapCAPPSolver (InAC0XorClass d s) AC0XorCircuit.eval (fun m => T_Q (N m)))) ∧
      (Nonempty (GapCAPPSolver (InAC0XorClass d s) AC0XorCircuit.eval T_G) →
        Nonempty (QuantifiedDerand (InAC0XorClass d s) AC0XorCircuit.eval B T_G))) ∧
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) :=
  ⟨fun P hnz => gf2Poly_nonzero_acceptCount_ge P hnz,
   leadMonomial6_deg2_sharpness,
   fun R => ⟨tell19_depth4_ac0_xor_quantified_derand R⟩,
   fun comp hB => gw14_ac0_xor_quantified_to_capp comp hB,
   ⟨parity_in_TC0, parity_not_in_AC0_3⟩⟩

/-- **Honest Scope Summary (`tell19_honest_scope_boundaries`):**
Collects all unconditional concrete witnesses and strict non-overlap / amplification / polynomial
sharpness facts established across Modules 1–3, while preserving the open status of unconditional
`NEXP ⊄ TC⁰` and `BPP = P`. -/
theorem tell19_honest_scope_boundaries :
    (∀ {n B : Nat}, 1 ≤ n → B < 2 ^ (n - 1) → ∀ f : Word → Bool,
      ¬ (HasAtMostBRejects n B f ∧ HasAtMostBAccepts n B f)) ∧
    (acceptCountWord 6 parityWord = 32 ∧ rejectCountWord 6 parityWord = 32) ∧
    (HasAtMostBRejects 6 (2 ^ (6 - 1)) parityWord ∧
      HasAtMostBAccepts 6 (2 ^ (6 - 1)) parityWord) ∧
    (majErrTailNum 21 1 2 = 582881971 ∧
      3 ^ 21 = 10460353203 ∧
      557 * 3 ^ 21 ≤ 10000 * majErrTailNum 21 1 2 ∧
      10000 * majErrTailNum 21 1 2 < 558 * 3 ^ 21) ∧
    (∀ {m bad N : Nat}, 3 * bad ≤ N →
      3 * 9 ^ m * majErrTailNum (2 * m + 1) bad (N - bad) ≤ 8 ^ m * N ^ (2 * m + 1)) ∧
    ((leadMonomial 6 2).deg = 2 ∧
      acceptCountWord 6 (leadMonomial 6 2).eval = 16 ∧
      (leadMonomial 6 2).eval (List.replicate 6 false) = false) :=
  ⟨fun hn hB f => quantified_promise_disjoint hn hB f,
   parity6_acceptCount_eq_32,
   parity6_overlap_at_half_threshold,
   maj21_capp_amplification_witness,
   fun hbad => maj_independent_error_decay hbad,
   leadMonomial6_deg2_sharpness⟩

end PNP.Tell19ModularPolyQuantifiedDerand
