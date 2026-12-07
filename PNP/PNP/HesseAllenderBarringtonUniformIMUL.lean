/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BeameCookHooverTC0Division
import PNP.AllenderKouckyTC0Amplification

/-!
# Hesse–Allender–Barrington Uniform `TC⁰` Iterated Multiplication & `FOM = Uniform TC⁰`

This module formalizes the descriptive-complexity equivalence `FOM = Uniform TC⁰` and the
two-level small-modulus CRT / `FOM` arithmetic core of Hesse, Allender, & Barrington
(*J. Comput. System Sci.* 65(4):695–716, 2002, `doi:10.1016/S0022-0000(02)00025-9`), building on
`PNP.SmallPrimeCRTAndLogTableCore` and `PNP.BeameCookHooverTC0Division`, and following Beame, Cook,
& Hoover (*SIAM J. Comput.* 15(4):994–1003, 1986, `doi:10.1137/0215070`), Barrington, Immerman, &
Straubing (*J. Comput. System Sci.* 41(3):274–306, 1990, `doi:10.1016/0022-0000(90)90022-D`),
and Jeřábek (*Arch. Math. Logic* (2022), `doi:10.1007/s00153-021-00810-6`):

1. **Descriptive Complexity `FOM` (`FO + MAJ + BIT`) & Equivalence `FOM = Uniform TC⁰` (`Section 1`):**
   - Defines `FOMTerm`, `FOMForm` (first-order arithmetic with `BIT`, input-bit predicate `inp`,
     bounded quantifiers `bEx`/`bAll`, and majority quantifiers `maj`), `InFOM`, and `FOM`-uniform
     constant-depth unit-weight layered threshold circuits (`FOMUniformLayeredTC0`,
     `FOMUniformTC0`).
   - Proves the constructive bidirectional equivalence `fom_eq_uniform_tc0 : InFOM L ↔ FOMUniformTC0 L`
     together with `fomUniformTC0_implies_inTC0 : FOMUniformTC0 L → InTC0 L`.
2. **Two-Level Iterated CRT Base Reduction (`M → M' ≤ poly(log n)`) & `FOM` Small-Modulus Arithmetic
   (`Section 2`):**
   - Formalizes the two-level prime basis `habLevel2Primes B` reducing Level-1 moduli
     `p ∈ smallPrimes B` (`p ≤ smallPrimesBound B`) to Level-2 poly-logarithmic moduli
     `q ∈ smallPrimes (4 * bitWidth (smallPrimesBound B) + 2)` (`q ≤ O((log B)²)`) whose product
     exceeds `(smallPrimesBound B)⁴`.
   - Proves the radix-`2^w` repeated-squaring power-trace theorem (`packSqTrace_spec`) and
     constructs explicit `FOM` formulas for small primality (`smallPrimeWord`), exact integer
     division (`smallDivBitWord`), and multi-modulus CRT reconstruction (`smallCRTWord`),
     summarized in `fom_computes_small_crt_and_div`.

Canonical `TC⁰` languages for `IMUL`/`POW`/`DIV`/`MOD` and unconditional `AC⁰`/`AC⁰[p]` lower
bounds are formalized atop this module in `PNP.UniformTC0ArithmeticLowerBounds`.

All definitions and proofs rely solely on Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace PNP.HesseAllenderBarringtonUniformIMUL

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0Depths tc0GateDepth
  intSum intSum_cons ltfWireSum InTC0)
open PNP.AllenderKouckyTC0Amplification (TC0MultiCircuit)
open PNP.SmallPrimeCRTAndLogTableCore
open PNP.BeameCookHooverTC0Division
open PNP.BonetPitassiRazSmallPrimes (IsPrime smallPrimes smallPrimesBound smallPrimes_spec
  prodList powMod)

/-! ## Section 1: Descriptive Complexity `FOM` (`FO + MAJ + BIT`) & `FOM = Uniform TC⁰` -/

/-- Environment update for `FOM` first-order numeric variables. -/
def fomUpd (ρ : Nat → Nat) (v k : Nat) : Nat → Nat :=
  fun u => if u = v then k else ρ u

@[simp] private theorem fomUpd_same (ρ : Nat → Nat) (v k : Nat) : fomUpd ρ v k v = k := by
  simp [fomUpd]

@[simp] private theorem fomUpd_ne (ρ : Nat → Nat) {v u : Nat} (h : u ≠ v) (k : Nat) :
    fomUpd ρ v k u = ρ u := by
  simp [fomUpd, h]

private theorem countP_range_split (a b : Nat) (p : Nat → Bool) :
    (List.range (a + b)).countP p =
      (List.range a).countP p + (List.range b).countP (fun k => p (a + k)) := by
  rw [List.range_add, List.countP_append, List.countP_map]; rfl

/-- Congruence of `countP` over `List.range m` for pointwise-agreeing predicates. -/
theorem countP_range_congr (m : Nat) {p q : Nat → Bool}
    (h : ∀ k < m, p k = q k) : (List.range m).countP p = (List.range m).countP q := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_append,
        ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
      simp [h m (Nat.lt_succ_self m)]

private theorem countP_range_const_true (m : Nat) :
    (List.range m).countP (fun _ => true) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.countP_append, ih]; simp

private theorem countP_range_const_false (m : Nat) :
    (List.range m).countP (fun _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.countP_append, ih]; simp

private theorem countP_range_eq_zero (m : Nat) {p : Nat → Bool} (h : ∀ k < m, p k = false) :
    (List.range m).countP p = 0 := by
  rw [countP_range_congr m (q := fun _ => false) h, countP_range_const_false]

private theorem countP_range_eq_self (m : Nat) {p : Nat → Bool} (h : ∀ k < m, p k = true) :
    (List.range m).countP p = m := by
  rw [countP_range_congr m (q := fun _ => true) h, countP_range_const_true]

private theorem countP_range_not (m : Nat) (p : Nat → Bool) :
    (List.range m).countP (fun k => !(p k)) + (List.range m).countP p = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_append]
      simp only [List.countP_cons, List.countP_nil]
      cases p m <;> simp <;> omega

private theorem countP_range_neg_partition (m : Nat) (e v : Nat → Bool) :
    (List.range m).countP (fun u => e u && !(v u)) +
      (List.range m).countP (fun u => !(e u)) +
      (List.range m).countP (fun u => e u && v u) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_append, List.countP_append]
      simp only [List.countP_cons, List.countP_nil]
      cases e m <;> cases v m <;> simp <;> omega

private theorem countP_range_eq_single (S g : Nat) (hg : g < S) (p : Nat → Bool) :
    (List.range S).countP (fun u => decide (g = u) && p u) = if p g then 1 else 0 := by
  have hsp : S = g + (1 + (S - g - 1)) := by omega
  rw [hsp, countP_range_split, countP_range_split]
  have h1 : (List.range g).countP (fun u => decide (g = u) && p u) = 0 :=
    countP_range_eq_zero g fun u hu => by simp [show g ≠ u by omega]
  have h2 : (List.range 1).countP (fun k => decide (g = g + k) && p (g + k)) =
      if p g then 1 else 0 := by
    simp only [List.range_one, List.countP_cons, List.countP_nil, Nat.add_zero, decide_true,
      Bool.true_and]
    cases p g <;> rfl
  have h3 : (List.range (S - g - 1)).countP (fun k =>
      decide (g = g + (1 + k)) && p (g + (1 + k))) = 0 :=
    countP_range_eq_zero _ fun k _ => by simp
  rw [h1, h2, h3]; omega

private theorem countP_range_lt_const (M K : Nat) (hKM : K ≤ M) :
    (List.range M).countP (fun t => decide (t < K)) = K := by
  have hsp : M = K + (M - K) := by omega
  rw [hsp, countP_range_split,
    countP_range_eq_self K fun t ht => by simp [ht],
    countP_range_eq_zero (M - K) fun k _ => by simp [show ¬ (K + k < K) by omega],
    Nat.add_zero]

/-- Characterization of `(List.range m).any p = true` as a bounded existential. -/
theorem any_range_eq_decide (m : Nat) (p : Nat → Bool) :
    (List.range m).any p = true ↔ ∃ k < m, p k = true := by
  simp [List.any_eq_true]

/-- First-order arithmetic terms for `FOM` over input length `len`, constants, variables, `+`, `×`. -/
inductive FOMTerm : Type where
  | const (c : Nat)
  | var (v : Nat)
  | len
  | add (t₁ t₂ : FOMTerm)
  | mul (t₁ t₂ : FOMTerm)
  deriving DecidableEq, Repr

/-- Standard evaluation of an `FOMTerm` at input length `n` and assignment `ρ`. -/
def FOMTerm.eval (n : Nat) (ρ : Nat → Nat) : FOMTerm → Nat
  | .const c => c
  | .var v => ρ v
  | .len => n
  | .add t₁ t₂ => t₁.eval n ρ + t₂.eval n ρ
  | .mul t₁ t₂ => t₁.eval n ρ * t₂.eval n ρ

/-- Maximum variable index occurring in an `FOMTerm` (`0` if closed or only var `0`). -/
def FOMTerm.maxVar : FOMTerm → Nat
  | .const _ | .len => 0
  | .var v => v
  | .add t₁ t₂ | .mul t₁ t₂ => max t₁.maxVar t₂.maxVar

/-- Checks whether all variables occurring in `t` are strictly less than `s`. -/
def FOMTerm.allVarsLt (s : Nat) : FOMTerm → Bool
  | .const _ | .len => true
  | .var u => decide (u < s)
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.allVarsLt s && t₂.allVarsLt s

/-- Checks whether `t` is closed (contains no variables). -/
def FOMTerm.isClosed : FOMTerm → Bool
  | .const _ | .len => true
  | .var _ => false
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.isClosed && t₂.isClosed

/-- Replaces every variable in `t` by upper-bound term `B` to obtain a closed polynomial bound term. -/
def FOMTerm.maxValTerm : FOMTerm → FOMTerm → FOMTerm
  | .const c, _ => .const c
  | .var _, B => B
  | .len, _ => .len
  | .add t₁ t₂, B => .add (t₁.maxValTerm B) (t₂.maxValTerm B)
  | .mul t₁ t₂, B => .mul (t₁.maxValTerm B) (t₂.maxValTerm B)

/-- Substitutes variables in an `FOMTerm` via term map `f`. -/
def FOMTerm.applyEnv (f : Nat → FOMTerm) : FOMTerm → FOMTerm
  | .const c => .const c
  | .var u => f u
  | .len => .len
  | .add t₁ t₂ => .add (t₁.applyEnv f) (t₂.applyEnv f)
  | .mul t₁ t₂ => .mul (t₁.applyEnv f) (t₂.applyEnv f)

/-- Repeated multiplication `t ^ e` as an `FOMTerm`. -/
def fomPowTerm (t : FOMTerm) : Nat → FOMTerm
  | 0 => .const 1
  | e + 1 => .mul (fomPowTerm t e) t

private theorem fomPowTerm_eval (t : FOMTerm) (n : Nat) (ρ : Nat → Nat) :
    ∀ e : Nat, (fomPowTerm t e).eval n ρ = (t.eval n ρ) ^ e
  | 0 => rfl
  | e + 1 => by dsimp only [fomPowTerm, FOMTerm.eval]; rw [fomPowTerm_eval t n ρ e, Nat.pow_succ]

private theorem fomPowTerm_isClosed (t : FOMTerm) (ht : t.isClosed = true) :
    ∀ e : Nat, (fomPowTerm t e).isClosed = true
  | 0 => rfl
  | e + 1 => by simp [fomPowTerm, FOMTerm.isClosed, fomPowTerm_isClosed t ht e, ht]

private theorem fomTerm_allVarsLt_mono {s₁ s₂ : Nat} (hle : s₁ ≤ s₂) :
    ∀ t : FOMTerm, t.allVarsLt s₁ = true → t.allVarsLt s₂ = true
  | .const _, _ | .len, _ => rfl
  | .var _, h => decide_eq_true (lt_of_lt_of_le (decide_eq_true_eq.mp h) hle)
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      simp only [FOMTerm.allVarsLt, Bool.and_eq_true] at h ⊢
      exact ⟨fomTerm_allVarsLt_mono hle t₁ h.1, fomTerm_allVarsLt_mono hle t₂ h.2⟩

private theorem fomTerm_eval_upd_of_allVarsLt (n s k : Nat) (ρ : Nat → Nat) :
    ∀ t : FOMTerm, t.allVarsLt s = true → t.eval n (fomUpd ρ s k) = t.eval n ρ
  | .const _, _ | .len, _ => rfl
  | .var u, h => fomUpd_ne ρ (Nat.ne_of_lt (decide_eq_true_eq.mp h)) k
  | .add t₁ t₂, h => by
      simp only [FOMTerm.allVarsLt, Bool.and_eq_true] at h
      dsimp only [FOMTerm.eval]
      rw [fomTerm_eval_upd_of_allVarsLt n s k ρ t₁ h.1, fomTerm_eval_upd_of_allVarsLt n s k ρ t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [FOMTerm.allVarsLt, Bool.and_eq_true] at h
      dsimp only [FOMTerm.eval]
      rw [fomTerm_eval_upd_of_allVarsLt n s k ρ t₁ h.1, fomTerm_eval_upd_of_allVarsLt n s k ρ t₂ h.2]

private theorem fomTerm_eval_applyEnv (n : Nat) (f : Nat → FOMTerm) (ρ : Nat → Nat) :
    ∀ t : FOMTerm, (t.applyEnv f).eval n ρ = t.eval n (fun u => (f u).eval n ρ)
  | .const _ | .len | .var _ => rfl
  | .add t₁ t₂ => by
      dsimp only [FOMTerm.applyEnv, FOMTerm.eval]
      rw [fomTerm_eval_applyEnv n f ρ t₁, fomTerm_eval_applyEnv n f ρ t₂]
  | .mul t₁ t₂ => by
      dsimp only [FOMTerm.applyEnv, FOMTerm.eval]
      rw [fomTerm_eval_applyEnv n f ρ t₁, fomTerm_eval_applyEnv n f ρ t₂]

private theorem fomTerm_eval_closed (n : Nat) (ρ₁ ρ₂ : Nat → Nat) :
    ∀ t : FOMTerm, t.isClosed = true → t.eval n ρ₁ = t.eval n ρ₂
  | .const _, _ | .len, _ => rfl
  | .var _, h => by simp [FOMTerm.isClosed] at h
  | .add t₁ t₂, h => by
      simp only [FOMTerm.isClosed, Bool.and_eq_true] at h
      dsimp only [FOMTerm.eval]
      rw [fomTerm_eval_closed n ρ₁ ρ₂ t₁ h.1, fomTerm_eval_closed n ρ₁ ρ₂ t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [FOMTerm.isClosed, Bool.and_eq_true] at h
      dsimp only [FOMTerm.eval]
      rw [fomTerm_eval_closed n ρ₁ ρ₂ t₁ h.1, fomTerm_eval_closed n ρ₁ ρ₂ t₂ h.2]

private theorem fomTerm_maxValTerm_isClosed (B : FOMTerm) (hB : B.isClosed = true) :
    ∀ t : FOMTerm, (t.maxValTerm B).isClosed = true
  | .const _ | .len => rfl
  | .var _ => hB
  | .add t₁ t₂ | .mul t₁ t₂ => by
      simp [FOMTerm.maxValTerm, FOMTerm.isClosed,
        fomTerm_maxValTerm_isClosed B hB t₁, fomTerm_maxValTerm_isClosed B hB t₂]

private theorem fomTerm_eval_le_maxValTerm (B : FOMTerm) (hB : B.isClosed = true) (n : Nat)
    (ρ : Nat → Nat) (hρ : ∀ v, ρ v ≤ B.eval n (fun _ => 0)) :
    ∀ t : FOMTerm, t.eval n ρ ≤ (t.maxValTerm B).eval n (fun _ => 0)
  | .const _ | .len => Nat.le_refl _
  | .var v => hρ v
  | .add t₁ t₂ =>
      Nat.add_le_add (fomTerm_eval_le_maxValTerm B hB n ρ hρ t₁)
        (fomTerm_eval_le_maxValTerm B hB n ρ hρ t₂)
  | .mul t₁ t₂ =>
      Nat.mul_le_mul (fomTerm_eval_le_maxValTerm B hB n ρ hρ t₁)
        (fomTerm_eval_le_maxValTerm B hB n ρ hρ t₂)

/-- Every closed `FOMTerm` is bounded by an explicit polynomial `A * (n + 2) ^ k`. -/
theorem fomTerm_poly_bound : ∀ t : FOMTerm, t.isClosed = true →
    ∃ A k : Nat, 1 ≤ A ∧ ∀ n : Nat, t.eval n (fun _ => 0) ≤ A * (n + 2) ^ k
  | .const c, _ => ⟨c + 1, 0, by omega, fun n => by simp [FOMTerm.eval]⟩
  | .len, _ => ⟨1, 1, by omega, fun n => by simp [FOMTerm.eval]⟩
  | .var _, h => by simp [FOMTerm.isClosed] at h
  | .add t₁ t₂, h => by
      simp only [FOMTerm.isClosed, Bool.and_eq_true] at h
      obtain ⟨A₁, k₁, hA1, hb1⟩ := fomTerm_poly_bound t₁ h.1
      obtain ⟨A₂, k₂, hA2, hb2⟩ := fomTerm_poly_bound t₂ h.2
      refine ⟨A₁ + A₂, max k₁ k₂, by omega, fun n => ?_⟩
      dsimp only [FOMTerm.eval]
      have h1 : t₁.eval n (fun _ => 0) ≤ A₁ * (n + 2) ^ max k₁ k₂ :=
        le_trans (hb1 n) (Nat.mul_le_mul_left A₁ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      have h2 : t₂.eval n (fun _ => 0) ≤ A₂ * (n + 2) ^ max k₁ k₂ :=
        le_trans (hb2 n) (Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      rw [Nat.add_mul]; omega
  | .mul t₁ t₂, h => by
      simp only [FOMTerm.isClosed, Bool.and_eq_true] at h
      obtain ⟨A₁, k₁, hA1, hb1⟩ := fomTerm_poly_bound t₁ h.1
      obtain ⟨A₂, k₂, hA2, hb2⟩ := fomTerm_poly_bound t₂ h.2
      refine ⟨A₁ * A₂, k₁ + k₂, Nat.mul_pos hA1 hA2, fun n => ?_⟩
      dsimp only [FOMTerm.eval]
      calc t₁.eval n (fun _ => 0) * t₂.eval n (fun _ => 0)
            ≤ (A₁ * (n + 2) ^ k₁) * (A₂ * (n + 2) ^ k₂) := Nat.mul_le_mul (hb1 n) (hb2 n)
        _ = (A₁ * A₂) * (n + 2) ^ (k₁ + k₂) := by rw [Nat.pow_add]; ac_rfl

/-- First-order logic with `BIT`, input-bit predicate `inp`, bounded existential quantifiers `bEx`,
and majority quantifiers `maj` (`FOM = FO + MAJ + BIT`, Barrington–Immerman–Straubing 1990).
Disjunction `or`, inequality `le`, equality `eq`, and universal quantification `bAll` are derived
combinators on `FOMForm`. -/
inductive FOMForm : Type where
  | const (b : Bool)
  | lt (t₁ t₂ : FOMTerm)
  | bit (t₁ t₂ : FOMTerm)
  | inp (t : FOMTerm)
  | neg (φ : FOMForm)
  | and (φ ψ : FOMForm)
  | bEx (v : Nat) (bound : FOMTerm) (φ : FOMForm)
  | maj (v : Nat) (bound : FOMTerm) (φ : FOMForm)
  deriving DecidableEq, Repr

/-- Derived disjunction `φ ∨ ψ` in `FOMForm`. -/
def FOMForm.or (φ ψ : FOMForm) : FOMForm := .neg (.and (.neg φ) (.neg ψ))

/-- Derived implication `φ → ψ` in `FOMForm`. -/
def FOMForm.imp (φ ψ : FOMForm) : FOMForm := .or (.neg φ) ψ

/-- Derived bi-implication `φ ↔ ψ` in `FOMForm`. -/
def FOMForm.iff (φ ψ : FOMForm) : FOMForm := .and (φ.imp ψ) (ψ.imp φ)

/-- Derived non-strict inequality `t₁ ≤ t₂` (`t₁ < t₂ + 1`) in `FOMForm`. -/
def FOMForm.le (t₁ t₂ : FOMTerm) : FOMForm := .lt t₁ (.add t₂ (.const 1))

/-- Derived equality `t₁ = t₂` (`t₁ ≤ t₂ ∧ t₂ ≤ t₁`) in `FOMForm`. -/
def FOMForm.eq (t₁ t₂ : FOMTerm) : FOMForm := .and (FOMForm.le t₁ t₂) (FOMForm.le t₂ t₁)

/-- Derived bounded universal quantifier `∀ v < b, φ` in `FOMForm`. -/
def FOMForm.bAll (v : Nat) (b : FOMTerm) (φ : FOMForm) : FOMForm := .neg (.bEx v b (.neg φ))

/-- Standard Boolean evaluation of an `FOMForm` on binary input word `x` and assignment `ρ`. -/
def FOMForm.eval (x : Word) (ρ : Nat → Nat) : FOMForm → Bool
  | .const b => b
  | .lt t₁ t₂ => decide (t₁.eval x.length ρ < t₂.eval x.length ρ)
  | .bit t₁ t₂ => (t₁.eval x.length ρ).testBit (t₂.eval x.length ρ)
  | .inp t => lookup x (t.eval x.length ρ)
  | .neg φ => !(φ.eval x ρ)
  | .and φ ψ => φ.eval x ρ && ψ.eval x ρ
  | .bEx v b φ => (List.range (b.eval x.length ρ)).any fun k => φ.eval x (fomUpd ρ v k)
  | .maj v b φ =>
      let m := b.eval x.length ρ
      decide (m ≤ 2 * ((List.range m).countP fun k => φ.eval x (fomUpd ρ v k)))

@[simp] private theorem fomForm_eval_or (x : Word) (ρ : Nat → Nat) (φ ψ : FOMForm) :
    (φ.or ψ).eval x ρ = (φ.eval x ρ || ψ.eval x ρ) := by
  dsimp only [FOMForm.or, FOMForm.eval]; cases φ.eval x ρ <;> cases ψ.eval x ρ <;> rfl

@[simp] private theorem fomForm_eval_imp (x : Word) (ρ : Nat → Nat) (φ ψ : FOMForm) :
    (φ.imp ψ).eval x ρ = (!(φ.eval x ρ) || ψ.eval x ρ) := by
  dsimp only [FOMForm.imp]; rw [fomForm_eval_or]; rfl

@[simp] private theorem fomForm_eval_iff (x : Word) (ρ : Nat → Nat) (φ ψ : FOMForm) :
    (φ.iff ψ).eval x ρ = decide (φ.eval x ρ = ψ.eval x ρ) := by
  dsimp only [FOMForm.iff, FOMForm.eval]; rw [fomForm_eval_imp, fomForm_eval_imp]
  cases φ.eval x ρ <;> cases ψ.eval x ρ <;> rfl

@[simp] private theorem fomForm_eval_le (x : Word) (ρ : Nat → Nat) (t₁ t₂ : FOMTerm) :
    (FOMForm.le t₁ t₂).eval x ρ = decide (t₁.eval x.length ρ ≤ t₂.eval x.length ρ) := by
  dsimp only [FOMForm.le, FOMForm.eval, FOMTerm.eval]; apply decide_eq_decide.mpr; omega

@[simp] private theorem fomForm_eval_eq (x : Word) (ρ : Nat → Nat) (t₁ t₂ : FOMTerm) :
    (FOMForm.eq t₁ t₂).eval x ρ = decide (t₁.eval x.length ρ = t₂.eval x.length ρ) := by
  dsimp only [FOMForm.eq, FOMForm.eval]; rw [fomForm_eval_le, fomForm_eval_le]
  apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

@[simp] private theorem fomForm_eval_bAll (x : Word) (ρ : Nat → Nat) (v : Nat) (b : FOMTerm)
    (φ : FOMForm) :
    (FOMForm.bAll v b φ).eval x ρ =
      (List.range (b.eval x.length ρ)).all fun k => φ.eval x (fomUpd ρ v k) := by
  dsimp only [FOMForm.bAll, FOMForm.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true]
  exact ⟨fun h k hk => Bool.eq_true_of_not_eq_false (h k hk), fun h k hk => by simp [h k hk]⟩

/-- Checks whether an `FOMForm` contains no input-bit predicates `.inp`. -/
def FOMForm.isInputFree : FOMForm → Bool
  | .const _ | .lt _ _ | .bit _ _ => true
  | .inp _ => false
  | .neg φ | .bEx _ _ φ | .maj _ _ φ => φ.isInputFree
  | .and φ ψ => φ.isInputFree && ψ.isInputFree

@[simp] private theorem fomForm_isInputFree_or (φ ψ : FOMForm) :
    (φ.or ψ).isInputFree = (φ.isInputFree && ψ.isInputFree) := rfl

@[simp] private theorem fomForm_isInputFree_eq (t₁ t₂ : FOMTerm) :
    (FOMForm.eq t₁ t₂).isInputFree = true := rfl

@[simp] private theorem fomForm_isInputFree_le (t₁ t₂ : FOMTerm) :
    (FOMForm.le t₁ t₂).isInputFree = true := rfl

@[simp] private theorem fomForm_isInputFree_bAll (v : Nat) (b : FOMTerm) (φ : FOMForm) :
    (FOMForm.bAll v b φ).isInputFree = φ.isInputFree := rfl

/-- Input-independent evaluation of an `isInputFree` `FOMForm` at length `n` and assignment `ρ`. -/
def FOMForm.evalLen (n : Nat) (ρ : Nat → Nat) (φ : FOMForm) : Bool :=
  φ.eval (List.replicate n false) ρ

/-- Maximum variable index occurring (free or bound) in an `FOMForm`. -/
def FOMForm.maxVar : FOMForm → Nat
  | .const _ => 0
  | .lt t₁ t₂ | .bit t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .inp t => t.maxVar
  | .neg φ => φ.maxVar
  | .and φ ψ => max φ.maxVar ψ.maxVar
  | .bEx v b φ | .maj v b φ => max v (max b.maxVar φ.maxVar)

/-- Closed polynomial upper bound on all quantifier bounds encountered while evaluating `φ` from an
initial environment bounded by `B`. -/
def FOMForm.allBoundsMax : FOMForm → FOMTerm → FOMTerm
  | .const _, B | .lt _ _, B | .bit _ _, B | .inp _, B => B
  | .neg φ, B => φ.allBoundsMax B
  | .and φ ψ, B => .add (φ.allBoundsMax B) (ψ.allBoundsMax B)
  | .bEx _ b φ, B | .maj _ b φ, B => φ.allBoundsMax (.add B (.add (b.maxValTerm B) (.const 1)))

private theorem allBoundsMax_isClosed (φ : FOMForm) :
    ∀ B, B.isClosed = true → (φ.allBoundsMax B).isClosed = true := by
  induction φ with
  | const _ | lt _ _ | bit _ _ | inp _ => intro _ hB; exact hB
  | neg φ ih => exact ih
  | and φ ψ ih1 ih2 =>
      intro B hB; simp [FOMForm.allBoundsMax, FOMTerm.isClosed, ih1 B hB, ih2 B hB]
  | bEx _ b φ ih | maj _ b φ ih =>
      intro B hB
      exact ih _ (by simp [FOMTerm.isClosed, hB, fomTerm_maxValTerm_isClosed B hB b])

private theorem allBoundsMax_ge (φ : FOMForm) (n : Nat) :
    ∀ B, B.eval n (fun _ => 0) ≤ (φ.allBoundsMax B).eval n (fun _ => 0) := by
  induction φ with
  | const _ | lt _ _ | bit _ _ | inp _ => intro _; exact Nat.le_refl _
  | neg φ ih => exact ih
  | and φ ψ ih1 _ =>
      intro B; dsimp only [FOMForm.allBoundsMax, FOMTerm.eval]
      exact Nat.le_trans (ih1 B) (Nat.le_add_right _ _)
  | bEx _ b φ ih | maj _ b φ ih =>
      intro B
      have h := ih (.add B (.add (b.maxValTerm B) (.const 1)))
      dsimp only [FOMTerm.eval] at h
      exact Nat.le_trans (Nat.le_add_right _ _) h

/-- Capture-avoiding simultaneous term substitution `φ[f]`, rebinding bound variables freshly from `s`. -/
def FOMForm.applyEnv (s : Nat) (f : Nat → FOMTerm) : FOMForm → FOMForm
  | .const b => .const b
  | .lt t₁ t₂ => .lt (t₁.applyEnv f) (t₂.applyEnv f)
  | .bit t₁ t₂ => .bit (t₁.applyEnv f) (t₂.applyEnv f)
  | .inp t => .inp (t.applyEnv f)
  | .neg φ => .neg (φ.applyEnv s f)
  | .and φ ψ => .and (φ.applyEnv s f) (ψ.applyEnv s f)
  | .bEx v b φ => .bEx s (b.applyEnv f) (φ.applyEnv (s + 1) (fun u => if u = v then .var s else f u))
  | .maj v b φ => .maj s (b.applyEnv f) (φ.applyEnv (s + 1) (fun u => if u = v then .var s else f u))

private theorem fomForm_eval_applyEnv (x : Word) :
    ∀ (φ : FOMForm) (s : Nat) (f : Nat → FOMTerm) (ρ : Nat → Nat),
      (∀ u, (f u).allVarsLt s = true) →
      (φ.applyEnv s f).eval x ρ = φ.eval x (fun u => (f u).eval x.length ρ)
  | .const _, _, _, _, _ => rfl
  | .lt t₁ t₂, _, f, ρ, _ | .bit t₁ t₂, _, f, ρ, _ => by
      dsimp only [FOMForm.applyEnv, FOMForm.eval]
      rw [fomTerm_eval_applyEnv _ f ρ t₁, fomTerm_eval_applyEnv _ f ρ t₂]
  | .inp t, _, f, ρ, _ => by
      dsimp only [FOMForm.applyEnv, FOMForm.eval]; rw [fomTerm_eval_applyEnv _ f ρ t]
  | .neg φ, s, f, ρ, hf => congrArg (!·) (fomForm_eval_applyEnv x φ s f ρ hf)
  | .and φ ψ, s, f, ρ, hf => by
      dsimp only [FOMForm.applyEnv, FOMForm.eval]
      rw [fomForm_eval_applyEnv x φ s f ρ hf, fomForm_eval_applyEnv x ψ s f ρ hf]
  | .bEx v b φ, s, f, ρ, hf => by
      dsimp only [FOMForm.applyEnv, FOMForm.eval]
      rw [fomTerm_eval_applyEnv _ f ρ b]; congr 2; funext k
      have hf' : ∀ u, (if u = v then FOMTerm.var s else f u).allVarsLt (s + 1) = true := fun u => by
        split_ifs
        · exact decide_eq_true (Nat.lt_succ_self s)
        · exact fomTerm_allVarsLt_mono (Nat.le_succ s) (f u) (hf u)
      rw [fomForm_eval_applyEnv x φ (s + 1) _ _ hf']
      congr 1; funext u; dsimp only [fomUpd]
      by_cases huv : u = v
      · subst huv; simp [FOMTerm.eval]
      · simp only [huv, ite_false]
        exact fomTerm_eval_upd_of_allVarsLt x.length s k ρ (f u) (hf u)
  | .maj v b φ, s, f, ρ, hf => by
      dsimp only [FOMForm.applyEnv, FOMForm.eval]
      rw [fomTerm_eval_applyEnv _ f ρ b]; apply decide_eq_decide.mpr
      have hf' : ∀ u, (if u = v then FOMTerm.var s else f u).allVarsLt (s + 1) = true := fun u => by
        split_ifs
        · exact decide_eq_true (Nat.lt_succ_self s)
        · exact fomTerm_allVarsLt_mono (Nat.le_succ s) (f u) (hf u)
      refine iff_of_eq (congrArg (_ ≤ 2 * ·) (countP_range_congr _ fun k _ => ?_))
      rw [fomForm_eval_applyEnv x φ (s + 1) _ _ hf']
      congr 1; funext u; dsimp only [fomUpd]
      by_cases huv : u = v
      · subst huv; simp [FOMTerm.eval]
      · simp only [huv, ite_false]
        exact fomTerm_eval_upd_of_allVarsLt x.length s k ρ (f u) (hf u)

private theorem fomForm_eval_inputFree :
    ∀ (φ : FOMForm), φ.isInputFree = true →
      ∀ (x y : Word) (_ : x.length = y.length) (ρ : Nat → Nat), φ.eval x ρ = φ.eval y ρ
  | .const _, _, _, _, _, _ => rfl
  | .lt _ _, _, _, _, hlen, _ | .bit _ _, _, _, _, hlen, _ => by simp [FOMForm.eval, hlen]
  | .inp _, h, _, _, _, _ => by simp [FOMForm.isInputFree] at h
  | .neg φ, h, x, y, hlen, ρ => congrArg (!·) (fomForm_eval_inputFree φ h x y hlen ρ)
  | .and φ ψ, h, x, y, hlen, ρ => by
      simp only [FOMForm.isInputFree, Bool.and_eq_true] at h
      dsimp only [FOMForm.eval]
      rw [fomForm_eval_inputFree φ h.1 x y hlen ρ, fomForm_eval_inputFree ψ h.2 x y hlen ρ]
  | .bEx u b φ, h, x, y, hlen, ρ => by
      dsimp only [FOMForm.eval]; rw [hlen]; congr 2; funext k
      exact fomForm_eval_inputFree φ h x y hlen (fomUpd ρ u k)
  | .maj u b φ, h, x, y, hlen, ρ => by
      dsimp only [FOMForm.eval]; rw [hlen]; apply decide_eq_decide.mpr
      rw [countP_range_congr _ fun k _ => fomForm_eval_inputFree φ h x y hlen (fomUpd ρ u k)]

/-- Input-free `FOMForm` evaluation depends only on `x.length`. -/
theorem fomForm_eval_eq_evalLen {φ : FOMForm} (h : φ.isInputFree = true) (x : Word)
    (ρ : Nat → Nat) : φ.eval x ρ = φ.evalLen x.length ρ :=
  fomForm_eval_inputFree φ h x (List.replicate x.length false) (by simp) ρ

/-- Language class `InFOM`: languages definable by a single `FOM` sentence. -/
def InFOM (L : Word → Bool) : Prop :=
  ∃ φ : FOMForm, ∀ x : Word, φ.eval x (fun _ => 0) = L x

/-- Two-variable environment mapping `0 ↦ a`, `1 ↦ b`, and all other variables to `0`. -/
def fomEnv2 (a b : Nat) : Nat → Nat :=
  fun u => if u = 0 then a else if u = 1 then b else 0

/-- Single-variable environment mapping `0 ↦ a` and all other variables to `0`. -/
def fomEnv1 (a : Nat) : Nat → Nat :=
  fun u => if u = 0 then a else 0

/-- Instantiates unary predicate `φ(var 0)` with term `t₀` (all vars `< s`), zeroing vars `≥ 1`. -/
def FOMForm.sub1 (t₀ : FOMTerm) (s : Nat) (φ : FOMForm) : FOMForm :=
  φ.applyEnv s (fun u => if u = 0 then t₀ else .const 0)

/-- Instantiates binary predicate `φ(var 0, var 1)` with terms `t₀, t₁` (vars `< s`). -/
def FOMForm.sub2 (t₀ t₁ : FOMTerm) (s : Nat) (φ : FOMForm) : FOMForm :=
  φ.applyEnv s (fun u => if u = 0 then t₀ else if u = 1 then t₁ else .const 0)

private theorem fomForm_eval_sub1 (x : Word) {t₀ : FOMTerm} {s : Nat} (h₀ : t₀.allVarsLt s = true)
    (φ : FOMForm) (ρ : Nat → Nat) :
    (φ.sub1 t₀ s).eval x ρ = φ.eval x (fomEnv1 (t₀.eval x.length ρ)) := by
  dsimp only [FOMForm.sub1]
  rw [fomForm_eval_applyEnv x φ s _ ρ (fun u => by split_ifs <;> [exact h₀; rfl])]
  congr 1; funext u; dsimp only [fomEnv1]; split_ifs <;> rfl

private theorem fomForm_eval_sub2 (x : Word) {t₀ t₁ : FOMTerm} {s : Nat}
    (h₀ : t₀.allVarsLt s = true) (h₁ : t₁.allVarsLt s = true) (φ : FOMForm) (ρ : Nat → Nat) :
    (φ.sub2 t₀ t₁ s).eval x ρ = φ.eval x (fomEnv2 (t₀.eval x.length ρ) (t₁.eval x.length ρ)) := by
  dsimp only [FOMForm.sub2]
  rw [fomForm_eval_applyEnv x φ s _ ρ (fun u => by split_ifs <;> [exact h₀; exact h₁; rfl])]
  congr 1; funext u; dsimp only [fomEnv2]; split_ifs <;> rfl

/-- `FOM`-uniform constant-depth unit-weight layered threshold circuit (`FOMUniformLayeredTC0`):
width `S(n) = width.eval n 0 + 1` (polynomial in `n`), `depth` threshold layers, layer-`0`
input/constant predicates `layer0Const` and `layer0Input` (functional & disjoint), and per-layer
input-free `FOMForm` descriptions of `+1` edges (`posEdge`), `-1` edges (`negEdge`), and shifted
unit-weight thresholds (`threshMask`, encoding `θ = #{t < 2S+1 : threshMask(g,t)} - S`). -/
structure FOMUniformLayeredTC0 where
  depth : Nat
  width : FOMTerm
  width_closed : width.isClosed = true
  layer0Const : FOMForm
  layer0Const_free : layer0Const.isInputFree = true
  layer0Input : FOMForm
  layer0Input_free : layer0Input.isInputFree = true
  layer0_disjoint : ∀ n u, u < width.eval n (fun _ => 0) + 1 →
    (layer0Const.evalLen n (fomEnv1 u) = true →
      ∀ i < n, layer0Input.evalLen n (fomEnv2 u i) = false) ∧
    (∀ i₁ < n, ∀ i₂ < n, layer0Input.evalLen n (fomEnv2 u i₁) = true →
      layer0Input.evalLen n (fomEnv2 u i₂) = true → i₁ = i₂)
  posEdge : Fin depth → FOMForm
  posEdge_free : ∀ ℓ, (posEdge ℓ).isInputFree = true
  negEdge : Fin depth → FOMForm
  negEdge_free : ∀ ℓ, (negEdge ℓ).isInputFree = true
  threshMask : Fin depth → FOMForm
  threshMask_free : ∀ ℓ, (threshMask ℓ).isInputFree = true

/-- Layer width `S(n) = C.width.eval n 0 + 1 ≥ 1` of a `FOMUniformLayeredTC0`. -/
def FOMUniformLayeredTC0.widthAt (C : FOMUniformLayeredTC0) (n : Nat) : Nat :=
  C.width.eval n (fun _ => 0) + 1

/-- Evaluates wire `g` at layer `ℓ ≤ C.depth` of `C` on input word `x`. -/
def FOMUniformLayeredTC0.evalLayer (C : FOMUniformLayeredTC0) (x : Word) :
    (ℓ : Nat) → ℓ ≤ C.depth → Nat → Bool
  | 0, _, u =>
      C.layer0Const.evalLen x.length (fomEnv1 u) ||
        (List.range x.length).any fun i =>
          C.layer0Input.evalLen x.length (fomEnv2 u i) && lookup x i
  | ℓ + 1, hℓ, g =>
      let S := C.widthAt x.length
      let prev := C.evalLayer x ℓ (Nat.le_of_succ_le hℓ)
      let idx : Fin C.depth := ⟨ℓ, hℓ⟩
      let posCnt := (List.range S).countP fun u =>
        (C.posEdge idx).evalLen x.length (fomEnv2 g u) && prev u
      let negCnt := (List.range S).countP fun u =>
        (C.negEdge idx).evalLen x.length (fomEnv2 g u) && prev u
      let thShift := (List.range (2 * S + 1)).countP fun t =>
        (C.threshMask idx).evalLen x.length (fomEnv2 g t)
      decide (negCnt + thShift ≤ posCnt + S)

/-- Output bit of a `FOMUniformLayeredTC0` (wire `0` of top layer `C.depth`). -/
def FOMUniformLayeredTC0.eval (C : FOMUniformLayeredTC0) (x : Word) : Bool :=
  C.evalLayer x C.depth (Nat.le_refl _) 0

/-- Language class `FOMUniformTC0`: languages computed by `FOM`-uniform constant-depth unit-weight
layered threshold circuits (`FOMUniformLayeredTC0`). -/
def FOMUniformTC0 (L : Word → Bool) : Prop :=
  ∃ C : FOMUniformLayeredTC0, ∀ x : Word, C.eval x = L x

/-! ### 1.1: Direction `FOMUniformTC0 L → InFOM L` via 5-Block Majority Simulation -/

/-- Evaluates a shifted existential `∃ v < B, z = off + v ∧ φ` cleanly for closed `B, off`. -/
private theorem fom_bEx_shift_eval (x : Word) (ρ : Nat → Nat) (v zVar : Nat) (hzn : zVar ≠ v)
    (B off : FOMTerm) (hBc : B.isClosed = true) (hoc : off.isClosed = true) (φ : FOMForm) :
    (FOMForm.bEx v B (.and (FOMForm.eq (.var zVar) (.add off (.var v))) φ)).eval x ρ =
      (decide (off.eval x.length (fun _ => 0) ≤ ρ zVar ∧
        ρ zVar < off.eval x.length (fun _ => 0) + B.eval x.length (fun _ => 0)) &&
        φ.eval x (fomUpd ρ v (ρ zVar - off.eval x.length (fun _ => 0)))) := by
  dsimp only [FOMForm.eval]
  rw [fomTerm_eval_closed x.length ρ (fun _ => 0) B hBc]
  apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
  simp only [fomForm_eval_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hrest⟩
    dsimp only [FOMTerm.eval] at hrest
    rw [fomTerm_eval_closed x.length _ (fun _ => 0) off hoc, fomUpd_same, fomUpd_ne _ hzn] at hrest
    have hk_eq : k = ρ zVar - off.eval x.length (fun _ => 0) := by omega
    subst hk_eq
    exact ⟨⟨by omega, by omega⟩, hrest.2⟩
  · rintro ⟨⟨hle, hlt⟩, hφ⟩
    refine ⟨ρ zVar - off.eval x.length (fun _ => 0), by omega, ?_⟩
    dsimp only [FOMTerm.eval]
    rw [fomTerm_eval_closed x.length (fomUpd ρ v _) (fun _ => 0) off hoc, fomUpd_same,
      fomUpd_ne _ hzn]
    exact ⟨by omega, hφ⟩

/-- Constructs an `FOMForm` evaluating wire `(ℓ, ρ 0)` of `C`. -/
private def layeredToFOM (C : FOMUniformLayeredTC0) : (ℓ : Nat) → ℓ ≤ C.depth → FOMForm
  | 0, _ =>
      (C.layer0Const.sub1 (.var 0) 1).or
        (.bEx 1 .len (.and (C.layer0Input.sub2 (.var 0) (.var 1) 2) (.inp (.var 1))))
  | ℓ + 1, hℓ =>
      let S : FOMTerm := .add C.width (.const 1)
      let twoS1 : FOMTerm := .add (.mul (.const 2) S) (.const 1)
      let dom : FOMTerm := .add (.mul (.const 6) S) (.const 2)
      let prevF := layeredToFOM C ℓ (Nat.le_of_succ_le hℓ)
      let idx : Fin C.depth := ⟨ℓ, hℓ⟩
      let b1 : FOMForm := .and (.lt (.var 1) S)
        (.and ((C.posEdge idx).sub2 (.var 0) (.var 1) 2) (prevF.sub1 (.var 1) 2))
      let b2 : FOMForm := .bEx 2 S
        (.and (FOMForm.eq (.var 1) (.add S (.var 2)))
          (.and ((C.negEdge idx).sub2 (.var 0) (.var 2) 3) (.neg (prevF.sub1 (.var 2) 3))))
      let b3 : FOMForm := .bEx 2 S
        (.and (FOMForm.eq (.var 1) (.add (.mul (.const 2) S) (.var 2)))
          (.neg ((C.negEdge idx).sub2 (.var 0) (.var 2) 3)))
      let b4 : FOMForm := .bEx 2 twoS1
        (.and (FOMForm.eq (.var 1) (.add (.mul (.const 3) S) (.var 2)))
          (.neg ((C.threshMask idx).sub2 (.var 0) (.var 2) 3)))
      let b5 : FOMForm := .and (FOMForm.le (.add (.mul (.const 5) S) (.const 1)) (.var 1))
        (.lt (.var 1) (.add (.mul (.const 6) S) (.const 1)))
      .maj 1 dom ((((b1.or b2).or b3).or b4).or b5)

private theorem layeredToFOM_eval (C : FOMUniformLayeredTC0) (x : Word) :
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ C.depth) (ρ : Nat → Nat),
      (layeredToFOM C ℓ hℓ).eval x ρ = C.evalLayer x ℓ hℓ (ρ 0) := by
  intro ℓ; induction ℓ with
  | zero =>
      intro _ ρ
      dsimp only [layeredToFOM, FOMUniformLayeredTC0.evalLayer]
      rw [fomForm_eval_or, fomForm_eval_sub1 x (by decide : (FOMTerm.var 0).allVarsLt 1 = true),
        fomForm_eval_eq_evalLen C.layer0Const_free]
      dsimp only [FOMForm.eval, FOMTerm.eval]; congr 2; funext k
      rw [fomForm_eval_sub2 x (by decide : (FOMTerm.var 0).allVarsLt 2 = true)
        (by decide : (FOMTerm.var 1).allVarsLt 2 = true),
        fomForm_eval_eq_evalLen C.layer0Input_free]
      simp [FOMTerm.eval, fomUpd]
  | succ ℓ ih =>
      intro hℓ ρ
      let S := C.widthAt x.length
      let ST : FOMTerm := .add C.width (.const 1)
      let twoS1T : FOMTerm := .add (.mul (.const 2) ST) (.const 1)
      let prev := C.evalLayer x ℓ (Nat.le_of_succ_le hℓ)
      let idx : Fin C.depth := ⟨ℓ, hℓ⟩
      let g := ρ 0
      have hSTc : ST.isClosed = true := by simp [ST, FOMTerm.isClosed, C.width_closed]
      have h2S1c : twoS1T.isClosed = true := by simp [twoS1T, FOMTerm.isClosed, hSTc]
      have h2Sc : (FOMTerm.mul (.const 2) ST).isClosed = true := by simp [FOMTerm.isClosed, hSTc]
      have h3Sc : (FOMTerm.mul (.const 3) ST).isClosed = true := by simp [FOMTerm.isClosed, hSTc]
      have hSTe : ∀ ρ', ST.eval x.length ρ' = S := fun ρ' => by
        rw [fomTerm_eval_closed x.length ρ' (fun _ => 0) ST hSTc]; rfl
      let body (z : Nat) : Bool :=
        (decide (z < S) && ((C.posEdge idx).evalLen x.length (fomEnv2 g z) && prev z)) ||
        (decide (S ≤ z ∧ z < S + S) &&
          ((C.negEdge idx).evalLen x.length (fomEnv2 g (z - S)) && !(prev (z - S)))) ||
        (decide (2 * S ≤ z ∧ z < 2 * S + S) &&
          !((C.negEdge idx).evalLen x.length (fomEnv2 g (z - 2 * S)))) ||
        (decide (3 * S ≤ z ∧ z < 3 * S + (2 * S + 1)) &&
          !((C.threshMask idx).evalLen x.length (fomEnv2 g (z - 3 * S)))) ||
        (decide (5 * S + 1 ≤ z) && decide (z < 6 * S + 1))
      have hdom : (FOMTerm.add (.mul (.const 6) ST) (.const 2)).eval x.length ρ = 6 * S + 2 := by
        dsimp only [FOMTerm.eval]; rw [hSTe]
      have hbody : (layeredToFOM C (ℓ + 1) hℓ).eval x ρ =
          decide (6 * S + 2 ≤ 2 * (List.range (6 * S + 2)).countP body) := by
        have hmaj : ∀ v b φ, (FOMForm.maj v b φ).eval x ρ =
            decide (b.eval x.length ρ ≤ 2 * (List.range (b.eval x.length ρ)).countP
              fun k => φ.eval x (fomUpd ρ v k)) := fun _ _ _ => rfl
        rw [layeredToFOM, hmaj, hdom]; apply decide_eq_decide.mpr
        refine iff_of_eq (congrArg (6 * S + 2 ≤ 2 * ·)
          (countP_range_congr (6 * S + 2) fun z _ => ?_))
        dsimp only [body]; simp only [fomForm_eval_or]
        rw [fom_bEx_shift_eval x _ 2 1 (by decide) ST ST hSTc hSTc,
          fom_bEx_shift_eval x _ 2 1 (by decide) ST (.mul (.const 2) ST) hSTc h2Sc,
          fom_bEx_shift_eval x _ 2 1 (by decide) twoS1T (.mul (.const 3) ST) h2S1c h3Sc]
        simp only [FOMForm.eval, fomForm_eval_le, FOMTerm.eval, hSTe, fomUpd_same]
        rw [fomForm_eval_sub2 x (by decide : (FOMTerm.var 0).allVarsLt 2 = true)
            (by decide : (FOMTerm.var 1).allVarsLt 2 = true),
          fomForm_eval_eq_evalLen (C.posEdge_free idx),
          fomForm_eval_sub1 x (by decide : (FOMTerm.var 1).allVarsLt 2 = true), ih,
          fomForm_eval_sub2 x (by decide : (FOMTerm.var 0).allVarsLt 3 = true)
            (by decide : (FOMTerm.var 2).allVarsLt 3 = true),
          fomForm_eval_eq_evalLen (C.negEdge_free idx),
          fomForm_eval_sub1 x (by decide : (FOMTerm.var 2).allVarsLt 3 = true), ih,
          fomForm_eval_sub2 x (by decide : (FOMTerm.var 0).allVarsLt 3 = true)
            (by decide : (FOMTerm.var 2).allVarsLt 3 = true),
          fomForm_eval_eq_evalLen (C.negEdge_free idx),
          fomForm_eval_sub2 x (by decide : (FOMTerm.var 0).allVarsLt 3 = true)
            (by decide : (FOMTerm.var 2).allVarsLt 3 = true),
          fomForm_eval_eq_evalLen (C.threshMask_free idx)]
        simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1),
          fomUpd_ne _ (by decide : (0 : Nat) ≠ 2), fomEnv1, ite_true, g, prev, twoS1T, hSTe,
          fomTerm_eval_closed x.length _ (fun _ => 0) C.width C.width_closed]
        rfl
      have hcnt : (List.range (6 * S + 2)).countP body =
          (List.range S).countP (fun z => (C.posEdge idx).evalLen x.length (fomEnv2 g z) && prev z) +
          (List.range S).countP (fun u => (C.negEdge idx).evalLen x.length (fomEnv2 g u) && !(prev u)) +
          (List.range S).countP (fun u => !((C.negEdge idx).evalLen x.length (fomEnv2 g u))) +
          (List.range (2 * S + 1)).countP (fun t => !((C.threshMask idx).evalLen x.length (fomEnv2 g t))) +
          S := by
        have hsp : 6 * S + 2 = ((((S + S) + S) + (2 * S + 1)) + S) + 1 := by omega
        rw [hsp, countP_range_split, countP_range_split, countP_range_split, countP_range_split,
          countP_range_split]
        have hc1 : (List.range S).countP body =
            (List.range S).countP (fun z => (C.posEdge idx).evalLen x.length (fomEnv2 g z) && prev z) :=
          countP_range_congr S fun z hz => by
            dsimp only [body]; simp [hz, show ¬ (S ≤ z ∧ z < S + S) by omega,
              show ¬ (2 * S ≤ z ∧ z < 2 * S + S) by omega,
              show ¬ (3 * S ≤ z ∧ z < 3 * S + (2 * S + 1)) by omega,
              show ¬ (5 * S + 1 ≤ z) by omega]
        have hc2 : (List.range S).countP (fun k => body (S + k)) =
            (List.range S).countP (fun u => (C.negEdge idx).evalLen x.length (fomEnv2 g u) && !(prev u)) :=
          countP_range_congr S fun u hu => by
            dsimp only [body]; simp [show ¬ (S + u < S) by omega, show S ≤ S + u ∧ S + u < S + S by omega,
              show ¬ (2 * S ≤ S + u ∧ S + u < 2 * S + S) by omega,
              show ¬ (3 * S ≤ S + u ∧ S + u < 3 * S + (2 * S + 1)) by omega,
              show ¬ (5 * S + 1 ≤ S + u) by omega]
        have hc3 : (List.range S).countP (fun k => body (S + S + k)) =
            (List.range S).countP (fun u => !((C.negEdge idx).evalLen x.length (fomEnv2 g u))) :=
          countP_range_congr S fun u hu => by
            dsimp only [body]; rw [show S + S + u = 2 * S + u by omega]
            simp [show ¬ (2 * S + u < S) by omega, show ¬ (S ≤ 2 * S + u ∧ 2 * S + u < S + S) by omega,
              show 2 * S ≤ 2 * S + u ∧ 2 * S + u < 2 * S + S by omega,
              show ¬ (3 * S ≤ 2 * S + u ∧ 2 * S + u < 3 * S + (2 * S + 1)) by omega,
              show ¬ (5 * S + 1 ≤ 2 * S + u) by omega]
        have hc4 : (List.range (2 * S + 1)).countP (fun k => body (S + S + S + k)) =
            (List.range (2 * S + 1)).countP (fun t => !((C.threshMask idx).evalLen x.length (fomEnv2 g t))) :=
          countP_range_congr (2 * S + 1) fun t ht => by
            dsimp only [body]; rw [show S + S + S + t = 3 * S + t by omega]
            simp [show ¬ (3 * S + t < S) by omega, show ¬ (S ≤ 3 * S + t ∧ 3 * S + t < S + S) by omega,
              show ¬ (2 * S ≤ 3 * S + t ∧ 3 * S + t < 2 * S + S) by omega,
              show 3 * S ≤ 3 * S + t ∧ 3 * S + t < 3 * S + (2 * S + 1) by omega,
              show ¬ (5 * S + 1 ≤ 3 * S + t) by omega]
        have hc5 : (List.range S).countP (fun k => body (S + S + S + (2 * S + 1) + k)) = S :=
          countP_range_eq_self S fun r hr => by
            dsimp only [body]; simp [show 5 * S + 1 ≤ S + S + S + (2 * S + 1) + r by omega,
              show S + S + S + (2 * S + 1) + r < 6 * S + 1 by omega]
        have hc6 : (List.range 1).countP (fun k => body (S + S + S + (2 * S + 1) + S + k)) = 0 := by
          simp only [List.range_one, List.countP_cons, List.countP_nil, Nat.add_zero]
          rw [show S + S + S + (2 * S + 1) + S = 6 * S + 1 by omega]; dsimp only [body]
          simp [show ¬ (6 * S + 1 < S) by omega,
            show ¬ (S ≤ 6 * S + 1 ∧ 6 * S + 1 < S + S) by omega,
            show ¬ (2 * S ≤ 6 * S + 1 ∧ 6 * S + 1 < 2 * S + S) by omega,
            show ¬ (3 * S ≤ 6 * S + 1 ∧ 6 * S + 1 < 3 * S + (2 * S + 1)) by omega]
        rw [hc1, hc2, hc3, hc4, hc5, hc6, Nat.add_zero]
      rw [hbody, hcnt]; dsimp only [FOMUniformLayeredTC0.evalLayer]
      have hneg := countP_range_neg_partition S
        (fun u => (C.negEdge idx).evalLen x.length (fomEnv2 g u)) prev
      have hth := countP_range_not (2 * S + 1)
        (fun t => (C.threshMask idx).evalLen x.length (fomEnv2 g t))
      apply decide_eq_decide.mpr; dsimp only [S, prev, idx, g] at hneg hth ⊢; omega

/-- **Direction `FOMUniformTC0 ⊆ InFOM`:** every `FOM`-uniform constant-depth unit-weight layered
threshold circuit family is definable by a single `FOM` sentence. -/
theorem fomUniformTC0_implies_inFOM {L : Word → Bool} (h : FOMUniformTC0 L) : InFOM L := by
  obtain ⟨C, hC⟩ := h
  refine ⟨layeredToFOM C C.depth (Nat.le_refl _), fun x => ?_⟩
  rw [layeredToFOM_eval C x C.depth (Nat.le_refl _) (fun _ => 0)]; exact hC x

/-! ### 1.2: Direction `InFOM L → FOMUniformTC0 L` via Tree-Indexed Base-`B` Compilation -/

/-- Decodes a `V`-variable environment with coordinates `< B` from a single wire index `g < B ^ V`. -/
def decodeEnv (V B g : Nat) : Nat → Nat :=
  fun v => if v < V then (g / B ^ v) % B else 0

/-- Replaces digit `v` of base-`B` number `g` with `k < B`. -/
def replaceDigitNat (B v g k : Nat) : Nat :=
  g - ((g / B ^ v) % B) * B ^ v + k * B ^ v

private theorem digit_mul_le (B v g : Nat) : ((g / B ^ v) % B) * B ^ v ≤ g :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _))
    (by rw [Nat.mul_comm]; exact Nat.mul_div_le g (B ^ v))

private theorem replaceDigitNat_eq_decomp (B v g k : Nat) :
    g = (g / B ^ (v + 1)) * B ^ (v + 1) + ((g / B ^ v) % B) * B ^ v + g % B ^ v ∧
    replaceDigitNat B v g k =
      (g / B ^ (v + 1)) * B ^ (v + 1) + k * B ^ v + g % B ^ v := by
  have h1 : g = (g / B ^ v) * B ^ v + g % B ^ v := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod g (B ^ v)).symm
  have h2 : g / B ^ v = (g / B ^ (v + 1)) * B + (g / B ^ v) % B := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm (g / B ^ v / B) B]
    exact (Nat.div_add_mod (g / B ^ v) B).symm
  have hg_eq : g = (g / B ^ (v + 1)) * B ^ (v + 1) + ((g / B ^ v) % B) * B ^ v + g % B ^ v := by
    calc g = ((g / B ^ (v + 1)) * B + (g / B ^ v) % B) * B ^ v + g % B ^ v := by rw [← h2, ← h1]
      _ = (g / B ^ (v + 1)) * (B * B ^ v) + ((g / B ^ v) % B) * B ^ v + g % B ^ v := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ = (g / B ^ (v + 1)) * B ^ (v + 1) + ((g / B ^ v) % B) * B ^ v + g % B ^ v := by
          rw [Nat.pow_succ, Nat.mul_comm B (B ^ v)]
  exact ⟨hg_eq, by dsimp only [replaceDigitNat]; have := digit_mul_le B v g; omega⟩

private theorem replaceDigitNat_lt {V B v g k : Nat} (hB : 1 ≤ B) (hv : v < V)
    (hg : g < B ^ V) (hk : k < B) : replaceDigitNat B v g k < B ^ V := by
  have hdec := (replaceDigitNat_eq_decomp B v g k).2
  have hmod : g % B ^ v < B ^ v := Nat.mod_lt g (Nat.pow_pos hB)
  have hdiv_lt : g / B ^ (v + 1) < B ^ (V - (v + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hB), ← Nat.pow_add,
      show V - (v + 1) + (v + 1) = V by omega]
    exact hg
  have hlow : k * B ^ v + g % B ^ v < B ^ (v + 1) := by
    have hk1 : (k + 1) * B ^ v ≤ B * B ^ v := Nat.mul_le_mul_right _ hk
    rw [Nat.pow_succ, Nat.mul_comm (B ^ v) B]; rw [Nat.add_mul, Nat.one_mul] at hk1; omega
  have htot : (g / B ^ (v + 1) + 1) * B ^ (v + 1) ≤ B ^ V := by
    calc (g / B ^ (v + 1) + 1) * B ^ (v + 1)
          ≤ B ^ (V - (v + 1)) * B ^ (v + 1) := Nat.mul_le_mul_right _ hdiv_lt
      _ = B ^ V := by rw [← Nat.pow_add, show V - (v + 1) + (v + 1) = V by omega]
  rw [Nat.add_mul, Nat.one_mul] at htot; omega

private theorem decodeEnv_replaceDigitNat {V B v g k : Nat} (hB : 1 ≤ B) (hv : v < V)
    (hk : k < B) : decodeEnv V B (replaceDigitNat B v g k) = fomUpd (decodeEnv V B g) v k := by
  funext u
  have ⟨hg_eq, hr_eq⟩ := replaceDigitNat_eq_decomp B v g k
  by_cases huv : u = v
  · subst huv; simp only [decodeEnv, hv, ite_true, fomUpd_same]
    have hpos : 0 < B ^ u := Nat.pow_pos hB
    have hmod : g % B ^ u < B ^ u := Nat.mod_lt g hpos
    rw [hr_eq, Nat.pow_succ, Nat.mul_comm (B ^ u) B, ← Nat.mul_assoc,
      ← Nat.add_mul, Nat.add_comm _ (g % B ^ u),
      Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hmod, Nat.zero_add,
      Nat.mul_comm _ B, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
  · simp only [fomUpd_ne _ huv]
    by_cases huV : u < V
    · simp only [decodeEnv, huV, ite_true]
      by_cases hlt : u < v
      · have hpos : 0 < B ^ u := Nat.pow_pos hB
        have hsp1 : B ^ v = B ^ (v - u - 1) * B * B ^ u := by
          rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        have hsp2 : B ^ (v + 1) = B ^ (v - u) * B * B ^ u := by
          rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        have hstep : ∀ d : Nat,
            (((g / B ^ (v + 1)) * B ^ (v + 1) + d * B ^ v + g % B ^ v) / B ^ u) % B =
            ((g % B ^ v) / B ^ u) % B := fun d => by
          have hlin : (g / B ^ (v + 1)) * B ^ (v + 1) + d * B ^ v + g % B ^ v =
              g % B ^ v + ((g / B ^ (v + 1)) * B ^ (v - u) + d * B ^ (v - u - 1)) * B * B ^ u := by
            rw [hsp1, hsp2, Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]; omega
          rw [hlin, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
        rw [hr_eq, hstep k]; conv_rhs => rw [hg_eq, hstep ((g / B ^ v) % B)]
      · have hpos : 0 < B ^ u := Nat.pow_pos hB
        have hmod : g % B ^ v < B ^ v := Nat.mod_lt g (Nat.pow_pos hB)
        have hq : g / B ^ (v + 1) = (g / B ^ u) * B ^ (u - (v + 1)) +
            (g / B ^ (v + 1)) % B ^ (u - (v + 1)) := by
          have h1 : g / B ^ u = (g / B ^ (v + 1)) / B ^ (u - (v + 1)) := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show v + 1 + (u - (v + 1)) = u by omega]
          rw [h1, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
        have hrm_lt : (g / B ^ (v + 1)) % B ^ (u - (v + 1)) < B ^ (u - (v + 1)) :=
          Nat.mod_lt _ (Nat.pow_pos hB)
        have hlow_k : k * B ^ v + g % B ^ v < B ^ (v + 1) := by
          have hk1 : (k + 1) * B ^ v ≤ B * B ^ v := Nat.mul_le_mul_right _ hk
          rw [Nat.pow_succ, Nat.mul_comm (B ^ v) B]; rw [Nat.add_mul, Nat.one_mul] at hk1; omega
        have hsub : ((g / B ^ (v + 1)) % B ^ (u - (v + 1))) * B ^ (v + 1) +
            (k * B ^ v + g % B ^ v) < B ^ u := by
          have h1 : ((g / B ^ (v + 1)) % B ^ (u - (v + 1)) + 1) * B ^ (v + 1) ≤
              B ^ (u - (v + 1)) * B ^ (v + 1) := Nat.mul_le_mul_right _ hrm_lt
          rw [← Nat.pow_add, show u - (v + 1) + (v + 1) = u by omega] at h1
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hmul : replaceDigitNat B v g k =
            ((g / B ^ (v + 1)) % B ^ (u - (v + 1))) * B ^ (v + 1) + (k * B ^ v + g % B ^ v) +
            (g / B ^ u) * B ^ u := by
          rw [hr_eq, Nat.add_assoc]; conv_lhs =>
            rw [hq, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
              show u - (v + 1) + (v + 1) = u by omega]
          omega
        rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hsub, Nat.zero_add]
    · simp only [decodeEnv, huV, ite_false]

private theorem replaceDigitNat_inj {B v g k₁ k₂ : Nat} (hB : 1 ≤ B)
    (heq : replaceDigitNat B v g k₁ = replaceDigitNat B v g k₂) : k₁ = k₂ := by
  have h1 := (replaceDigitNat_eq_decomp B v g k₁).2
  have h2 := (replaceDigitNat_eq_decomp B v g k₂).2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := v) hB) (by omega)

/-- Pure arithmetic `FOMForm` characterizing `d = (g / B ^ v) % B` for `g < B ^ V`. -/
private def fomDigitRel (V : Nat) (B : FOMTerm) (v gVar dVar fresh : Nat) : FOMForm :=
  if v < V then
    .and (.lt (.var dVar) B)
      (.bEx fresh (fomPowTerm B V)
        (.bEx (fresh + 1) (fomPowTerm B v)
          (FOMForm.eq (.var gVar)
            (.add (.mul (.add (.mul (.var fresh) B) (.var dVar)) (fomPowTerm B v))
              (.var (fresh + 1))))))
  else
    FOMForm.eq (.var dVar) (.const 0)

private theorem fomDigitRel_isInputFree (V : Nat) (B : FOMTerm) (v gVar dVar fresh : Nat) :
    (fomDigitRel V B v gVar dVar fresh).isInputFree = true := by
  unfold fomDigitRel; split_ifs <;> rfl

private theorem fomDigitRel_evalLen (V : Nat) (B : FOMTerm) (hB : B.isClosed = true)
    (v gVar dVar fresh : Nat) (hgf : gVar < fresh) (hdf : dVar < fresh)
    (n : Nat) (ρ : Nat → Nat) (hB1 : 1 ≤ B.eval n (fun _ => 0))
    (hg_lt : ρ gVar < (B.eval n (fun _ => 0)) ^ V) :
    (fomDigitRel V B v gVar dVar fresh).evalLen n ρ =
      decide (ρ dVar = decodeEnv V (B.eval n (fun _ => 0)) (ρ gVar) v) := by
  let Bv := B.eval n (fun _ => 0)
  have hBe : ∀ ρ', B.eval n ρ' = Bv := fun ρ' => fomTerm_eval_closed n ρ' (fun _ => 0) B hB
  have hP : ∀ e ρ', (fomPowTerm B e).eval n ρ' = Bv ^ e := fun e ρ' => by rw [fomPowTerm_eval, hBe]
  unfold fomDigitRel; dsimp only [decodeEnv]; split_ifs with hv
  · dsimp only [FOMForm.evalLen, FOMForm.eval]; simp only [List.length_replicate, fomForm_eval_eq]
    rw [hBe, hP V]
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq, any_range_eq_decide]
    constructor
    · rintro ⟨hd_lt, q, _, r, hr_lt, heq⟩
      dsimp only [FOMTerm.eval] at hd_lt hr_lt heq
      rw [hP v] at hr_lt; rw [hBe, hP v] at heq
      simp only [fomUpd_same, fomUpd_ne _ (by omega : gVar ≠ fresh + 1),
        fomUpd_ne _ (by omega : gVar ≠ fresh), fomUpd_ne _ (by omega : dVar ≠ fresh + 1),
        fomUpd_ne _ (by omega : dVar ≠ fresh), fomUpd_ne _ (by omega : fresh ≠ fresh + 1)] at hr_lt heq
      have hdiv : ρ gVar / Bv ^ v = q * Bv + ρ dVar := by
        rw [heq, Nat.add_comm _ r, Nat.add_mul_div_right _ _ (Nat.pow_pos hB1),
          Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      rw [hdiv, Nat.mul_comm q Bv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd_lt]
    · intro hdeq
      have hpos : 0 < Bv ^ v := Nat.pow_pos hB1
      refine ⟨by dsimp only [FOMTerm.eval]; rw [hdeq]; exact Nat.mod_lt _ hB1, ρ gVar / Bv ^ (v + 1),
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hg_lt, ρ gVar % Bv ^ v,
        by rw [hP v]; exact Nat.mod_lt _ hpos, ?_⟩
      dsimp only [FOMTerm.eval]; rw [hBe, hP v]
      simp only [fomUpd_same, fomUpd_ne _ (by omega : gVar ≠ fresh + 1),
        fomUpd_ne _ (by omega : gVar ≠ fresh), fomUpd_ne _ (by omega : dVar ≠ fresh + 1),
        fomUpd_ne _ (by omega : dVar ≠ fresh), fomUpd_ne _ (by omega : fresh ≠ fresh + 1)]
      have hdec := (replaceDigitNat_eq_decomp Bv v (ρ gVar) 0).1
      rw [hdeq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm Bv (Bv ^ v), ← Nat.pow_succ]
      simpa [Bv, Nat.mul_assoc, Nat.mul_comm] using hdec
  · dsimp only [FOMForm.evalLen]; rw [fomForm_eval_eq]; rfl

/-- Pure arithmetic `FOMForm` characterizing `out = t.eval n (decodeEnv V B g)`. -/
private def fomEvalTermRel (V : Nat) (B : FOMTerm) : FOMTerm → Nat → Nat → Nat → FOMForm
  | .const c, _, outVar, _ => FOMForm.eq (.var outVar) (.const c)
  | .len, _, outVar, _ => FOMForm.eq (.var outVar) .len
  | .var v, gVar, outVar, fresh => fomDigitRel V B v gVar outVar fresh
  | .add t₁ t₂, gVar, outVar, fresh =>
      .bEx fresh (.add (t₁.maxValTerm B) (.const 1))
        (.bEx (fresh + 1) (.add (t₂.maxValTerm B) (.const 1))
          (.and (fomEvalTermRel V B t₁ gVar fresh (fresh + 2))
            (.and (fomEvalTermRel V B t₂ gVar (fresh + 1) (fresh + 2))
              (FOMForm.eq (.var outVar) (.add (.var fresh) (.var (fresh + 1)))))))
  | .mul t₁ t₂, gVar, outVar, fresh =>
      .bEx fresh (.add (t₁.maxValTerm B) (.const 1))
        (.bEx (fresh + 1) (.add (t₂.maxValTerm B) (.const 1))
          (.and (fomEvalTermRel V B t₁ gVar fresh (fresh + 2))
            (.and (fomEvalTermRel V B t₂ gVar (fresh + 1) (fresh + 2))
              (FOMForm.eq (.var outVar) (.mul (.var fresh) (.var (fresh + 1)))))))

private theorem fomEvalTermRel_isInputFree (V : Nat) (B : FOMTerm) :
    ∀ t gVar outVar fresh, (fomEvalTermRel V B t gVar outVar fresh).isInputFree = true
  | .const _, _, _, _ | .len, _, _, _ => rfl
  | .var v, gVar, outVar, fresh => fomDigitRel_isInputFree V B v gVar outVar fresh
  | .add t₁ t₂, gVar, outVar, fresh | .mul t₁ t₂, gVar, outVar, fresh => by
      dsimp only [fomEvalTermRel, FOMForm.isInputFree]
      rw [fomEvalTermRel_isInputFree V B t₁, fomEvalTermRel_isInputFree V B t₂]; rfl

private theorem fomEvalTermRel_evalLen (V : Nat) (B : FOMTerm) (hB : B.isClosed = true)
    (n : Nat) (hB1 : 1 ≤ B.eval n (fun _ => 0)) :
    ∀ t gVar outVar fresh, gVar < fresh → outVar < fresh →
      ∀ ρ, ρ gVar < (B.eval n (fun _ => 0)) ^ V →
        (fomEvalTermRel V B t gVar outVar fresh).evalLen n ρ =
          decide (ρ outVar = t.eval n (decodeEnv V (B.eval n (fun _ => 0)) (ρ gVar))) := by
  let Bv := B.eval n (fun _ => 0)
  have hdec_le : ∀ g v, decodeEnv V Bv g v ≤ Bv := fun g v => by
    dsimp only [decodeEnv]; split_ifs
    · exact Nat.le_of_lt (Nat.mod_lt _ hB1)
    · exact Nat.zero_le _
  intro t; induction t with
  | const _ => intro _ _ _ _ _ _ _; dsimp only [fomEvalTermRel, FOMForm.evalLen]; rw [fomForm_eval_eq]; rfl
  | len =>
      intro _ _ _ _ _ _ _
      dsimp only [fomEvalTermRel, FOMForm.evalLen]; rw [fomForm_eval_eq]
      simp only [FOMTerm.eval, List.length_replicate]; rfl
  | var v =>
      intro gVar outVar fresh hgf hdf ρ hg
      exact fomDigitRel_evalLen V B hB v gVar outVar fresh hgf hdf n ρ hB1 hg
  | add t₁ t₂ ih1 ih2 | mul t₁ t₂ ih1 ih2 =>
      intro gVar outVar fresh hgf hdf ρ hg_lt
      dsimp only [fomEvalTermRel, FOMForm.evalLen, FOMForm.eval]
      simp only [List.length_replicate, fomForm_eval_eq]
      have hcl1 : (FOMTerm.add (t₁.maxValTerm B) (.const 1)).isClosed = true := by
        simp [FOMTerm.isClosed, fomTerm_maxValTerm_isClosed B hB t₁]
      have hcl2 : (FOMTerm.add (t₂.maxValTerm B) (.const 1)).isClosed = true := by
        simp [FOMTerm.isClosed, fomTerm_maxValTerm_isClosed B hB t₂]
      rw [fomTerm_eval_closed n ρ (fun _ => 0) _ hcl1]
      apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, decide_eq_true_eq]
      constructor
      · rintro ⟨a, _, b, _, hrest⟩
        simp only [Bool.and_eq_true] at hrest
        have h1 := ih1 gVar fresh (fresh + 2) (by omega) (by omega)
          (fomUpd (fomUpd ρ fresh a) (fresh + 1) b) (by
            simp only [fomUpd_ne _ (by omega : gVar ≠ fresh + 1),
              fomUpd_ne _ (by omega : gVar ≠ fresh)]; exact hg_lt)
        have h2 := ih2 gVar (fresh + 1) (fresh + 2) (by omega) (by omega)
          (fomUpd (fomUpd ρ fresh a) (fresh + 1) b) (by
            simp only [fomUpd_ne _ (by omega : gVar ≠ fresh + 1),
              fomUpd_ne _ (by omega : gVar ≠ fresh)]; exact hg_lt)
        dsimp only [FOMForm.evalLen] at h1 h2; rw [h1, h2] at hrest
        simp only [decide_eq_true_eq, FOMTerm.eval, fomUpd_same,
          fomUpd_ne _ (by omega : gVar ≠ fresh + 1), fomUpd_ne _ (by omega : gVar ≠ fresh),
          fomUpd_ne _ (by omega : fresh ≠ fresh + 1), fomUpd_ne _ (by omega : outVar ≠ fresh + 1),
          fomUpd_ne _ (by omega : outVar ≠ fresh)] at hrest
        rw [hrest.2.2, hrest.1, hrest.2.1]; rfl
      · intro heq
        let v1 := t₁.eval n (decodeEnv V Bv (ρ gVar))
        let v2 := t₂.eval n (decodeEnv V Bv (ρ gVar))
        have hv1 : v1 < (FOMTerm.add (t₁.maxValTerm B) (.const 1)).eval n (fun _ => 0) :=
          Nat.lt_succ_of_le (fomTerm_eval_le_maxValTerm B hB n _ (hdec_le _) t₁)
        have hv2 : v2 < (FOMTerm.add (t₂.maxValTerm B) (.const 1)).eval n (fun _ => 0) :=
          Nat.lt_succ_of_le (fomTerm_eval_le_maxValTerm B hB n _ (hdec_le _) t₂)
        refine ⟨v1, hv1, v2, by rw [fomTerm_eval_closed n _ (fun _ => 0) _ hcl2]; exact hv2, ?_⟩
        simp only [Bool.and_eq_true]
        have h1 := ih1 gVar fresh (fresh + 2) (by omega) (by omega)
          (fomUpd (fomUpd ρ fresh v1) (fresh + 1) v2) (by
            simp only [fomUpd_ne _ (by omega : gVar ≠ fresh + 1),
              fomUpd_ne _ (by omega : gVar ≠ fresh)]; exact hg_lt)
        have h2 := ih2 gVar (fresh + 1) (fresh + 2) (by omega) (by omega)
          (fomUpd (fomUpd ρ fresh v1) (fresh + 1) v2) (by
            simp only [fomUpd_ne _ (by omega : gVar ≠ fresh + 1),
              fomUpd_ne _ (by omega : gVar ≠ fresh)]; exact hg_lt)
        dsimp only [FOMForm.evalLen] at h1 h2; rw [h1, h2]
        simp only [decide_eq_true_eq, FOMTerm.eval, fomUpd_same,
          fomUpd_ne _ (by omega : gVar ≠ fresh + 1), fomUpd_ne _ (by omega : gVar ≠ fresh),
          fomUpd_ne _ (by omega : fresh ≠ fresh + 1), fomUpd_ne _ (by omega : outVar ≠ fresh + 1),
          fomUpd_ne _ (by omega : outVar ≠ fresh)]
        exact ⟨rfl, rfl, heq⟩

private inductive NodeKind : Type where
  | const (b : Bool)
  | binAtom (isBit : Bool) (t₁ t₂ : FOMTerm)
  | inp (t : FOMTerm)
  | neg (child : Nat)
  | and (left right : Nat)
  | quant (isMaj : Bool) (v : Nat) (b : FOMTerm) (child : Nat)

private def FOMForm.numNodes : FOMForm → Nat
  | .const _ | .lt _ _ | .bit _ _ | .inp _ => 1
  | .neg φ | .bEx _ _ φ | .maj _ _ φ => 1 + φ.numNodes
  | .and φ ψ => 1 + φ.numNodes + ψ.numNodes

private theorem numNodes_pos : ∀ φ : FOMForm, 1 ≤ φ.numNodes
  | .const _ | .lt _ _ | .bit _ _ | .inp _ => Nat.le_refl 1
  | .neg _ | .bEx _ _ _ | .maj _ _ _ | .and _ _ => by dsimp only [FOMForm.numNodes]; omega

private def FOMForm.height : FOMForm → Nat
  | .const _ | .lt _ _ | .bit _ _ | .inp _ => 0
  | .neg φ | .bEx _ _ φ | .maj _ _ φ => 1 + φ.height
  | .and φ ψ => 1 + max φ.height ψ.height

private def flattenFOM (off : Nat) : FOMForm → List (Nat × NodeKind)
  | .const b => [(off, .const b)]
  | .lt t₁ t₂ => [(off, .binAtom false t₁ t₂)]
  | .bit t₁ t₂ => [(off, .binAtom true t₁ t₂)]
  | .inp t => [(off, .inp t)]
  | .neg φ => (off, .neg (off + 1)) :: flattenFOM (off + 1) φ
  | .and φ ψ => (off, .and (off + 1) (off + 1 + φ.numNodes)) ::
      (flattenFOM (off + 1) φ ++ flattenFOM (off + 1 + φ.numNodes) ψ)
  | .bEx v b φ => (off, .quant false v b (off + 1)) :: flattenFOM (off + 1) φ
  | .maj v b φ => (off, .quant true v b (off + 1)) :: flattenFOM (off + 1) φ

private theorem flattenFOM_length (φ : FOMForm) :
    ∀ off, (flattenFOM off φ).length = φ.numNodes := by
  induction φ with
  | const _ | lt _ _ | bit _ _ | inp _ => intro _; rfl
  | neg φ ih | bEx _ _ φ ih | maj _ _ φ ih =>
      intro off; simp [flattenFOM, FOMForm.numNodes, ih]; omega
  | and φ ψ ih1 ih2 =>
      intro off; simp [flattenFOM, FOMForm.numNodes, ih1, ih2]; omega

private theorem flattenFOM_getElem_fst (φ : FOMForm) :
    ∀ off j (hj : j < (flattenFOM off φ).length),
      (let l := flattenFOM off φ; l[j]'hj).1 = off + j := by
  induction φ with
  | const _ | lt _ _ | bit _ _ | inp _ =>
      intro off j hj; simp [flattenFOM] at hj; subst hj; rfl
  | neg φ ih | bEx _ _ φ ih | maj _ _ φ ih =>
      intro off j hj
      cases j with
      | zero => rfl
      | succ j =>
          dsimp only [flattenFOM] at hj ⊢
          rw [List.getElem_cons_succ, ih (off + 1) j (by simpa using hj)]; omega
  | and φ ψ ih1 ih2 =>
      intro off j hj
      cases j with
      | zero => rfl
      | succ j =>
          dsimp only [flattenFOM] at hj ⊢
          rw [List.getElem_cons_succ]
          by_cases hlt : j < (flattenFOM (off + 1) φ).length
          · rw [List.getElem_append_left hlt, ih1 (off + 1) j hlt]; omega
          · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), ih2 (off + 1 + φ.numNodes) _ _]
            rw [flattenFOM_length] at hlt ⊢; omega

private def fomBigOr : List FOMForm → FOMForm
  | [] => .const false
  | φ :: φs => φ.or (fomBigOr φs)

private theorem fomBigOr_isInputFree (l : List FOMForm) (h : ∀ φ ∈ l, φ.isInputFree = true) :
    (fomBigOr l).isInputFree = true := by
  induction l with
  | nil => rfl
  | cons φ φs ih =>
      simp [fomBigOr, h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)]

private theorem fomBigOr_evalLen (l : List FOMForm) (n : Nat) (ρ : Nat → Nat) :
    (fomBigOr l).evalLen n ρ = l.any (fun φ => φ.evalLen n ρ) := by
  induction l with
  | nil => rfl
  | cons φ φs ih =>
      dsimp only [fomBigOr, FOMForm.evalLen] at ih ⊢
      rw [fomForm_eval_or, ih]; rfl

/-- Disjoint wire-block guard `∃ v₂ < BV, v₀ = id * BV + v₂ ∧ body`. -/
private def inBlock (id : Nat) (BV : FOMTerm) (body : FOMForm) : FOMForm :=
  .bEx 2 BV (.and (FOMForm.eq (.var 0) (.add (.mul (.const id) BV) (.var 2))) body)

private theorem fomBigOr_inBlock_evalLen {α : Type} (nodes : List (Nat × α))
    (hidx : ∀ j (hj : j < nodes.length), (nodes[j]'hj).1 = j)
    (BV : FOMTerm) (hBV : BV.isClosed = true) (f : Nat × α → FOMForm) (n : Nat) (ρ : Nat → Nat) :
    let N := BV.eval n (fun _ => 0)
    (∀ id (hid : id < nodes.length) (g : Nat), g < N → ρ 0 = id * N + g →
      (fomBigOr (nodes.map fun p => inBlock p.1 BV (f p))).evalLen n ρ =
        (f (nodes[id]'hid)).evalLen n (fomUpd ρ 2 g)) ∧
    (nodes.length * N ≤ ρ 0 →
      (fomBigOr (nodes.map fun p => inBlock p.1 BV (f p))).evalLen n ρ = false) := by
  intro N
  have h1 : ∀ p : Nat × α, (inBlock p.1 BV (f p)).evalLen n ρ =
      (decide (p.1 * N ≤ ρ 0 ∧ ρ 0 < p.1 * N + N) &&
        (f p).evalLen n (fomUpd ρ 2 (ρ 0 - p.1 * N))) := fun p => by
    have hmul : (FOMTerm.mul (.const p.1) BV).isClosed = true := by simp [FOMTerm.isClosed, hBV]
    have hsh := fom_bEx_shift_eval (List.replicate n false) ρ 2 0 (by decide) BV
      (.mul (.const p.1) BV) hBV hmul (f p)
    simpa [inBlock, FOMForm.evalLen, FOMTerm.eval, N] using hsh
  constructor
  · intro id hid g hg hρ0
    rw [fomBigOr_evalLen, List.any_map]
    apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true]
    constructor
    · rintro ⟨p, hp, hpe⟩
      dsimp only [Function.comp_def] at hpe; rw [h1] at hpe
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [hidx j hj, hρ0] at hpe
      have hjid : j = id := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (j + 1) * N ≤ id * N := Nat.mul_le_mul_right N hlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have : (id + 1) * N ≤ j * N := Nat.mul_le_mul_right N hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      subst hjid; simpa [Nat.add_sub_cancel_left] using hpe.2
    · intro hval
      refine ⟨nodes[id]'hid, List.getElem_mem hid, ?_⟩
      dsimp only [Function.comp_def]; rw [h1, hidx id hid, hρ0, Nat.add_sub_cancel_left]
      simp [show id * N ≤ id * N + g ∧ id * N + g < id * N + N by omega, hval]
  · intro hge
    rw [fomBigOr_evalLen, List.any_map, List.any_eq_false]
    intro p hp; dsimp only [Function.comp_def]; rw [h1]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp; rw [hidx j hj]
    have hlt : j * N + N ≤ nodes.length * N := by
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at this; exact this
    simp [show ¬ (j * N ≤ ρ 0 ∧ ρ 0 < j * N + N) by omega]

private def nodeL0Const (V : Nat) (B : FOMTerm) : NodeKind → FOMForm
  | .const b => .const b
  | .binAtom isBit t₁ t₂ =>
      .bEx 3 (.add (t₁.maxValTerm B) (.const 1))
        (.bEx 4 (.add (t₂.maxValTerm B) (.const 1))
          (.and (fomEvalTermRel V B t₁ 2 3 5)
            (.and (fomEvalTermRel V B t₂ 2 4 5)
              (if isBit then .bit (.var 3) (.var 4) else .lt (.var 3) (.var 4)))))
  | _ => .const false

private def nodeL0Input (V : Nat) (B : FOMTerm) : NodeKind → FOMForm
  | .inp t => fomEvalTermRel V B t 2 1 3
  | _ => .const false

private def nodePos (V : Nat) (B : FOMTerm) : NodeKind → FOMForm
  | .const _ | .binAtom _ _ _ | .inp _ => FOMForm.eq (.var 1) (.var 0)
  | .neg _ => .const false
  | .and a b =>
      let BV := fomPowTerm B V
      (FOMForm.eq (.var 1) (.add (.mul (.const a) BV) (.var 2))).or
        (FOMForm.eq (.var 1) (.add (.mul (.const b) BV) (.var 2)))
  | .quant _ v b a =>
      let BV := fomPowTerm B V
      let Bv := fomPowTerm B v
      .bEx 3 B
        (.and (fomEvalTermRel V B b 2 3 6)
          (.bEx 4 (.var 3)
            (.bEx 5 B
              (.and (fomDigitRel V B v 2 5 6)
                (FOMForm.eq (.add (.var 1) (.mul (.var 5) Bv))
                  (.add (.add (.mul (.const a) BV) (.var 2)) (.mul (.var 4) Bv)))))))

private def nodeNeg (V : Nat) (B : FOMTerm) : NodeKind → FOMForm
  | .neg a => FOMForm.eq (.var 1) (.add (.mul (.const a) (fomPowTerm B V)) (.var 2))
  | _ => .const false

private def nodeTh (V : Nat) (B S : FOMTerm) : NodeKind → FOMForm
  | .const _ | .binAtom _ _ _ | .inp _ | .quant false _ _ _ => .lt (.var 1) (.add S (.const 1))
  | .neg _ => .lt (.var 1) S
  | .and _ _ => .lt (.var 1) (.add S (.const 2))
  | .quant true _ b _ =>
      (FOMForm.lt (.var 1) S).or
        (.bEx 3 B
          (.and (fomEvalTermRel V B b 2 3 5)
            (.bEx 4 (.add S (.const 1))
              (.and (FOMForm.eq (.var 1) (.add S (.var 4)))
                (.lt (.mul (.const 2) (.var 4)) (.var 3))))))

private theorem countP_range_replaceDigit_off {V Bv S a v g m : Nat} (hB1 : 1 ≤ Bv) (hv : v < V)
    (hg : g < Bv ^ V) (hS : (a + 1) * Bv ^ V ≤ S) (hm : m ≤ Bv) (p : Nat → Bool) :
    (List.range S).countP (fun u =>
      decide (∃ k < m, u = a * Bv ^ V + replaceDigitNat Bv v g k) && p u) =
      (List.range m).countP (fun k => p (a * Bv ^ V + replaceDigitNat Bv v g k)) := by
  induction m with
  | zero =>
      simp only [List.range_zero, List.countP_nil]
      exact countP_range_eq_zero S fun _ _ => by simp
  | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.add_zero]
      let um := a * Bv ^ V + replaceDigitNat Bv v g m
      have hum_lt : um < S := by
        have hlt := replaceDigitNat_lt hB1 hv hg (by omega : m < Bv)
        rw [Nat.add_mul, Nat.one_mul] at hS; omega
      have hdisj : ∀ u, (decide (∃ k < m + 1, u = a * Bv ^ V + replaceDigitNat Bv v g k) && p u) =
          ((decide (∃ k < m, u = a * Bv ^ V + replaceDigitNat Bv v g k) && p u) ||
           (decide (um = u) && p u)) := fun u => by
        cases p u <;> simp only [Bool.and_false, Bool.and_true, Bool.or_false]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_cases hkm : k < m
          · exact Or.inl ⟨k, hkm, rfl⟩
          · have hke : k = m := by omega
            subst hke; exact Or.inr rfl
        · rintro (⟨k, hk, rfl⟩ | rfl)
          · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
          · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      have hadd : ∀ (l : List Nat) (f₁ f₂ : Nat → Bool),
          (∀ u ∈ l, !(f₁ u && f₂ u) = true) →
          l.countP (fun u => f₁ u || f₂ u) = l.countP f₁ + l.countP f₂ := by
        intro l f₁ f₂ hd; induction l with
        | nil => rfl
        | cons x xs ihs =>
            simp only [List.countP_cons]
            have hx := hd x List.mem_cons_self
            have hxs := ihs fun y hy => hd y (List.mem_cons_of_mem _ hy)
            rw [hxs]; cases hf1 : f₁ x <;> cases hf2 : f₂ x <;> simp [hf1, hf2] at hx ⊢
            · exact Nat.add_assoc _ _ _
            · rw [Nat.add_right_comm]
      rw [countP_range_congr S fun u _ => hdisj u, hadd _ _ _ (fun u _ => by
        cases hpu : p u
        · simp
        · simp only [Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
            decide_eq_true_eq, not_and]
          rintro ⟨k, hk, hku⟩ heq
          subst heq
          have hrep : replaceDigitNat Bv v g m = replaceDigitNat Bv v g k := by omega
          have := replaceDigitNat_inj hB1 hrep; omega)]
      rw [ih (by omega), countP_range_eq_single S um hum_lt p]
      cases p um <;> simp

private theorem countP_range_two_mul_lt (M m : Nat) (hm : m ≤ M) :
    (List.range M).countP (fun r => decide (2 * r < m)) = (m + 1) / 2 := by
  have hlt_iff : ∀ r, 2 * r < m ↔ r < (m + 1) / 2 := fun r => by omega
  rw [countP_range_congr M fun r _ => decide_eq_decide.mpr (hlt_iff r),
    countP_range_lt_const M ((m + 1) / 2) (by omega)]

/-- Compiles a fixed `FOMForm` `φ₀` into a flat tree-indexed `FOMUniformLayeredTC0` of depth
`φ₀.height` and width `φ₀.numNodes * B ^ (φ₀.maxVar + 1) + 1`, with root `φ₀` at block `0`. -/
private def compileFOMCircuit (φ₀ : FOMForm) : FOMUniformLayeredTC0 :=
  let V := φ₀.maxVar + 1
  let B : FOMTerm := φ₀.allBoundsMax (.const 2)
  have hBc : B.isClosed = true := allBoundsMax_isClosed φ₀ (.const 2) rfl
  let BV : FOMTerm := fomPowTerm B V
  have hBVc : BV.isClosed = true := fomPowTerm_isClosed B hBc V
  let M := φ₀.numNodes
  let W : FOMTerm := .mul (.const M) BV
  have hWc : W.isClosed = true := by simp [W, FOMTerm.isClosed, hBVc]
  let S : FOMTerm := .add W (.const 1)
  let nodes := flattenFOM 0 φ₀
  have hlen : nodes.length = M := flattenFOM_length φ₀ 0
  have hidx : ∀ j (hj : j < nodes.length), (nodes[j]'hj).1 = j := fun j hj => by
    simpa [Nat.zero_add] using flattenFOM_getElem_fst φ₀ 0 j hj
  let mkField (f : NodeKind → FOMForm) : FOMForm :=
    fomBigOr (nodes.map fun p => inBlock p.1 BV (f p.2))
  { depth := φ₀.height
    width := W
    width_closed := hWc
    layer0Const := mkField (nodeL0Const V B)
    layer0Const_free := fomBigOr_isInputFree _ fun ψ hψ => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
      cases p.2 with
      | binAtom isBit t₁ t₂ =>
          cases isBit <;> simp [inBlock, nodeL0Const, FOMForm.isInputFree,
            fomEvalTermRel_isInputFree]
      | _ => rfl
    layer0Input := mkField (nodeL0Input V B)
    layer0Input_free := fomBigOr_isInputFree _ fun ψ hψ => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
      cases p.2 with
      | inp t => exact fomEvalTermRel_isInputFree V B t 2 1 3
      | _ => rfl
    layer0_disjoint := fun n u _ => by
      have hB1 : 1 ≤ B.eval n (fun _ => 0) :=
        le_trans (by decide : 1 ≤ 2) (allBoundsMax_ge φ₀ n (.const 2))
      have hNpos : 0 < BV.eval n (fun _ => 0) := by
        dsimp only [BV]; rw [fomPowTerm_eval]; exact Nat.pow_pos hB1
      let N := BV.eval n (fun _ => 0)
      by_cases hlt : u < M * N
      · let id := u / N
        let g := u % N
        have hid : id < nodes.length := by
          rw [hlen]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hg : g < N := Nat.mod_lt u hNpos
        have hu_eq : u = id * N + g := by
          dsimp only [id, g]; rw [Nat.mul_comm]; exact (Nat.div_add_mod u N).symm
        have hC := (fomBigOr_inBlock_evalLen nodes hidx BV hBVc (fun p => nodeL0Const V B p.2)
          n (fomEnv1 u)).1 id hid g hg hu_eq
        have hI : ∀ i, (mkField (nodeL0Input V B)).evalLen n (fomEnv2 u i) =
            (nodeL0Input V B (nodes[id]'hid).2).evalLen n (fomUpd (fomEnv2 u i) 2 g) := fun i =>
          (fomBigOr_inBlock_evalLen nodes hidx BV hBVc (fun p => nodeL0Input V B p.2)
            n (fomEnv2 u i)).1 id hid g hg hu_eq
        rw [hC]; simp only [hI]
        cases hk : (nodes[id]'hid).2 with
        | inp t =>
            refine ⟨fun h => (by cases h), fun i₁ _ i₂ _ h1 h2 => ?_⟩
            have hg_lt : g < (B.eval n (fun _ => 0)) ^ V := by
              simpa [N, BV, fomPowTerm_eval] using hg
            have he1 := fomEvalTermRel_evalLen V B hBc n hB1 t 2 1 3 (by decide) (by decide)
              (fomUpd (fomEnv2 u i₁) 2 g) (by simp [hg_lt])
            have he2 := fomEvalTermRel_evalLen V B hBc n hB1 t 2 1 3 (by decide) (by decide)
              (fomUpd (fomEnv2 u i₂) 2 g) (by simp [hg_lt])
            dsimp only [nodeL0Input] at h1 h2; rw [he1] at h1; rw [he2] at h2
            simp only [fomUpd_same, fomUpd_ne _ (by decide : (1 : Nat) ≠ 2), fomEnv2,
              show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, decide_eq_true_eq] at h1 h2
            rw [h1, h2]
        | const _ | binAtom _ _ _ | neg _ | and _ _ | quant _ _ _ _ =>
            exact ⟨fun _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩
      · have hge : nodes.length * N ≤ u := by rw [hlen]; omega
        have hI : ∀ i, (mkField (nodeL0Input V B)).evalLen n (fomEnv2 u i) = false := fun i =>
          (fomBigOr_inBlock_evalLen nodes hidx BV hBVc (fun p => nodeL0Input V B p.2)
            n (fomEnv2 u i)).2 hge
        exact ⟨fun _ i _ => hI i, fun i₁ _ _ _ h1 => by rw [hI i₁] at h1; cases h1⟩
    posEdge := fun _ => mkField (nodePos V B)
    posEdge_free := fun _ => fomBigOr_isInputFree _ fun ψ hψ => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
      cases p.2 with
      | quant _ v b a =>
          simp [inBlock, nodePos, FOMForm.isInputFree, fomEvalTermRel_isInputFree,
            fomDigitRel_isInputFree]
      | _ => rfl
    negEdge := fun _ => mkField (nodeNeg V B)
    negEdge_free := fun _ => fomBigOr_isInputFree _ fun ψ hψ => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ; cases p.2 <;> rfl
    threshMask := fun _ => mkField (nodeTh V B S)
    threshMask_free := fun _ => fomBigOr_isInputFree _ fun ψ hψ => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hψ
      cases p.2 with
      | quant isMaj _ b _ =>
          cases isMaj <;> simp [inBlock, nodeTh, FOMForm.isInputFree, fomEvalTermRel_isInputFree]
      | _ => rfl }

private theorem compileFOMCircuit_eval (φ₀ : FOMForm) (x : Word) :
    let V := φ₀.maxVar + 1
    let B : FOMTerm := φ₀.allBoundsMax (.const 2)
    let Bv := B.eval x.length (fun _ => 0)
    let C := compileFOMCircuit φ₀
    ∀ (ψ : FOMForm) (off : Nat),
      (∃ pre suf, flattenFOM 0 φ₀ = pre ++ flattenFOM off ψ ++ suf ∧ pre.length = off) →
      ∀ (B_in : FOMTerm), B_in.isClosed = true →
      ψ.maxVar < V →
      (ψ.allBoundsMax B_in).eval x.length (fun _ => 0) ≤ Bv →
      ∀ (ℓ : Nat) (hℓ : ℓ ≤ C.depth), ψ.height ≤ ℓ →
      ∀ g < Bv ^ V, (∀ v < V, decodeEnv V Bv g v ≤ B_in.eval x.length (fun _ => 0)) →
        C.evalLayer x ℓ hℓ (off * Bv ^ V + g) = ψ.eval x (decodeEnv V Bv g) := by
  intro V B Bv C
  have hBc : B.isClosed = true := allBoundsMax_isClosed φ₀ (.const 2) rfl
  let BV : FOMTerm := fomPowTerm B V
  have hBVc : BV.isClosed = true := fomPowTerm_isClosed B hBc V
  let M := φ₀.numNodes
  let W : FOMTerm := .mul (.const M) BV
  have hWc : W.isClosed = true := by simp [W, FOMTerm.isClosed, hBVc]
  let ST : FOMTerm := .add W (.const 1)
  have hSc : ST.isClosed = true := by simp [ST, FOMTerm.isClosed, hWc]
  let nodes := flattenFOM 0 φ₀
  have hlen : nodes.length = M := flattenFOM_length φ₀ 0
  have hidx : ∀ j (hj : j < nodes.length), (nodes[j]'hj).1 = j := fun j hj => by
    simpa [Nat.zero_add] using flattenFOM_getElem_fst φ₀ 0 j hj
  have hB2 : 2 ≤ Bv := allBoundsMax_ge φ₀ x.length (.const 2)
  have hB1 : 1 ≤ Bv := by omega
  let N := Bv ^ V
  have hBVe : BV.eval x.length (fun _ => 0) = N := by dsimp only [BV, N]; rw [fomPowTerm_eval]
  have hNpos : 0 < N := Nat.pow_pos hB1
  have hBv_le_N : Bv ≤ N := Nat.le_self_pow (by omega : V ≠ 0) Bv
  let S := C.widthAt x.length
  have hS_eq : S = M * N + 1 := by
    dsimp only [S, C, compileFOMCircuit, FOMUniformLayeredTC0.widthAt, FOMTerm.eval]
    rw [fomPowTerm_eval]
  have hSTe : ∀ ρ', ST.eval x.length ρ' = S := fun ρ' => by
    rw [fomTerm_eval_closed x.length ρ' (fun _ => 0) ST hSc]
    dsimp only [ST, W, BV, FOMTerm.eval]; rw [fomPowTerm_eval, hS_eq]
  have hS_ge2 : 2 ≤ S := by
    have hM1 : 1 ≤ M := numNodes_pos φ₀
    have hMN : 1 ≤ M * N := Nat.mul_pos hM1 hNpos
    omega
  have hdec_le : ∀ g v, decodeEnv V Bv g v ≤ Bv := fun g v => by
    dsimp only [decodeEnv]; split_ifs
    · exact Nat.le_of_lt (Nat.mod_lt _ hB1)
    · exact Nat.zero_le _
  have hblock_C : ∀ id (hid : id < nodes.length) g, g < N →
      C.layer0Const.evalLen x.length (fomEnv1 (id * N + g)) =
        (nodeL0Const V B (nodes[id]'hid).2).evalLen x.length (fomUpd (fomEnv1 (id * N + g)) 2 g) :=
    fun id hid g hg => (fomBigOr_inBlock_evalLen nodes hidx BV hBVc
      (fun p => nodeL0Const V B p.2) x.length (fomEnv1 (id * N + g))).1 id hid g (hBVe ▸ hg)
      (by simp [fomEnv1, hBVe])
  have hblock_I : ∀ id (hid : id < nodes.length) g i, g < N →
      C.layer0Input.evalLen x.length (fomEnv2 (id * N + g) i) =
        (nodeL0Input V B (nodes[id]'hid).2).evalLen x.length (fomUpd (fomEnv2 (id * N + g) i) 2 g) :=
    fun id hid g i hg => (fomBigOr_inBlock_evalLen nodes hidx BV hBVc
      (fun p => nodeL0Input V B p.2) x.length (fomEnv2 (id * N + g) i)).1 id hid g (hBVe ▸ hg)
      (by simp [fomEnv2, hBVe])
  have hblock_P : ∀ (idx : Fin C.depth) id (hid : id < nodes.length) g u, g < N →
      (C.posEdge idx).evalLen x.length (fomEnv2 (id * N + g) u) =
        (nodePos V B (nodes[id]'hid).2).evalLen x.length (fomUpd (fomEnv2 (id * N + g) u) 2 g) :=
    fun _ id hid g u hg => (fomBigOr_inBlock_evalLen nodes hidx BV hBVc
      (fun p => nodePos V B p.2) x.length (fomEnv2 (id * N + g) u)).1 id hid g (hBVe ▸ hg)
      (by simp [fomEnv2, hBVe])
  have hblock_N : ∀ (idx : Fin C.depth) id (hid : id < nodes.length) g u, g < N →
      (C.negEdge idx).evalLen x.length (fomEnv2 (id * N + g) u) =
        (nodeNeg V B (nodes[id]'hid).2).evalLen x.length (fomUpd (fomEnv2 (id * N + g) u) 2 g) :=
    fun _ id hid g u hg => (fomBigOr_inBlock_evalLen nodes hidx BV hBVc
      (fun p => nodeNeg V B p.2) x.length (fomEnv2 (id * N + g) u)).1 id hid g (hBVe ▸ hg)
      (by simp [fomEnv2, hBVe])
  have hblock_T : ∀ (idx : Fin C.depth) id (hid : id < nodes.length) g t, g < N →
      (C.threshMask idx).evalLen x.length (fomEnv2 (id * N + g) t) =
        (nodeTh V B ST (nodes[id]'hid).2).evalLen x.length (fomUpd (fomEnv2 (id * N + g) t) 2 g) :=
    fun _ id hid g t hg => (fomBigOr_inBlock_evalLen nodes hidx BV hBVc
      (fun p => nodeTh V B ST p.2) x.length (fomEnv2 (id * N + g) t)).1 id hid g (hBVe ▸ hg)
      (by simp [fomEnv2, hBVe])
  have hnode_at : ∀ {ψ : FOMForm} {off : Nat} {k : NodeKind} {rest : List (Nat × NodeKind)},
      (∃ pre suf, nodes = pre ++ flattenFOM off ψ ++ suf ∧ pre.length = off) →
      flattenFOM off ψ = (off, k) :: rest →
      ∃ hoff : off < nodes.length, (nodes[off]'hoff).2 = k := by
    rintro ψ off k rest ⟨pre, suf, hnd, hpre⟩ hfl
    have heq : nodes = pre ++ ((off, k) :: (rest ++ suf)) := by
      rw [hnd, hfl, List.append_assoc, List.cons_append]
    have hoff : off < nodes.length := by rw [heq]; simp [hpre]
    refine ⟨hoff, ?_⟩
    let L := pre ++ ((off, k) :: (rest ++ suf))
    have hlen' : off < L.length := by dsimp only [L]; rwa [← heq]
    have h1 : L[off]'hlen' = (off, k) := by
      dsimp only [L]
      rw [List.getElem_append_right (by omega : pre.length ≤ off)]; simp [hpre]
    have hget : nodes[off]'hoff = (off, k) := by simpa [heq, L] using h1
    rw [hget]
  have hcopy_atomic : ∀ (id : Nat) (hid : id < nodes.length) (g : Nat) (hg : g < N),
      nodePos V B (nodes[id]'hid).2 = FOMForm.eq (.var 1) (.var 0) →
      nodeNeg V B (nodes[id]'hid).2 = .const false →
      nodeTh V B ST (nodes[id]'hid).2 = .lt (.var 1) (.add ST (.const 1)) →
      ∀ (ℓ : Nat) (hℓ : ℓ ≤ C.depth),
        C.evalLayer x ℓ hℓ (id * N + g) = C.evalLayer x 0 (Nat.zero_le _) (id * N + g) := by
    intro id hid g hg hp hn ht ℓ; induction ℓ with
    | zero => intro _; rfl
    | succ ℓ ih =>
        intro hℓ
        have hw_lt : id * N + g < S := by
          have hidM : id < M := by rwa [← hlen]
          have h1 : (id + 1) * N ≤ M * N := Nat.mul_le_mul_right N hidM
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hpc : (List.range S).countP (fun u =>
            (C.posEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (id * N + g) u) &&
              C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) =
            if C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) (id * N + g) then 1 else 0 := by
          rw [countP_range_congr S (q := fun u =>
            decide (id * N + g = u) && C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) fun u _ => by
              rw [hblock_P ⟨ℓ, hℓ⟩ id hid g u hg, hp]
              dsimp only [FOMForm.evalLen]; rw [fomForm_eval_eq]
              simp only [FOMTerm.eval, fomUpd_ne _ (by decide : (0 : Nat) ≠ 2),
                fomUpd_ne _ (by decide : (1 : Nat) ≠ 2), fomEnv2, ite_true,
                show (1 : Nat) ≠ 0 by decide, ite_false]
              rw [decide_eq_decide.mpr eq_comm],
            countP_range_eq_single S (id * N + g) hw_lt]
        have hnc : (List.range S).countP (fun u =>
            (C.negEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (id * N + g) u) &&
              C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) = 0 :=
          countP_range_eq_zero S fun u _ => by rw [hblock_N ⟨ℓ, hℓ⟩ id hid g u hg, hn]; rfl
        have hth : (List.range (2 * S + 1)).countP (fun t =>
            (C.threshMask ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (id * N + g) t)) = S + 1 := by
          rw [countP_range_congr (2 * S + 1) (q := fun t => decide (t < S + 1)) fun t _ => by
            rw [hblock_T ⟨ℓ, hℓ⟩ id hid g t hg, ht]
            simp [FOMForm.evalLen, FOMForm.eval, FOMTerm.eval, fomUpd, fomEnv2, hSTe],
            countP_range_lt_const (2 * S + 1) (S + 1) (by omega)]
        conv_lhs => unfold FOMUniformLayeredTC0.evalLayer
        dsimp only
        rw [show C.widthAt x.length = S from rfl, hpc, hnc, hth, ih (Nat.le_of_succ_le hℓ)]
        cases C.evalLayer x 0 (Nat.zero_le _) (id * N + g)
        · simp only [Bool.false_eq_true, ite_false]; exact decide_eq_false (by omega)
        · simp only [ite_true]; exact decide_eq_true (by omega)
  have hbinAtom : ∀ (isBit : Bool) (t₁ t₂ : FOMTerm) (off g : Nat), g < N →
      (nodeL0Const V B (.binAtom isBit t₁ t₂)).evalLen x.length
          (fomUpd (fomEnv1 (off * N + g)) 2 g) =
        if isBit then (t₁.eval x.length (decodeEnv V Bv g)).testBit (t₂.eval x.length (decodeEnv V Bv g))
        else decide (t₁.eval x.length (decodeEnv V Bv g) < t₂.eval x.length (decodeEnv V Bv g)) := by
    intro isBit t₁ t₂ off g hg
    have hcl1 : (FOMTerm.add (t₁.maxValTerm B) (.const 1)).isClosed = true := by
      simp [FOMTerm.isClosed, fomTerm_maxValTerm_isClosed B hBc t₁]
    have hcl2 : (FOMTerm.add (t₂.maxValTerm B) (.const 1)).isClosed = true := by
      simp [FOMTerm.isClosed, fomTerm_maxValTerm_isClosed B hBc t₂]
    have hop_ev : ∀ ρ, (if isBit then FOMForm.bit (.var 3) (.var 4) else .lt (.var 3) (.var 4)).eval
        (List.replicate x.length false) ρ =
        if isBit then (ρ 3).testBit (ρ 4) else decide (ρ 3 < ρ 4) := fun ρ => by
      cases isBit <;> rfl
    dsimp only [nodeL0Const, FOMForm.evalLen, FOMForm.eval]; simp only [List.length_replicate]
    rw [fomTerm_eval_closed x.length _ (fun _ => 0) _ hcl1]
    apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
    constructor
    · rintro ⟨a, _, hb⟩
      rw [fomTerm_eval_closed x.length _ (fun _ => 0) _ hcl2, any_range_eq_decide] at hb
      rcases hb with ⟨b, _, hrest⟩; simp only [Bool.and_eq_true] at hrest
      have h1 := fomEvalTermRel_evalLen V B hBc x.length hB1 t₁ 2 3 5 (by decide) (by decide)
        (fomUpd (fomUpd (fomUpd (fomEnv1 (off * N + g)) 2 g) 3 a) 4 b) (by simpa [fomUpd] using hg)
      have h2 := fomEvalTermRel_evalLen V B hBc x.length hB1 t₂ 2 4 5 (by decide) (by decide)
        (fomUpd (fomUpd (fomUpd (fomEnv1 (off * N + g)) 2 g) 3 a) 4 b) (by simpa [fomUpd] using hg)
      dsimp only [FOMForm.evalLen] at h1 h2; rw [h1, h2, hop_ev] at hrest
      simp only [decide_eq_true_eq, fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), fomUpd_ne _ (by decide : (3 : Nat) ≠ 4)] at hrest
      rw [← hrest.1, ← hrest.2.1]; exact hrest.2.2
    · intro hval
      let v1 := t₁.eval x.length (decodeEnv V Bv g)
      let v2 := t₂.eval x.length (decodeEnv V Bv g)
      refine ⟨v1, Nat.lt_succ_of_le (fomTerm_eval_le_maxValTerm B hBc x.length _ (hdec_le g) t₁), ?_⟩
      rw [fomTerm_eval_closed x.length _ (fun _ => 0) _ hcl2, any_range_eq_decide]
      refine ⟨v2, Nat.lt_succ_of_le (fomTerm_eval_le_maxValTerm B hBc x.length _ (hdec_le g) t₂), ?_⟩
      simp only [Bool.and_eq_true]
      have h1 := fomEvalTermRel_evalLen V B hBc x.length hB1 t₁ 2 3 5 (by decide) (by decide)
        (fomUpd (fomUpd (fomUpd (fomEnv1 (off * N + g)) 2 g) 3 v1) 4 v2) (by simpa [fomUpd] using hg)
      have h2 := fomEvalTermRel_evalLen V B hBc x.length hB1 t₂ 2 4 5 (by decide) (by decide)
        (fomUpd (fomUpd (fomUpd (fomEnv1 (off * N + g)) 2 g) 3 v1) 4 v2) (by simpa [fomUpd] using hg)
      dsimp only [FOMForm.evalLen] at h1 h2; rw [h1, h2, hop_ev]
      simp only [decide_eq_true_eq, fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), fomUpd_ne _ (by decide : (3 : Nat) ≠ 4)]
      exact ⟨rfl, rfl, hval⟩
  have hquant_core : ∀ (isMaj : Bool) (v : Nat) (b : FOMTerm) (φ : FOMForm) (off : Nat)
      (hoff : off < nodes.length) (hk : (nodes[off]'hoff).2 = .quant isMaj v b (off + 1))
      (hsub_c : ∃ pre' suf', nodes = pre' ++ flattenFOM (off + 1) φ ++ suf' ∧ pre'.length = off + 1)
      (ha_ltM : off + 1 < M) (B_in : FOMTerm) (hBic : B_in.isClosed = true)
      (hv : v < V) (hmvφ : φ.maxVar < V)
      (hbd : (φ.allBoundsMax (.add B_in (.add (b.maxValTerm B_in) (.const 1)))).eval x.length
        (fun _ => 0) ≤ Bv)
      (ℓ : Nat) (hℓ : ℓ + 1 ≤ C.depth) (hht : φ.height ≤ ℓ) (g : Nat) (hg : g < N)
      (hdec : ∀ w < V, decodeEnv V Bv g w ≤ B_in.eval x.length (fun _ => 0))
      (ih : ∀ (off' : Nat),
        (∃ pre' suf', nodes = pre' ++ flattenFOM off' φ ++ suf' ∧ pre'.length = off') →
        ∀ (B_in' : FOMTerm), B_in'.isClosed = true → φ.maxVar < V →
        (φ.allBoundsMax B_in').eval x.length (fun _ => 0) ≤ Bv →
        ∀ (ℓ' : Nat) (hℓ' : ℓ' ≤ C.depth), φ.height ≤ ℓ' →
        ∀ g' < Bv ^ V, (∀ w < V, decodeEnv V Bv g' w ≤ B_in'.eval x.length (fun _ => 0)) →
          C.evalLayer x ℓ' hℓ' (off' * Bv ^ V + g') = φ.eval x (decodeEnv V Bv g')),
      let m := b.eval x.length (decodeEnv V Bv g)
      m < Bv ∧
      (List.range S).countP (fun u =>
        (C.posEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
          C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) =
        (List.range m).countP (fun k => φ.eval x (fomUpd (decodeEnv V Bv g) v k)) ∧
      (List.range S).countP (fun u =>
        (C.negEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
          C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) = 0 := by
    intro isMaj v b φ off hoff hk hsub_c ha_ltM B_in hBic hv hmvφ hbd ℓ hℓ hht g hg hdec ih
    let a := off + 1
    have ha1_le : (a + 1) * N ≤ S := by
      have h1 : (a + 1) * N ≤ M * N := Nat.mul_le_mul_right N ha_ltM; omega
    let B_next : FOMTerm := .add B_in (.add (b.maxValTerm B_in) (.const 1))
    have hBnc : B_next.isClosed = true := by
      simp [B_next, FOMTerm.isClosed, hBic, fomTerm_maxValTerm_isClosed B_in hBic b]
    have hBnext_le : B_next.eval x.length (fun _ => 0) ≤ Bv :=
      le_trans (allBoundsMax_ge φ x.length B_next) hbd
    let m := b.eval x.length (decodeEnv V Bv g)
    have hm_lt : m < Bv := by
      have h1 : m ≤ (b.maxValTerm B_in).eval x.length (fun _ => 0) :=
        fomTerm_eval_le_maxValTerm B_in hBic x.length _ (fun u => by
          by_cases hu : u < V; exact hdec u hu; simp [decodeEnv, hu]) b
      dsimp only [B_next, FOMTerm.eval] at hBnext_le; omega
    have hpos_pt : ∀ u, (C.posEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) =
        decide (∃ k < m, u = a * N + replaceDigitNat Bv v g k) := fun u => by
      rw [hblock_P ⟨ℓ, hℓ⟩ off hoff g u hg, hk]
      dsimp only [nodePos, FOMForm.evalLen, FOMForm.eval]
      simp only [List.length_replicate, fomForm_eval_eq]
      rw [fomTerm_eval_closed x.length _ (fun _ => 0) B hBc]
      apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m', _, hm_eq, k, hk_lt, old, _, hold, heq⟩
        have hr1 := fomEvalTermRel_evalLen V B hBc x.length hB1 b 2 3 6 (by decide) (by decide)
          (fomUpd (fomUpd (fomEnv2 (off * N + g) u) 2 g) 3 m') (by simpa [fomUpd] using hg)
        dsimp only [FOMForm.evalLen] at hr1; rw [hr1] at hm_eq
        simp only [fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3), decide_eq_true_eq] at hm_eq
        subst hm_eq; simp only [FOMTerm.eval, fomUpd_same] at hk_lt
        have hr2 := fomDigitRel_evalLen V B hBc v 2 5 6 (by decide) (by decide) x.length
          (fomUpd (fomUpd (fomUpd (fomUpd (fomEnv2 (off * N + g) u) 2 g) 3 m) 4 k) 5 old)
          hB1 (by simpa [fomUpd] using hg)
        dsimp only [FOMForm.evalLen] at hr2; rw [hr2] at hold
        simp only [fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
          fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 5),
          decide_eq_true_eq, decodeEnv, hv] at hold
        simp only [FOMTerm.eval, fomPowTerm_eval,
          fomTerm_eval_closed x.length _ (fun _ => 0) B hBc, fomUpd_same,
          fomUpd_ne _ (by decide : (1 : Nat) ≠ 2), fomUpd_ne _ (by decide : (1 : Nat) ≠ 3),
          fomUpd_ne _ (by decide : (1 : Nat) ≠ 4), fomUpd_ne _ (by decide : (1 : Nat) ≠ 5),
          fomUpd_ne _ (by decide : (2 : Nat) ≠ 3), fomUpd_ne _ (by decide : (2 : Nat) ≠ 4),
          fomUpd_ne _ (by decide : (2 : Nat) ≠ 5), fomUpd_ne _ (by decide : (4 : Nat) ≠ 5),
          fomEnv2, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true] at heq
        have hdm := digit_mul_le Bv v g
        have hold' : old = (g / Bv ^ v) % Bv := by simpa [Bv] using hold
        exact ⟨k, hk_lt, by
          dsimp only [replaceDigitNat, N, Bv, a] at hdm heq hold' ⊢; rw [← hold'] at hdm ⊢; omega⟩
      · rintro ⟨k, hk_lt, rfl⟩
        refine ⟨m, hm_lt, ?_, k, by simp [FOMTerm.eval, fomUpd_same, hk_lt], (g / Bv ^ v) % Bv,
          by rw [fomTerm_eval_closed x.length _ (fun _ => 0) B hBc]; exact Nat.mod_lt _ hB1, ?_, ?_⟩
        · have hr1 := fomEvalTermRel_evalLen V B hBc x.length hB1 b 2 3 6 (by decide) (by decide)
            (fomUpd (fomUpd (fomEnv2 (off * N + g) (a * N + replaceDigitNat Bv v g k)) 2 g) 3 m)
            (by simpa [fomUpd] using hg)
          dsimp only [FOMForm.evalLen] at hr1; rw [hr1]
          simp only [fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3)]; exact decide_eq_true rfl
        · have hr2 := fomDigitRel_evalLen V B hBc v 2 5 6 (by decide) (by decide) x.length
            (fomUpd (fomUpd (fomUpd (fomUpd (fomEnv2 (off * N + g)
              (a * N + replaceDigitNat Bv v g k)) 2 g) 3 m) 4 k) 5 ((g / Bv ^ v) % Bv))
            hB1 (by simpa [fomUpd] using hg)
          dsimp only [FOMForm.evalLen] at hr2; rw [hr2]; simp [fomUpd, decodeEnv, hv]; rfl
        · simp only [FOMTerm.eval, fomPowTerm_eval,
            fomTerm_eval_closed x.length _ (fun _ => 0) B hBc, fomUpd_same,
            fomUpd_ne _ (by decide : (1 : Nat) ≠ 2), fomUpd_ne _ (by decide : (1 : Nat) ≠ 3),
            fomUpd_ne _ (by decide : (1 : Nat) ≠ 4), fomUpd_ne _ (by decide : (1 : Nat) ≠ 5),
            fomUpd_ne _ (by decide : (2 : Nat) ≠ 3), fomUpd_ne _ (by decide : (2 : Nat) ≠ 4),
            fomUpd_ne _ (by decide : (2 : Nat) ≠ 5), fomUpd_ne _ (by decide : (4 : Nat) ≠ 5),
            fomEnv2, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
          have hdm := digit_mul_le Bv v g; dsimp only [replaceDigitNat, N, Bv, a] at *; omega
    refine ⟨hm_lt, ?_, countP_range_eq_zero S fun u _ => by rw [hblock_N ⟨ℓ, hℓ⟩ off hoff g u hg, hk]; rfl⟩
    rw [countP_range_congr S fun u _ => by rw [hpos_pt u],
      countP_range_replaceDigit_off hB1 hv hg ha1_le (Nat.le_of_lt hm_lt)]
    apply countP_range_congr; intro k hk_lt
    have hkB : k < Bv := lt_of_lt_of_le hk_lt (Nat.le_of_lt hm_lt)
    have hdec' : ∀ w < V, decodeEnv V Bv (replaceDigitNat Bv v g k) w ≤
        B_next.eval x.length (fun _ => 0) := fun w hw => by
      rw [decodeEnv_replaceDigitNat hB1 hv hkB]
      by_cases hwv : w = v
      · subst hwv; rw [fomUpd_same]
        have h1 : m ≤ (b.maxValTerm B_in).eval x.length (fun _ => 0) :=
          fomTerm_eval_le_maxValTerm B_in hBic x.length _ (fun u => by
            by_cases hu : u < V; exact hdec u hu; simp [decodeEnv, hu]) b
        dsimp only [B_next, FOMTerm.eval]; omega
      · rw [fomUpd_ne _ hwv]; have := hdec w hw; dsimp only [B_next, FOMTerm.eval]; omega
    rw [ih a hsub_c B_next hBnc hmvφ hbd ℓ (Nat.le_of_succ_le hℓ) hht (replaceDigitNat Bv v g k)
      (replaceDigitNat_lt hB1 hv hg hkB) hdec', decodeEnv_replaceDigitNat hB1 hv hkB]
  intro ψ; induction ψ with
  | const b =>
      intro off hsub _ _ _ _ ℓ hℓ _ g hg _
      obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
      rw [hcopy_atomic off hoff g hg (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl) ℓ hℓ]
      dsimp only [FOMUniformLayeredTC0.evalLayer]; rw [hblock_C off hoff g hg, hk]
      have h0 : (List.range x.length).any (fun i =>
          C.layer0Input.evalLen x.length (fomEnv2 (off * N + g) i) && lookup x i) = false := by
        rw [List.any_eq_false]; intro i _; rw [hblock_I off hoff g i hg, hk]
        simp [nodeL0Input, FOMForm.evalLen, FOMForm.eval]
      rw [h0, Bool.or_false]; rfl
  | lt t₁ t₂ | bit t₁ t₂ =>
      intro off hsub _ _ _ _ ℓ hℓ _ g hg _
      obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
      rw [hcopy_atomic off hoff g hg (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl) ℓ hℓ]
      dsimp only [FOMUniformLayeredTC0.evalLayer]; rw [hblock_C off hoff g hg, hk]
      have h0 : (List.range x.length).any (fun i =>
          C.layer0Input.evalLen x.length (fomEnv2 (off * N + g) i) && lookup x i) = false := by
        rw [List.any_eq_false]; intro i _; rw [hblock_I off hoff g i hg, hk]
        simp [nodeL0Input, FOMForm.evalLen, FOMForm.eval]
      rw [h0, Bool.or_false, hbinAtom _ t₁ t₂ off g hg]; rfl
  | inp t =>
      intro off hsub _ _ _ _ ℓ hℓ _ g hg _
      obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
      rw [hcopy_atomic off hoff g hg (by rw [hk]; rfl) (by rw [hk]; rfl) (by rw [hk]; rfl) ℓ hℓ]
      dsimp only [FOMUniformLayeredTC0.evalLayer, FOMForm.eval]
      rw [hblock_C off hoff g hg, hk]; change (false || _) = _; rw [Bool.false_or]
      apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
      have hcon : ∀ i, C.layer0Input.evalLen x.length (fomEnv2 (off * N + g) i) =
          decide (i = t.eval x.length (decodeEnv V Bv g)) := fun i => by
        rw [hblock_I off hoff g i hg, hk]
        have hr := fomEvalTermRel_evalLen V B hBc x.length hB1 t 2 1 3 (by decide) (by decide)
          (fomUpd (fomEnv2 (off * N + g) i) 2 g) (by simpa [fomUpd] using hg)
        simpa [nodeL0Input, fomUpd, fomEnv2] using hr
      simp only [hcon, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, _, rfl, hlu⟩; exact hlu
      · intro hlu
        have hlt : t.eval x.length (decodeEnv V Bv g) < x.length := by
          by_contra hge; dsimp only [lookup] at hlu
          rw [List.getElem?_eq_none (by omega)] at hlu; cases hlu
        exact ⟨_, hlt, rfl, hlu⟩
  | neg φ ih =>
      intro off hsub B_in hBic hmv hbd ℓ hℓ hht g hg hdec
      cases ℓ with
      | zero => dsimp only [FOMForm.height] at hht; omega
      | succ ℓ =>
          obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
          rcases hsub with ⟨pre, suf, hnd, hpre⟩
          have hsub_c : ∃ pre' suf', nodes = pre' ++ flattenFOM (off + 1) φ ++ suf' ∧
              pre'.length = off + 1 :=
            ⟨pre ++ [(off, .neg (off + 1))], suf,
              by simpa [flattenFOM, List.append_assoc] using hnd, by simp [hpre]⟩
          have ha_lt : (off + 1) * N + g < S := by
            have h1 : off + 1 < M := by
              have hl := congrArg List.length hnd
              simp only [List.length_append, flattenFOM_length, hpre, FOMForm.numNodes] at hl
              have := numNodes_pos φ; omega
            have h2 : (off + 1 + 1) * N ≤ M * N := Nat.mul_le_mul_right N h1
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          dsimp only [FOMUniformLayeredTC0.evalLayer, FOMForm.eval]
          have hpc : (List.range S).countP (fun u =>
              (C.posEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
                C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) = 0 :=
            countP_range_eq_zero S fun u _ => by rw [hblock_P ⟨ℓ, hℓ⟩ off hoff g u hg, hk]; rfl
          have hnc : (List.range S).countP (fun u =>
              (C.negEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
                C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) =
              if φ.eval x (decodeEnv V Bv g) then 1 else 0 := by
            rw [countP_range_congr S (q := fun u =>
              decide ((off + 1) * N + g = u) && C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) fun u _ => by
                rw [hblock_N ⟨ℓ, hℓ⟩ off hoff g u hg, hk]
                dsimp only [nodeNeg, FOMForm.evalLen]; rw [fomForm_eval_eq]
                simp only [List.length_replicate, FOMTerm.eval, fomUpd_same,
                  fomUpd_ne _ (by decide : (1 : Nat) ≠ 2), fomEnv2,
                  show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, fomPowTerm_eval,
                  fomTerm_eval_closed x.length _ (fun _ => 0) B hBc]
                rw [show Bv ^ V = N from rfl, decide_eq_decide.mpr eq_comm],
              countP_range_eq_single S ((off + 1) * N + g) ha_lt,
              ih (off + 1) hsub_c B_in hBic hmv hbd ℓ (Nat.le_of_succ_le hℓ)
                (by dsimp [FOMForm.height] at hht; omega) g hg hdec]
          have hth : (List.range (2 * S + 1)).countP (fun t =>
              (C.threshMask ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) t)) = S := by
            rw [countP_range_congr (2 * S + 1) (q := fun t => decide (t < S)) fun t _ => by
              rw [hblock_T ⟨ℓ, hℓ⟩ off hoff g t hg, hk]
              simp [nodeTh, FOMForm.evalLen, FOMForm.eval, FOMTerm.eval, fomUpd, fomEnv2, hSTe],
              countP_range_lt_const (2 * S + 1) S (by omega)]
          rw [show C.widthAt x.length = S from rfl, hpc, hnc, hth]
          cases φ.eval x (decodeEnv V Bv g) <;> simp
  | and φ ψ ih1 ih2 =>
      intro off hsub B_in hBic hmv hbd ℓ hℓ hht g hg hdec
      cases ℓ with
      | zero => dsimp only [FOMForm.height] at hht; omega
      | succ ℓ =>
          obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
          rcases hsub with ⟨pre, suf, hnd, hpre⟩
          let a := off + 1; let b := off + 1 + φ.numNodes
          have hsub1 : ∃ pre' suf', nodes = pre' ++ flattenFOM a φ ++ suf' ∧ pre'.length = a :=
            ⟨pre ++ [(off, (nodes[off]'hoff).2)], flattenFOM b ψ ++ suf, by
              rw [hk]; simpa [flattenFOM, a, b, List.append_assoc] using hnd, by simp [hpre, a]⟩
          have hsub2 : ∃ pre' suf', nodes = pre' ++ flattenFOM b ψ ++ suf' ∧ pre'.length = b :=
            ⟨pre ++ [(off, (nodes[off]'hoff).2)] ++ flattenFOM a φ, suf, by
              rw [hk]; simpa [flattenFOM, a, b, List.append_assoc] using hnd,
              by simp [hpre, flattenFOM_length, a, b]; omega⟩
          have hab_lt : a < b := by have := numNodes_pos φ; dsimp [a, b]; omega
          have hb_ltM : b < M := by
            have hl := congrArg List.length hnd
            simp only [List.length_append, flattenFOM_length, hpre, FOMForm.numNodes] at hl
            have := numNodes_pos ψ; dsimp [b]; omega
          have hwa_lt : a * N + g < S := by
            have h1 : (a + 1) * N ≤ M * N := Nat.mul_le_mul_right N (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hwb_lt : b * N + g < S := by
            have h1 : (b + 1) * N ≤ M * N := Nat.mul_le_mul_right N hb_ltM
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hne_w : a * N + g ≠ b * N + g := by
            have h1 : (a + 1) * N ≤ b * N := Nat.mul_le_mul_right N hab_lt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hv1 := ih1 a hsub1 B_in hBic (by dsimp [FOMForm.maxVar] at hmv; omega)
            (by dsimp [FOMForm.allBoundsMax, FOMTerm.eval] at hbd; omega) ℓ (Nat.le_of_succ_le hℓ)
            (by dsimp [FOMForm.height] at hht; omega) g hg hdec
          have hv2 := ih2 b hsub2 B_in hBic (by dsimp [FOMForm.maxVar] at hmv; omega)
            (by dsimp [FOMForm.allBoundsMax, FOMTerm.eval] at hbd; omega) ℓ (Nat.le_of_succ_le hℓ)
            (by dsimp [FOMForm.height] at hht; omega) g hg hdec
          have hadd : ∀ (l : List Nat) (f₁ f₂ : Nat → Bool),
              (∀ u ∈ l, !(f₁ u && f₂ u) = true) →
              l.countP (fun u => f₁ u || f₂ u) = l.countP f₁ + l.countP f₂ := by
            intro l f₁ f₂ hd; induction l with
            | nil => rfl
            | cons z zs ihs =>
                simp only [List.countP_cons]
                have hz := hd z List.mem_cons_self
                have hzs := ihs fun y hy => hd y (List.mem_cons_of_mem _ hy)
                rw [hzs]; cases hf1 : f₁ z <;> cases hf2 : f₂ z <;> simp [hf1, hf2] at hz ⊢
                · exact Nat.add_assoc _ _ _
                · rw [Nat.add_right_comm]
          dsimp only [FOMUniformLayeredTC0.evalLayer, FOMForm.eval]
          have hpc : (List.range S).countP (fun u =>
              (C.posEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
                C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) =
              (if φ.eval x (decodeEnv V Bv g) then 1 else 0) +
              (if ψ.eval x (decodeEnv V Bv g) then 1 else 0) := by
            have hcon := countP_range_congr S (p := fun u =>
              (C.posEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
                C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u)
              (q := fun u =>
                (decide (a * N + g = u) && C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) ||
                (decide (b * N + g = u) && C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u)) fun u _ => by
              rw [hblock_P ⟨ℓ, hℓ⟩ off hoff g u hg, hk]
              dsimp only [nodePos, FOMForm.evalLen]; rw [fomForm_eval_or, fomForm_eval_eq, fomForm_eval_eq]
              simp only [List.length_replicate, FOMTerm.eval, fomUpd_same,
                fomUpd_ne _ (by decide : (1 : Nat) ≠ 2), fomEnv2,
                show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, fomPowTerm_eval,
                fomTerm_eval_closed x.length _ (fun _ => 0) B hBc]
              rw [show Bv ^ V = N from rfl,
                decide_eq_decide.mpr (eq_comm (a := u) (b := a * N + g)),
                decide_eq_decide.mpr (eq_comm (a := u) (b := b * N + g))]
              cases decide (a * N + g = u) <;> cases decide (b * N + g = u) <;>
                cases C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u <;> rfl
            rw [hcon, hadd _ _ _ (fun u _ => by
              by_cases h1 : a * N + g = u
              · subst h1; simp [show b ≠ a by omega, show N ≠ 0 by omega]
              · simp [h1]),
              countP_range_eq_single S (a * N + g) hwa_lt,
              countP_range_eq_single S (b * N + g) hwb_lt, hv1, hv2]
          have hnc : (List.range S).countP (fun u =>
              (C.negEdge ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) u) &&
                C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u) = 0 :=
            countP_range_eq_zero S fun u _ => by rw [hblock_N ⟨ℓ, hℓ⟩ off hoff g u hg, hk]; rfl
          have hth : (List.range (2 * S + 1)).countP (fun t =>
              (C.threshMask ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) t)) = S + 2 := by
            rw [countP_range_congr (2 * S + 1) (q := fun t => decide (t < S + 2)) fun t _ => by
              rw [hblock_T ⟨ℓ, hℓ⟩ off hoff g t hg, hk]
              simp [nodeTh, FOMForm.evalLen, FOMForm.eval, FOMTerm.eval, fomUpd, fomEnv2, hSTe],
              countP_range_lt_const (2 * S + 1) (S + 2) (by omega)]
          rw [show C.widthAt x.length = S from rfl, hpc, hnc, hth]
          cases φ.eval x (decodeEnv V Bv g) <;> cases ψ.eval x (decodeEnv V Bv g)
          · simp only [Bool.false_eq_true, ite_false]; exact decide_eq_false (by omega)
          · simp only [Bool.false_eq_true, ite_false, ite_true]; exact decide_eq_false (by omega)
          · simp only [Bool.false_eq_true, ite_false, ite_true]; exact decide_eq_false (by omega)
          · simp only [ite_true]; exact decide_eq_true (by omega)
  | bEx v b φ ih =>
      intro off hsub B_in hBic hmv hbd ℓ hℓ hht g hg hdec
      cases ℓ with
      | zero => dsimp only [FOMForm.height] at hht; omega
      | succ ℓ =>
          obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
          rcases hsub with ⟨pre, suf, hnd, hpre⟩
          have hsub_c : ∃ pre' suf', nodes = pre' ++ flattenFOM (off + 1) φ ++ suf' ∧
              pre'.length = off + 1 :=
            ⟨pre ++ [(off, (nodes[off]'hoff).2)], suf, by
              rw [hk]; simpa [flattenFOM, List.append_assoc] using hnd, by simp [hpre]⟩
          have ha_ltM : off + 1 < M := by
            have hl := congrArg List.length hnd
            simp only [List.length_append, flattenFOM_length, hpre, FOMForm.numNodes] at hl
            have := numNodes_pos φ; omega
          obtain ⟨_, hpc, hnc⟩ := hquant_core false v b φ off hoff hk hsub_c ha_ltM B_in hBic
            (by dsimp [FOMForm.maxVar] at hmv; omega) (by dsimp [FOMForm.maxVar] at hmv; omega)
            hbd ℓ hℓ (by dsimp [FOMForm.height] at hht; omega) g hg hdec ih
          have hth : (List.range (2 * S + 1)).countP (fun t =>
              (C.threshMask ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) t)) = S + 1 := by
            rw [countP_range_congr (2 * S + 1) (q := fun t => decide (t < S + 1)) fun t _ => by
              rw [hblock_T ⟨ℓ, hℓ⟩ off hoff g t hg, hk]
              simp [nodeTh, FOMForm.evalLen, FOMForm.eval, FOMTerm.eval, fomUpd, fomEnv2, hSTe],
              countP_range_lt_const (2 * S + 1) (S + 1) (by omega)]
          dsimp only [FOMUniformLayeredTC0.evalLayer, FOMForm.eval]
          rw [show C.widthAt x.length = S from rfl, hpc, hnc, hth]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, any_range_eq_decide]
          constructor
          · intro hge
            have hpos : 0 < (List.range (b.eval x.length (decodeEnv V Bv g))).countP
                (fun k => φ.eval x (fomUpd (decodeEnv V Bv g) v k)) := by omega
            obtain ⟨k, hk_m, hfk⟩ := List.countP_pos_iff.mp hpos
            exact ⟨k, List.mem_range.mp hk_m, hfk⟩
          · rintro ⟨k, hk_lt, hfk⟩
            have hpos : 0 < (List.range (b.eval x.length (decodeEnv V Bv g))).countP
                (fun k => φ.eval x (fomUpd (decodeEnv V Bv g) v k)) :=
              List.countP_pos_iff.mpr ⟨k, List.mem_range.mpr hk_lt, hfk⟩
            omega
  | maj v b φ ih =>
      intro off hsub B_in hBic hmv hbd ℓ hℓ hht g hg hdec
      cases ℓ with
      | zero => dsimp only [FOMForm.height] at hht; omega
      | succ ℓ =>
          obtain ⟨hoff, hk⟩ := hnode_at hsub rfl
          rcases hsub with ⟨pre, suf, hnd, hpre⟩
          have hsub_c : ∃ pre' suf', nodes = pre' ++ flattenFOM (off + 1) φ ++ suf' ∧
              pre'.length = off + 1 :=
            ⟨pre ++ [(off, (nodes[off]'hoff).2)], suf, by
              rw [hk]; simpa [flattenFOM, List.append_assoc] using hnd, by simp [hpre]⟩
          have ha_ltM : off + 1 < M := by
            have hl := congrArg List.length hnd
            simp only [List.length_append, flattenFOM_length, hpre, FOMForm.numNodes] at hl
            have := numNodes_pos φ; omega
          let m := b.eval x.length (decodeEnv V Bv g)
          obtain ⟨hm_lt, hpc, hnc⟩ := hquant_core true v b φ off hoff hk hsub_c ha_ltM B_in hBic
            (by dsimp [FOMForm.maxVar] at hmv; omega) (by dsimp [FOMForm.maxVar] at hmv; omega)
            hbd ℓ hℓ (by dsimp [FOMForm.height] at hht; omega) g hg hdec ih
          have hm_le_S : m ≤ S := by
            have hN_le : N ≤ M * N := Nat.le_mul_of_pos_left N (numNodes_pos φ₀); omega
          have hth : (List.range (2 * S + 1)).countP (fun t =>
              (C.threshMask ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) t)) =
              S + (m + 1) / 2 := by
            have hcon : ∀ t, (C.threshMask ⟨ℓ, hℓ⟩).evalLen x.length (fomEnv2 (off * N + g) t) =
                (decide (t < S) ||
                  (decide (S ≤ t ∧ t < S + (S + 1)) && decide (2 * (t - S) < m))) := fun t => by
              rw [hblock_T ⟨ℓ, hℓ⟩ off hoff g t hg, hk]
              dsimp only [nodeTh, FOMForm.evalLen]; rw [fomForm_eval_or]
              dsimp only [FOMForm.eval]; simp only [List.length_replicate]
              rw [fomTerm_eval_closed x.length _ (fun _ => 0) B hBc]
              simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (1 : Nat) ≠ 2),
                fomEnv2, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, hSTe]
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, any_range_eq_decide,
                Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro (ht | ⟨m', _, hm_eq, r, hr_lt, heqr, h2r⟩)
                · exact Or.inl ht
                · have hr1 := fomEvalTermRel_evalLen V B hBc x.length hB1 b 2 3 5 (by decide)
                    (by decide) (fomUpd (fomUpd (fomEnv2 (off * N + g) t) 2 g) 3 m')
                    (by simpa [fomUpd] using hg)
                  dsimp only [FOMForm.evalLen] at hr1; rw [hr1] at hm_eq
                  simp only [fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
                    decide_eq_true_eq] at hm_eq
                  subst hm_eq
                  rw [fomForm_eval_eq] at heqr
                  simp only [List.length_replicate, FOMTerm.eval, fomUpd_same,
                    fomUpd_ne _ (by decide : (1 : Nat) ≠ 2),
                    fomUpd_ne _ (by decide : (1 : Nat) ≠ 3),
                    fomUpd_ne _ (by decide : (1 : Nat) ≠ 4),
                    fomUpd_ne _ (by decide : (3 : Nat) ≠ 4), fomEnv2,
                    show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, hSTe,
                    decide_eq_true_eq] at hr_lt heqr h2r
                  exact Or.inr ⟨⟨by omega, by omega⟩, by dsimp only [m, Bv] at h2r ⊢; omega⟩
              · rintro (ht | ⟨h1, h2⟩)
                · exact Or.inl ht
                · refine Or.inr ⟨m, hm_lt, ?_, t - S, by omega, ?_, ?_⟩
                  · have hr1 := fomEvalTermRel_evalLen V B hBc x.length hB1 b 2 3 5 (by decide)
                      (by decide) (fomUpd (fomUpd (fomEnv2 (off * N + g) t) 2 g) 3 m)
                      (by simpa [fomUpd] using hg)
                    dsimp only [FOMForm.evalLen] at hr1; rw [hr1]
                    simp only [fomUpd_same, fomUpd_ne _ (by decide : (2 : Nat) ≠ 3)]
                    exact decide_eq_true rfl
                  · rw [fomForm_eval_eq]
                    simp only [List.length_replicate, FOMTerm.eval, fomUpd_same,
                      fomUpd_ne _ (by decide : (1 : Nat) ≠ 2),
                      fomUpd_ne _ (by decide : (1 : Nat) ≠ 3),
                      fomUpd_ne _ (by decide : (1 : Nat) ≠ 4), fomEnv2,
                      show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, hSTe,
                      decide_eq_true_eq]; omega
                  · simp only [fomUpd_same,
                      fomUpd_ne _ (by decide : (3 : Nat) ≠ 4)]; exact h2
            have hsp : 2 * S + 1 = S + (S + 1) := by omega
            rw [countP_range_congr _ fun t _ => hcon t, hsp, countP_range_split]
            have hc1 : (List.range S).countP (fun t =>
                decide (t < S) || (decide (S ≤ t ∧ t < S + (S + 1)) && decide (2 * (t - S) < m))) = S :=
              countP_range_eq_self S fun t ht => by simp [ht]
            have hc2 : (List.range (S + 1)).countP (fun r =>
                decide (S + r < S) || (decide (S ≤ S + r ∧ S + r < S + (S + 1)) &&
                  decide (2 * (S + r - S) < m))) = (m + 1) / 2 := by
              rw [countP_range_congr (S + 1) (q := fun r => decide (2 * r < m)) fun r hr => by
                simp [show ¬ (S + r < S) by omega, show S ≤ S + r ∧ S + r < S + (S + 1) by omega],
                countP_range_two_mul_lt (S + 1) m (by omega)]
            rw [hc1, hc2]
          dsimp only [FOMUniformLayeredTC0.evalLayer, FOMForm.eval]
          rw [show C.widthAt x.length = S from rfl, hpc, hnc, hth]
          apply decide_eq_decide.mpr; dsimp only [m]; omega

/-- **Direction `InFOM ⊆ FOMUniformTC0`:** every `FOM` sentence compiles into an equivalent
constant-depth unit-weight `FOMUniformLayeredTC0` circuit family. -/
theorem inFOM_implies_fomUniformTC0 {L : Word → Bool} (h : InFOM L) : FOMUniformTC0 L := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨compileFOMCircuit φ, fun x => ?_⟩
  have hB1 : 1 ≤ (φ.allBoundsMax (.const 2)).eval x.length (fun _ => 0) :=
    le_trans (by decide : 1 ≤ 2) (allBoundsMax_ge φ x.length (.const 2))
  have hdec0 : decodeEnv (φ.maxVar + 1) ((φ.allBoundsMax (.const 2)).eval x.length (fun _ => 0)) 0 =
      fun _ => 0 := by funext v; simp [decodeEnv]
  have hev := compileFOMCircuit_eval φ x φ 0 ⟨[], [], by simp, rfl⟩ (.const 2) rfl
    (Nat.lt_succ_self _) (Nat.le_refl _) (compileFOMCircuit φ).depth (Nat.le_refl _)
    (Nat.le_refl _) 0 (Nat.pow_pos hB1) (fun v _ => by simp [decodeEnv])
  rw [Nat.zero_mul, Nat.zero_add, hdec0, hφ x] at hev
  exact hev

/-- **Barrington–Immerman–Straubing / Hesse–Allender–Barrington (`FOM = Uniform TC⁰`):**
A Boolean language `L` is definable in first-order logic with majority quantifiers and `BIT`
(`InFOM L`) if and only if it is computed by an `FOM`-uniform constant-depth unit-weight threshold
circuit family (`FOMUniformTC0 L`). -/
theorem fom_eq_uniform_tc0 (L : Word → Bool) : InFOM L ↔ FOMUniformTC0 L :=
  ⟨inFOM_implies_fomUniformTC0, fomUniformTC0_implies_inFOM⟩

/-! ### 1.3: Explicit Compilation `FOMUniformTC0 L → InTC0 L` -/

private def layeredToTC0Gates (C : FOMUniformLayeredTC0) (n : Nat) :
    (ℓ : Nat) → ℓ ≤ C.depth → List TC0GateOp
  | 0, _ =>
      (List.range (C.widthAt n)).map fun u =>
        if C.layer0Const.evalLen n (fomEnv1 u) then .const true
        else match (List.range n).find? (fun i => C.layer0Input.evalLen n (fomEnv2 u i)) with
          | some i => .input i
          | none => .const false
  | ℓ + 1, hℓ =>
      let S := C.widthAt n
      let pre := layeredToTC0Gates C n ℓ (Nat.le_of_succ_le hℓ)
      let idx : Fin C.depth := ⟨ℓ, hℓ⟩
      let newGates : List TC0GateOp := (List.range S).map fun g =>
        let posW := ((List.range S).filter fun u =>
          (C.posEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)
        let negW := ((List.range S).filter fun u =>
          (C.negEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)
        let thShift := (List.range (2 * S + 1)).countP fun t =>
          (C.threshMask idx).evalLen n (fomEnv2 g t)
        .ltf (posW ++ negW)
          (List.replicate posW.length (1 : Int) ++ List.replicate negW.length (-1 : Int))
          ((thShift : Int) - (S : Int))
      pre ++ newGates

/-- Compiles a `FOMUniformLayeredTC0` circuit at input length `n` into a well-formed `TC0Circuit`
of depth `≤ C.depth`, unit weights (`|w| ≤ 1`), and `(C.depth + 1) * C.widthAt n` gates. -/
def layeredToTC0Circuit (C : FOMUniformLayeredTC0) (n : Nat) : TC0Circuit :=
  { varCount := n
    gates := layeredToTC0Gates C n C.depth (Nat.le_refl _)
    output := C.depth * C.widthAt n }

private theorem find?_some_prop {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.find?] at h
      cases hpx : p x with
      | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self, hpx⟩
      | false =>
          rw [hpx] at h; obtain ⟨hmem, hpa⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hmem, hpa⟩

private theorem ltfWireSum_append_m3 (vals : Word) (ws₁ ws₂ : List Nat) (wts₁ wts₂ : List Int)
    (hlen : ws₁.length = wts₁.length) :
    ltfWireSum vals (ws₁ ++ ws₂) (wts₁ ++ wts₂) =
      ltfWireSum vals ws₁ wts₁ + ltfWireSum vals ws₂ wts₂ := by
  dsimp only [ltfWireSum]; rw [List.zip_append hlen]
  induction (ws₁.zip wts₁) with
  | nil => simp [intSum]
  | cons p ps ih => rw [List.cons_append, intSum_cons, intSum_cons, ih, Int.add_assoc]

/-- Unit-weight `+1` `ltfWireSum` equals the integer count of `true` wires. -/
theorem ltfWireSum_pos_ones (vals : Word) (ws : List Nat) :
    ltfWireSum vals ws (List.replicate ws.length (1 : Int)) =
      ((ws.countP (lookup vals) : Nat) : Int) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      dsimp only [ltfWireSum] at ih ⊢
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, ih,
        List.countP_cons]
      cases lookup vals w with
      | false => simp
      | true => simp; omega

private theorem ltfWireSum_neg_ones (vals : Word) (ws : List Nat) :
    ltfWireSum vals ws (List.replicate ws.length (-1 : Int)) =
      -((ws.countP (lookup vals) : Nat) : Int) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      dsimp only [ltfWireSum] at ih ⊢
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, ih,
        List.countP_cons]
      cases lookup vals w with
      | false => simp
      | true => simp

private theorem countP_filter_eq (l : List Nat) (p q : Nat → Bool) :
    (l.filter p).countP q = l.countP (fun u => p u && q u) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases p a
      · simp [ih]
      · simp [List.countP_cons, ih]

private theorem layeredToTC0Circuit_spec (C : FOMUniformLayeredTC0) (n : Nat) :
    let circ := layeredToTC0Circuit C n
    circ.WellFormed ∧ circ.varCount = n ∧ circ.depth ≤ C.depth ∧
    circ.gates.length = (C.depth + 1) * C.widthAt n ∧
    circ.maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = n → circ.eval x = C.eval x := by
  let S := C.widthAt n
  have hS_pos : 0 < S := by dsimp [S, FOMUniformLayeredTC0.widthAt]; omega
  have hgo : ∀ (ℓ : Nat) (hℓ : ℓ ≤ C.depth),
      let gs := layeredToTC0Gates C n ℓ hℓ
      gs.length = (ℓ + 1) * S ∧
      (∀ i : Fin gs.length, (gs[i.val]).valid n i.val = true) ∧
      (∀ d ∈ tc0Depths gs, d ≤ ℓ) ∧
      (TC0MultiCircuit.mk n gs []).maxAbsWeight ≤ 1 ∧
      ∀ x : Word, x.length = n → ∀ u < S,
        lookup (tc0EvalGates x gs []) (ℓ * S + u) = C.evalLayer x ℓ hℓ u := by
    intro ℓ; induction ℓ with
    | zero =>
        intro _
        let layer0 := layeredToTC0Gates C n 0 (Nat.zero_le _)
        have hlen : layer0.length = S := by simp [layer0, layeredToTC0Gates, S]
        have hval : ∀ i : Fin layer0.length, (layer0[i.val]).valid n i.val = true := fun ⟨i, hi⟩ => by
          simp only [layer0, layeredToTC0Gates, List.getElem_map, List.getElem_range]
          split_ifs
          · rfl
          · cases hf : (List.range n).find? (fun j => C.layer0Input.evalLen n (fomEnv2 i j)) with
            | none => rfl
            | some j =>
                have hjn : j < n := List.mem_range.mp (find?_some_prop hf).1
                simp [TC0GateOp.valid, hjn]
        have hl0_shape : ∀ g ∈ layer0, (∃ b, g = .const b) ∨ (∃ j, g = .input j) := by
          intro g hg; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
          split_ifs
          · exact Or.inl ⟨true, rfl⟩
          · cases (List.range n).find? (fun i => C.layer0Input.evalLen n (fomEnv2 u i)) with
            | none => exact Or.inl ⟨false, rfl⟩
            | some i => exact Or.inr ⟨i, rfl⟩
        have hdp : ∀ d ∈ tc0Depths layer0, d ≤ 0 := by
          have hfold : ∀ (l : List TC0GateOp) (acc : List Nat),
              (∀ g ∈ l, (∃ b, g = .const b) ∨ (∃ j, g = .input j)) → (∀ d ∈ acc, d ≤ 0) →
              ∀ d ∈ l.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) acc, d ≤ 0 := by
            intro l; induction l with
            | nil => intro acc _ hacc; exact hacc
            | cons g gs ih =>
                intro acc hl hacc; rw [List.foldl_cons]
                refine ih _ (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) fun d hd => ?_
                rcases List.mem_append.mp hd with h1 | h2
                · exact hacc d h1
                · rw [List.mem_singleton.mp h2]
                  rcases hl g List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Nat.le_refl 0
          exact hfold layer0 [] hl0_shape fun _ h => nomatch h
        have hwt : (TC0MultiCircuit.mk n layer0 []).maxAbsWeight ≤ 1 := by
          have hfold : ∀ (l : List TC0GateOp) (acc : Nat), acc ≤ 1 →
              (∀ g ∈ l, (∃ b, g = .const b) ∨ (∃ j, g = .input j)) →
              l.foldl (fun acc g => match g with
                | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
                | _ => acc) acc ≤ 1 := by
            intro l; induction l with
            | nil => intro acc h _; exact h
            | cons g gs ih =>
                intro acc ha hl; rw [List.foldl_cons]
                cases g with
                | const _ | input _ => exact ih acc ha fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
                | neg _ | maj _ | ltf _ _ _ =>
                    rcases hl _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          exact hfold layer0 0 (by decide) hl0_shape
        have hev : ∀ x : Word, x.length = n → ∀ u < S,
            lookup (tc0EvalGates x layer0 []) (0 * S + u) = C.evalLayer x 0 (Nat.zero_le _) u := by
          intro x hx u hu
          have hev_l0 : ∀ (l : List TC0GateOp) (acc : List Bool),
              (∀ g ∈ l, (∃ b, g = .const b) ∨ (∃ j, g = .input j)) →
              tc0EvalGates x l acc = acc ++ l.map (fun g => g.eval x []) := by
            intro l; induction l with
            | nil => intro acc _; simp [tc0EvalGates]
            | cons g gs ih =>
                intro acc hl; dsimp only [tc0EvalGates] at ih ⊢
                rw [List.foldl_cons, ih _ fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')]
                have hg_eq : g.eval x acc = g.eval x [] := by
                  rcases hl g List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
                rw [hg_eq, List.append_assoc, List.singleton_append, List.map_cons]
          have h0 : tc0EvalGates x layer0 [] = layer0.map (fun g => g.eval x []) := by
            rw [hev_l0 layer0 [] hl0_shape]; rfl
          rw [Nat.zero_mul, Nat.zero_add, h0]
          dsimp only [lookup]
          rw [List.getElem?_map, show layer0[u]? = some (layer0[u]'(by rw [hlen]; exact hu)) from
            List.getElem?_eq_getElem (by rw [hlen]; exact hu), Option.map_some, Option.getD_some]
          simp only [layer0, layeredToTC0Gates, List.getElem_map, List.getElem_range]
          dsimp only [FOMUniformLayeredTC0.evalLayer]; rw [hx]
          split_ifs with hc
          · simp [hc, TC0GateOp.eval]
          · simp only [hc, Bool.false_or]
            cases hf : (List.range n).find? (fun i => C.layer0Input.evalLen n (fomEnv2 u i)) with
            | none =>
                dsimp only [TC0GateOp.eval]; symm; rw [List.any_eq_false]; intro i hi
                simp [List.find?_eq_none.mp hf i hi]
            | some i =>
                have ⟨hi_mem, hi_ok⟩ := find?_some_prop hf
                have hi_n : i < n := List.mem_range.mp hi_mem
                dsimp only [TC0GateOp.eval]
                apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
                constructor
                · intro hlu; exact ⟨i, hi_n, by simp [hi_ok, hlu]⟩
                · rintro ⟨j, hj, hju⟩
                  simp only [Bool.and_eq_true] at hju
                  have hji : j = i := (C.layer0_disjoint n u hu).2 j hj i hi_n hju.1 hi_ok
                  subst hji; exact hju.2
        exact ⟨by simpa using hlen, hval, hdp, hwt, hev⟩
    | succ ℓ ih =>
        intro hℓ
        obtain ⟨ih_len, ih_val, ih_dp, ih_wt, ih_ev⟩ := ih (Nat.le_of_succ_le hℓ)
        let pre := layeredToTC0Gates C n ℓ (Nat.le_of_succ_le hℓ)
        let idx : Fin C.depth := ⟨ℓ, hℓ⟩
        let newGates : List TC0GateOp := (List.range S).map fun g =>
          let posW := ((List.range S).filter fun u =>
            (C.posEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)
          let negW := ((List.range S).filter fun u =>
            (C.negEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)
          let thShift := (List.range (2 * S + 1)).countP fun t =>
            (C.threshMask idx).evalLen n (fomEnv2 g t)
          .ltf (posW ++ negW)
            (List.replicate posW.length (1 : Int) ++ List.replicate negW.length (-1 : Int))
            ((thShift : Int) - (S : Int))
        have hstep := appendLTFLayer_spec n ℓ ℓ 1 1 pre newGates ih_val ih_dp ih_wt
          (fun g hg => by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
            refine ⟨_, _, _, rfl, by simp, fun w hw => ?_,
              fun w _ => tc0Depths_getD_le_of_mem_le pre ℓ ih_dp w, fun wt hwt => ?_⟩
            · rcases List.mem_append.mp hw with h1 | h2
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
                have huS : u < S := List.mem_range.mp (List.mem_filter.mp hu).1
                rw [ih_len, Nat.succ_mul]; omega
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
                have huS : u < S := List.mem_range.mp (List.mem_filter.mp hu).1
                rw [ih_len, Nat.succ_mul]; omega
            · rcases List.mem_append.mp hwt with h1 | h2
              · rw [List.mem_replicate.mp h1 |>.2]; decide
              · rw [List.mem_replicate.mp h2 |>.2]; decide)
        obtain ⟨_, _, hsval, hsdp, _, _, hswt, hsev⟩ := hstep
        have hsdp' : ∀ d ∈ tc0Depths (appendLTFLayer pre newGates).1, d ≤ ℓ + 1 := fun d hd =>
          le_trans (hsdp d hd) (max_le (Nat.le_succ ℓ) (Nat.le_refl _))
        have hswt' : (TC0MultiCircuit.mk n (pre ++ newGates) []).maxAbsWeight ≤ 1 := by
          simpa [TC0MultiCircuit.maxAbsWeight, appendLTFLayer, max_self] using hswt
        have hnew_len : newGates.length = S := by simp [newGates]
        refine ⟨?_, hsval, hsdp', hswt', fun x hx g hg => ?_⟩
        · change (pre ++ newGates).length = (ℓ + 1 + 1) * S
          rw [List.length_append, ih_len, hnew_len, ← Nat.succ_mul]
        · have he := (hsev x).2 g (by rw [hnew_len]; exact hg)
          have hidx_eq : (appendLTFLayer pre newGates).2.getD g 0 = (ℓ + 1) * S + g := by
            dsimp only [appendLTFLayer]
            rw [List.getD_eq_getElem _ 0 (by simp [hnew_len, hg]), List.getElem_map,
              List.getElem_range, ih_len]
          rw [hidx_eq] at he
          change lookup (tc0EvalGates x (appendLTFLayer pre newGates).1 []) ((ℓ + 1) * S + g) = _
          rw [he]
          have hge : newGates[g]'(by rw [hnew_len]; exact hg) =
              TC0GateOp.ltf
                ((((List.range S).filter fun u =>
                    (C.posEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)) ++
                 (((List.range S).filter fun u =>
                    (C.negEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)))
                (List.replicate (((List.range S).filter fun u =>
                    (C.posEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)).length (1 : Int) ++
                 List.replicate (((List.range S).filter fun u =>
                    (C.negEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)).length (-1 : Int))
                ((((List.range (2 * S + 1)).countP fun t =>
                    (C.threshMask idx).evalLen n (fomEnv2 g t) : Nat) : Int) - (S : Int)) := by
            simp [newGates]
          rw [hge]; dsimp only [TC0GateOp.eval]
          rw [ltfWireSum_append_m3 _ _ _ _ _ (by simp), ltfWireSum_pos_ones, ltfWireSum_neg_ones]
          have hpos_eq : ((((List.range S).filter fun u =>
              (C.posEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)).countP
              (lookup (tc0EvalGates x pre []))) =
              (List.range S).countP fun u =>
                (C.posEdge idx).evalLen n (fomEnv2 g u) && C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u := by
            rw [List.countP_map, countP_filter_eq]
            apply countP_range_congr S; intro u hu
            dsimp only [Function.comp_def]; rw [ih_ev x hx u hu]
          have hneg_eq : ((((List.range S).filter fun u =>
              (C.negEdge idx).evalLen n (fomEnv2 g u)).map (ℓ * S + ·)).countP
              (lookup (tc0EvalGates x pre []))) =
              (List.range S).countP fun u =>
                (C.negEdge idx).evalLen n (fomEnv2 g u) && C.evalLayer x ℓ (Nat.le_of_succ_le hℓ) u := by
            rw [List.countP_map, countP_filter_eq]
            apply countP_range_congr S; intro u hu
            dsimp only [Function.comp_def]; rw [ih_ev x hx u hu]
          rw [hpos_eq, hneg_eq]
          dsimp only [FOMUniformLayeredTC0.evalLayer]; rw [hx]
          apply decide_eq_decide.mpr; dsimp only [S, idx]; omega
  obtain ⟨hlen, hval, hdp, hwt, hev⟩ := hgo C.depth (Nat.le_refl _)
  refine ⟨⟨?_, hval⟩, rfl, depth_le_of_mem_le _ C.depth hdp, hlen, hwt, fun x hx => ?_⟩
  · change C.depth * S < (layeredToTC0Gates C n C.depth (Nat.le_refl _)).length
    rw [hlen, Nat.succ_mul]; omega
  · have := hev x hx 0 hS_pos
    simpa [layeredToTC0Circuit, TC0Circuit.eval, FOMUniformLayeredTC0.eval] using this

/-- **Every `FOMUniformTC0` language lies in `InTC0`:** compiles `FOMUniformLayeredTC0` into an
explicit constant-depth, polynomial-size, unit-weight `TC0Circuit` family. -/
theorem fomUniformTC0_implies_inTC0 {L : Word → Bool} (h : FOMUniformTC0 L) : InTC0 L := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨A, k, hA, hbd⟩ := fomTerm_poly_bound C.width C.width_closed
  refine ⟨C.depth, (C.depth + 1) * (A + 1), k, layeredToTC0Circuit C,
    fun n => (layeredToTC0Circuit_spec C n).1,
    fun n => (layeredToTC0Circuit_spec C n).2.1,
    fun n => (layeredToTC0Circuit_spec C n).2.2.1,
    fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · rw [(layeredToTC0Circuit_spec C n).2.2.2.1]
    have hS : C.widthAt n ≤ (A + 1) * (n + 2) ^ k := by
      have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have hb := hbd n
      dsimp only [FOMUniformLayeredTC0.widthAt]; rw [Nat.add_mul, Nat.one_mul]; omega
    calc (C.depth + 1) * C.widthAt n ≤ (C.depth + 1) * ((A + 1) * (n + 2) ^ k) :=
          Nat.mul_le_mul_left _ hS
      _ = ((C.depth + 1) * (A + 1)) * (n + 2) ^ k := (Nat.mul_assoc _ _ _).symm
  · have h1 : 1 ≤ (C.depth + 1) * (A + 1) * (n + 2) ^ k :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by omega)) (Nat.pow_pos (by omega))
    exact le_trans (layeredToTC0Circuit_spec C n).2.2.2.2.1 h1
  · rw [(layeredToTC0Circuit_spec C n).2.2.2.2.2 x ((mem_wordsOfLen_iff n x).mp hx), hC x]

/-- Every `InFOM` language lies in `InTC0` (`InFOM ⊆ InTC0`). -/
theorem inFOM_implies_inTC0 {L : Word → Bool} (h : InFOM L) : InTC0 L :=
  fomUniformTC0_implies_inTC0 (inFOM_implies_fomUniformTC0 h)

/-! ## Section 2: Two-Level HAB CRT Base Reduction (`M → M' ≤ poly(log n)`) & `FOM` Small Arithmetic -/

/-- Level-2 bit budget `4 * bitWidth (smallPrimesBound B) + 2` for Hesse–Allender–Barrington
two-level iterated Chinese Remainder base reduction. -/
def habLevel2Bits (B : Nat) : Nat :=
  4 * bitWidth (smallPrimesBound B) + 2

/-- Level-2 poly-logarithmic prime basis `smallPrimes (habLevel2Bits B)` whose primorial exceeds
`(smallPrimesBound B) ^ 4` while every prime `q` satisfies `q ≤ O((log B)²)`. -/
def habLevel2Primes (B : Nat) : List Nat :=
  smallPrimes (habLevel2Bits B)

/-- **Two-Level HAB CRT Base Reduction (`M → M' ≤ poly(log n)`):**
Every Level-2 prime `q ∈ habLevel2Primes B` is prime and bounded by
`smallPrimesBound (4 * bitWidth (smallPrimesBound B) + 2)`; their product `primorial (habLevel2Bits B)`
strictly exceeds `(smallPrimesBound B) ^ 4`, so every product `x * y` with `x, y < p ∈ smallPrimes B`
reconstructs exactly via `crtReconNat (habLevel2Primes B)`; and every `B`-bit iterated product
reconstructs from its Level-1 prime residues via `crtReconNat (smallPrimes B)` and discrete-log sums. -/
theorem habTwoLevelCRT_spec (B : Nat) :
    (∀ q ∈ habLevel2Primes B, IsPrime q ∧ q ≤ smallPrimesBound (habLevel2Bits B)) ∧
    (habLevel2Primes B).Nodup ∧
    (smallPrimesBound B) ^ 4 < primorial (habLevel2Bits B) ∧
    (∀ p ∈ smallPrimes B, ∀ x y : Nat, x < p → y < p →
      crtReconNat (habLevel2Primes B) ((habLevel2Primes B).map fun q => (x * y) % q) = x * y) ∧
    (∀ xs : List Nat, iterProd xs < 2 ^ B →
      crtReconNat (smallPrimes B) ((smallPrimes B).map fun p => iterModProd p xs) = iterProd xs) := by
  have ⟨hpr2, hpw2, hbd2, hprod2, _, _⟩ := smallPrimes_spec (habLevel2Bits B)
  have ⟨hpr1, hpw1, hbd1, hprod1, _, _⟩ := smallPrimes_spec B
  have hnd2 : (habLevel2Primes B).Nodup := hpw2.imp fun h => Nat.ne_of_lt h
  have hnd1 : (smallPrimes B).Nodup := hpw1.imp fun h => Nat.ne_of_lt h
  have hlt_pow : smallPrimesBound B < 2 ^ bitWidth (smallPrimesBound B) :=
    lt_pow_bitWidth (smallPrimesBound B)
  have hpow4 : (smallPrimesBound B) ^ 4 < primorial (habLevel2Bits B) := by
    have h1 : (smallPrimesBound B) ^ 4 < (2 ^ bitWidth (smallPrimesBound B)) ^ 4 := by
      have hsq : smallPrimesBound B * smallPrimesBound B <
          2 ^ bitWidth (smallPrimesBound B) * 2 ^ bitWidth (smallPrimesBound B) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt_pow hlt_pow
      have h4 := Nat.mul_lt_mul_of_lt_of_lt hsq hsq
      simpa [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc] using h4
    have h2 : (2 ^ bitWidth (smallPrimesBound B)) ^ 4 ≤ 2 ^ habLevel2Bits B := by
      rw [← Nat.pow_mul, Nat.mul_comm]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [habLevel2Bits]; omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hprod2
  refine ⟨fun q hq => ⟨hpr2 q hq, hbd2 q hq⟩, hnd2, hpow4, ?_, ?_⟩
  · intro p hp x y hx hy
    have hp_le : p ≤ smallPrimesBound B := hbd1 p hp
    have hxy_lt : x * y < prodList (habLevel2Primes B) := by
      have h1 : x * y < smallPrimesBound B * smallPrimesBound B :=
        Nat.mul_lt_mul_of_lt_of_lt (lt_of_lt_of_le hx hp_le) (lt_of_lt_of_le hy hp_le)
      have hsb_pos : 1 ≤ smallPrimesBound B :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos B)) (by omega)
      have h2 : smallPrimesBound B * smallPrimesBound B ≤ (smallPrimesBound B) ^ 4 := by
        have hsq1 : 1 ≤ smallPrimesBound B * smallPrimesBound B := Nat.mul_pos hsb_pos hsb_pos
        calc smallPrimesBound B * smallPrimesBound B
              = (smallPrimesBound B * smallPrimesBound B) * 1 := (Nat.mul_one _).symm
          _ ≤ (smallPrimesBound B * smallPrimesBound B) *
                (smallPrimesBound B * smallPrimesBound B) := Nat.mul_le_mul_left _ hsq1
          _ = (smallPrimesBound B) ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_of_lt hpow4))
    refine crtReconNat_unique hpr2 hnd2 _ hxy_lt fun j hj => ?_
    dsimp only [habLevel2Primes] at *
    rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_map, Nat.mod_mod]
  · intro xs hxs
    have hlt : iterProd xs < prodList (smallPrimes B) := lt_of_lt_of_le hxs hprod1
    refine crtReconNat_unique hpr1 hnd1 _ hlt fun j hj => ?_
    rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_map]
    dsimp only [iterModProd]; rw [Nat.mod_mod]

/-- Binary repeated-squaring trace state `(cur_i, base_i)` after `i` bits of exponent `e` mod `q`. -/
def sqTraceState (a e q : Nat) : Nat → Nat × Nat
  | 0 => (1 % q, a % q)
  | i + 1 =>
      let (cur, base) := sqTraceState a e q i
      (if e.testBit i then (cur * base) % q else cur, (base * base) % q)

private theorem sqTraceState_spec (a e q : Nat) (hq : 1 ≤ q) :
    ∀ i : Nat,
      (sqTraceState a e q i).1 = powMod a (e % 2 ^ i) q ∧
      (sqTraceState a e q i).2 = powMod a (2 ^ i) q
  | 0 => by simp [sqTraceState, powMod, Nat.mod_one]
  | i + 1 => by
      have ⟨ih1, ih2⟩ := sqTraceState_spec a e q hq i
      dsimp only [sqTraceState]
      have hpow_add : ∀ u v : Nat, (powMod a u q * powMod a v q) % q = powMod a (u + v) q := by
        intro u v
        have hspec : ∀ k, powMod a k q = a ^ k % q := by
          intro k; induction k with
          | zero => simp [powMod]
          | succ k ihk =>
              simp only [powMod, ihk, Nat.pow_succ]
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]
        rw [hspec, hspec, hspec, Nat.pow_add, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hmod_step : e % 2 ^ (i + 1) =
          (e % 2 ^ i) + (if e.testBit i then 2 ^ i else 0) := by
        have hb : e.testBit i = decide ((e / 2 ^ i) % 2 = 1) :=
          Nat.testBit_eq_decide_div_mod_eq
        have hdiv : e % 2 ^ (i + 1) = (e / 2 ^ i % 2) * 2 ^ i + e % 2 ^ i := by
          have h1 := Nat.div_add_mod (e % 2 ^ (i + 1)) (2 ^ i)
          have h2 : e % 2 ^ (i + 1) / 2 ^ i = e / 2 ^ i % 2 := by
            rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self]
          have h3 : e % 2 ^ (i + 1) % 2 ^ i = e % 2 ^ i := by
            rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_mod]
          rw [h2, h3, Nat.mul_comm] at h1; exact h1.symm
        rw [hb, hdiv]
        have hlt2 : e / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : e / 2 ^ i % 2 = 1
        · simp [h1, Nat.add_comm]
        · have h0 : e / 2 ^ i % 2 = 0 := by omega
          simp [h0]
      constructor
      · rw [ih1, ih2, hmod_step]
        cases e.testBit i
        · simp
        · simp [hpow_add]
      · rw [ih2, hpow_add, Nat.pow_succ, Nat.mul_two]

/-- Packs the `w + 1` pairs `(cur_i, base_i)` of `sqTraceState a e q` in `w`-bit radix-`2^w` fields
into a single natural number `< 2 ^ (2 * (w + 1) * w)`. -/
def packSqTrace (a e q w : Nat) : Nat :=
  (List.range (w + 1)).foldl
    (fun acc i =>
      acc + (sqTraceState a e q i).1 * 2 ^ (2 * i * w) +
        (sqTraceState a e q i).2 * 2 ^ ((2 * i + 1) * w))
    0

/-- **Radix-`2^w` Repeated-Squaring Trace Packing:**
For `1 ≤ q < 2^w` and `e < 2^w`, `packSqTrace a e q w < 2 ^ (2 * (w + 1) * w)` and its `w`-bit
field at index `2*w` holds `powMod a e q`. -/
theorem packSqTrace_spec (a e q w : Nat) (hq : 1 ≤ q) (hqw : q < 2 ^ w) (hew : e < 2 ^ w) :
    packSqTrace a e q w < 2 ^ (2 * (w + 1) * w) ∧
    (sqTraceState a e q w).1 = powMod a e q := by
  have hst_lt : ∀ i, (sqTraceState a e q i).1 < 2 ^ w ∧ (sqTraceState a e q i).2 < 2 ^ w := fun i => by
    have ⟨h1, h2⟩ := sqTraceState_spec a e q hq i
    have hpm : ∀ k, powMod a k q < q := fun k => by
      cases k with
      | zero => exact Nat.mod_lt 1 hq
      | succ k => exact Nat.mod_lt _ hq
    exact ⟨lt_trans (h1 ▸ hpm _) hqw, lt_trans (h2 ▸ hpm _) hqw⟩
  have hfold : ∀ k : Nat,
      (List.range k).foldl
        (fun acc i =>
          acc + (sqTraceState a e q i).1 * 2 ^ (2 * i * w) +
            (sqTraceState a e q i).2 * 2 ^ ((2 * i + 1) * w))
        0 < 2 ^ (2 * k * w) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ⟨hc, hb⟩ := hst_lt k
        have hstep1 : (sqTraceState a e q k).1 * 2 ^ (2 * k * w) + 2 ^ (2 * k * w) ≤
            2 ^ ((2 * k + 1) * w) := by
          have h1 : ((sqTraceState a e q k).1 + 1) * 2 ^ (2 * k * w) ≤ 2 ^ w * 2 ^ (2 * k * w) :=
            Nat.mul_le_mul_right _ hc
          rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add,
            show w + 2 * k * w = (2 * k + 1) * w by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at h1
          exact h1
        have hstep2 : (sqTraceState a e q k).2 * 2 ^ ((2 * k + 1) * w) + 2 ^ ((2 * k + 1) * w) ≤
            2 ^ (2 * (k + 1) * w) := by
          have h1 : ((sqTraceState a e q k).2 + 1) * 2 ^ ((2 * k + 1) * w) ≤
              2 ^ w * 2 ^ ((2 * k + 1) * w) := Nat.mul_le_mul_right _ hb
          rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add,
            show w + (2 * k + 1) * w = 2 * (k + 1) * w by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega] at h1
          exact h1
        omega
  exact ⟨hfold (w + 1), by rw [(sqTraceState_spec a e q hq w).1, Nat.mod_eq_of_lt hew]⟩

/-- Pure `FOMForm` for exact Euclidean division & remainder: `q * d + r = a ∧ r < d`. -/
def fomDivModForm (a d q r : FOMTerm) : FOMForm :=
  .and (FOMForm.eq (.add (.mul q d) r) a) (.lt r d)

/-- Exact semantics of `fomDivModForm`: true iff `0 < d`, `q = a / d`, and `r = a % d`. -/
theorem fomDivModForm_eval (x : Word) (ρ : Nat → Nat) (a d q r : FOMTerm) :
    (fomDivModForm a d q r).eval x ρ =
      decide (0 < d.eval x.length ρ ∧
        q.eval x.length ρ = a.eval x.length ρ / d.eval x.length ρ ∧
        r.eval x.length ρ = a.eval x.length ρ % d.eval x.length ρ) := by
  dsimp only [fomDivModForm]
  change ((FOMForm.eq (.add (.mul q d) r) a).eval x ρ && (FOMForm.lt r d).eval x ρ) = _
  rw [fomForm_eval_eq]; dsimp only [FOMForm.eval]; apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [FOMTerm.eval]
  constructor
  · rintro ⟨heq, hlt⟩
    have hd : 0 < d.eval x.length ρ := by omega
    refine ⟨hd, ?_, ?_⟩
    · rw [← heq, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add]
    · rw [← heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rintro ⟨hd, hq, hr⟩
    refine ⟨?_, hr ▸ Nat.mod_lt _ hd⟩
    rw [hq, hr, Nat.mul_comm]; exact Nat.div_add_mod _ _

/-- Computable Boolean primality check matching `IsPrime`. -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d => decide (d < 2) || decide (p % d ≠ 0)

/-- `isPrimeBool p = true` iff `IsPrime p`. -/
theorem isPrimeBool_eq_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  dsimp only [isPrimeBool]
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun d hd2 hdd => ?_⟩
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
    rcases hall d (by omega) with hlt2 | hndvd
    · omega
    · exact hndvd
  · rintro ⟨hp2, hpr⟩
    refine ⟨hp2, fun d hd_lt => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right; intro hmod
      by_cases hdd : d * d ≤ p
      · exact hpr d (by omega) hdd hmod
      · let k := p / d
        have hdk : d * k = p := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hkd : k < d := Nat.lt_of_mul_lt_mul_left (by omega : d * k < d * d)
        have hk2 : 2 ≤ k := by
          by_contra hlt2
          have : d * k ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
          omega
        have hkk : k * k ≤ p := le_trans (Nat.mul_le_mul_right k (Nat.le_of_lt hkd)) (by omega)
        exact hpr k hk2 hkk (Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hdk.symm⟩)

/-- Pure `FOMForm` characterizing primality `IsPrime (ρ pVar)` (with fresh quantifiers `fresh, fresh+1`). -/
def fomIsPrimeForm (pVar fresh : Nat) : FOMForm :=
  .and (FOMForm.le (.const 2) (.var pVar))
    (FOMForm.bAll fresh (.var pVar)
      (FOMForm.imp (FOMForm.le (.const 2) (.var fresh))
        (.neg (.bEx (fresh + 1) (.var pVar)
          (FOMForm.eq (.mul (.var (fresh + 1)) (.var fresh)) (.var pVar))))))

/-- Exact semantics of `fomIsPrimeForm`: evaluates to `isPrimeBool (ρ pVar)`. -/
theorem fomIsPrimeForm_eval (x : Word) (ρ : Nat → Nat) (pVar fresh : Nat) (hpf : pVar < fresh) :
    (fomIsPrimeForm pVar fresh).eval x ρ = isPrimeBool (ρ pVar) := by
  dsimp only [fomIsPrimeForm, FOMForm.eval, isPrimeBool]
  rw [fomForm_eval_le, fomForm_eval_bAll]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [List.all_eq_true, List.mem_range, fomForm_eval_imp, FOMForm.eval, fomForm_eval_le,
    fomForm_eval_eq, FOMTerm.eval, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.any_eq_false, fomUpd_same, fomUpd_ne _ (by omega : pVar ≠ fresh),
    fomUpd_ne _ (by omega : pVar ≠ fresh + 1), fomUpd_ne _ (by omega : fresh ≠ fresh + 1)]
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun d hd_lt => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right; intro hmod
      rcases hall d hd_lt with hbad | hno
      · exact hbad (by omega)
      · have hdk : d * (ρ pVar / d) = ρ pVar := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hk_lt : ρ pVar / d < ρ pVar := Nat.div_lt_self (by omega) (by omega)
        exact hno (ρ pVar / d) hk_lt (by rw [Nat.mul_comm]; exact hdk)
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun d hd_lt => ?_⟩
    rcases hall d hd_lt with hlt2 | hndvd
    · exact Or.inl (by omega)
    · right; intro k _ hk
      exact hndvd (Nat.mod_eq_zero_of_dvd ⟨k, by rw [Nat.mul_comm]; exact hk.symm⟩)

/-- Pure `FOMForm` characterizing `p = 2 ^ b` via the `BIT` predicate (`b < p ∧ ∀ j ≤ p, bit(p,j) ↔ j=b`). -/
def fomIsPow2Form (pVar bVar fresh : Nat) : FOMForm :=
  .and (.lt (.var bVar) (.var pVar))
    (FOMForm.bAll fresh (.add (.var pVar) (.const 1))
      ((FOMForm.bit (.var pVar) (.var fresh)).iff (FOMForm.eq (.var fresh) (.var bVar))))

private theorem fomIsPow2Form_eval (x : Word) (ρ : Nat → Nat) (pVar bVar fresh : Nat)
    (hpf : pVar < fresh) (hbf : bVar < fresh) :
    (fomIsPow2Form pVar bVar fresh).eval x ρ = decide (ρ pVar = 2 ^ ρ bVar) := by
  dsimp only [fomIsPow2Form, FOMForm.eval]; rw [fomForm_eval_bAll]
  apply Bool.eq_iff_iff.mpr; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [List.all_eq_true, List.mem_range, fomForm_eval_iff, FOMForm.eval, fomForm_eval_eq,
    FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by omega : pVar ≠ fresh),
    fomUpd_ne _ (by omega : bVar ≠ fresh), decide_eq_true_eq]
  constructor
  · rintro ⟨hbp, hall⟩
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow, decide_eq_decide.mpr eq_comm]
    by_cases hj : j < ρ pVar + 1
    · exact hall j hj
    · have hlt : ρ pVar < 2 ^ j := lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
      rw [Nat.testBit_eq_false_of_lt hlt, decide_eq_false (by omega)]
  · intro heq
    refine ⟨heq ▸ Nat.lt_two_pow_self, fun j _ => ?_⟩
    rw [heq, Nat.testBit_two_pow, decide_eq_decide.mpr eq_comm]

/-- Helper decoding an unsigned `w`-bit little-endian integer from slice `[off, off + w)` of `x`. -/
def smallDecodeNat (x : Word) (off w : Nat) : Nat :=
  bitsToNat ((x.drop off).take w)

/-- Bit `b < w` of `smallDecodeNat x off w` equals `lookup x (off + b)`. -/
theorem testBit_smallDecodeNat (x : Word) (off w b : Nat) (hb : b < w) :
    (smallDecodeNat x off w).testBit b = lookup x (off + b) := by
  dsimp only [smallDecodeNat]
  rw [testBit_bitsToNat]
  by_cases hlt : off + b < x.length
  · dsimp only [lookup]
    have htake : ((x.drop off).take w).length = min w (x.length - off) := by simp
    have hb_len : b < ((x.drop off).take w).length := by rw [htake]; omega
    rw [List.getElem?_eq_getElem hb_len, List.getElem_take, List.getElem_drop,
      List.getElem?_eq_getElem hlt]
  · dsimp only [lookup]
    have htake : ((x.drop off).take w).length ≤ b := by simp; omega
    rw [List.getElem?_eq_none htake, List.getElem?_eq_none (by omega)]

/-- `FOMForm` characterizing `ρ vVar = smallDecodeNat x (off.eval) (w.eval)` when `2^w = pw`. -/
def fomDecodeBits (off w pw : FOMTerm) (vVar fresh : Nat) : FOMForm :=
  .and (.lt (.var vVar) pw)
    (FOMForm.bAll fresh w
      ((FOMForm.bit (.var vVar) (.var fresh)).iff (.inp (.add off (.var fresh)))))

private theorem fomDecodeBits_eval (x : Word) (ρ : Nat → Nat) (off w pw : FOMTerm)
    (vVar fresh : Nat) (hvf : vVar < fresh)
    (ho : off.allVarsLt fresh = true) (hpw : pw.eval x.length ρ = 2 ^ w.eval x.length ρ) :
    (fomDecodeBits off w pw vVar fresh).eval x ρ =
      decide (ρ vVar = smallDecodeNat x (off.eval x.length ρ) (w.eval x.length ρ)) := by
  dsimp only [fomDecodeBits, FOMForm.eval]; rw [fomForm_eval_bAll]
  apply Bool.eq_iff_iff.mpr; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [List.all_eq_true, List.mem_range, fomForm_eval_iff, FOMForm.eval, FOMTerm.eval,
    fomUpd_same, fomUpd_ne _ (by omega : vVar ≠ fresh), hpw, decide_eq_true_eq]
  constructor
  · rintro ⟨hv_lt, hall⟩
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < w.eval x.length ρ
    · rw [testBit_smallDecodeNat x _ _ b hb, ← fomTerm_eval_upd_of_allVarsLt x.length fresh b ρ off ho]
      exact hall b hb
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
      have hsl : smallDecodeNat x (off.eval x.length ρ) (w.eval x.length ρ) < 2 ^ b :=
        lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by decide) (by simp; omega))
      rw [Nat.testBit_eq_false_of_lt hsl]
  · intro heq
    refine ⟨heq ▸ lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by decide) (by simp)),
      fun b hb => ?_⟩
    rw [heq, testBit_smallDecodeNat x _ _ b hb,
      fomTerm_eval_upd_of_allVarsLt x.length fresh b ρ off ho]

/-- Canonical `FOM` small-modulus primality language (`p < 2^(log₂ n)` decoded from `x[0..w)`). -/
def smallPrimeWord (x : Word) : Bool :=
  if x.length < 2 then false
  else isPrimeBool (smallDecodeNat x 0 (Nat.log2 x.length))

/-- Canonical `FOM` small-modulus exact division bit-query language (`a, d, b < 2^(log₂(n/4))`). -/
def smallDivBitWord (x : Word) : Bool :=
  if x.length < 4 then false
  else
    let w := Nat.log2 (x.length / 4)
    let a := smallDecodeNat x 0 w
    let d := smallDecodeNat x w w
    let b := smallDecodeNat x (2 * w) w
    if d = 0 then false else (a / d).testBit b

/-- Canonical `FOM` small-modulus CRT bit-query language: decodes `k` small modulus-residue pairs
`(q_i, r_i)` of width `w = log₂(n/8)` and bit index `b`, returning bit `b` of the least `X < n`
satisfying `∀ i < k, X % q_i = r_i` (which equals `crtReconNat qs rs` whenever `∏ q_i ≤ n`). -/
def smallCRTWord (x : Word) : Bool :=
  let n := x.length
  if n < 8 then false
  else
    let w := Nat.log2 (n / 8)
    let k := smallDecodeNat x 0 w
    let b := smallDecodeNat x ((1 + 2 * k) * w) w
    decide (1 ≤ k ∧ (2 + 2 * k) * w ≤ n ∧
      (∀ i < k, 1 ≤ smallDecodeNat x ((1 + 2 * i) * w) w ∧
        smallDecodeNat x ((2 + 2 * i) * w) w < smallDecodeNat x ((1 + 2 * i) * w) w) ∧
      ∃ X < n,
        (∀ i < k, X % smallDecodeNat x ((1 + 2 * i) * w) w =
          smallDecodeNat x ((2 + 2 * i) * w) w) ∧
        (∀ Y < X, ¬ ∀ i < k, Y % smallDecodeNat x ((1 + 2 * i) * w) w =
          smallDecodeNat x ((2 + 2 * i) * w) w) ∧
        X.testBit b = true)

private theorem nat_log2_unique {m w : Nat} (hm : 1 ≤ m) (h1 : 2 ^ w ≤ m) (h2 : m < 2 * 2 ^ w) :
    w = Nat.log2 m := by
  have hle : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
  have hlt : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ, Nat.mul_comm] at hlt
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hltw | hgtw
  · have : 2 * 2 ^ w ≤ 2 ^ Nat.log2 m := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hltw
    omega
  · have : 2 * 2 ^ Nat.log2 m ≤ 2 ^ w := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hgtw
    omega

/-- Strict `2^w` upper bound on `smallDecodeNat x off w`. -/
theorem smallDecodeNat_lt (x : Word) (off w : Nat) :
    smallDecodeNat x off w < 2 ^ w :=
  lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by decide) (by simp))

private def fomWithLog2 (c f : Nat) (ψ : FOMForm) : FOMForm :=
  .and (FOMForm.le (.const c) .len)
    (.bEx 0 .len
      (.bEx 1 (.add .len (.const 1))
        (.and (fomIsPow2Form 1 0 f)
          (.and (FOMForm.le (.mul (.const c) (.var 1)) .len)
            (.and (.lt .len (.mul (.const (2 * c)) (.var 1))) ψ)))))

private theorem fomWithLog2_eval (c f : Nat) (hc : 1 ≤ c) (hf : 2 ≤ f) (ψ : FOMForm) (x : Word) :
    (fomWithLog2 c f ψ).eval x (fun _ => 0) =
      if x.length < c then false
      else ψ.eval x (fomUpd (fomUpd (fun _ => 0) 0 (Nat.log2 (x.length / c))) 1
        (2 ^ Nat.log2 (x.length / c))) := by
  dsimp only [fomWithLog2, FOMForm.eval]; rw [fomForm_eval_le]
  by_cases hlt : x.length < c
  · simp [FOMTerm.eval, hlt, show ¬ (c ≤ x.length) by omega]
  · simp only [hlt, ite_false, FOMTerm.eval, show c ≤ x.length by omega, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [any_range_eq_decide, Bool.and_eq_true, fomForm_eval_le, decide_eq_true_eq]
    constructor
    · rintro ⟨w, _, pw, _, hpow, hcpw, h2cpw, hψ⟩
      rw [fomIsPow2Form_eval x _ 1 0 f (by omega) (by omega)] at hpow
      simp only [fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1), decide_eq_true_eq] at hpow
      simp only [FOMTerm.eval, fomUpd_same] at hcpw h2cpw
      subst hpow
      have hdiv1 : 2 ^ w ≤ x.length / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
      have hdiv2 : x.length / c < 2 * 2 ^ w := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ w) c, ← Nat.mul_assoc]; exact decide_eq_true_eq.mp h2cpw)
      have hw : w = Nat.log2 (x.length / c) := nat_log2_unique (Nat.div_pos (by omega) (by omega)) hdiv1 hdiv2
      subst hw; exact hψ
    · intro hψ
      let w := Nat.log2 (x.length / c)
      have hpw_le : 2 ^ w ≤ x.length / c :=
        Nat.log2_self_le (by have := Nat.div_pos (show c ≤ x.length by omega) (by omega); omega)
      have h2pw : x.length / c < 2 * 2 ^ w := by
        have h := @Nat.lt_log2_self (x.length / c); rw [Nat.pow_succ, Nat.mul_comm] at h; exact h
      have hcpw : c * 2 ^ w ≤ x.length := by
        have := Nat.mul_le_mul_left c hpw_le; exact le_trans this (Nat.mul_div_le x.length c)
      have h2cpw : x.length < 2 * c * 2 ^ w := by
        have h1 : x.length < c * (x.length / c + 1) := by
          have := Nat.div_add_mod x.length c; have := Nat.mod_lt x.length (show 0 < c by omega)
          rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : c * (x.length / c + 1) ≤ c * (2 * 2 ^ w) := Nat.mul_le_mul_left c h2pw
        rw [Nat.mul_left_comm, ← Nat.mul_assoc] at h2; exact lt_of_lt_of_le h1 h2
      have h1pw : 2 ^ w ≤ x.length := le_trans (Nat.le_mul_of_pos_left _ hc) hcpw
      refine ⟨w, lt_of_lt_of_le Nat.lt_two_pow_self h1pw, 2 ^ w, by simp; omega,
        ?_, by simp [FOMTerm.eval, hcpw], by simp [h2cpw], hψ⟩
      rw [fomIsPow2Form_eval x _ 1 0 f (by omega) (by omega)]; simp [fomUpd]

/-- Small-modulus primality `smallPrimeWord` lies in `InFOM` (hence `FOMUniformTC0`). -/
theorem smallPrimeWord_in_fom : InFOM smallPrimeWord := by
  let φ : FOMForm :=
    .and (FOMForm.le (.const 2) .len)
      (fomWithLog2 1 3 (.bEx 2 (.var 1)
        (.and (fomDecodeBits (.const 0) (.var 0) (.var 1) 2 3) (fomIsPrimeForm 2 3))))
  refine ⟨φ, fun x => ?_⟩
  dsimp only [smallPrimeWord, φ, FOMForm.eval]; rw [fomForm_eval_le, fomWithLog2_eval 1 3 (by decide) (by decide)]
  by_cases h2 : x.length < 2
  · simp [FOMTerm.eval, h2, show ¬ (2 ≤ x.length) by omega]
  · simp only [h2, ite_false, show ¬ (x.length < 1) by omega, Nat.div_one, FOMTerm.eval,
      show 2 ≤ x.length by omega, decide_true, Bool.true_and, FOMForm.eval]
    apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, Bool.and_eq_true]
    constructor
    · rintro ⟨p, _, hdec, hpr⟩
      rw [fomDecodeBits_eval x _ (.const 0) (.var 0) (.var 1) 2 3 (by decide) rfl
        (by simp [FOMTerm.eval, fomUpd])] at hdec
      rw [fomIsPrimeForm_eval x _ 2 3 (by decide)] at hpr
      simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 2), decide_eq_true_eq] at hdec hpr
      rwa [← hdec]
    · intro hpr
      refine ⟨smallDecodeNat x 0 (Nat.log2 x.length),
        by simpa [FOMTerm.eval, fomUpd] using smallDecodeNat_lt x 0 (Nat.log2 x.length), ?_, ?_⟩
      · rw [fomDecodeBits_eval x _ (.const 0) (.var 0) (.var 1) 2 3 (by decide) rfl
          (by simp [FOMTerm.eval, fomUpd])]; simp [FOMTerm.eval, fomUpd]
      · rw [fomIsPrimeForm_eval x _ 2 3 (by decide)]; simp [fomUpd, hpr]

/-- Small-modulus exact integer division `smallDivBitWord` lies in `InFOM` (hence `FOMUniformTC0`). -/
theorem smallDivBitWord_in_fom : InFOM smallDivBitWord := by
  let body : FOMForm :=
    .bEx 2 (.var 1) (.bEx 3 (.var 1) (.bEx 4 (.var 1)
      (.and (fomDecodeBits (.const 0) (.var 0) (.var 1) 2 7)
        (.and (fomDecodeBits (.var 0) (.var 0) (.var 1) 3 7)
          (.and (fomDecodeBits (.mul (.const 2) (.var 0)) (.var 0) (.var 1) 4 7)
            (.bEx 5 (.var 1) (.bEx 6 (.var 1)
              (.and (fomDivModForm (.var 2) (.var 3) (.var 5) (.var 6)) (.bit (.var 5) (.var 4))))))))))
  refine ⟨fomWithLog2 4 7 body, fun x => ?_⟩
  rw [fomWithLog2_eval 4 7 (by decide) (by decide)]; dsimp only [smallDivBitWord]
  by_cases h4 : x.length < 4
  · simp [h4]
  · simp only [h4, ite_false]; dsimp only [body, FOMForm.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [any_range_eq_decide, Bool.and_eq_true]
    let w := Nat.log2 (x.length / 4)
    constructor
    · rintro ⟨a, _, d, _, b, _, ha, hd, hb, q, _, r, _, hdm, hbit⟩
      rw [fomDecodeBits_eval x _ (.const 0) (.var 0) (.var 1) 2 7 (by decide) rfl
        (by simp [FOMTerm.eval, fomUpd])] at ha
      rw [fomDecodeBits_eval x _ (.var 0) (.var 0) (.var 1) 3 7 (by decide) (by decide)
        (by simp [FOMTerm.eval, fomUpd])] at hd
      rw [fomDecodeBits_eval x _ (.mul (.const 2) (.var 0)) (.var 0) (.var 1) 4 7 (by decide)
        (by decide) (by simp [FOMTerm.eval, fomUpd])] at hb
      rw [fomDivModForm_eval] at hdm
      simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 2), fomUpd_ne _ (by decide : (0 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 5),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 6), fomUpd_ne _ (by decide : (3 : Nat) ≠ 4),
        fomUpd_ne _ (by decide : (3 : Nat) ≠ 5), fomUpd_ne _ (by decide : (3 : Nat) ≠ 6),
        fomUpd_ne _ (by decide : (4 : Nat) ≠ 5), fomUpd_ne _ (by decide : (4 : Nat) ≠ 6),
        fomUpd_ne _ (by decide : (5 : Nat) ≠ 6), decide_eq_true_eq] at ha hd hb hdm hbit
      rcases hdm with ⟨hd0, hq, _⟩
      rw [← ha, ← hd, ← hb, show (if d = 0 then false else (a / d).testBit b) = (a / d).testBit b by
        simp [show d ≠ 0 by omega], ← hq]; exact hbit
    · intro hres
      let a := smallDecodeNat x 0 w; let d := smallDecodeNat x w w; let b := smallDecodeNat x (2 * w) w
      have hd0 : d ≠ 0 := by intro h0; simp [w, d, h0] at hres
      have hbit : (a / d).testBit b = true := by simpa [w, a, d, b, hd0] using hres
      refine ⟨a, by simpa [FOMTerm.eval, fomUpd, a, w] using smallDecodeNat_lt x 0 w,
        d, by simpa [FOMTerm.eval, fomUpd, d, w] using smallDecodeNat_lt x w w,
        b, by simpa [FOMTerm.eval, fomUpd, b, w] using smallDecodeNat_lt x (2 * w) w, ?_, ?_, ?_,
        a / d, by simp [FOMTerm.eval, fomUpd]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (smallDecodeNat_lt x 0 w),
        a % d, by simp [FOMTerm.eval, fomUpd]; exact lt_trans (Nat.mod_lt _ (by omega)) (smallDecodeNat_lt x w w),
        ?_, ?_⟩
      · rw [fomDecodeBits_eval x _ (.const 0) (.var 0) (.var 1) 2 7 (by decide) rfl
          (by simp [FOMTerm.eval, fomUpd])]; simp [FOMTerm.eval, fomUpd, a, w]
      · rw [fomDecodeBits_eval x _ (.var 0) (.var 0) (.var 1) 3 7 (by decide) (by decide)
          (by simp [FOMTerm.eval, fomUpd])]; simp [FOMTerm.eval, fomUpd, d, w]
      · rw [fomDecodeBits_eval x _ (.mul (.const 2) (.var 0)) (.var 0) (.var 1) 4 7 (by decide)
          (by decide) (by simp [FOMTerm.eval, fomUpd])]; simp [FOMTerm.eval, fomUpd, b, w]
      · rw [fomDivModForm_eval]; simp [FOMTerm.eval, fomUpd]; omega
      · simp [FOMTerm.eval, fomUpd, hbit]

/-- Exact CRT equivalence: whenever pairwise-coprime small primes `qs` satisfy `prodList qs < n`
and `x` encodes `(k = qs.length, [(q_i, r_i)], b)` at width `w = Nat.log2 (n / 8)` (`r_i < q_i < 2^w`),
`smallCRTWord x` equals `(crtReconNat qs rs).testBit b`. -/
theorem smallCRTWord_eq_crtReconNat (x : Word) (qs rs : List Nat) (b : Nat)
    (hn8 : 8 ≤ x.length) (hpr : ∀ q ∈ qs, IsPrime q) (hnd : qs.Nodup) (hqs_ne : 1 ≤ qs.length)
    (hprod_lt : prodList qs < x.length) (hlen_eq : rs.length = qs.length)
    (hr_lt : ∀ i (hi : i < qs.length), rs[i]'(hlen_eq ▸ hi) < qs[i]'hi)
    (hw_fit : (2 + 2 * qs.length) * Nat.log2 (x.length / 8) ≤ x.length)
    (hk_enc : smallDecodeNat x 0 (Nat.log2 (x.length / 8)) = qs.length)
    (hb_enc : smallDecodeNat x ((1 + 2 * qs.length) * Nat.log2 (x.length / 8))
      (Nat.log2 (x.length / 8)) = b)
    (hq_enc : ∀ i (hi : i < qs.length),
      smallDecodeNat x ((1 + 2 * i) * Nat.log2 (x.length / 8)) (Nat.log2 (x.length / 8)) = qs[i]'hi)
    (hr_enc : ∀ i (hi : i < qs.length),
      smallDecodeNat x ((2 + 2 * i) * Nat.log2 (x.length / 8)) (Nat.log2 (x.length / 8)) =
        rs[i]'(hlen_eq ▸ hi)) :
    smallCRTWord x = (crtReconNat qs rs).testBit b := by
  dsimp only [smallCRTWord]
  simp only [show ¬ (x.length < 8) by omega, ite_false]
  rw [hk_enc, hb_enc]
  have hspec := crtReconNat_spec hpr hnd rs
  have hX_lt : crtReconNat qs rs < x.length := lt_trans hspec.1 hprod_lt
  have hX_mod : ∀ i (hi : i < qs.length), crtReconNat qs rs % qs[i]'hi = rs[i]'(hlen_eq ▸ hi) := by
    intro i hi
    have hm := hspec.2.2.2 i hi
    rw [List.getD_eq_getElem _ 0 (hlen_eq ▸ hi), Nat.mod_eq_of_lt (hr_lt i hi)] at hm
    exact hm
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, _, X, _, hXm, hXmin, hXb⟩
    have hX_le : X ≤ crtReconNat qs rs := by
      by_contra hgt
      exact hXmin (crtReconNat qs rs) (by omega) fun i hi => by
        rw [hq_enc i hi, hr_enc i hi]; exact hX_mod i hi
    have hX_eq : X = crtReconNat qs rs :=
      (crtReconNat_unique hpr hnd rs (lt_of_le_of_lt hX_le hspec.1) fun i hi => by
        rw [List.getD_eq_getElem _ 0 (hlen_eq ▸ hi), Nat.mod_eq_of_lt (hr_lt i hi),
          ← hq_enc i hi, ← hr_enc i hi]; exact hXm i hi).symm
    rwa [← hX_eq]
  · intro hbit
    refine ⟨hqs_ne, hw_fit, fun i hi => by
      rw [hq_enc i hi, hr_enc i hi]; exact ⟨by have := (hpr _ (List.getElem_mem hi)).1; omega, hr_lt i hi⟩,
      crtReconNat qs rs, hX_lt,
      fun i hi => by rw [hq_enc i hi, hr_enc i hi]; exact hX_mod i hi,
      fun Y hY hYm => ?_, hbit⟩
    have hY_eq : Y = crtReconNat qs rs :=
      (crtReconNat_unique hpr hnd rs (lt_trans hY hspec.1) fun i hi => by
        rw [List.getD_eq_getElem _ 0 (hlen_eq ▸ hi), Nat.mod_eq_of_lt (hr_lt i hi),
          ← hq_enc i hi, ← hr_enc i hi]; exact hYm i hi).symm
    omega

/-- Small-modulus CRT `smallCRTWord` lies in `InFOM` (hence `FOMUniformTC0`). -/
theorem smallCRTWord_in_fom : InFOM smallCRTWord := by
  let matchesAll (xVar : Nat) : FOMForm :=
    FOMForm.bAll 6 (.var 2)
      (.bEx 7 (.var 1) (.bEx 8 (.var 1)
        (.and (fomDecodeBits (.mul (.add (.const 1) (.mul (.const 2) (.var 6))) (.var 0)) (.var 0) (.var 1) 7 10)
          (.and (fomDecodeBits (.mul (.add (.const 2) (.mul (.const 2) (.var 6))) (.var 0)) (.var 0) (.var 1) 8 10)
            (.bEx 9 (.add .len (.const 1)) (fomDivModForm (.var xVar) (.var 7) (.var 9) (.var 8)))))))
  let body : FOMForm :=
    .bEx 2 (.var 1) (.bEx 3 (.var 1)
      (.and (fomDecodeBits (.const 0) (.var 0) (.var 1) 2 10)
        (.and (fomDecodeBits (.mul (.add (.const 1) (.mul (.const 2) (.var 2))) (.var 0)) (.var 0) (.var 1) 3 10)
          (.and (FOMForm.le (.const 1) (.var 2))
            (.and (FOMForm.le (.mul (.add (.const 2) (.mul (.const 2) (.var 2))) (.var 0)) .len)
              (.bEx 4 .len
                (.and (matchesAll 4)
                  (.and (FOMForm.bAll 5 (.var 4) (.neg (matchesAll 5))) (.bit (.var 4) (.var 3))))))))))
  refine ⟨fomWithLog2 8 10 body, fun x => ?_⟩
  have hmatch : ∀ (xVar : Nat) (hxVar : xVar = 4 ∨ xVar = 5) (ρ : Nat → Nat),
      ρ 1 = 2 ^ ρ 0 → ρ xVar < x.length →
      (matchesAll xVar).eval x ρ =
        decide (∀ i < ρ 2,
          ρ xVar % smallDecodeNat x ((1 + 2 * i) * ρ 0) (ρ 0) =
            smallDecodeNat x ((2 + 2 * i) * ρ 0) (ρ 0) ∧
          smallDecodeNat x ((2 + 2 * i) * ρ 0) (ρ 0) <
            smallDecodeNat x ((1 + 2 * i) * ρ 0) (ρ 0)) := by
    intro xVar hxVar ρ hpw hxlt
    have hxn6 : xVar ≠ 6 := by omega
    have hxn7 : xVar ≠ 7 := by omega
    have hxn8 : xVar ≠ 8 := by omega
    have hxn9 : xVar ≠ 9 := by omega
    dsimp only [matchesAll]; rw [fomForm_eval_bAll]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, FOMForm.eval, any_range_eq_decide,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hall i hi
      obtain ⟨q, _, r, _, hq, hr, quot, _, hdm⟩ := hall i hi
      rw [fomDecodeBits_eval x _ _ (.var 0) (.var 1) 7 10 (by decide) (by decide)
        (by simp [FOMTerm.eval, fomUpd, hpw])] at hq
      rw [fomDecodeBits_eval x _ _ (.var 0) (.var 1) 8 10 (by decide) (by decide)
        (by simp [FOMTerm.eval, fomUpd, hpw])] at hr
      rw [fomDivModForm_eval] at hdm
      simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 6),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 7), fomUpd_ne _ (by decide : (0 : Nat) ≠ 8),
        fomUpd_ne _ (by decide : (6 : Nat) ≠ 7), fomUpd_ne _ (by decide : (6 : Nat) ≠ 8),
        fomUpd_ne _ (by decide : (7 : Nat) ≠ 8), fomUpd_ne _ (by decide : (7 : Nat) ≠ 9),
        fomUpd_ne _ (by decide : (8 : Nat) ≠ 9), fomUpd_ne _ hxn6, fomUpd_ne _ hxn7,
        fomUpd_ne _ hxn8, fomUpd_ne _ hxn9, decide_eq_true_eq] at hq hr hdm
      rw [← hq, ← hr]; exact ⟨hdm.2.2.symm, hdm.2.2 ▸ Nat.mod_lt _ hdm.1⟩
    · intro hall i hi
      have ⟨hmod, hrlt⟩ := hall i hi
      let q := smallDecodeNat x ((1 + 2 * i) * ρ 0) (ρ 0)
      let r := smallDecodeNat x ((2 + 2 * i) * ρ 0) (ρ 0)
      refine ⟨q, by simpa [FOMTerm.eval, fomUpd, hpw, q] using smallDecodeNat_lt x ((1 + 2 * i) * ρ 0) (ρ 0),
        r, by simpa [FOMTerm.eval, fomUpd, hpw, r] using smallDecodeNat_lt x ((2 + 2 * i) * ρ 0) (ρ 0),
        ?_, ?_, ρ xVar / q, by simp [FOMTerm.eval]; exact le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hxlt), ?_⟩
      · rw [fomDecodeBits_eval x _ _ (.var 0) (.var 1) 7 10 (by decide) (by decide)
          (by simp [FOMTerm.eval, fomUpd, hpw])]; simp [FOMTerm.eval, fomUpd, q]
      · rw [fomDecodeBits_eval x _ _ (.var 0) (.var 1) 8 10 (by decide) (by decide)
          (by simp [FOMTerm.eval, fomUpd, hpw])]; simp [FOMTerm.eval, fomUpd, r]
      · rw [fomDivModForm_eval]
        simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (7 : Nat) ≠ 8),
          fomUpd_ne _ (by decide : (7 : Nat) ≠ 9), fomUpd_ne _ (by decide : (8 : Nat) ≠ 9),
          fomUpd_ne _ hxn6, fomUpd_ne _ hxn7, fomUpd_ne _ hxn8, fomUpd_ne _ hxn9, decide_eq_true_eq]
        exact ⟨by omega, trivial, hmod.symm⟩
  rw [fomWithLog2_eval 8 10 (by decide) (by decide)]; dsimp only [smallCRTWord]
  by_cases h8 : x.length < 8
  · simp [h8]
  · simp only [h8, ite_false]; dsimp only [body, FOMForm.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [any_range_eq_decide, Bool.and_eq_true, fomForm_eval_le, fomForm_eval_bAll,
      List.all_eq_true, List.mem_range, FOMForm.eval, decide_eq_true_eq]
    let w := Nat.log2 (x.length / 8)
    constructor
    · rintro ⟨k, _, b, _, hk, hb, hk1, hfit, X, hXlt, hXm, hXmin, hXb⟩
      rw [fomDecodeBits_eval x _ (.const 0) (.var 0) (.var 1) 2 10 (by decide) rfl
        (by simp [FOMTerm.eval, fomUpd])] at hk
      rw [fomDecodeBits_eval x _ _ (.var 0) (.var 1) 3 10 (by decide) (by decide)
        (by simp [FOMTerm.eval, fomUpd])] at hb
      simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 2), fomUpd_ne _ (by decide : (0 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 3), decide_eq_true_eq] at hk hb hk1 hfit hXlt
      rw [hmatch 4 (Or.inl rfl) _ (by simp [fomUpd]) (by simp [fomUpd, hXlt])] at hXm
      simp only [fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 2), fomUpd_ne _ (by decide : (0 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), decide_eq_true_eq] at hXm
      simp only [FOMTerm.eval, fomUpd_same, fomUpd_ne _ (by decide : (3 : Nat) ≠ 4)] at hXb
      rw [← hk, ← hb]
      refine ⟨hk1, hfit, fun i hi => ⟨by have := (hXm i hi).2; omega, (hXm i hi).2⟩,
        X, hXlt, fun i hi => (hXm i hi).1, fun Y hY hYm => ?_, hXb⟩
      have hmn := hXmin Y (by simpa [FOMTerm.eval, fomUpd] using hY)
      rw [hmatch 5 (Or.inr rfl) _ (by simp [fomUpd]) (by simp [fomUpd]; omega)] at hmn
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, fomUpd_same,
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 1), fomUpd_ne _ (by decide : (0 : Nat) ≠ 2),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 3), fomUpd_ne _ (by decide : (0 : Nat) ≠ 4),
        fomUpd_ne _ (by decide : (0 : Nat) ≠ 5), fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
        fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 5)] at hmn
      exact hmn fun i hi => ⟨hYm i hi, (hXm i hi).2⟩
    · rintro ⟨hk1, hfit, hqr, X, hXlt, hXm, hXmin, hXb⟩
      let k := smallDecodeNat x 0 w; let b := smallDecodeNat x ((1 + 2 * k) * w) w
      refine ⟨k, by simpa [FOMTerm.eval, fomUpd, k, w] using smallDecodeNat_lt x 0 w,
        b, by simpa [FOMTerm.eval, fomUpd, b, w] using smallDecodeNat_lt x ((1 + 2 * k) * w) w,
        ?_, ?_, by simpa [FOMTerm.eval, fomUpd, w, k] using hk1,
        by simpa [FOMTerm.eval, fomUpd, w, k] using hfit, X, by simpa [FOMTerm.eval] using hXlt, ?_, ?_,
        by simpa [FOMTerm.eval, fomUpd, w, k, b] using hXb⟩
      · rw [fomDecodeBits_eval x _ (.const 0) (.var 0) (.var 1) 2 10 (by decide) rfl
          (by simp [FOMTerm.eval, fomUpd])]; simp [FOMTerm.eval, fomUpd, k, w]
      · rw [fomDecodeBits_eval x _ _ (.var 0) (.var 1) 3 10 (by decide) (by decide)
          (by simp [FOMTerm.eval, fomUpd])]; simp [FOMTerm.eval, fomUpd, k, b, w]
      · rw [hmatch 4 (Or.inl rfl) _ (by simp [fomUpd]) (by simp [fomUpd, hXlt])]
        simp only [fomUpd_same, fomUpd_ne _ (by decide : (0 : Nat) ≠ 1),
          fomUpd_ne _ (by decide : (0 : Nat) ≠ 2), fomUpd_ne _ (by decide : (0 : Nat) ≠ 3),
          fomUpd_ne _ (by decide : (0 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
          fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), decide_eq_true_eq]
        exact fun i hi => ⟨hXm i hi, (hqr i hi).2⟩
      · intro Y hY
        simp only [FOMTerm.eval, fomUpd_same] at hY
        rw [hmatch 5 (Or.inr rfl) _ (by simp [fomUpd]) (by simp [fomUpd]; omega)]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, fomUpd_same,
          fomUpd_ne _ (by decide : (0 : Nat) ≠ 1), fomUpd_ne _ (by decide : (0 : Nat) ≠ 2),
          fomUpd_ne _ (by decide : (0 : Nat) ≠ 3), fomUpd_ne _ (by decide : (0 : Nat) ≠ 4),
          fomUpd_ne _ (by decide : (0 : Nat) ≠ 5), fomUpd_ne _ (by decide : (2 : Nat) ≠ 3),
          fomUpd_ne _ (by decide : (2 : Nat) ≠ 4), fomUpd_ne _ (by decide : (2 : Nat) ≠ 5)]
        exact fun hYm => hXmin Y hY fun i hi => (hYm i hi).1

/-- **Hesse–Allender–Barrington `FOM` Small-Modulus Arithmetic & Two-Level CRT (`fom_computes_small_crt_and_div`):**
`FOM` (`= FOMUniformTC0`) computes small-modulus primality, exact integer division, and multi-modulus
CRT reconstruction (matching `crtReconNat`), while two-level prime reduction `habLevel2Primes B`
reduces Level-1 prime products `x * y` (`x, y < p ∈ smallPrimes B`) to `O((log B)²)`-bounded moduli
and radix-`2^w` repeated-squaring traces pack modular exponentiation into `2 * (w + 1) * w` bits. -/
theorem fom_computes_small_crt_and_div :
    (InFOM smallPrimeWord ∧ FOMUniformTC0 smallPrimeWord) ∧
    (InFOM smallDivBitWord ∧ FOMUniformTC0 smallDivBitWord) ∧
    (InFOM smallCRTWord ∧ FOMUniformTC0 smallCRTWord) ∧
    (∀ B : Nat, (smallPrimesBound B) ^ 4 < primorial (habLevel2Bits B) ∧
      ∀ p ∈ smallPrimes B, ∀ x y : Nat, x < p → y < p →
        crtReconNat (habLevel2Primes B) ((habLevel2Primes B).map fun q => (x * y) % q) = x * y) ∧
    (∀ a e q w : Nat, 1 ≤ q → q < 2 ^ w → e < 2 ^ w →
      packSqTrace a e q w < 2 ^ (2 * (w + 1) * w) ∧ (sqTraceState a e q w).1 = powMod a e q) :=
  ⟨⟨smallPrimeWord_in_fom, (fom_eq_uniform_tc0 _).mp smallPrimeWord_in_fom⟩,
   ⟨smallDivBitWord_in_fom, (fom_eq_uniform_tc0 _).mp smallDivBitWord_in_fom⟩,
   ⟨smallCRTWord_in_fom, (fom_eq_uniform_tc0 _).mp smallCRTWord_in_fom⟩,
   fun B => ⟨(habTwoLevelCRT_spec B).2.2.1, (habTwoLevelCRT_spec B).2.2.2.1⟩,
   fun a e q w hq hqw hew => packSqTrace_spec a e q w hq hqw hew⟩

end PNP.HesseAllenderBarringtonUniformIMUL
