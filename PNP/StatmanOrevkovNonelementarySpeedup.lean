/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HerbrandAndCutFreeLKCore
import PNP.S12FreeCutEliminationCore
import PNP.S12FreeCutElimination
import PNP.WilkieParisExpIndependence

/-!
# Statman–Orevkov Unconditional Nonelementary (`Tower(n)`) Cut-Elimination Speedup in `LK`

This module formalizes the landmark unconditional nonelementary (`2 ⇑ n = tower n`) proof-length
and proof-size speedup of Gentzen's cut rule over cut-free first-order sequent calculus `LK`, due
independently to Statman (1978, *Ann. Math. Logic* 15, 225–287) and Orevkov (1979, *Zap. Nauchn.
Sem. LOMI* 88, 137–162; see also Krajíček–Pudlák 1988 and Troelstra–Schwichtenberg 2000, §6.11),
and unifies the three regimes of cut-elimination complexity across bounded arithmetic and
first-order predicate logic. Every definition and theorem in this module is constructive over
`[propext, Quot.sound]` without `Classical.choice`.

## Architecture

1. **Section 1 — Kalmár Tower Function `tower` and Eventual Domination over Elementary Envelopes:**
   - Defines `tower : Nat → Nat` (`tower 0 = 1`, `tower (k + 1) = 2 ^ tower k`) and fixed-height
     iterated exponential towers `iterTower : Nat → Nat → Nat`.
   - Proves strict monotonicity and constructive eventual domination of `tower` over every
     polynomial (`poly_eventually_lt_tower`), single and double exponential
     (`exp_and_double_exp_eventually_lt_tower`), fixed-height exponential tower
     (`fixed_tower_eventually_lt_tower`), single-exponential-inside-fixed-tower envelope
     (`exp3_inside_fixed_tower_eventually_lt_tower`), and general Kalmár elementary function
     (`elementary_eventually_lt_tower`).
2. **Section 2 — Orevkov's Relational-Tower Sequent Family and `O(n)`-Line Proofs with Cut:**
   - Defines the signature `orevkovSig` (`{0, s; R, T, D}`) and the fixed 6-axiom universal Horn
     theory `orevkovAxioms` axiomatizing `R(y, x, z)` (`y + 2^x = z`), `T(k, w)`
     (`w = orevkovTower k`), and `0`/`s`-accessibility `D(x)`.
   - Defines the linear-size (`n + 61` symbols) prenex-existential target `towerGoal n`
     (`∃w, T(s^{n+1}(0), w) ∧ D(w)`) and constructs an explicit cut-enabled derivation
     `orevkovCutProof n : FOLKProof true orevkovAxioms [towerGoal n]` using Orevkov's inductive
     level-`k` accessibility formulas `formA k` with **`≤ 102 * n + 163` inference lines**,
     `cutRank ≤ 4 * n + 7`, and elementary symbol size `≤ 331000 * (n + 1) * 3 ^ n`.
3. **Section 3 — Standard-`ℕ` Cutoff Countermodels and `≥ tower n` Cut-Free Lower Bound:**
   - Constructs for each cutoff `m < tower n` the Tarski structure `orevkovCutoffStruct m` on `ℕ`
     where `R`, `T`, `D_m(0)` hold identically while `towerGoal n` fails and an instance of
     `∀y (D(y) → D(s(y)))` at term `t` fails if and only if `evalStdOrevkovTerm t = m`.
   - Applies Syntactic Herbrand's Theorem (`cutFreeLK_extracts_herbrand_disjunction`) and finite
     pigeonhole to prove that **every** cut-free derivation
     `π : FOLKProof false orevkovAxioms [towerGoal n]` satisfies
     `tower n ≤ (extractHerbrand π).instΓ.length`, `tower n ≤ π.proofLines`, and
     `tower n ≤ π.proofSize` (`tower_herbrand_instances_lower_bound`,
     `orevkov_cutfree_tower_lower_bound`).
4. **Section 4 — Main Nonelementary Speedup Theorem & Three-Regime Cut-Elimination Panorama:**
   - Proves `statman_orevkov_nonelementary_speedup`: no fixed-height exponential tower
     `iterTower d` can bound either the inference-line blowup or the full symbol-size blowup of
     cut elimination in first-order `LK`.
   - Unifies `PNP.S12FreeCutElimination` (quasi-polynomial anchored `S¹₂` / `IS¹₂` free-cut
     elimination), `PNP.WilkieParisExpIndependence` (`2^k` single-exponential fixed-cut-rank chain
     speedup), and `statman_orevkov_nonelementary_speedup` (`tower n` nonelementary full-`LK`
     speedup) in `cut_elimination_three_regime_panorama`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StatmanOrevkovNonelementarySpeedup

open PNP.HerbrandAndCutFreeLKCore
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.WilkieParisExpIndependence

/-! ## Section 1: Kalmár Tower Function `tower` and Eventual Domination over Elementary Envelopes -/

/-- Kalmár hyperexponential tower `tower k = 2 ⇑ k` (`tower 0 = 1`, `tower (k + 1) = 2 ^ tower k`). -/
def tower : Nat → Nat
  | 0 => 1
  | k + 1 => 2 ^ tower k

/-- Fixed-height iterated exponential `iterTower d x` (`iterTower 0 x = x`,
`iterTower (d + 1) x = 2 ^ iterTower d x`), representing height-`d` Kalmár elementary growth. -/
def iterTower : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x => 2 ^ iterTower d x

/-- Zero-seeded auxiliary tower `orevkovTower k` (`0, 1, 2, 4, 16, ...`) matching `T(0, 0)`. -/
def orevkovTower : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ orevkovTower k

/-- `orevkovTower (n + 1)` equals `tower n` for every `n : Nat`. -/
@[simp] theorem orevkovTower_succ : ∀ n : Nat, orevkovTower (n + 1) = tower n
  | 0 => rfl
  | n + 1 => congrArg (2 ^ ·) (orevkovTower_succ n)

/-- Strictly positive growth `x < 2 ^ x` for every natural number `x`. -/
theorem lt_two_pow_self : ∀ x : Nat, x < 2 ^ x
  | 0 => by decide
  | x + 1 => by
      have ih := lt_two_pow_self x
      have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by decide)
      rw [Nat.pow_succ]
      omega

/-- Every tower value is positive (`1 ≤ tower k`). -/
theorem tower_pos : ∀ k : Nat, 1 ≤ tower k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.one_le_pow (tower k) 2 (by decide)

/-- Stepwise strict monotonicity `tower k < tower (k + 1)`. -/
theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) :=
  lt_two_pow_self (tower k)

/-- Strict monotonicity of `tower`. -/
theorem tower_strictMono {a b : Nat} (h : a < b) : tower a < tower b := by
  induction b with
  | zero => omega
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
      · exact Nat.lt_trans (ih hlt) (tower_lt_succ b)
      · exact tower_lt_succ a

/-- Monotonicity of `tower`. -/
theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  rcases Nat.lt_or_eq_of_le h with hlt | rfl
  · exact Nat.le_of_lt (tower_strictMono hlt)
  · exact Nat.le_refl _

/-- Every natural number is strictly dominated by `tower n` (`n < tower n`). -/
theorem id_lt_tower : ∀ n : Nat, n < tower n
  | 0 => by decide
  | n + 1 => by
      have ih := id_lt_tower n
      have hstep := tower_lt_succ n
      omega

private theorem two_pow_strictMono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
      · have := ih hlt; omega
      · omega

/-- Strict monotonicity of `iterTower d` in its input argument. -/
theorem iterTower_strictMono_right :
    ∀ (d : Nat) {x y : Nat}, x < y → iterTower d x < iterTower d y
  | 0, _, _, h => h
  | d + 1, _, _, h => two_pow_strictMono (iterTower_strictMono_right d h)

/-- Monotonicity of `iterTower d` in its input argument. -/
theorem iterTower_mono_right (d : Nat) {x y : Nat} (h : x ≤ y) :
    iterTower d x ≤ iterTower d y := by
  rcases Nat.lt_or_eq_of_le h with hlt | rfl
  · exact Nat.le_of_lt (iterTower_strictMono_right d hlt)
  · exact Nat.le_refl _

/-- Composing `iterTower d₁` with `iterTower d₂` adds their heights (`d₁ + d₂`). -/
@[simp] theorem iterTower_add :
    ∀ (d₁ d₂ x : Nat), iterTower d₁ (iterTower d₂ x) = iterTower (d₁ + d₂) x
  | 0, _, _ => by simp [iterTower]
  | d₁ + 1, d₂, x => by
      simp only [iterTower, Nat.succ_add, iterTower_add d₁ d₂ x]

/-- Applying `iterTower d` to `tower k` yields `tower (d + k)`. -/
@[simp] theorem iterTower_tower :
    ∀ (d k : Nat), iterTower d (tower k) = tower (d + k)
  | 0, k => by simp [iterTower]
  | d + 1, k => by
      simp only [iterTower, Nat.succ_add, tower, iterTower_tower d k]

private theorem seven_mul_lt_two_pow : ∀ {m : Nat}, 6 ≤ m → 7 * m < 2 ^ m
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h => by omega
  | 6, _ => by decide
  | m + 7, _ => by
      have ih := seven_mul_lt_two_pow (m := m + 6) (by omega)
      have h64 : 64 ≤ 2 ^ (m + 6) :=
        Nat.le_trans (show 64 ≤ 2 ^ 6 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      have hp : 2 ^ (m + 7) = 2 ^ (m + 6) * 2 := Nat.pow_succ 2 (m + 6)
      omega

private theorem three_pow_le_two_pow_two_mul : ∀ n : Nat, 3 ^ n ≤ 2 ^ (2 * n)
  | 0 => by decide
  | n + 1 => by
      have ih := three_pow_le_two_pow_two_mul n
      have hmul : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
      have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hmul, h2, Nat.pow_add]
      change 3 ^ n * 3 ≤ 2 ^ (2 * n) * 4
      omega

private theorem sq_le_two_pow : ∀ {n : Nat}, 4 ≤ n → n * n ≤ 2 ^ n
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
      have ih := sq_le_two_pow (n := n + 4) (by omega)
      have hlin : 2 * (n + 4) + 1 ≤ (n + 4) * (n + 4) := by
        have : 4 * (n + 4) ≤ (n + 4) * (n + 4) := Nat.mul_le_mul_right (n + 4) (by omega)
        omega
      have hexp : (n + 5) * (n + 5) = (n + 4) * (n + 4) + (2 * (n + 4) + 1) := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      rw [hexp, Nat.pow_succ]
      omega

/-- Linear-times-`2^n` is bounded by `2 * 3^n`. -/
theorem linear_mul_two_pow_le_three_pow : ∀ n : Nat, (n + 1) * 2 ^ n ≤ 2 * 3 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      have ih := linear_mul_two_pow_le_three_pow (n + 1)
      have hstep : 2 * (n + 3) ≤ 3 * (n + 2) := by omega
      calc
        (n + 3) * 2 ^ (n + 2)
            = (2 * (n + 3)) * 2 ^ (n + 1) := by
              rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm (n + 3) 2]
        _ ≤ (3 * (n + 2)) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ hstep
        _ = 3 * ((n + 2) * 2 ^ (n + 1)) := Nat.mul_assoc 3 (n + 2) (2 ^ (n + 1))
        _ ≤ 3 * (2 * 3 ^ (n + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 2 * 3 ^ (n + 2) := by
              rw [Nat.pow_succ 3 (n + 1), Nat.mul_left_comm 3 2 (3 ^ (n + 1)),
                Nat.mul_comm 3 (3 ^ (n + 1))]

/-- **Single-Exponential-Inside-Fixed-Tower Domination (`exp3_inside_fixed_tower_eventually_lt_tower`):**
For every fixed tower height `d : Nat` and constant `C : Nat`, for all `n ≥ 2 * d + C + 18`,
`iterTower d ((C + 1) * (n + 1) * 3 ^ n) < tower n`. -/
theorem exp3_inside_fixed_tower_eventually_lt_tower (d C : Nat) :
    ∀ {n : Nat}, 2 * d + C + 18 ≤ n →
      iterTower d ((C + 1) * (n + 1) * 3 ^ n) < tower n := by
  intro n hn
  let m := n - (d + 3)
  have hm_ge : d + C + 15 ≤ m := by omega
  have hn_eq : n = m + d + 3 := by omega
  have hc_pow : C + 1 ≤ 2 ^ (C + 1) := Nat.le_of_lt (lt_two_pow_self (C + 1))
  have hn_pow : n + 1 ≤ 2 ^ n := lt_two_pow_self n
  have h3_pow : 3 ^ n ≤ 2 ^ (2 * n) := three_pow_le_two_pow_two_mul n
  have hprod : (C + 1) * (n + 1) * 3 ^ n ≤ 2 ^ (C + 1 + n + 2 * n) := by
    calc
      (C + 1) * (n + 1) * 3 ^ n
          ≤ 2 ^ (C + 1) * 2 ^ n * 2 ^ (2 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul hc_pow hn_pow) h3_pow
      _ = 2 ^ (C + 1 + n + 2 * n) := by rw [← Nat.pow_add, ← Nat.pow_add]
  have hexp_lt_7m : C + 1 + n + 2 * n < 7 * m := by omega
  have h7m_lt : 7 * m < 2 ^ m := seven_mul_lt_two_pow (by omega)
  have hm_le_tm : m ≤ tower m := Nat.le_of_lt (id_lt_tower m)
  have hpow_le_tm1 : 2 ^ m ≤ tower (m + 1) :=
    Nat.pow_le_pow_right (by decide) hm_le_tm
  have hexp_lt_tm1 : C + 1 + n + 2 * n < tower (m + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hexp_lt_7m h7m_lt) hpow_le_tm1
  have hbase_lt_tm2 : (C + 1) * (n + 1) * 3 ^ n < tower (m + 2) :=
    Nat.lt_of_le_of_lt hprod (two_pow_strictMono hexp_lt_tm1)
  have hiter_lt : iterTower d ((C + 1) * (n + 1) * 3 ^ n) < iterTower d (tower (m + 2)) :=
    iterTower_strictMono_right d hbase_lt_tm2
  rw [iterTower_tower] at hiter_lt
  have hidx_lt : d + (m + 2) < n := by omega
  exact Nat.lt_trans hiter_lt (tower_strictMono hidx_lt)

/-- **Fixed-Height Tower Domination (`fixed_tower_eventually_lt_tower`):**
For every fixed height `d : Nat`, there exists an explicit threshold `N₀` (`= 2 * d + 18`) such
that `iterTower d n < tower n` for all `n ≥ N₀`. -/
theorem fixed_tower_eventually_lt_tower (d : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → iterTower d n < tower n := by
  refine ⟨2 * d + 18, fun n hn => ?_⟩
  have hle : n ≤ 1 * (n + 1) * 3 ^ n := by
    rw [Nat.one_mul]
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have h2 : (n + 1) * 1 ≤ (n + 1) * 3 ^ n := Nat.mul_le_mul_left (n + 1) h1
    rw [Nat.mul_one] at h2
    omega
  exact Nat.lt_of_le_of_lt (iterTower_mono_right d hle)
    (exp3_inside_fixed_tower_eventually_lt_tower d 0 hn)

/-- **Kalmár Elementary Domination (`elementary_eventually_lt_tower`):**
For every fixed tower height `d : Nat` and polynomial parameters `c deg : Nat`, there exists an
explicit threshold `N₀` such that `iterTower d (c * (n + 1) ^ deg) < tower n` for all `n ≥ N₀`. -/
theorem elementary_eventually_lt_tower (d c deg : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → iterTower d (c * (n + 1) ^ deg) < tower n := by
  let N₀ := Nat.max (deg + 4) (2 * (d + 2) + (c + 1) + 18)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_deg : deg + 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn_tw : 2 * (d + 2) + (c + 1) + 18 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnp1 : n + 1 ≤ 2 ^ n := lt_two_pow_self n
  have hpow_deg : (n + 1) ^ deg ≤ 2 ^ (n * deg) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hnp1 deg
  have hmul_sq : n * deg ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have hsq : n * n ≤ 2 ^ n := sq_le_two_pow (by omega)
  have hdeg_2n : (n + 1) ^ deg ≤ 2 ^ (2 ^ n) :=
    Nat.le_trans hpow_deg (Nat.pow_le_pow_right (by decide) (Nat.le_trans hmul_sq hsq))
  have hc_pow : c ≤ 2 ^ c := Nat.le_of_lt (lt_two_pow_self c)
  have hprod : c * (n + 1) ^ deg ≤ 2 ^ (c + 2 ^ n) := by
    calc
      c * (n + 1) ^ deg ≤ 2 ^ c * 2 ^ (2 ^ n) := Nat.mul_le_mul hc_pow hdeg_2n
      _ = 2 ^ (c + 2 ^ n) := (Nat.pow_add 2 c (2 ^ n)).symm
  have hexp_sum : c + 2 ^ n ≤ 2 ^ (c + n + 1) := by
    have hc1 : c < 2 ^ (c + n) :=
      Nat.lt_of_lt_of_le (lt_two_pow_self c) (Nat.pow_le_pow_right (by decide) (by omega))
    have hn1 : 2 ^ n ≤ 2 ^ (c + n) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (c + n + 1) = 2 ^ (c + n) * 2 := Nat.pow_succ 2 (c + n)
    omega
  have hiter2 : c * (n + 1) ^ deg ≤ iterTower 2 (c + n + 1) :=
    Nat.le_trans hprod (Nat.pow_le_pow_right (by decide) hexp_sum)
  have hlin3 : c + n + 1 ≤ (c + 2) * (n + 1) * 3 ^ n := by
    have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hbase : c + n + 1 ≤ (c + 2) * (n + 1) := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    have hm : (c + 2) * (n + 1) ≤ (c + 2) * (n + 1) * 3 ^ n := by
      have hm' := Nat.mul_le_mul_left ((c + 2) * (n + 1)) h3
      rw [Nat.mul_one] at hm'
      exact hm'
    exact Nat.le_trans hbase hm
  have hiter_le :
      iterTower d (c * (n + 1) ^ deg) ≤ iterTower (d + 2) ((c + 2) * (n + 1) * 3 ^ n) := by
    rw [← iterTower_add]
    exact iterTower_mono_right d (Nat.le_trans hiter2 (iterTower_mono_right 2 hlin3))
  exact Nat.lt_of_le_of_lt hiter_le
    (exp3_inside_fixed_tower_eventually_lt_tower (d + 2) (c + 1) hn_tw)

/-- **Polynomial Domination (`poly_eventually_lt_tower`):**
Every polynomial `c * (n + 1) ^ deg` is eventually strictly dominated by `tower n`. -/
theorem poly_eventually_lt_tower (c deg : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → c * (n + 1) ^ deg < tower n :=
  elementary_eventually_lt_tower 0 c deg

/-- Single-exponential (`2 ^ n`) and double-exponential (`2 ^ (2 ^ n)`) functions are strictly
dominated by `tower n` for all `n ≥ 3` and `n ≥ 5` respectively. -/
theorem exp_and_double_exp_eventually_lt_tower :
    (∀ n : Nat, 3 ≤ n → 2 ^ n < tower n) ∧
    (∀ n : Nat, 5 ≤ n → 2 ^ (2 ^ n) < tower n) := by
  have haux : ∀ k : Nat, k + 3 + 2 < tower (k + 3) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hst := tower_lt_succ (k + 3)
        change k + 3 + 1 + 2 < tower (k + 3 + 1)
        omega
  have haux1 : ∀ k : Nat, k + 3 < tower (k + 2) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hst := tower_lt_succ (k + 2)
        change k + 2 + 1 + 1 < tower (k + 2 + 1)
        omega
  constructor
  · intro n hn
    have heq : n = (n - 3) + 3 := by omega
    rw [heq]
    change 2 ^ ((n - 3) + 3) < 2 ^ tower ((n - 3) + 2)
    exact two_pow_strictMono (haux1 (n - 3))
  · intro n hn
    have heq : n = ((n - 5) + 3) + 2 := by omega
    rw [heq]
    change 2 ^ (2 ^ (((n - 5) + 3) + 2)) < 2 ^ (2 ^ tower ((n - 5) + 3))
    exact two_pow_strictMono (two_pow_strictMono (haux (n - 5)))

/-! ## Section 2: Orevkov's Relational-Tower Sequent Family & `O(n)`-Line Cut Proofs -/

/-- Casts the succedent of an `FOLKProof` along a propositional list equality. -/
def castR {sig : FOSig} {allowCut : Bool} {Γ Δ₁ Δ₂ : List (FOForm sig)}
    (h : Δ₁ = Δ₂) (d : FOLKProof allowCut Γ Δ₁) : FOLKProof allowCut Γ Δ₂ :=
  h ▸ d

/-- `castR` preserves `proofLines`. -/
@[simp] theorem proofLines_castR {sig : FOSig} {allowCut : Bool}
    {Γ Δ₁ Δ₂ : List (FOForm sig)} (h : Δ₁ = Δ₂) (d : FOLKProof allowCut Γ Δ₁) :
    (castR h d).proofLines = d.proofLines := by
  subst h; rfl

/-- `castR` preserves `proofSize`. -/
@[simp] theorem proofSize_castR {sig : FOSig} {allowCut : Bool}
    {Γ Δ₁ Δ₂ : List (FOForm sig)} (h : Δ₁ = Δ₂) (d : FOLKProof allowCut Γ Δ₁) :
    (castR h d).proofSize = d.proofSize := by
  subst h; rfl

/-- `castR` preserves `maxSeqNode`. -/
@[simp] theorem maxSeqNode_castR {sig : FOSig} {allowCut : Bool}
    {Γ Δ₁ Δ₂ : List (FOForm sig)} (h : Δ₁ = Δ₂) (d : FOLKProof allowCut Γ Δ₁) :
    (castR h d).maxSeqNode = d.maxSeqNode := by
  subst h; rfl

/-- `castR` preserves `cutRank`. -/
@[simp] theorem cutRank_castR {sig : FOSig} {allowCut : Bool}
    {Γ Δ₁ Δ₂ : List (FOForm sig)} (h : Δ₁ = Δ₂) (d : FOLKProof allowCut Γ Δ₁) :
    (castR h d).cutRank = d.cutRank := by
  subst h; rfl

@[simp] private theorem proofLines_axHead {sig : FOSig} {allowCut : Bool}
    (φ : FOForm sig) (Γ Δ : List (FOForm sig)) :
    (FOLKProof.axHead (allowCut := allowCut) φ Γ Δ).proofLines = 1 := rfl

@[simp] private theorem cutRank_axHead {sig : FOSig} {allowCut : Bool}
    (φ : FOForm sig) (Γ Δ : List (FOForm sig)) :
    (FOLKProof.axHead (allowCut := allowCut) φ Γ Δ).cutRank = 0 := rfl

@[simp] private theorem maxSeqNode_axHead {sig : FOSig} {allowCut : Bool}
    (φ : FOForm sig) (Γ Δ : List (FOForm sig)) :
    (FOLKProof.axHead (allowCut := allowCut) φ Γ Δ).maxSeqNode =
      1 + sequentSize (φ :: Γ) (φ :: Δ) := rfl

local macro "defeq_eq(" a:term ", " b:term ")" : term =>
  `(by exact @Eq.trans _ $a $a $b rfl rfl)

local macro "castL_defeq(" d:term ", " a:term ", " b:term ")" : term =>
  `(FOLKProof.castL (defeq_eq($a, $b)) $d)

local macro "castR_defeq(" d:term ", " a:term ", " b:term ")" : term =>
  `(castR (defeq_eq($a, $b)) $d)

local macro "mk_ax0(" Γ:term ", " a:term ", " rest:term ", " idx:term ", " hidx:term ")" : term =>
  `(let i_ax : Fin ($Γ : List _).length := ⟨$idx, $hidx⟩
    let j_ax : Fin (($a :: $rest) : List _).length := ⟨0, Nat.zero_lt_succ _⟩
    FOLKProof.ax (Γ := $Γ) (Δ := $a :: $rest) i_ax j_ax
      (defeq_eq(($Γ : List _).get i_ax, (($a :: $rest) : List _).get j_ax)))

/-- Function symbols `{zero, succ}` of Orevkov's relational-tower signature. -/
inductive OrevkovFunc : Type
  | zero : OrevkovFunc
  | succ : OrevkovFunc
  deriving DecidableEq

/-- Relation symbols `{R, T, D}` of Orevkov's relational-tower signature:
`R(y, x, z)` represents `y + 2^x = z`, `T(k, w)` represents `w = orevkovTower k`, and `D(x)`
represents inductive `0`/`s`-accessibility. -/
inductive OrevkovRel : Type
  | relR : OrevkovRel
  | relT : OrevkovRel
  | predD : OrevkovRel
  deriving DecidableEq

/-- First-order signature `{zero, succ; R, T, D}` for Orevkov's nonelementary speedup sequents. -/
def orevkovSig : FOSig where
  Func := OrevkovFunc
  Rel := OrevkovRel
  funcArity
    | .zero => 0
    | .succ => 1
  relArity
    | .relR => 3
    | .relT => 2
    | .predD => 1
  decEqFunc := inferInstance
  decEqRel := inferInstance

/-- Constant term `0` in `orevkovSig`. -/
def ozero : FOTerm orevkovSig := .func .zero []

/-- Unary successor term `s(t)` in `orevkovSig`. -/
def osucc (t : FOTerm orevkovSig) : FOTerm orevkovSig := .func .succ [t]

/-- Unary numeral `s^k(0)` in `orevkovSig`. -/
def onumeral : Nat → FOTerm orevkovSig
  | 0 => ozero
  | k + 1 => osucc (onumeral k)

/-- Ternary atomic formula `R(y, x, z)`. -/
def atomR (y x z : FOTerm orevkovSig) : FOForm orevkovSig := .rel .relR [y, x, z]

/-- Binary atomic formula `T(k, w)`. -/
def atomT (k w : FOTerm orevkovSig) : FOForm orevkovSig := .rel .relT [k, w]

/-- Unary atomic formula `D(x)`. -/
def atomD (x : FOTerm orevkovSig) : FOForm orevkovSig := .rel .predD [x]

/-- Every numeral `onumeral k` is locally closed (`isLC = true`). -/
@[simp] theorem onumeral_isLC : ∀ k : Nat, (onumeral k).isLC = true
  | 0 => rfl
  | k + 1 => by
      simp only [onumeral, osucc, FOTerm.isLC, FOTerm.lcAt, termListLcAt, Bool.and_true]
      exact onumeral_isLC k

private theorem fvar_isLC (x : Nat) : (FOTerm.fvar (sig := orevkovSig) x).isLC = true := rfl

private theorem ozero_isLC : ozero.isLC = true := rfl

private theorem osucc_fvar_isLC (x : Nat) : (osucc (.fvar x)).isLC = true := rfl

@[simp] private theorem ozero_size : ozero.size = 1 := rfl

@[simp] private theorem osucc_size (t : FOTerm orevkovSig) : (osucc t).size = 1 + t.size := by
  simp [osucc, FOTerm.size, termListSize]

/-- Every numeral `onumeral k` is closed (`freeVars = []`). -/
@[simp] theorem onumeral_freeVars : ∀ k : Nat, (onumeral k).freeVars = []
  | 0 => rfl
  | k + 1 => by
      simp only [onumeral, osucc, FOTerm.freeVars, termListFreeVars, List.append_nil]
      exact onumeral_freeVars k

/-- Exact syntactic symbol size `(onumeral k).size = k + 1`. -/
@[simp] theorem onumeral_size : ∀ k : Nat, (onumeral k).size = k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [onumeral, osucc, FOTerm.size, termListSize, onumeral_size k]
      omega

/-- Orevkov Axiom 1 (`Hyp₁`): `∀y, R(y, 0, s(y))`. -/
abbrev axR0 : FOForm orevkovSig :=
  .all (atomR (.bvar 0) ozero (osucc (.bvar 0)))

/-- Orevkov Axiom 2 (`Hyp₂`): `∀y ∀x ∀u ∀z, (R(y, x, u) ∧ R(u, x, z)) → R(y, s(x), z)`. -/
abbrev axRStep : FOForm orevkovSig :=
  .all (.all (.all (.all
    (.impl (.conj (atomR (.bvar 3) (.bvar 2) (.bvar 1))
                  (atomR (.bvar 1) (.bvar 2) (.bvar 0)))
           (atomR (.bvar 3) (osucc (.bvar 2)) (.bvar 0))))))

/-- Tower Base Axiom: `T(0, 0)`. -/
abbrev axT0 : FOForm orevkovSig :=
  atomT ozero ozero

/-- Tower Step Axiom: `∀k ∀m ∀w, (T(k, m) ∧ R(0, m, w)) → T(s(k), w)`. -/
abbrev axTStep : FOForm orevkovSig :=
  .all (.all (.all
    (.impl (.conj (atomT (.bvar 2) (.bvar 1))
                  (atomR ozero (.bvar 1) (.bvar 0)))
           (atomT (osucc (.bvar 2)) (.bvar 0)))))

/-- Accessibility Base Axiom: `D(0)`. -/
abbrev axD0 : FOForm orevkovSig :=
  atomD ozero

/-- Accessibility Step Axiom: `∀y, D(y) → D(s(y))`. -/
abbrev axDStep : FOForm orevkovSig :=
  .all (.impl (atomD (.bvar 0)) (atomD (osucc (.bvar 0))))

/-- Fixed 6-axiom universal Horn theory `Γ_orevkov` (syntactic size `53`, independent of `n`). -/
def orevkovAxioms : List (FOForm orevkovSig) :=
  [axR0, axRStep, axT0, axTStep, axD0, axDStep]

private theorem formListSize_orevkovAxioms : formListSize orevkovAxioms = 53 := by decide

/-- Every axiom in `orevkovAxioms` is prenex universal. -/
theorem orevkovAxioms_univ : AllUnivPrenex orevkovAxioms := by
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | m₁; · rfl
  rcases List.mem_cons.mp m₁ with rfl | m₂; · rfl
  rcases List.mem_cons.mp m₂ with rfl | m₃; · rfl
  rcases List.mem_cons.mp m₃ with rfl | m₄; · rfl
  rcases List.mem_cons.mp m₄ with rfl | m₅; · rfl
  rw [List.mem_singleton.mp m₅]; rfl

/-- Every axiom in `orevkovAxioms` is a closed sentence (`freeVars = []`). -/
theorem orevkovAxioms_no_freeVars {y : Nat} {γ : FOForm orevkovSig}
    (hγ : γ ∈ orevkovAxioms) : y ∉ γ.freeVars := by
  rcases List.mem_cons.mp hγ with rfl | m₁; · intro h; cases h
  rcases List.mem_cons.mp m₁ with rfl | m₂; · intro h; cases h
  rcases List.mem_cons.mp m₂ with rfl | m₃; · intro h; cases h
  rcases List.mem_cons.mp m₃ with rfl | m₄; · intro h; cases h
  rcases List.mem_cons.mp m₄ with rfl | m₅; · intro h; cases h
  rw [List.mem_singleton.mp m₅]; intro h; cases h

/-- Orevkov's level-`k` inductive accessibility schema `formASchema k` (with `bvar 0` as its sole
parameter): `A_0(x) = D(x)` and `A_{k+1}(x) = ∀y (A_k(y) → ∃z (R(y, x, z) ∧ A_k(z)))`. -/
def formASchema : Nat → FOForm orevkovSig
  | 0 => atomD (.bvar 0)
  | k + 1 =>
      .all (.impl (formASchema k)
        (.ex (.conj (atomR (.bvar 1) (.bvar 2) (.bvar 0)) (formASchema k))))

/-- Instantiates `formASchema k` at term `t` (`formA k t := (formASchema k).inst t`). -/
def formA (k : Nat) (t : FOTerm orevkovSig) : FOForm orevkovSig :=
  (formASchema k).inst t

/-- Matrix of `reachGoal j c` (`T(s^j(0), w) ∧ A_c(w)`). -/
def reachGoalBody (j c : Nat) : FOForm orevkovSig :=
  .conj (atomT (onumeral j) (.bvar 0)) (formASchema c)

/-- Level-`(j, c)` intermediate tower-reachability formula `∃w (T(s^j(0), w) ∧ A_c(w))`. -/
def reachGoal (j c : Nat) : FOForm orevkovSig :=
  .ex (reachGoalBody j c)

/-- Target prenex-existential formula `towerGoal n := ∃w (T(s^{n+1}(0), w) ∧ D(w))` of linear
syntactic size `n + 8`. -/
def towerGoal (n : Nat) : FOForm orevkovSig :=
  reachGoal (n + 1) 0

/-- `towerGoal n` is prenex existential (`isExPrenex = true`). -/
theorem towerGoal_isExPrenex (n : Nat) : (towerGoal n).isExPrenex = true := rfl

/-- Exact linear sequent size `sequentSize orevkovAxioms [towerGoal n] = n + 61`. -/
theorem orevkovSequent_size (n : Nat) :
    sequentSize orevkovAxioms [towerGoal n] = n + 61 := by
  have hax := formListSize_orevkovAxioms
  have hgoal : (towerGoal n).size = n + 8 := by
    simp only [towerGoal, reachGoal, reachGoalBody, formASchema, atomT, atomD,
      FOForm.size, termListSize, FOTerm.size, onumeral_size]
    omega
  simp only [sequentSize, hax, formListSize, hgoal]
  omega

/-- `formASchema k` has all bound variables strictly below `1` (`lcAt 1 = true`). -/
theorem formASchema_lcAt_one : ∀ k : Nat, (formASchema k).lcAt 1 = true
  | 0 => rfl
  | k + 1 => by
      have ih1 := formASchema_lcAt_one k
      have ih2 : (formASchema k).lcAt 2 = true := foForm_lcAt_mono (formASchema k) (by decide) ih1
      have ih3 : (formASchema k).lcAt 3 = true := foForm_lcAt_mono (formASchema k) (by decide) ih1
      simp only [formASchema, FOForm.lcAt, atomR, termListLcAt, FOTerm.lcAt,
        ih2, ih3, Bool.and_true]
      decide

/-- `formASchema k` contains no free variables (`freeVars = []`). -/
@[simp] theorem formASchema_freeVars : ∀ k : Nat, (formASchema k).freeVars = []
  | 0 => rfl
  | k + 1 => by
      simp [formASchema, FOForm.freeVars, atomR, termListFreeVars, FOTerm.freeVars,
        formASchema_freeVars k]

/-- Free variables of `formA k t` are contained in `t.freeVars`. -/
theorem mem_freeVars_formA {k y : Nat} {t : FOTerm orevkovSig}
    (h : y ∈ (formA k t).freeVars) : y ∈ t.freeVars := by
  rcases mem_foForm_freeVars_openRec (formASchema k) 0 t h with h₁ | h₂
  · rw [formASchema_freeVars] at h₁; cases h₁
  · exact h₂

/-- `reachGoalBody j c` contains no free variables (`freeVars = []`). -/
@[simp] theorem reachGoalBody_freeVars (j c : Nat) : (reachGoalBody j c).freeVars = [] := by
  simp [reachGoalBody, FOForm.freeVars, atomT, termListFreeVars, FOTerm.freeVars,
    onumeral_freeVars, formASchema_freeVars]

/-- `reachGoal j c` contains no free variables (`freeVars = []`). -/
@[simp] theorem reachGoal_freeVars (j c : Nat) : (reachGoal j c).freeVars = [] :=
  reachGoalBody_freeVars j c

/-- Logical rank `(formASchema k).rank = 4 * k`. -/
@[simp] theorem formASchema_rank : ∀ k : Nat, (formASchema k).rank = 4 * k
  | 0 => rfl
  | k + 1 => by
      simp only [formASchema, FOForm.rank, atomR, formASchema_rank k, Nat.max_def]
      split <;> (try split) <;> omega

/-- Logical rank `(formA k t).rank = 4 * k`. -/
@[simp] theorem formA_rank (k : Nat) (t : FOTerm orevkovSig) :
    (formA k t).rank = 4 * k := by
  simp [formA, FOForm.inst, foForm_rank_openRec, formASchema_rank]

/-- Logical rank `(reachGoal j c).rank = 4 * c + 2`. -/
@[simp] theorem reachGoal_rank (j c : Nat) : (reachGoal j c).rank = 4 * c + 2 := by
  simp only [reachGoal, reachGoalBody, FOForm.rank, atomT, formASchema_rank, Nat.max_def]
  split <;> omega

/-- Exact formula size identity `(formASchema k).size + 8 = 10 * 2 ^ k`. -/
theorem formASchema_size_eq : ∀ k : Nat, (formASchema k).size + 8 = 10 * 2 ^ k
  | 0 => rfl
  | k + 1 => by
      have ih := formASchema_size_eq k
      simp only [formASchema, FOForm.size, atomR, termListSize, FOTerm.size, Nat.pow_succ]
      omega

/-- Formula size bound `(formA k t).size ≤ 10 * 2 ^ k + t.size`. -/
theorem formA_size_le : ∀ (k : Nat) (t : FOTerm orevkovSig),
    (formA k t).size ≤ 10 * 2 ^ k + t.size
  | 0, t => by
      simp only [formA, formASchema, FOForm.inst, FOForm.openRec, atomD, openRecTermList,
        openFOTerm, Nat.lt_irrefl, ↓reduceIte, FOForm.size, termListSize]
      omega
  | k + 1, t => by
      have hschema := formASchema_size_eq k
      have hc1 :=
        foForm_openRec_of_lcAt t (formASchema k) (m := 1) (k := 1) (by decide) (formASchema_lcAt_one k)
      have hc2 :=
        foForm_openRec_of_lcAt t (formASchema k) (m := 1) (k := 2) (by decide) (formASchema_lcAt_one k)
      have hb1 : openFOTerm 2 t (.bvar 1) = .bvar 1 := rfl
      have hb2 : openFOTerm 2 t (.bvar 2) = t := rfl
      have hb0 : openFOTerm 2 t (.bvar 0) = .bvar 0 := rfl
      simp only [formA, formASchema, FOForm.inst, FOForm.openRec, hc1, hc2, atomR,
        openRecTermList, hb1, hb2, hb0, FOForm.size, termListSize, FOTerm.size, Nat.pow_succ]
      omega

private def formABody (k : Nat) (t : FOTerm orevkovSig) : FOForm orevkovSig :=
  .impl (formASchema k)
    (.ex (.conj (atomR (.bvar 1) t (.bvar 0)) (formASchema k)))

private def formAExBody (k : Nat) (u t : FOTerm orevkovSig) : FOForm orevkovSig :=
  .conj (atomR u t (.bvar 0)) (formASchema k)

private theorem freeVars_formABody (k : Nat) (t : FOTerm orevkovSig) :
    (formABody k t).freeVars = t.freeVars := by
  simp [formABody, FOForm.freeVars, atomR, termListFreeVars, FOTerm.freeVars, formASchema_freeVars]

private theorem freeVars_formAExBody (k : Nat) (u t : FOTerm orevkovSig) :
    (formAExBody k u t).freeVars = u.freeVars ++ t.freeVars := by
  simp [formAExBody, FOForm.freeVars, atomR, termListFreeVars, FOTerm.freeVars,
    formASchema_freeVars]

private theorem formA_succ_eq (k : Nat) (t : FOTerm orevkovSig) :
    formA (k + 1) t = .all (formABody k t) := by
  have hc1 :=
    foForm_openRec_of_lcAt t (formASchema k) (m := 1) (k := 1) (by decide) (formASchema_lcAt_one k)
  have hc2 :=
    foForm_openRec_of_lcAt t (formASchema k) (m := 1) (k := 2) (by decide) (formASchema_lcAt_one k)
  simp only [formA, formASchema, FOForm.inst, FOForm.openRec, hc1, hc2, formABody, atomR,
    openRecTermList, openFOTerm, Nat.lt_irrefl, ↓reduceIte]
  rfl

private theorem inst_formABody (k : Nat) {t u : FOTerm orevkovSig}
    (ht : t.isLC = true) :
    (formABody k t).inst u = .impl (formA k u) (.ex (formAExBody k u t)) := by
  have htu : openFOTerm 1 u t = t := foTerm_openRec_of_lcAt u (Nat.zero_le 1) t ht
  have hc1 :=
    foForm_openRec_of_lcAt u (formASchema k) (m := 1) (k := 1) (by decide) (formASchema_lcAt_one k)
  simp only [formABody, FOForm.inst, FOForm.openRec, formA, formAExBody, atomR,
    openRecTermList, openFOTerm, Nat.lt_irrefl, ↓reduceIte, htu, hc1]
  rfl

private theorem inst_formAExBody (k : Nat) {u t w : FOTerm orevkovSig}
    (hu : u.isLC = true) (ht : t.isLC = true) :
    (formAExBody k u t).inst w = .conj (atomR u t w) (formA k w) := by
  have huw : openFOTerm 0 w u = u := foTerm_openRec_of_lcAt w (Nat.le_refl 0) u hu
  have htw : openFOTerm 0 w t = t := foTerm_openRec_of_lcAt w (Nat.le_refl 0) t ht
  simp only [formAExBody, FOForm.inst, FOForm.openRec, formA, atomR,
    openRecTermList, openFOTerm, huw, htw]
  rfl

private theorem inst_reachGoalBody (j c : Nat) (w : FOTerm orevkovSig) :
    (reachGoalBody j c).inst w = .conj (atomT (onumeral j) w) (formA c w) := by
  have hnum : openFOTerm 0 w (onumeral j) = onumeral j :=
    foTerm_openRec_of_lcAt w (Nat.le_refl 0) (onumeral j) (onumeral_isLC j)
  simp only [reachGoalBody, FOForm.inst, FOForm.openRec, formA, atomT,
    openRecTermList, openFOTerm, hnum]
  rfl

@[simp] private theorem inst_formABody_fvar (k x : Nat) (u : FOTerm orevkovSig) :
    (formABody k (.fvar x)).inst u = .impl (formA k u) (.ex (formAExBody k u (.fvar x))) :=
  inst_formABody k (fvar_isLC x)

@[simp] private theorem inst_formABody_ozero (k : Nat) (u : FOTerm orevkovSig) :
    (formABody k ozero).inst u = .impl (formA k u) (.ex (formAExBody k u ozero)) :=
  inst_formABody k ozero_isLC

@[simp] private theorem inst_formABody_osucc_fvar (k x : Nat) (u : FOTerm orevkovSig) :
    (formABody k (osucc (.fvar x))).inst u =
      .impl (formA k u) (.ex (formAExBody k u (osucc (.fvar x)))) :=
  inst_formABody k (osucc_fvar_isLC x)

@[simp] private theorem inst_formAExBody_fvar_fvar (k x y : Nat) (w : FOTerm orevkovSig) :
    (formAExBody k (.fvar x) (.fvar y)).inst w =
      .conj (atomR (.fvar x) (.fvar y) w) (formA k w) :=
  inst_formAExBody k (fvar_isLC x) (fvar_isLC y)

@[simp] private theorem inst_formAExBody_fvar_osucc (k x y : Nat) (w : FOTerm orevkovSig) :
    (formAExBody k (.fvar x) (osucc (.fvar y))).inst w =
      .conj (atomR (.fvar x) (osucc (.fvar y)) w) (formA k w) :=
  inst_formAExBody k (fvar_isLC x) (osucc_fvar_isLC y)

@[simp] private theorem inst_formAExBody_fvar_ozero (k x : Nat) (w : FOTerm orevkovSig) :
    (formAExBody k (.fvar x) ozero).inst w = .conj (atomR (.fvar x) ozero w) (formA k w) :=
  inst_formAExBody k (fvar_isLC x) ozero_isLC

@[simp] private theorem inst_formAExBody_ozero_fvar (k x : Nat) (w : FOTerm orevkovSig) :
    (formAExBody k ozero (.fvar x)).inst w = .conj (atomR ozero (.fvar x) w) (formA k w) :=
  inst_formAExBody k ozero_isLC (fvar_isLC x)

private def useAxR0FVar0 (k : Nat) :
    FOLKProof true ([formA k (.fvar 0)] ++ orevkovAxioms)
      [atomR (.fvar 0) ozero (osucc (.fvar 0))] :=
  let tail5 : List (FOForm orevkovSig) := [axRStep, axT0, axTStep, axD0, axDStep]
  let ctx := [formA k (.fvar 0)] ++ axR0 :: tail5
  let body := atomR (.bvar 0) ozero (osucc (.bvar 0))
  let concl := atomR (.fvar 0) ozero (osucc (.fvar 0))
  castL_defeq(
    FOLKProof.copyFromL [formA k (.fvar 0)] axR0 tail5
      (.allL body (.fvar 0) (fvar_isLC 0)
        (castL_defeq(FOLKProof.axHead concl ctx [], concl :: ctx, body.inst (.fvar 0) :: ctx))),
    ctx, [formA k (.fvar 0)] ++ orevkovAxioms)

private def useAxDStepFVar0 :
    FOLKProof true (atomD (.fvar 0) :: orevkovAxioms) [atomD (osucc (.fvar 0))] :=
  let pre6 : List (FOForm orevkovSig) :=
    [atomD (.fvar 0), axR0, axRStep, axT0, axTStep, axD0]
  let ctxL := pre6 ++ axDStep :: []
  let dLeaf : FOLKProof true ctxL [atomD (.fvar 0), atomD (osucc (.fvar 0))] :=
    mk_ax0(ctxL, atomD (.fvar 0), [atomD (osucc (.fvar 0))], 0, by decide)
  let impForm := FOForm.impl (atomD (.fvar 0)) (atomD (osucc (.fvar 0)))
  let dImpl : FOLKProof true (impForm :: ctxL) [atomD (osucc (.fvar 0))] :=
    .implL (atomD (.fvar 0)) (atomD (osucc (.fvar 0))) dLeaf
      (FOLKProof.axHead (atomD (osucc (.fvar 0))) ctxL [])
  let body := FOForm.impl (atomD (.bvar 0)) (atomD (osucc (.bvar 0)))
  let dAll : FOLKProof true (axDStep :: ctxL) [atomD (osucc (.fvar 0))] :=
    .allL body (.fvar 0) (fvar_isLC 0)
      (castL_defeq(dImpl, impForm :: ctxL, body.inst (.fvar 0) :: ctxL))
  castL_defeq(FOLKProof.copyFromL pre6 axDStep [] dAll, ctxL, atomD (.fvar 0) :: orevkovAxioms)

private def useAxRStepInStepA (k : Nat) :
    FOLKProof true
      ([atomR (.fvar 2) (.fvar 0) (.fvar 3), formA k (.fvar 3),
        atomR (.fvar 1) (.fvar 0) (.fvar 2), formA k (.fvar 2),
        formA k (.fvar 1), formA (k + 1) (.fvar 0)] ++ orevkovAxioms)
      [atomR (.fvar 1) (osucc (.fvar 0)) (.fvar 3)] :=
  let fx : FOTerm orevkovSig := .fvar 0
  let fy : FOTerm orevkovSig := .fvar 1
  let fu : FOTerm orevkovSig := .fvar 2
  let fz : FOTerm orevkovSig := .fvar 3
  let pre6 : List (FOForm orevkovSig) :=
    [atomR fu fx fz, formA k fz, atomR fy fx fu, formA k fu, formA k fy, formA (k + 1) fx]
  let pre7 : List (FOForm orevkovSig) := pre6 ++ [axR0]
  let tailAx : List (FOForm orevkovSig) := [axT0, axTStep, axD0, axDStep]
  let ctxL : List (FOForm orevkovSig) := pre7 ++ axRStep :: tailAx
  let b₃ := FOForm.all (.all (.all
    (.impl (.conj (atomR (.bvar 3) (.bvar 2) (.bvar 1)) (atomR (.bvar 1) (.bvar 2) (.bvar 0)))
           (atomR (.bvar 3) (osucc (.bvar 2)) (.bvar 0)))))
  let b₂ := FOForm.all (.all
    (.impl (.conj (atomR fy (.bvar 2) (.bvar 1)) (atomR (.bvar 1) (.bvar 2) (.bvar 0)))
           (atomR fy (osucc (.bvar 2)) (.bvar 0))))
  let b₁ := FOForm.all
    (.impl (.conj (atomR fy fx (.bvar 1)) (atomR (.bvar 1) fx (.bvar 0)))
           (atomR fy (osucc fx) (.bvar 0)))
  let b₀ := FOForm.impl (.conj (atomR fy fx fu) (atomR fu fx (.bvar 0)))
                        (atomR fy (osucc fx) (.bvar 0))
  let concl := atomR fy (osucc fx) fz
  let dLeaf₁ : FOLKProof true ctxL [atomR fy fx fu, concl] :=
    mk_ax0(ctxL, atomR fy fx fu, [concl], 2,
      Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
  let dLeaf₂ : FOLKProof true ctxL [atomR fu fx fz, concl] :=
    mk_ax0(ctxL, atomR fu fx fz, [concl], 0, Nat.zero_lt_succ _)
  let impForm := FOForm.impl (.conj (atomR fy fx fu) (atomR fu fx fz)) concl
  let dImpl : FOLKProof true (impForm :: ctxL) [concl] :=
    FOLKProof.implL (.conj (atomR fy fx fu) (atomR fu fx fz)) concl
      (.conjR (atomR fy fx fu) (atomR fu fx fz) dLeaf₁ dLeaf₂)
      (FOLKProof.axHead concl ctxL [])
  let d₁ : FOLKProof true (.all b₀ :: ctxL) [concl] :=
    .allL b₀ fz (fvar_isLC 3) (castL_defeq(dImpl, impForm :: ctxL, b₀.inst fz :: ctxL))
  let d₂ : FOLKProof true (.all b₁ :: ctxL) [concl] :=
    .allL b₁ fu (fvar_isLC 2) (castL_defeq(d₁, .all b₀ :: ctxL, b₁.inst fu :: ctxL))
  let d₃ : FOLKProof true (.all b₂ :: ctxL) [concl] :=
    .allL b₂ fx (fvar_isLC 0) (castL_defeq(d₂, .all b₁ :: ctxL, b₂.inst fx :: ctxL))
  let d₄ : FOLKProof true (axRStep :: ctxL) [concl] :=
    .allL b₃ fy (fvar_isLC 1) (castL_defeq(d₃, .all b₂ :: ctxL, b₃.inst fy :: ctxL))
  castL_defeq(FOLKProof.copyFromL pre7 axRStep tailAx d₄, ctxL, pre6 ++ orevkovAxioms)

private def useAxTStepInReach (j c : Nat) :
    FOLKProof true
      ([atomR ozero (.fvar 0) (.fvar 1), formA c (.fvar 1),
        formA c ozero, atomT (onumeral j) (.fvar 0)] ++ orevkovAxioms)
      [atomT (osucc (onumeral j)) (.fvar 1)] :=
  let fm : FOTerm orevkovSig := .fvar 0
  let fw : FOTerm orevkovSig := .fvar 1
  let tk : FOTerm orevkovSig := onumeral j
  let pre4 : List (FOForm orevkovSig) :=
    [atomR ozero fm fw, formA c fw, formA c ozero, atomT tk fm]
  let pre7 : List (FOForm orevkovSig) := pre4 ++ [axR0, axRStep, axT0]
  let tailAx : List (FOForm orevkovSig) := [axD0, axDStep]
  let ctxL : List (FOForm orevkovSig) := pre7 ++ axTStep :: tailAx
  let c₂ := FOForm.all (.all
    (.impl (.conj (atomT (.bvar 2) (.bvar 1)) (atomR ozero (.bvar 1) (.bvar 0)))
           (atomT (osucc (.bvar 2)) (.bvar 0))))
  let c₁ := FOForm.all
    (.impl (.conj (atomT tk (.bvar 1)) (atomR ozero (.bvar 1) (.bvar 0)))
           (atomT (osucc tk) (.bvar 0)))
  let c₀ := FOForm.impl (.conj (atomT tk fm) (atomR ozero fm (.bvar 0)))
                        (atomT (osucc tk) (.bvar 0))
  have hc₂ : c₂.inst tk = .all c₁ := by
    simp only [c₂, c₁, FOForm.inst, FOForm.openRec, atomT, atomR, ozero, osucc,
      openRecTermList, openFOTerm, Nat.lt_irrefl, ↓reduceIte]
    rfl
  have hc₁ : c₁.inst fm = .all c₀ := by
    have h₁ := foTerm_openRec_of_lcAt fm (m := 0) (k := 1) (Nat.zero_le 1) tk (onumeral_isLC j)
    simp only [c₁, c₀, FOForm.inst, FOForm.openRec, atomT, atomR, ozero, osucc,
      openRecTermList, openFOTerm, Nat.lt_irrefl, ↓reduceIte, h₁]
    rfl
  have hc₀ : c₀.inst fw =
      .impl (.conj (atomT tk fm) (atomR ozero fm fw)) (atomT (osucc tk) fw) := by
    have h₁ := foTerm_openRec_of_lcAt fw (m := 0) (k := 0) (Nat.le_refl 0) tk (onumeral_isLC j)
    simp only [c₀, FOForm.inst, FOForm.openRec, atomT, atomR, ozero, osucc,
      openRecTermList, openFOTerm, Nat.lt_irrefl, ↓reduceIte, h₁]
    rfl
  let dLeaf₁ : FOLKProof true ctxL [atomT tk fm, atomT (osucc tk) fw] :=
    mk_ax0(ctxL, atomT tk fm, [atomT (osucc tk) fw], 3,
      Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))
  let dLeaf₂ : FOLKProof true ctxL [atomR ozero fm fw, atomT (osucc tk) fw] :=
    mk_ax0(ctxL, atomR ozero fm fw, [atomT (osucc tk) fw], 0, Nat.zero_lt_succ _)
  let dImpl : FOLKProof true (c₀.inst fw :: ctxL) [atomT (osucc tk) fw] :=
    (FOLKProof.implL (.conj (atomT tk fm) (atomR ozero fm fw)) (atomT (osucc tk) fw)
      (.conjR (atomT tk fm) (atomR ozero fm fw) dLeaf₁ dLeaf₂)
      (FOLKProof.axHead (atomT (osucc tk) fw) ctxL [])).castL (congrArg (· :: ctxL) hc₀.symm)
  let d₁ : FOLKProof true (.all c₀ :: ctxL) [atomT (osucc tk) fw] :=
    .allL c₀ fw (fvar_isLC 1) dImpl
  let d₂ : FOLKProof true (.all c₁ :: ctxL) [atomT (osucc tk) fw] :=
    .allL c₁ fm (fvar_isLC 0) (d₁.castL (congrArg (· :: ctxL) hc₁.symm))
  let d₃ : FOLKProof true (axTStep :: ctxL) [atomT (osucc tk) fw] :=
    .allL c₂ tk (onumeral_isLC j) (d₂.castL (congrArg (· :: ctxL) hc₂.symm))
  castL_defeq(FOLKProof.copyFromL pre7 axTStep tailAx d₃, ctxL, pre4 ++ orevkovAxioms)

/-- Constant-line (`≤ 49` inference nodes, non-recursive!) derivation of
`formA k (fvar 0) :: orevkovAxioms ⊢ [formA k (s(fvar 0))]` for every level `k : Nat`. -/
def proveStepAFVar0 : (k : Nat) →
    FOLKProof true (formA k (.fvar 0) :: orevkovAxioms) [formA k (osucc (.fvar 0))]
  | 0 =>
      castR_defeq(
        castL_defeq(useAxDStepFVar0,
          atomD (.fvar 0) :: orevkovAxioms, formA 0 (.fvar 0) :: orevkovAxioms),
        [atomD (osucc (.fvar 0))], [formA 0 (osucc (.fvar 0))])
  | k + 1 =>
      let fx : FOTerm orevkovSig := .fvar 0
      let fy : FOTerm orevkovSig := .fvar 1
      let fu : FOTerm orevkovSig := .fvar 2
      let fz : FOTerm orevkovSig := .fvar 3
      let goalEx : FOForm orevkovSig := .ex (formAExBody k fy (osucc fx))
      let ctx₆ : List (FOForm orevkovSig) :=
        [atomR fu fx fz, formA k fz, atomR fy fx fu, formA k fu, formA k fy, formA (k + 1) fx] ++
          orevkovAxioms
      -- Step 6: Witness `z := fvar 3` in `∃z (R(y, s(x), z) ∧ A_k(z))`
      let dWitnessZ : FOLKProof true ctx₆ [goalEx] :=
        .exR (formAExBody k fy (osucc fx)) fz (fvar_isLC 3)
          (castR (congrArg (· :: [])
              (inst_formAExBody (w := fz) k (fvar_isLC 1) (osucc_fvar_isLC 0)).symm)
            (.conjR (atomR fy (osucc fx) fz) (formA k fz)
              (useAxRStepInStepA k)
              (mk_ax0(ctx₆, formA k fz, [], 1, Nat.succ_lt_succ (Nat.zero_lt_succ _)))))
      -- Step 5: Unpack `∃z (R(u, x, z) ∧ A_k(z))` with fresh eigenvariable `3`
      let ctx₄ : List (FOForm orevkovSig) :=
        [atomR fy fx fu, formA k fu, formA k fy, formA (k + 1) fx] ++ orevkovAxioms
      let dUnpackZ : FOLKProof true (.ex (formAExBody k fu fx) :: ctx₄) [goalEx] :=
        .exL (formAExBody k fu fx) 3
          (by
            intro γ hγ hm
            simp only [ctx₄, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hγ
            rcases hγ with (rfl | rfl | rfl | rfl) | hax
            · simp [atomR, fy, fx, fu, FOForm.freeVars, termListFreeVars, FOTerm.freeVars] at hm
            · have := mem_freeVars_formA hm; simp [fu, FOTerm.freeVars] at this
            · have := mem_freeVars_formA hm; simp [fy, FOTerm.freeVars] at this
            · have := mem_freeVars_formA hm; simp [fx, FOTerm.freeVars] at this
            · exact orevkovAxioms_no_freeVars hax hm)
          (by
            intro δ hδ hm
            rw [List.mem_singleton.mp hδ] at hm
            simp [goalEx, FOForm.freeVars, freeVars_formAExBody, fy, fx, osucc,
              termListFreeVars, FOTerm.freeVars] at hm)
          (by
            intro hm
            simp [freeVars_formAExBody, fu, fx, FOTerm.freeVars] at hm)
          ((FOLKProof.conjL (atomR fu fx fz) (formA k fz) dWitnessZ).castL
            (congrArg (· :: ctx₄)
              (inst_formAExBody (w := fz) k (fvar_isLC 2) (fvar_isLC 0)).symm))
      -- Step 4: Instantiate `formA (k + 1) fx` (at index 3 of `ctx₄`) with `fu`
      let pre₃ : List (FOForm orevkovSig) := [atomR fy fx fu, formA k fu, formA k fy]
      let dUseA₂ : FOLKProof true ctx₄ [goalEx] :=
        FOLKProof.copyFromL pre₃ (formA (k + 1) fx) orevkovAxioms
          ((FOLKProof.allL (formABody k fx) fu (fvar_isLC 2)
            ((FOLKProof.implL (formA k fu) (.ex (formAExBody k fu fx))
              (mk_ax0(ctx₄, formA k fu, [goalEx], 1, Nat.succ_lt_succ (Nat.zero_lt_succ _)))
              dUnpackZ).castL
                (congrArg (· :: ctx₄) (inst_formABody (u := fu) k (fvar_isLC 0)).symm))).castL
            (congrArg (· :: ctx₄) (formA_succ_eq k fx).symm))
      -- Step 3: Unpack `∃u (R(y, x, u) ∧ A_k(u))` with fresh eigenvariable `2`
      let ctx₂ : List (FOForm orevkovSig) := [formA k fy, formA (k + 1) fx] ++ orevkovAxioms
      let dUnpackU : FOLKProof true (.ex (formAExBody k fy fx) :: ctx₂) [goalEx] :=
        .exL (formAExBody k fy fx) 2
          (by
            intro γ hγ hm
            simp only [ctx₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hγ
            rcases hγ with (rfl | rfl) | hax
            · have := mem_freeVars_formA hm; simp [fy, FOTerm.freeVars] at this
            · have := mem_freeVars_formA hm; simp [fx, FOTerm.freeVars] at this
            · exact orevkovAxioms_no_freeVars hax hm)
          (by
            intro δ hδ hm
            rw [List.mem_singleton.mp hδ] at hm
            simp [goalEx, FOForm.freeVars, freeVars_formAExBody, fy, fx, osucc,
              termListFreeVars, FOTerm.freeVars] at hm)
          (by
            intro hm
            simp [freeVars_formAExBody, fy, fx, FOTerm.freeVars] at hm)
          ((FOLKProof.conjL (atomR fy fx fu) (formA k fu) dUseA₂).castL
            (congrArg (· :: ctx₂)
              (inst_formAExBody (w := fu) k (fvar_isLC 1) (fvar_isLC 0)).symm))
      -- Step 2: Instantiate `formA (k + 1) fx` (at index 1 of `ctx₂`) with `fy`
      let dUseA₁ : FOLKProof true ctx₂ [goalEx] :=
        FOLKProof.copyFromL [formA k fy] (formA (k + 1) fx) orevkovAxioms
          ((FOLKProof.allL (formABody k fx) fy (fvar_isLC 1)
            ((FOLKProof.implL (formA k fy) (.ex (formAExBody k fy fx))
              (FOLKProof.axHead (formA k fy) ([formA (k + 1) fx] ++ orevkovAxioms) [goalEx])
              dUnpackU).castL
                (congrArg (· :: ctx₂) (inst_formABody (u := fy) k (fvar_isLC 0)).symm))).castL
            (congrArg (· :: ctx₂) (formA_succ_eq k fx).symm))
      -- Step 1: Introduce `∀y (A_k(y) → goalEx)` with fresh eigenvariable `1`
      let dImplR : FOLKProof true (formA (k + 1) fx :: orevkovAxioms)
          [(formABody k (osucc fx)).inst fy] :=
        castR (congrArg (· :: []) (inst_formABody (u := fy) k (osucc_fvar_isLC 0)).symm)
          (.implR (formA k fy) goalEx dUseA₁)
      castR (congrArg (· :: []) (formA_succ_eq k (osucc fx)).symm)
        (.allR (formABody k (osucc fx)) 1
          (by
            intro γ hγ hm
            rcases List.mem_cons.mp hγ with rfl | hax
            · have := mem_freeVars_formA hm; simp [fx, FOTerm.freeVars] at this
            · exact orevkovAxioms_no_freeVars hax hm)
          (fun _ h => nomatch h)
          (by
            intro hm
            simp [freeVars_formABody, fx, osucc, termListFreeVars, FOTerm.freeVars] at hm)
          dImplR)

/-- Constant-line (`≤ 58` inference nodes, non-recursive!) derivation of
`orevkovAxioms ⊢ [formA k 0]` for every level `k : Nat`. -/
def proveZeroA : (k : Nat) → FOLKProof true orevkovAxioms [formA k ozero]
  | 0 =>
      castR_defeq(mk_ax0(orevkovAxioms, axD0, [], 4, by decide), [axD0], [formA 0 ozero])
  | k + 1 =>
      let fy : FOTerm orevkovSig := .fvar 0
      let dConj : FOLKProof true (formA k fy :: orevkovAxioms)
          [(formAExBody k fy ozero).inst (osucc fy)] :=
        castR (congrArg (· :: [])
            (inst_formAExBody (w := osucc fy) k (fvar_isLC 0) ozero_isLC).symm)
          (.conjR (atomR fy ozero (osucc fy)) (formA k (osucc fy))
            (useAxR0FVar0 k)
            (proveStepAFVar0 k))
      let dEx : FOLKProof true (formA k fy :: orevkovAxioms) [.ex (formAExBody k fy ozero)] :=
        .exR (formAExBody k fy ozero) (osucc fy) (osucc_fvar_isLC 0) dConj
      let dImpl : FOLKProof true orevkovAxioms [(formABody k ozero).inst fy] :=
        castR (congrArg (· :: []) (inst_formABody (u := fy) k ozero_isLC).symm)
          (.implR (formA k fy) (.ex (formAExBody k fy ozero)) dEx)
      castR (congrArg (· :: []) (formA_succ_eq k ozero).symm)
        (.allR (formABody k ozero) 0
          (fun _ hγ => orevkovAxioms_no_freeVars hγ)
          (fun _ h => nomatch h)
          (by simp [freeVars_formABody, ozero, FOTerm.freeVars, termListFreeVars])
          dImpl)

/-- Inductive cut-enabled derivation of `orevkovAxioms ⊢ [∃w (T(s^j(0), w) ∧ A_c(w))]` in `O(j)`
inference lines. -/
def proveReachTower : (j c : Nat) → FOLKProof true orevkovAxioms [reachGoal j c]
  | 0, c =>
      let dAx : FOLKProof true orevkovAxioms [atomT (onumeral 0) ozero] :=
        castR_defeq(mk_ax0(orevkovAxioms, axT0, [], 2, by decide), [axT0],
          [atomT (onumeral 0) ozero])
      let dConj : FOLKProof true orevkovAxioms [(reachGoalBody 0 c).inst ozero] :=
        castR (congrArg (· :: []) (inst_reachGoalBody 0 c ozero).symm)
          (.conjR (atomT (onumeral 0) ozero) (formA c ozero)
            dAx
            (proveZeroA c))
      .exR (reachGoalBody 0 c) ozero ozero_isLC dConj
  | j + 1, c =>
      let fm : FOTerm orevkovSig := .fvar 0
      let fw : FOTerm orevkovSig := .fvar 1
      let goal : FOForm orevkovSig := reachGoal (j + 1) c
      let prev : FOForm orevkovSig := reachGoal j (c + 1)
      -- Innermost witness `w := fvar 1` for `∃w (T(s(s^j(0)), w) ∧ A_c(w))`
      let ctx₄ : List (FOForm orevkovSig) :=
        [atomR ozero fm fw, formA c fw, formA c ozero, atomT (onumeral j) fm] ++ orevkovAxioms
      let dTStep : FOLKProof true ctx₄ [atomT (onumeral (j + 1)) fw] :=
        castR_defeq(useAxTStepInReach j c, [atomT (osucc (onumeral j)) fw],
          [atomT (onumeral (j + 1)) fw])
      let dWitnessW : FOLKProof true ctx₄ [goal] :=
        .exR (reachGoalBody (j + 1) c) fw (fvar_isLC 1)
          (castR (congrArg (· :: []) (inst_reachGoalBody (j + 1) c fw).symm)
            (.conjR (atomT (onumeral (j + 1)) fw) (formA c fw)
              dTStep
              (mk_ax0(ctx₄, formA c fw, [], 1, Nat.succ_lt_succ (Nat.zero_lt_succ _)))))
      -- Unpack `∃w (R(0, m, w) ∧ A_c(w))` with fresh eigenvariable `1`
      let ctx₂ : List (FOForm orevkovSig) :=
        [formA c ozero, atomT (onumeral j) fm] ++ orevkovAxioms
      let dUnpackW : FOLKProof true (.ex (formAExBody c ozero fm) :: ctx₂) [goal] :=
        .exL (formAExBody c ozero fm) 1
          (by
            intro γ hγ hm
            simp only [ctx₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hγ
            rcases hγ with (rfl | rfl) | hax
            · have := mem_freeVars_formA hm
              simp [ozero, FOTerm.freeVars, termListFreeVars] at this
            · simp [atomT, fm, FOForm.freeVars, termListFreeVars, FOTerm.freeVars,
                onumeral_freeVars] at hm
            · exact orevkovAxioms_no_freeVars hax hm)
          (by
            intro δ hδ hm
            rw [List.mem_singleton.mp hδ] at hm
            simp [goal, reachGoal_freeVars] at hm)
          (by
            intro hm
            simp [freeVars_formAExBody, ozero, fm, FOTerm.freeVars, termListFreeVars] at hm)
          ((FOLKProof.conjL (atomR ozero fm fw) (formA c fw) dWitnessW).castL
            (congrArg (· :: ctx₂)
              (inst_formAExBody (w := fw) c ozero_isLC (fvar_isLC 0)).symm))
      -- Pull `formA (c + 1) fm` to head and instantiate at `0`
      let ctx₃ : List (FOForm orevkovSig) :=
        [formA c ozero, atomT (onumeral j) fm, formA (c + 1) fm] ++ orevkovAxioms
      let dUseAm : FOLKProof true ctx₃ [goal] :=
        FOLKProof.pullL [formA c ozero, atomT (onumeral j) fm] (formA (c + 1) fm) orevkovAxioms
          ((FOLKProof.allL (formABody c fm) ozero ozero_isLC
            ((FOLKProof.implL (formA c ozero) (.ex (formAExBody c ozero fm))
              (FOLKProof.axHead (formA c ozero) ([atomT (onumeral j) fm] ++ orevkovAxioms) [goal])
              dUnpackW).castL
                (congrArg (· :: ctx₂) (inst_formABody (u := ozero) c (fvar_isLC 0)).symm))).castL
            (congrArg (· :: ctx₂) (formA_succ_eq c fm).symm))
      -- Cut on `formA c ozero` using `proveZeroA c`
      let ctx₁ : List (FOForm orevkovSig) :=
        [atomT (onumeral j) fm, formA (c + 1) fm] ++ orevkovAxioms
      let dZeroWeak : FOLKProof true ctx₁ [formA c ozero, goal] :=
        .permR [] goal (formA c ozero) []
          (.weakR goal (.weakL (atomT (onumeral j) fm) (.weakL (formA (c + 1) fm) (proveZeroA c))))
      let dCutZero : FOLKProof true ctx₁ [goal] :=
        .cut rfl (formA c ozero) dZeroWeak dUseAm
      -- Unpack `prev = ∃m (T(s^j(0), m) ∧ A_{c+1}(m))` with fresh eigenvariable `0`
      let dUnpackM : FOLKProof true (prev :: orevkovAxioms) [goal] :=
        .exL (reachGoalBody j (c + 1)) 0
          (fun _ hγ => orevkovAxioms_no_freeVars hγ)
          (by
            intro δ hδ hm
            rw [List.mem_singleton.mp hδ] at hm
            simp [goal, reachGoal_freeVars] at hm)
          (by simp [reachGoalBody_freeVars])
          ((FOLKProof.conjL (atomT (onumeral j) fm) (formA (c + 1) fm) dCutZero).castL
            (congrArg (· :: orevkovAxioms) (inst_reachGoalBody j (c + 1) fm).symm))
      -- Outer cut on `prev` using recursive `proveReachTower j (c + 1)`
      let dPrevWeak : FOLKProof true orevkovAxioms [prev, goal] :=
        .permR [] goal prev [] (.weakR goal (proveReachTower j (c + 1)))
      .cut rfl prev dPrevWeak dUnpackM

/-- **Orevkov's Cut-Enabled Derivation (`orevkovCutProof n`):**
Explicit `LK`-with-cut proof of `orevkovAxioms ⊢ [towerGoal n]` (`∃w, T(s^{n+1}(0), w) ∧ D(w)`). -/
def orevkovCutProof (n : Nat) : FOLKProof true orevkovAxioms [towerGoal n] :=
  proveReachTower (n + 1) 0

private theorem proveStepAFVar0_lines (k : Nat) :
    (proveStepAFVar0 k).proofLines ≤ 49 := by
  cases k with
  | zero =>
      dsimp only [proveStepAFVar0, useAxDStepFVar0]
      simp only [proofLines_castR, FOLKProof.proofLines_castL, FOLKProof.proofLines_copyFromL,
        FOLKProof.proofLines, proofLines_axHead, List.length_cons, List.length_nil]
      omega
  | succ k =>
      dsimp only [proveStepAFVar0, useAxRStepInStepA]
      simp only [FOLKProof.proofLines, proofLines_axHead, proofLines_castR,
        FOLKProof.proofLines_castL, FOLKProof.proofLines_copyFromL,
        List.length_cons, List.length_nil, List.length_append]
      omega

private theorem proveZeroA_lines (k : Nat) :
    (proveZeroA k).proofLines ≤ 58 := by
  cases k with
  | zero =>
      dsimp only [proveZeroA]
      simp only [proofLines_castR, FOLKProof.proofLines]
      omega
  | succ k =>
      have hs := proveStepAFVar0_lines k
      dsimp only [proveZeroA, useAxR0FVar0]
      simp only [FOLKProof.proofLines, proofLines_axHead, proofLines_castR,
        FOLKProof.proofLines_castL, FOLKProof.proofLines_copyFromL,
        List.length_cons, List.length_nil]
      generalize (proveStepAFVar0 k).proofLines = ls at *
      omega

private theorem proveReachTower_lines :
    ∀ (j c : Nat), (proveReachTower j c).proofLines ≤ 102 * j + 61
  | 0, c => by
      have hz := proveZeroA_lines c
      dsimp only [proveReachTower]
      simp only [FOLKProof.proofLines, proofLines_castR]
      generalize (proveZeroA c).proofLines = lz at *
      omega
  | j + 1, c => by
      have ih := proveReachTower_lines j (c + 1)
      have hz := proveZeroA_lines c
      dsimp only [proveReachTower, useAxTStepInReach, FOLKProof.pullL]
      simp only [FOLKProof.proofLines, proofLines_axHead, proofLines_castR,
        FOLKProof.proofLines_castL, FOLKProof.proofLines_copyFromL,
        FOLKProof.proofLines_bubbleLeft, List.length_cons, List.length_nil, List.length_append]
      generalize (proveReachTower j (c + 1)).proofLines = lr at *
      generalize (proveZeroA c).proofLines = lz at *
      omega

/-- **Theorem 2a — Linear Line Upper Bound WITH Cut (`orevkovCutProof_lines_linear`):**
`orevkovCutProof n` has at most `102 * n + 163` inference lines (`O(n)` lines!). -/
theorem orevkovCutProof_lines_linear (n : Nat) :
    (orevkovCutProof n).proofLines ≤ 102 * n + 163 := by
  dsimp only [orevkovCutProof, towerGoal]
  have h := proveReachTower_lines (n + 1) 0
  generalize (proveReachTower (n + 1) 0).proofLines = lr at *
  omega

private theorem proveStepAFVar0_cutRank (k : Nat) :
    (proveStepAFVar0 k).cutRank = 0 := by
  cases k with
  | zero =>
      dsimp only [proveStepAFVar0, useAxDStepFVar0]
      simp [cutRank_castR, FOLKProof.cutRank_castL, FOLKProof.cutRank_copyFromL,
        FOLKProof.cutRank, cutRank_axHead]
  | succ k =>
      dsimp only [proveStepAFVar0, useAxRStepInStepA]
      simp [FOLKProof.cutRank, cutRank_axHead, cutRank_castR,
        FOLKProof.cutRank_castL, FOLKProof.cutRank_copyFromL]

private theorem proveZeroA_cutRank (k : Nat) :
    (proveZeroA k).cutRank = 0 := by
  cases k with
  | zero =>
      dsimp only [proveZeroA]
      simp [cutRank_castR, FOLKProof.cutRank]
  | succ k =>
      dsimp only [proveZeroA, useAxR0FVar0]
      simp [FOLKProof.cutRank, cutRank_axHead, cutRank_castR,
        FOLKProof.cutRank_castL, FOLKProof.cutRank_copyFromL, proveStepAFVar0_cutRank]

private theorem proveReachTower_cutRank :
    ∀ (j c : Nat), (proveReachTower j c).cutRank ≤ 4 * (j + c) + 3
  | 0, c => by
      dsimp only [proveReachTower]
      simp only [FOLKProof.cutRank, cutRank_castR, proveZeroA_cutRank, Nat.max_self]
      exact Nat.zero_le _
  | j + 1, c => by
      have ih := proveReachTower_cutRank j (c + 1)
      have ih' : (proveReachTower j (c + 1)).cutRank ≤ 4 * (j + 1 + c) + 3 := by
        generalize (proveReachTower j (c + 1)).cutRank = cr at *
        omega
      have hprev : (reachGoal j (c + 1)).rank + 1 ≤ 4 * (j + 1 + c) + 3 := by
        rw [reachGoal_rank]; omega
      have hzero : (formA c ozero).rank + 1 ≤ 4 * (j + 1 + c) + 3 := by
        rw [formA_rank]; omega
      dsimp only [proveReachTower, useAxTStepInReach, FOLKProof.pullL]
      simp only [FOLKProof.cutRank, cutRank_axHead, cutRank_castR,
        FOLKProof.cutRank_castL, FOLKProof.cutRank_copyFromL,
        FOLKProof.cutRank_bubbleLeft, proveZeroA_cutRank, Nat.max_zero]
      repeat' apply Nat.max_le.mpr; constructor
      all_goals
        first
        | exact ih'
        | exact hprev
        | exact hzero

/-- **Cut-Rank Bound (`orevkovCutProof_cutRank`):**
`orevkovCutProof n` has linear Gentzen cut-rank `≤ 4 * n + 7`. -/
theorem orevkovCutProof_cutRank (n : Nat) :
    (orevkovCutProof n).cutRank ≤ 4 * n + 7 := by
  dsimp only [orevkovCutProof, towerGoal]
  have h := proveReachTower_cutRank (n + 1) 0
  generalize (proveReachTower (n + 1) 0).cutRank = cr at *
  omega

private theorem nat_max_eq_max (a b : Nat) : Nat.max a b = max a b := rfl

private theorem maxSeqNode_copyFromL_bound {Γ₁ Γ₂ Δ : List (FOForm orevkovSig)}
    {φ : FOForm orevkovSig} {d : FOLKProof true (φ :: (Γ₁ ++ φ :: Γ₂)) Δ} {B : Nat}
    (hseq : 1 + sequentSize (φ :: φ :: (Γ₁ ++ Γ₂)) Δ ≤ B) (hd : d.maxSeqNode ≤ B) :
    (FOLKProof.copyFromL Γ₁ φ Γ₂ d).maxSeqNode ≤ B :=
  Nat.le_trans (FOLKProof.maxSeqNode_copyFromL_le Γ₁ φ Γ₂ d) (Nat.max_le.mpr ⟨hseq, hd⟩)

private theorem maxSeqNode_pullL_bound {Γ₁ Γ₂ Δ : List (FOForm orevkovSig)}
    {φ : FOForm orevkovSig} {d : FOLKProof true (φ :: (Γ₁ ++ Γ₂)) Δ} {B : Nat}
    (hseq : 1 + sequentSize ([] ++ φ :: (Γ₁ ++ Γ₂)) Δ ≤ B) (hd : d.maxSeqNode ≤ B) :
    (FOLKProof.pullL Γ₁ φ Γ₂ d).maxSeqNode ≤ B :=
  Nat.le_trans (FOLKProof.maxSeqNode_bubbleLeft_le [] Γ₁ φ Γ₂ d) (Nat.max_le.mpr ⟨hseq, hd⟩)

private theorem maxSeqNode_useAxRStepInStepA (k : Nat) :
    (useAxRStepInStepA k).maxSeqNode ≤ 220 * 2 ^ (k + 1) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have ha_fx := formA_size_le (k + 1) (.fvar 0)
  have ha_fy := formA_size_le k (.fvar 1)
  have ha_fu := formA_size_le k (.fvar 2)
  have ha_fz := formA_size_le k (.fvar 3)
  simp only [FOTerm.size] at ha_fx ha_fy ha_fu ha_fz
  dsimp only [useAxRStepInStepA]
  rw [FOLKProof.maxSeqNode_castL]
  refine Nat.le_trans (FOLKProof.maxSeqNode_copyFromL_le _ _ _ _) ?_
  simp only [FOLKProof.maxSeqNode_castL, FOLKProof.maxSeqNode, maxSeqNode_axHead]
  simp only [List.append_eq, List.nil_append, List.cons_append, sequentSize, formListSize_append,
    formListSize, axR0, axRStep, axT0, axTStep, axD0, axDStep, atomR, atomT, atomD,
    ozero_size, osucc_size, FOForm.size, termListSize, FOTerm.size]
  generalize (formA (k + 1) (.fvar 0)).size = sfx at *
  generalize (formA k (.fvar 1)).size = sfy at *
  generalize (formA k (.fvar 2)).size = sfu at *
  generalize (formA k (.fvar 3)).size = sfz at *
  generalize 2 ^ (k + 1) = pk1 at *
  generalize 2 ^ k = pk at *
  repeat' apply Nat.max_le.mpr; constructor
  all_goals omega

private theorem maxSeqNode_useAxR0FVar0 (k : Nat) :
    (useAxR0FVar0 k).maxSeqNode ≤ 220 * 2 ^ (k + 1) := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have ha_fy := formA_size_le k (.fvar 0)
  simp only [FOTerm.size] at ha_fy
  dsimp only [useAxR0FVar0]
  rw [FOLKProof.maxSeqNode_castL]
  refine Nat.le_trans (FOLKProof.maxSeqNode_copyFromL_le _ _ _ _) ?_
  simp only [FOLKProof.maxSeqNode_castL, FOLKProof.maxSeqNode, maxSeqNode_axHead]
  simp only [List.append_eq, List.nil_append, List.cons_append, sequentSize, formListSize_append,
    formListSize, axR0, axRStep, axT0, axTStep, axD0, axDStep, atomR, atomT, atomD,
    ozero_size, osucc_size, FOForm.size, termListSize, FOTerm.size]
  generalize (formA k (.fvar 0)).size = sfy at *
  generalize 2 ^ (k + 1) = pk1 at *
  generalize 2 ^ k = pk at *
  repeat' apply Nat.max_le.mpr; constructor
  all_goals omega

private theorem maxSeqNode_useAxTStepInReach (j c : Nat) :
    (useAxTStepInReach j c).maxSeqNode ≤ 300 * 2 ^ (j + 1 + c) + 12 * (j + 1) := by
  have hpow_c : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
  have hpow_le : 2 * 2 ^ c ≤ 2 ^ (j + 1 + c) := by
    have hle : c + 1 ≤ j + 1 + c := by omega
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) hle
    rw [Nat.pow_succ] at hp; omega
  have ha_z := formA_size_le c ozero
  have ha_fw := formA_size_le c (.fvar 1)
  simp only [ozero_size, FOTerm.size] at ha_z ha_fw
  dsimp only [useAxTStepInReach]
  rw [FOLKProof.maxSeqNode_castL]
  refine Nat.le_trans (FOLKProof.maxSeqNode_copyFromL_le _ _ _ _) ?_
  simp only [FOLKProof.maxSeqNode_castL, FOLKProof.maxSeqNode, maxSeqNode_axHead]
  simp only [List.append_eq, List.nil_append, List.cons_append, sequentSize, formListSize_append,
    formListSize, axR0, axRStep, axT0, axTStep, axD0, axDStep, atomT, atomR, atomD,
    ozero_size, osucc_size, FOForm.size, termListSize, FOTerm.size, onumeral_size]
  generalize (formA c ozero).size = sz at *
  generalize (formA c (.fvar 1)).size = sfw at *
  generalize 2 ^ (j + 1 + c) = pjc at *
  generalize 2 ^ c = pc at *
  repeat' apply Nat.max_le.mpr; constructor
  all_goals omega

private theorem maxSeqNode_proveStepAFVar0 (k : Nat) :
    (proveStepAFVar0 k).maxSeqNode ≤ 220 * 2 ^ k := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  cases k with
  | zero =>
      dsimp only [proveStepAFVar0, useAxDStepFVar0]
      rw [maxSeqNode_castR, FOLKProof.maxSeqNode_castL, FOLKProof.maxSeqNode_castL]
      refine Nat.le_trans (FOLKProof.maxSeqNode_copyFromL_le _ _ _ _) ?_
      simp only [FOLKProof.maxSeqNode_castL, FOLKProof.maxSeqNode, maxSeqNode_axHead,
        List.append_eq, List.nil_append, List.cons_append, sequentSize, formListSize_append,
        formListSize, axR0, axRStep, axT0, axTStep, axD0, axDStep, atomR, atomT, atomD,
        ozero_size, osucc_size, FOForm.size, termListSize, FOTerm.size]
      decide
  | succ k =>
      have hs0 := formASchema_size_eq k
      have hs1 := formASchema_size_eq (k + 1)
      have ha_fx := formA_size_le (k + 1) (.fvar 0)
      have ha_sfx := formA_size_le (k + 1) (osucc (.fvar 0))
      have ha_fy := formA_size_le k (.fvar 1)
      have ha_fu := formA_size_le k (.fvar 2)
      have ha_fz := formA_size_le k (.fvar 3)
      simp only [osucc_size, FOTerm.size] at ha_fx ha_sfx ha_fy ha_fu ha_fz
      have hax := formListSize_orevkovAxioms
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hmr := maxSeqNode_useAxRStepInStepA k
      dsimp only [proveStepAFVar0]
      generalize useAxRStepInStepA k = dR at hmr ⊢
      repeat' first
        | refine And.intro ?_ ?_
        | exact hmr
        | apply maxSeqNode_copyFromL_bound
        | simp only [FOLKProof.maxSeqNode_castL, maxSeqNode_castR, FOLKProof.maxSeqNode,
            maxSeqNode_axHead, nat_max_eq_max, Nat.max_le]
      all_goals (
        try simp only [inst_formABody_fvar, inst_formABody_ozero, inst_formABody_osucc_fvar,
          inst_formAExBody_fvar_fvar, inst_formAExBody_fvar_osucc,
          inst_formAExBody_fvar_ozero, inst_formAExBody_ozero_fvar]
        simp only [List.append_eq, List.nil_append, List.cons_append, formABody, formAExBody,
          atomR, ozero_size, osucc_size, sequentSize, formListSize_append, formListSize, hax,
          FOForm.size, termListSize, FOTerm.size]
        clear hmr dR hax
        generalize (formASchema (k + 1)).size = s1 at *
        generalize (formASchema k).size = s0 at *
        generalize (formA (k + 1) (osucc (.fvar 0))).size = ssfx at *
        generalize (formA (k + 1) (.fvar 0)).size = sfx at *
        generalize (formA k (.fvar 1)).size = sfy at *
        generalize (formA k (.fvar 2)).size = sfu at *
        generalize (formA k (.fvar 3)).size = sfz at *
        generalize 2 ^ (k + 1) = pk1 at *
        generalize 2 ^ k = pk at *
        omega)

private theorem maxSeqNode_proveZeroA (k : Nat) :
    (proveZeroA k).maxSeqNode ≤ 220 * 2 ^ k := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  cases k with
  | zero =>
      dsimp only [proveZeroA]
      simp only [maxSeqNode_castR, FOLKProof.maxSeqNode, sequentSize, formListSize,
        formListSize_orevkovAxioms, axD0, atomD, ozero_size, FOForm.size, termListSize]
      decide
  | succ k =>
      have hs : (proveStepAFVar0 k).maxSeqNode ≤ 220 * 2 ^ (k + 1) := by
        have h1 := maxSeqNode_proveStepAFVar0 k
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        generalize (proveStepAFVar0 k).maxSeqNode = ms at *
        generalize 2 ^ (k + 1) = pk1 at *
        generalize 2 ^ k = pk at *
        omega
      have hmr := maxSeqNode_useAxR0FVar0 k
      have hschema := formASchema_size_eq k
      have ha_z := formA_size_le (k + 1) ozero
      have ha_fy := formA_size_le k (.fvar 0)
      have ha_sfy := formA_size_le k (osucc (.fvar 0))
      simp only [ozero_size, osucc_size, FOTerm.size] at ha_z ha_fy ha_sfy
      have hax := formListSize_orevkovAxioms
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      dsimp only [proveZeroA]
      generalize useAxR0FVar0 k = dR0 at hmr ⊢
      generalize proveStepAFVar0 k = dStep at hs ⊢
      repeat' first
        | refine And.intro ?_ ?_
        | exact hmr
        | exact hs
        | simp only [maxSeqNode_castR, FOLKProof.maxSeqNode, nat_max_eq_max, Nat.max_le]
      all_goals (
        try simp only [inst_formABody_ozero, inst_formAExBody_fvar_ozero]
        simp only [List.append_eq, List.nil_append, List.cons_append, formABody, formAExBody,
          atomR, ozero_size, osucc_size, sequentSize, formListSize_append, formListSize, hax,
          FOForm.size, termListSize, FOTerm.size]
        clear hmr dR0 hs dStep hax
        generalize (formASchema k).size = s0 at *
        generalize (formA (k + 1) ozero).size = sz1 at *
        generalize (formA k (osucc (.fvar 0))).size = ssfy at *
        generalize (formA k (.fvar 0)).size = sfy at *
        generalize 2 ^ (k + 1) = pk1 at *
        generalize 2 ^ k = pk at *
        omega)

private theorem maxSeqNode_proveReachTower :
    ∀ (j c : Nat), (proveReachTower j c).maxSeqNode ≤ 300 * 2 ^ (j + c) + 12 * j
  | 0, c => by
      have hz : (proveZeroA c).maxSeqNode ≤ 300 * 2 ^ c := by
        have h1 := maxSeqNode_proveZeroA c
        generalize (proveZeroA c).maxSeqNode = mz at *
        generalize 2 ^ c = pc at *
        omega
      have hpow : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have hschema := formASchema_size_eq c
      have ha_z := formA_size_le c ozero
      simp only [ozero_size] at ha_z
      have hax := formListSize_orevkovAxioms
      dsimp only [proveReachTower]
      generalize proveZeroA c = dZero at hz ⊢
      repeat' first
        | refine And.intro ?_ ?_
        | exact hz
        | simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, maxSeqNode_castR,
            FOLKProof.maxSeqNode, nat_max_eq_max, Nat.max_le]
      all_goals (
        try simp only [inst_reachGoalBody]
        simp only [List.append_eq, List.nil_append, List.cons_append, reachGoal, reachGoalBody,
          axT0, atomT, onumeral, ozero_size, sequentSize, formListSize_append, formListSize,
          hax, FOForm.size, termListSize, FOTerm.size]
        clear hz dZero hax
        generalize (formASchema c).size = sc at *
        generalize (formA c ozero).size = sz at *
        generalize 2 ^ c = pc at *
        omega)
  | j + 1, c => by
      have ih_bound :
          (proveReachTower j (c + 1)).maxSeqNode ≤ 300 * 2 ^ (j + 1 + c) + 12 * (j + 1) := by
        have ih := maxSeqNode_proveReachTower j (c + 1)
        have heq_jc : j + (c + 1) = j + 1 + c := by omega
        rw [heq_jc] at ih
        generalize (proveReachTower j (c + 1)).maxSeqNode = mr at *
        generalize 2 ^ (j + 1 + c) = pjc at *
        omega
      have hpow_c : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have hpow_le : 2 * 2 ^ c ≤ 2 ^ (j + 1 + c) := by
        have hle : c + 1 ≤ j + 1 + c := by omega
        have hp := Nat.pow_le_pow_right (n := 2) (by decide) hle
        rw [Nat.pow_succ] at hp; omega
      have hz_bound : (proveZeroA c).maxSeqNode ≤ 300 * 2 ^ (j + 1 + c) + 12 * (j + 1) := by
        have hz := maxSeqNode_proveZeroA c
        generalize (proveZeroA c).maxSeqNode = mz at *
        generalize 2 ^ (j + 1 + c) = pjc at *
        generalize 2 ^ c = pc at *
        omega
      have hmt := maxSeqNode_useAxTStepInReach j c
      have hsc := formASchema_size_eq c
      have hsc1 := formASchema_size_eq (c + 1)
      have ha_z := formA_size_le c ozero
      have ha_fw := formA_size_le c (.fvar 1)
      have ha1_fm := formA_size_le (c + 1) (.fvar 0)
      simp only [ozero_size, FOTerm.size] at ha_z ha_fw ha1_fm
      have hax := formListSize_orevkovAxioms
      have h2c1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
      dsimp only [proveReachTower]
      generalize useAxTStepInReach j c = dTS at hmt ⊢
      generalize proveReachTower j (c + 1) = dPrev at ih_bound ⊢
      generalize proveZeroA c = dZero at hz_bound ⊢
      repeat' first
        | refine And.intro ?_ ?_
        | exact hmt
        | exact ih_bound
        | exact hz_bound
        | apply maxSeqNode_pullL_bound
        | simp only [FOLKProof.maxSeqNode_castL, maxSeqNode_castR, FOLKProof.maxSeqNode,
            maxSeqNode_axHead, nat_max_eq_max, Nat.max_le]
      all_goals (
        try simp only [inst_reachGoalBody, inst_formABody_fvar, inst_formAExBody_ozero_fvar]
        simp only [List.append_eq, List.nil_append, List.cons_append, reachGoal, reachGoalBody,
          formABody, formAExBody, atomT, atomR, ozero_size, osucc_size, sequentSize,
          formListSize_append, formListSize, hax, FOForm.size, termListSize, FOTerm.size,
          onumeral_size]
        clear hmt dTS ih_bound dPrev hz_bound dZero hax
        generalize (formASchema (c + 1)).size = sc1 at *
        generalize (formASchema c).size = sc at *
        generalize (formA (c + 1) (.fvar 0)).size = s1fm at *
        generalize (formA c (.fvar 1)).size = sfw at *
        generalize (formA c ozero).size = sz at *
        generalize 2 ^ (j + 1 + c) = pjc at *
        generalize 2 ^ (c + 1) = pc1 at *
        generalize 2 ^ c = pc at *
        omega)

/-- **Theorem 2b — Elementary Symbol-Size Upper Bound WITH Cut (`orevkovCutProof_size_bound`):**
`orevkovCutProof n` has full syntactic symbol size `≤ 331000 * (n + 1) * 3 ^ n`. -/
theorem orevkovCutProof_size_bound (n : Nat) :
    (orevkovCutProof n).proofSize ≤ 331000 * (n + 1) * 3 ^ n := by
  have hlines := orevkovCutProof_lines_linear n
  have hlines_le : (orevkovCutProof n).proofLines ≤ 265 * (n + 1) := by
    generalize (orevkovCutProof n).proofLines = pl at *
    omega
  have hmax := maxSeqNode_proveReachTower (n + 1) 0
  rw [Nat.add_zero] at hmax
  have hn_pow : n + 1 ≤ 2 ^ n := lt_two_pow_self n
  have hmax_le : (orevkovCutProof n).maxSeqNode ≤ 624 * 2 ^ n := by
    dsimp only [orevkovCutProof, towerGoal]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    generalize (proveReachTower (n + 1) 0).maxSeqNode = pm at *
    generalize 2 ^ (n + 1) = pn1 at *
    generalize 2 ^ n = pn at *
    omega
  have hprod := (orevkovCutProof n).proofSize_le_proofLines_mul hmax_le
  have hmul : (orevkovCutProof n).proofLines * (624 * 2 ^ n) ≤
      (265 * (n + 1)) * (624 * 2 ^ n) :=
    Nat.mul_le_mul_right _ hlines_le
  have hlin3 := linear_mul_two_pow_le_three_pow n
  calc
    (orevkovCutProof n).proofSize
        ≤ (265 * (n + 1)) * (624 * 2 ^ n) := Nat.le_trans hprod hmul
    _ = 165360 * ((n + 1) * 2 ^ n) := by
          rw [Nat.mul_assoc 265 (n + 1) (624 * 2 ^ n),
            Nat.mul_left_comm (n + 1) 624 (2 ^ n),
            ← Nat.mul_assoc 265 624 ((n + 1) * 2 ^ n)]
    _ ≤ 165360 * (2 * 3 ^ n) := Nat.mul_le_mul_left 165360 hlin3
    _ = 330720 * 3 ^ n := by rw [← Nat.mul_assoc]
    _ ≤ 331000 * (n + 1) * 3 ^ n := by
          have : 1 ≤ n + 1 := Nat.le_add_left 1 n
          have : 330720 ≤ 331000 * (n + 1) := by omega
          exact Nat.mul_le_mul_right (3 ^ n) this

/-! ## Section 3: Standard-`ℕ` Cutoff Countermodels & `≥ tower n` Cut-Free Lower Bound -/

/-- Standard valuation of `FOTerm orevkovSig` on `(ℕ, 0, +1)` (independent of cutoff `m`). -/
def evalStdOrevkovTerm (ρ : Nat → Nat) (β : Nat → Nat) : FOTerm orevkovSig → Nat
  | .bvar i => β i
  | .fvar x => ρ x
  | .func .zero _ => 0
  | .func .succ [t] => evalStdOrevkovTerm ρ β t + 1
  | .func .succ _ => 0

/-- Standard valuation of locally-closed terms under `ρ₀ := fun _ => 0`. -/
def evalClosedOrevkov (t : FOTerm orevkovSig) : Nat :=
  evalStdOrevkovTerm (fun _ => 0) (fun _ => 0) t

/-- Cutoff Tarski structure `M_m` on carrier `ℕ`: `0` and `s` have their standard meanings,
`R(y, x, z)` is `y + 2^x = z`, `T(k, w)` is `w = orevkovTower k`, and `D_m(x)` is `x ≤ m`. -/
abbrev orevkovCutoffStruct (m : Nat) : FOStruct orevkovSig where
  Dom := Nat
  defaultElem := 0
  interpFunc
    | .zero, _ => 0
    | .succ, [x] => x + 1
    | .succ, _ => 0
  interpRel
    | .relR, [y, x, z] => decide (y + 2 ^ x = z)
    | .relT, [k, w] => decide (w = orevkovTower k)
    | .predD, [x] => decide (x ≤ m)
    | _, _ => false

private theorem evalFOTerm_orevkovCutoffStruct (m : Nat) (ρ β : Nat → Nat) :
    ∀ t : FOTerm orevkovSig,
      evalFOTerm (orevkovCutoffStruct m) ρ β t = evalStdOrevkovTerm ρ β t
  | .bvar _ | .fvar _ => rfl
  | .func .zero _ => rfl
  | .func .succ [] => rfl
  | .func .succ [t] => by
      have ih := evalFOTerm_orevkovCutoffStruct m ρ β t
      dsimp only [evalFOTerm, evalFOTermList, orevkovCutoffStruct, evalStdOrevkovTerm]
      rw [ih]
  | .func .succ (_ :: _ :: _) => rfl

private theorem evalTerm_orevkovCutoffStruct_zero (m : Nat) (t : FOTerm orevkovSig) :
    HerbrandAndCutFreeLKCore.evalTerm (orevkovCutoffStruct m) (fun _ => 0) t =
      evalClosedOrevkov t :=
  evalFOTerm_orevkovCutoffStruct m (fun _ => 0) (fun _ => 0) t

private theorem evalClosedOrevkov_onumeral : ∀ k : Nat, evalClosedOrevkov (onumeral k) = k
  | 0 => rfl
  | k + 1 => by
      simp [onumeral, osucc, evalClosedOrevkov, evalStdOrevkovTerm]
      exact evalClosedOrevkov_onumeral k

private theorem sat_axR0_cutoff (m : Nat) :
    satFOForm (orevkovCutoffStruct m) (fun _ => 0) axR0 := by
  intro y
  simp [satFOFormAux, orevkovCutoffStruct, atomR, ozero, osucc, evalFOTermList, evalFOTerm,
    consBEnv]

private theorem sat_axRStep_cutoff (m : Nat) :
    satFOForm (orevkovCutoffStruct m) (fun _ => 0) axRStep := by
  intro y x u z
  simp only [satFOFormAux, orevkovCutoffStruct, atomR, osucc, evalFOTermList, evalFOTerm,
    consBEnv, decide_eq_true_eq]
  rintro ⟨h₁, h₂⟩
  rw [Nat.pow_succ]
  omega

private theorem sat_axT0_cutoff (m : Nat) :
    satFOForm (orevkovCutoffStruct m) (fun _ => 0) axT0 := by
  simp [satFOForm, satFOFormAux, orevkovCutoffStruct, axT0, atomT, ozero, evalFOTermList,
    evalFOTerm, orevkovTower]

private theorem sat_axTStep_cutoff (m : Nat) :
    satFOForm (orevkovCutoffStruct m) (fun _ => 0) axTStep := by
  intro k m' w
  simp only [satFOFormAux, orevkovCutoffStruct, atomT, atomR, ozero, osucc, evalFOTermList,
    evalFOTerm, consBEnv, decide_eq_true_eq, orevkovTower]
  rintro ⟨rfl, h₂⟩
  exact decide_eq_true (by rw [Nat.zero_add] at h₂; exact h₂.symm)

private theorem sat_axD0_cutoff (m : Nat) :
    satFOForm (orevkovCutoffStruct m) (fun _ => 0) axD0 := by
  simp [satFOForm, satFOFormAux, orevkovCutoffStruct, axD0, atomD, ozero, evalFOTermList,
    evalFOTerm]

private theorem exists_false_in_list {α : Type} (p : α → Bool) :
    ∀ (l : List α), ¬ (∀ x ∈ l, p x = true) → ∃ x ∈ l, p x = false
  | [], h => False.elim (h (fun _ hx => nomatch hx))
  | a :: as, h => by
      cases ha : p a with
      | false => exact ⟨a, List.mem_cons_self, ha⟩
      | true =>
          obtain ⟨x, hx, hfx⟩ := exists_false_in_list p as (fun hall => h (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hm
            · exact ha
            · exact hall y hm))
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private def firstAllTerm {sig : FOSig} : {φ : FOForm sig} → HerbrandInst φ → Option (FOTerm sig)
  | _, .stepAll t _ _ => some t
  | _, _ => none

/-- Extracts `some (evalClosedOrevkov t)` from an antecedent Herbrand instance `e` when `e`
instantiates `axDStep` (`∀y, D(y) → D(s(y))`) at term `t`, and `none` otherwise. -/
def antCutpointVal (e : AntecedentInst orevkovAxioms) : Option Nat :=
  if e.idx.val = 5 then (firstAllTerm e.inst).map evalClosedOrevkov else none

private theorem antCutpointVal_of_false_in_cutoff {m : Nat}
    (e : AntecedentInst orevkovAxioms)
    (hf : evalQFBool (orevkovCutoffStruct m) (fun _ => 0) (fun _ => 0) e.inst.matrix = false) :
    antCutpointVal e = some m := by
  have hnot : ¬ satFOForm (orevkovCutoffStruct m) (fun _ => 0) e.inst.matrix := by
    rw [satFOForm, satFOFormAux_iff_evalQFBool _ _ _ _ e.inst.matrix_isQF, hf]
    exact Bool.false_ne_true
  rcases e with ⟨⟨i, hi⟩, inst⟩
  have hi6 : i < 6 := hi
  match i, hi, inst with
  | 0, _, inst =>
      exact False.elim (hnot (inst.sat_matrix_of_univ _ _ rfl (sat_axR0_cutoff m)))
  | 1, _, inst =>
      exact False.elim (hnot (inst.sat_matrix_of_univ _ _ rfl (sat_axRStep_cutoff m)))
  | 2, _, inst =>
      exact False.elim (hnot (inst.sat_matrix_of_univ _ _ rfl (sat_axT0_cutoff m)))
  | 3, _, inst =>
      exact False.elim (hnot (inst.sat_matrix_of_univ _ _ rfl (sat_axTStep_cutoff m)))
  | 4, _, inst =>
      exact False.elim (hnot (inst.sat_matrix_of_univ _ _ rfl (sat_axD0_cutoff m)))
  | 5, hi, inst =>
      change HerbrandInst axDStep at inst
      cases inst with
      | qf _ hqf => cases hqf
      | stepAll t ht rest =>
          have hmat : rest.matrix = .impl (atomD t) (atomD (osucc t)) :=
            rest.matrix_eq_of_isQF rfl
          simp only [antCutpointVal, firstAllTerm, Option.map, ↓reduceIte]
          congr 1
          change ¬ satFOForm (orevkovCutoffStruct m) (fun _ => 0) rest.matrix at hnot
          rw [hmat] at hnot
          have ht1 : evalFOTerm (orevkovCutoffStruct m) (fun _ => 0) (fun _ => 0) t =
              evalClosedOrevkov t := evalFOTerm_orevkovCutoffStruct m _ _ t
          have ht2 : evalFOTerm (orevkovCutoffStruct m) (fun _ => 0) (fun _ => 0) (osucc t) =
              evalClosedOrevkov t + 1 := by
            rw [evalFOTerm_orevkovCutoffStruct]; rfl
          simp only [satFOForm, satFOFormAux, atomD, evalFOTermList, ht1, ht2] at hnot
          simp only [orevkovCutoffStruct, decide_eq_true_eq] at hnot
          clear hf hi hi6 hmat ht1 ht2 ht
          generalize evalClosedOrevkov t = ct at *
          rcases Decidable.em (ct ≤ m) with hle | hnle
          · have hnle1 : ¬ (ct + 1 ≤ m) := fun h1 => hnot (fun _ => h1)
            clear hnot
            omega
          · exact False.elim (hnot (fun h => absurd h hnle))
  | k + 6, hi, _ =>
      have hi' : k + 6 < 6 := hi
      omega

private theorem succedent_false_in_cutoff {n m : Nat} (hm : m < tower n)
    (e : SuccedentInst [towerGoal n]) :
    ¬ satFOForm (orevkovCutoffStruct m) (fun _ => 0) e.inst.matrix := by
  rcases e with ⟨⟨i, hi⟩, inst⟩
  have hi0 : i = 0 := by change i < 1 at hi; omega
  subst hi0
  change HerbrandInst (towerGoal n) at inst
  cases inst with
  | qf _ hqf => cases hqf
  | stepEx u hu rest =>
      have hmat : rest.matrix = .conj (atomT (onumeral (n + 1)) u) (atomD u) := by
        have hinst : (reachGoalBody (n + 1) 0).inst u =
            .conj (atomT (onumeral (n + 1)) u) (atomD u) := inst_reachGoalBody (n + 1) 0 u
        exact rest.matrix_eq_of_isQF (by rw [hinst]; rfl) |>.trans hinst
      change ¬ satFOForm (orevkovCutoffStruct m) (fun _ => 0) rest.matrix
      rw [hmat]
      simp only [satFOForm, satFOFormAux, orevkovCutoffStruct, atomT, atomD, evalFOTermList,
        evalFOTerm_eq_evalTerm_of_isLC _ _ _ (onumeral_isLC (n + 1)),
        evalFOTerm_eq_evalTerm_of_isLC _ _ _ hu, evalTerm_orevkovCutoffStruct_zero,
        evalClosedOrevkov_onumeral, orevkovTower_succ, decide_eq_true_eq]
      omega

/-- Every cutoff `m < tower n` must appear as `some m` in `(extractHerbrand π).instΓ.map antCutpointVal`
for any cut-free derivation `π` of `orevkovAxioms ⊢ [towerGoal n]`. -/
theorem mem_antCutpointVal_of_lt_tower {n m : Nat} (hm : m < tower n)
    (π : FOLKProof false orevkovAxioms [towerGoal n]) :
    some m ∈ (extractHerbrand π).instΓ.map antCutpointVal := by
  have hΔ : AllExPrenex [towerGoal n] := fun δ hδ => by
    rw [List.mem_singleton.mp hδ]; rfl
  have hMod := (cutFreeLK_extracts_herbrand_disjunction π orevkovAxioms_univ hΔ).2.2.2.2.2.2.1
    (orevkovCutoffStruct m) (fun _ => 0)
  have hnotAll :
      ¬ (∀ e ∈ (extractHerbrand π).instΓ,
        evalQFBool (orevkovCutoffStruct m) (fun _ => 0) (fun _ => 0) e.inst.matrix = true) := by
    intro hall
    have hant : satFOForm (orevkovCutoffStruct m) (fun _ => 0)
        (extractHerbrand π).antecedentConj := by
      rw [HerbrandCertificate.antecedentConj, satFOForm_bigConj]
      intro θ hθ
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hθ
      rw [satFOForm, satFOFormAux_iff_evalQFBool _ _ _ _ e.inst.matrix_isQF]
      exact hall e he
    have hdisj : satFOForm (orevkovCutoffStruct m) (fun _ => 0)
        (extractHerbrand π).succedentDisj := hMod hant
    rw [HerbrandCertificate.succedentDisj, satFOForm_bigDisj] at hdisj
    obtain ⟨ψ, hψ, hsatψ⟩ := hdisj
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hψ
    exact succedent_false_in_cutoff hm e hsatψ
  obtain ⟨e, he, hfe⟩ := exists_false_in_list
    (fun e : AntecedentInst orevkovAxioms =>
      evalQFBool (orevkovCutoffStruct m) (fun _ => 0) (fun _ => 0) e.inst.matrix)
    (extractHerbrand π).instΓ hnotAll
  rw [List.mem_map]
  exact ⟨e, he, antCutpointVal_of_false_in_cutoff e hfe⟩

private def eraseFirstEq {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: bs => if a = b then bs else b :: eraseFirstEq a bs

private theorem length_eraseFirstEq_add_one {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseFirstEq a l).length + 1 = l.length
  | [], h => nomatch h
  | b :: bs, h => by
      simp only [eraseFirstEq]
      rcases Decidable.em (a = b) with hab | hab
      · simp [hab]
      · rcases List.mem_cons.mp h with rfl | hm
        · exact False.elim (hab rfl)
        · simp [hab, length_eraseFirstEq_add_one hm]

private theorem mem_eraseFirstEq_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ eraseFirstEq a l
  | [], h => nomatch h
  | b :: bs, h => by
      simp only [eraseFirstEq]
      rcases Decidable.em (a = b) with hab | hab
      · subst hab
        simp only [↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hm
        · exact False.elim (hne rfl)
        · exact hm
      · simp only [hab, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_eraseFirstEq_of_ne hne hm)

private theorem nodup_sub_length {α : Type} [DecidableEq α] :
    ∀ (s t : List α), s.Nodup → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: s, t, hnd, hsub => by
      obtain ⟨hna, hnds⟩ := List.nodup_cons.mp hnd
      have hat : a ∈ t := hsub a List.mem_cons_self
      have hlen := length_eraseFirstEq_add_one hat
      have ih := nodup_sub_length s (eraseFirstEq a t) hnds (fun x hx =>
        mem_eraseFirstEq_of_ne (fun e => by subst e; exact hna hx)
          (hsub x (List.mem_cons_of_mem _ hx)))
      simp only [List.length_cons]
      omega

private def natRangeDown : Nat → List Nat
  | 0 => []
  | k + 1 => k :: natRangeDown k

private theorem natRangeDown_length : ∀ k : Nat, (natRangeDown k).length = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (natRangeDown_length k)

private theorem mem_natRangeDown_lt : ∀ {k m : Nat}, m ∈ natRangeDown k → m < k
  | 0, _, h => nomatch h
  | k + 1, _, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (mem_natRangeDown_lt hm)

private theorem nodup_natRangeDown : ∀ k : Nat, (natRangeDown k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl k (mem_natRangeDown_lt hm),
      nodup_natRangeDown k⟩

private theorem nodup_map_some : ∀ {l : List Nat}, l.Nodup → (l.map Option.some).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
      obtain ⟨hna, hndl⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, nodup_map_some hndl⟩
      intro hm
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
      cases heq
      exact hna hb

/-- **Theorem 3a — Tower Herbrand-Instance Lower Bound (`tower_herbrand_instances_lower_bound`,
`100%` `[propext, Quot.sound]`):**
Every cut-free derivation `π : FOLKProof false orevkovAxioms [towerGoal n]` extracts at least
`tower n` antecedent instances in `(extractHerbrand π).instΓ`. -/
theorem tower_herbrand_instances_lower_bound (n : Nat)
    (π : FOLKProof false orevkovAxioms [towerGoal n]) :
    tower n ≤ (extractHerbrand π).instΓ.length := by
  let cutpoints := (natRangeDown (tower n)).map Option.some
  let extracted := (extractHerbrand π).instΓ.map antCutpointVal
  have hnd : cutpoints.Nodup := nodup_map_some (nodup_natRangeDown (tower n))
  have hsub : ∀ x ∈ cutpoints, x ∈ extracted := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact mem_antCutpointVal_of_lt_tower (mem_natRangeDown_lt hm) π
  have hle := nodup_sub_length cutpoints extracted hnd hsub
  simp only [cutpoints, extracted, List.length_map, natRangeDown_length] at hle
  exact hle

/-- **Theorem 3b — Unconditional `tower n` Cut-Free Proof-Size & Line Lower Bound
(`orevkov_cutfree_tower_lower_bound`, `100%` `[propext, Quot.sound]`):**
Every cut-free derivation `π : FOLKProof false orevkovAxioms [towerGoal n]` has at least `tower n`
inference lines (`tower n ≤ π.proofLines`) and at least `tower n` symbols (`tower n ≤ π.proofSize`). -/
theorem orevkov_cutfree_tower_lower_bound (n : Nat)
    (π : FOLKProof false orevkovAxioms [towerGoal n]) :
    tower n ≤ π.proofLines ∧ tower n ≤ π.proofSize := by
  have hinst := tower_herbrand_instances_lower_bound n π
  have hlines := (herbrand_instances_le_proofLines π).1
  have hln := Nat.le_trans hinst hlines
  exact ⟨hln, Nat.le_trans hln π.proofLines_le_proofSize⟩

/-! ## Section 4: Nonelementary Speedup Theorem & Three-Regime Cut-Elimination Panorama -/

/-- **Main Theorem — Statman (1978) / Orevkov (1979) Unconditional Nonelementary Cut-Elimination
Speedup in First-Order `LK` (`statman_orevkov_nonelementary_speedup`, `100%` `[propext, Quot.sound]`):**
For the explicit sequent family `orevkovAxioms ⊢ [towerGoal n]` over `{0, s; R, T, D}`:
1. The sequent itself has exact linear symbol size `n + 61`;
2. In `LK` **with cut**, `orevkovCutProof n` proves `orevkovAxioms ⊢ [towerGoal n]` in
   **`≤ 102 * n + 163` lines** (`cutRank ≤ 4 * n + 7`) and `≤ 331000 * (n + 1) * 3 ^ n` symbols;
3. In **cut-free** `LK`, **every** derivation `π` of `orevkovAxioms ⊢ [towerGoal n]` requires
   `≥ tower n` Herbrand instances, **`≥ tower n` lines**, and **`≥ tower n` symbols**;
4. **Unconditional Nonelementary Separation (Both Lines and Full Symbol Size):** For **every**
   fixed elementary tower height `d : Nat`, there exists an explicit `N₀ : Nat` such that for all
   `n ≥ N₀` and every cut-free derivation `π`, both `iterTower d (orevkovCutProof n).proofLines < π.proofLines`
   and `iterTower d (orevkovCutProof n).proofSize < π.proofSize`. -/
theorem statman_orevkov_nonelementary_speedup :
    (∀ n : Nat, sequentSize orevkovAxioms [towerGoal n] = n + 61) ∧
    (∀ n : Nat,
      ∃ dCut : FOLKProof true orevkovAxioms [towerGoal n],
        dCut.proofLines ≤ 102 * n + 163 ∧
        dCut.cutRank ≤ 4 * n + 7 ∧
        dCut.proofSize ≤ 331000 * (n + 1) * 3 ^ n) ∧
    (∀ (n : Nat) (dCF : FOLKProof false orevkovAxioms [towerGoal n]),
      tower n ≤ (extractHerbrand dCF).instΓ.length ∧
      tower n ≤ dCF.proofLines ∧
      tower n ≤ dCF.proofSize) ∧
    (∀ d : Nat, ∃ N₀ : Nat, ∀ (n : Nat), N₀ ≤ n →
      ∀ (dCF : FOLKProof false orevkovAxioms [towerGoal n]),
        iterTower d (orevkovCutProof n).proofLines < dCF.proofLines ∧
        iterTower d (orevkovCutProof n).proofSize < dCF.proofSize) := by
  refine ⟨orevkovSequent_size,
    fun n => ⟨orevkovCutProof n, orevkovCutProof_lines_linear n,
      orevkovCutProof_cutRank n, orevkovCutProof_size_bound n⟩,
    fun n dCF => ⟨tower_herbrand_instances_lower_bound n dCF,
      (orevkov_cutfree_tower_lower_bound n dCF).1,
      (orevkov_cutfree_tower_lower_bound n dCF).2⟩,
    fun d => ⟨2 * d + 331000 + 18, fun n hn dCF => ?_⟩⟩
  have hsz_bound := orevkovCutProof_size_bound n
  have hsz_le : (orevkovCutProof n).proofSize ≤ (331000 + 1) * (n + 1) * 3 ^ n := by
    have : 331000 ≤ 331000 + 1 := Nat.le_succ _
    exact Nat.le_trans hsz_bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  have hiter_sz_lt : iterTower d (orevkovCutProof n).proofSize < tower n :=
    Nat.lt_of_le_of_lt (iterTower_mono_right d hsz_le)
      (exp3_inside_fixed_tower_eventually_lt_tower d 331000 hn)
  have hiter_ln_lt : iterTower d (orevkovCutProof n).proofLines < tower n :=
    Nat.lt_of_le_of_lt
      (iterTower_mono_right d (orevkovCutProof n).proofLines_le_proofSize) hiter_sz_lt
  obtain ⟨hln_ge, hsz_ge⟩ := orevkov_cutfree_tower_lower_bound n dCF
  exact ⟨Nat.lt_of_lt_of_le hiter_ln_lt hln_ge, Nat.lt_of_lt_of_le hiter_sz_lt hsz_ge⟩

/-- **Theorem 4 — Bounded vs. Unbounded Cut-Elimination Three-Regime Panorama
(`cut_elimination_three_regime_panorama`, `100%` `[propext, Quot.sound]`):**
Packages in one choice-free theorem the three distinct complexity regimes of Gentzen cut
elimination across bounded arithmetic and first-order sequent calculus:
1. **Regime I (Anchored Bounded Arithmetic `S¹₂` / `IS¹₂` — Quasi-Polynomial Subformula Discipline):**
   Unrestricted cuts in `FullS12Proof` / `FullIS12Proof` eliminate into anchored `Σ₁ᵇ` proofs
   (`fullS12_free_cut_elimination`, `fullIS12_free_cut_elimination`), and first-order existential
   proofs over `ParikhBasicAx` admit explicit `PV₁` smash-bounded terms (`parikh_bounding_choiceFree`,
   `pv1Term_growth_bound`);
2. **Regime II (Fixed-Cut-Rank Doubling Chains — `Ω(2^k)` Single-Exponential Speedup):**
   `cut_vs_cutfree_exponential_speedup` (`WilkieParisExpIndependence`) gives `O(k)`-size fixed-depth
   cut proofs requiring `≥ 2 ^ k` size in every cut-free `ChainLKProof false`, matching
   `two_pow_eventually_beats_smash_poly`;
3. **Regime III (Full First-Order `LK` — `Ω(tower n)` Unconditional Nonelementary Speedup):**
   Syntactic Herbrand extraction (`cutFreeLK_extracts_herbrand_disjunction`) plus
   `statman_orevkov_nonelementary_speedup` establishes `O(n)`-line proofs with cut whose cut-free
   `FOLKProof false` counterparts require `≥ tower n` lines and symbols, strictly beating every
   fixed-height exponential tower `iterTower d`. -/
theorem cut_elimination_three_regime_panorama :
    -- Regime I: Anchored S¹₂ / IS¹₂ free-cut elimination + choice-free Parikh PV₁ bounding
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
        AllSigma1b Γ → AllSigma1b Δ → FullS12Proof Γ Δ → S12Proof Γ Δ) ∧
     (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx},
        AllSigma1b Γ → IsSigma1b C = true → FullIS12Proof Γ C → IS12Proof Γ C) ∧
     (∀ {ctx : Nat} {φ : BussForm (ctx + 1)},
        FOS12Proof ParikhBasicAx [] [.exU (ofBussForm φ)] →
          ∃ t : PV1Term false ctx,
            FullS12ProofAx ParikhBasicAx [] [.exB t φ] ∧
            ∀ ρ : Fin ctx → Nat, ∃ y ≤ evalTermPure ρ t, Sat (consEnv y ρ) φ)) ∧
    -- Regime II: Ω(2^k) fixed-rank cut vs. cut-free exponential speedup
    (∀ k : Nat,
      listFormSize (chainAntecedent k) + (ChainForm.predP (ctx := 2) 1).size ≤ 16 * k + 18 ∧
      (∃ d : ChainLKProof true (chainAntecedent k) [.predP 1], d.size ≤ 29 * k + 11) ∧
      (∀ d : ChainLKProof false (chainAntecedent k) [.predP 1], 2 ^ k ≤ d.size)) ∧
    -- Regime III: Syntactic Herbrand Theorem + Ω(tower n) nonelementary LK cut-elimination speedup
    ((∀ {sig : FOSig} {Γ Δ : List (FOForm sig)} (π : FOLKProof false Γ Δ),
        AllUnivPrenex Γ → AllExPrenex Δ →
          isPropTautology (extractHerbrand π).implication ∧
          (extractHerbrand π).instΓ.length ≤ π.proofLines) ∧
     (∀ d : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∀ dCF : FOLKProof false orevkovAxioms [towerGoal n],
          iterTower d (orevkovCutProof n).proofLines < dCF.proofLines ∧
          iterTower d (orevkovCutProof n).proofSize < dCF.proofSize)) :=
  ⟨⟨fun hΓ hΔ π => fullS12_free_cut_elimination hΓ hΔ π,
    fun hΓ hC π => fullIS12_free_cut_elimination hΓ hC π,
    fun π => parikh_bounding_choiceFree π⟩,
   cut_vs_cutfree_exponential_speedup,
   ⟨fun π hΓ hΔ =>
      ⟨(cutFreeLK_extracts_herbrand_disjunction π hΓ hΔ).2.2.2.2.2.1,
       (cutFreeLK_extracts_herbrand_disjunction π hΓ hΔ).2.1⟩,
    statman_orevkov_nonelementary_speedup.2.2.2⟩⟩

end PNP.StatmanOrevkovNonelementarySpeedup
