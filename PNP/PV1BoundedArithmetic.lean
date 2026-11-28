import PNP.ProbabilisticBoundedArithmeticAPX1

/-!
# Cook `PV₁` / Cobham Function Algebra, `PIND`, & Relativized `APX₁(α)` vs. `APC₁(α)`

Formalizes Cook's polynomial-time bounded arithmetic `PV₁` over the genuine Cobham function algebra
(limited recursion on binary notation) with binary-length induction (`PIND`), its relativization
`PV₁(α)` to retraction weak pigeonhole oracle families, and the separation between relativized
`APX₁(α)` (approximate counting) and `APC₁(α)` (dual weak pigeonhole principle `dWPHP(PV₁(α))`)
over genuine `PV₁(α)` syntax.

## Architecture

1. **Section 1 — Binary Notation & Polynomial Envelopes (`bitLen`, `smash`, `PolyBound`):**
   - Defines binary bit-length `bitLen x = ⌈log₂(x + 1)⌉`, Cobham's `smash x y = 2 ^ (|x| · |y|)`,
     and monotone polynomial envelopes `M ↦ coeff · (M + 1) ^ deg` (`PolyBound`), proving closure
     under addition, maximum, multiplication, and composition, plus explicit eventual domination by
     `2 ^ (n / 2)` (`poly_lt_half_exp_eventually`).
2. **Section 2 — Genuine Cook `PV₁` & Relativized `PV₁(α)` Function Algebra (`PV1Func`):**
   - Formalizes `PV1Func withOracle k` (`zero`, `proj`, `s0`, `s1`, `half`, `smash`, `cond`, `eqB`,
     `leB`, `comp`, Cobham's limited recursion on binary notation `lrn`, and relativized oracle
     symbols `oracleF`, `oracleG` when `withOracle = true`).
   - Proves constructively (`[propext, Quot.sound]`, zero `Classical.choice`) that every `PV1Func`
     satisfies polynomial bit-length growth (`pv1_poly_bitLen`, `pv1_rel_poly_bitLen`) and
     polynomial evaluation step complexity (`pv1_poly_steps`, `pv1_rel_poly_steps`).
   - Constructs explicit Cobham `PV₁` functions `onesLenFunc` (`x ↦ 2 ^ |x| - 1`, giving `PV₁`
     domain bounds `x < 2 ^ |a|` via `x ≤ onesLen(a)`) and monotone `smash`-built polynomial upper
     bounds `polyBoundFunc`.
3. **Section 3 — Adaptive `QueryTree` Compilation for `PV₁(α)` Functions:**
   - Compiles any `f : PV1Func true k` at a target bit-length parameter `n` into an adaptive
     `QueryTree n (n + 1) Nat` whose execution matches `evalPV1` on every `RWPHPInstance n (n + 1)`
     (`compilePV1Tree_run`) and whose query depth is bounded by `(queryPoly f).eval (maxBitLen xs)`
     (`compilePV1Tree_depth`), projecting unary witnesses directly into `RWPHPDecisionTree n (n + 1)`
     (`pv1_func_to_rwphp_tree`).
4. **Section 4 — `PV₁` / `PV₁(α)` Equational + `PIND` Calculus, Soundness, & Herbrand Witnessing:**
   - Formalizes first-order terms `PV1Term`, quantifier-free formulas `PV1QFFormula`, Cobham
     defining equations `PV1EqAx`, and the Gentzen sequent calculus `PV1SeqProof` with equality,
     quantifier-free cuts, `∃R`, and binary-length induction `PIND`.
   - Proves standard-model soundness (`pv1_eq_pind_sound`) and constructive Herbrand / `∀Σ_1^b`
     witnessing (`pv1_herbrand_witnessing`), where `PIND` witnessing uses `lrn` and `polyBoundFunc`.
   - Combines witnessing with `ProbabilisticBoundedArithmeticAPX1.rwphp_half_exp_query_lower_bound`
     to prove `PV₁(α) + PIND ⊬ rwPHP(α)` (`pv1_unprovable_rwphp`).
5. **Section 5 — Relativized `APX₁(α)` vs. `APC₁(α)` Over Genuine `PV₁(α)` + `PIND`:**
   - Extends `PV₁(α)` with approximate-counting predicates (`PV1APX1Proof`: normalization,
     consistency, monotonicity, union bound, disjoint additivity, complementation, Fubini, Markov,
     positivity sampling, `1 / m`-tight existence, and parity half-density) and Jeřábek's
     `dWPHP`-covering calculus (`PV1APC1Proof`: `dWPHP(PV₁(α))` + covering rules).
   - Proves `APX₁(α) ⊆ APC₁(α)` (`pv1_apx1_subseteq_apc1`), standard-model soundness of `APC₁(α)`
     (`pv1_apc1_sound_standard`), `APC₁(α) ⊢ rwPHP(α)` (`pv1_apc1_proves_rwphp`), `APX₁(α)`
     Herbrand witnessing (`pv1_apx1_herbrand_witnessing`), and `APX₁(α) ⊬ rwPHP(α)`
     (`pv1_apx1_unprovable_rwphp`).
6. **Section 6 — Unified Synthesis (`pv1_bounded_arithmetic_synthesis`).**

Scope note: All unprovability and separation theorems are relativized to oracle families
`α = {(f_n, g_n)}` and proved in the explicit sequent calculi defined below (where `APX₁(α)`
carries the approximate-counting schema without shift/XOR-invariance axioms, so the finite
two-point sample measure lifts `APX₁(α)` proofs into `PV₁(α)` witnesses). No unrelativized
complexity separation (`P ≠ NP`, `NP ≠ coNP`, or unrelativized `APX₁ ⊬ rwPHP`) is claimed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PV1BoundedArithmetic

open PNP.ProbabilisticBoundedArithmeticAPX1

/-! ## Section 1: Binary Notation (`bitLen`, `smash`), `PolyBound`, & Environment Helpers -/

/-- Binary bit-length `|x| = ⌈log₂(x + 1)⌉` (`bitLen 0 = 0`, `bitLen (x + 1) = bitLen ((x + 1) / 2) + 1`). -/
def bitLen (x : Nat) : Nat :=
  if _h : x = 0 then 0 else bitLen (x / 2) + 1
termination_by x
decreasing_by omega

/-- Bit-length of `0` is `0`. -/
@[simp] theorem bitLen_zero : bitLen 0 = 0 := by
  rw [bitLen]; rfl

/-- Bit-length recursion equation for nonzero natural numbers. -/
theorem bitLen_pos {x : Nat} (hx : x ≠ 0) : bitLen x = bitLen (x / 2) + 1 := by
  rw [bitLen]; simp only [hx, ↓reduceDIte]

/-- Bit-length of `1` is `1`. -/
@[simp] theorem bitLen_one : bitLen 1 = 1 := by
  rw [bitLen_pos (by omega)]
  change bitLen 0 + 1 = 1
  rw [bitLen_zero]

/-- Halving drops the bit-length by `1` (clamped at `0`). -/
theorem bitLen_div_two (x : Nat) : bitLen (x / 2) = bitLen x - 1 := by
  cases x with
  | zero =>
      change bitLen 0 = bitLen 0 - 1
      rw [bitLen_zero]
  | succ m =>
      rw [bitLen_pos (by omega : m + 1 ≠ 0)]
      omega

/-- Appending a `0` bit (`2 * x`) increases bit-length by at most `1`. -/
theorem bitLen_s0_le (x : Nat) : bitLen (2 * x) ≤ bitLen x + 1 := by
  cases x with
  | zero => simp only [Nat.mul_zero, bitLen_zero]; omega
  | succ m =>
      rw [bitLen_pos (by omega : 2 * (m + 1) ≠ 0), Nat.mul_div_right (m + 1) Nat.zero_lt_two]

/-- Appending a `1` bit (`2 * x + 1`) increases bit-length by exactly `1`. -/
@[simp] theorem bitLen_s1 (x : Nat) : bitLen (2 * x + 1) = bitLen x + 1 := by
  rw [bitLen_pos (by omega)]
  have hdiv : (2 * x + 1) / 2 = x := by omega
  rw [hdiv]

/-- Every natural number `x` satisfies `x < 2 ^ bitLen x`. -/
theorem lt_two_pow_bitLen (x : Nat) : x < 2 ^ bitLen x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => simp only [bitLen_zero, Nat.pow_zero]; exact Nat.zero_lt_one
      | succ m =>
          rw [bitLen_pos (by omega : m + 1 ≠ 0), Nat.pow_succ]
          have hsub := ih ((m + 1) / 2) (by omega)
          omega

/-- Lower bound on nonzero `x` in terms of its bit-length: `2 ^ (bitLen x - 1) ≤ x`. -/
theorem two_pow_bitLen_pred_le {x : Nat} (hx : x ≠ 0) : 2 ^ (bitLen x - 1) ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => exact absurd rfl hx
      | succ m =>
          rw [bitLen_pos (by omega : m + 1 ≠ 0), Nat.add_sub_cancel]
          cases hdiv : (m + 1) / 2 with
          | zero =>
              rw [bitLen_zero, Nat.pow_zero]; omega
          | succ k =>
              have hsub := ih (k + 1) (by omega) (by omega)
              rw [bitLen_pos (by omega : k + 1 ≠ 0), Nat.pow_succ]
              have hsub' : 2 ^ bitLen ((k + 1) / 2) ≤ k + 1 := by
                rw [bitLen_pos (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hsub
                exact hsub
              omega

/-- `bitLen x ≤ k` holds if and only if `x < 2 ^ k`. -/
theorem bitLen_le_iff_lt_two_pow {x k : Nat} : bitLen x ≤ k ↔ x < 2 ^ k := by
  constructor
  · intro hle
    exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen x) (Nat.pow_le_pow_right (Nat.le_succ 1) hle)
  · intro hlt
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · rw [bitLen_zero]; exact Nat.zero_le k
    · rcases Nat.lt_or_ge k (bitLen x) with hgt | hle
      · exfalso
        have hge : k ≤ bitLen x - 1 := by
          have : 1 ≤ bitLen x := by rw [bitLen_pos (Nat.ne_of_gt hpos)]; omega
          omega
        have h1 : 2 ^ k ≤ 2 ^ (bitLen x - 1) := Nat.pow_le_pow_right (Nat.le_succ 1) hge
        have h2 : 2 ^ (bitLen x - 1) ≤ x := two_pow_bitLen_pred_le (Nat.ne_of_gt hpos)
        omega
      · exact hle

/-- Bit-length is monotone with respect to `≤`. -/
theorem bitLen_mono {x y : Nat} (h : x ≤ y) : bitLen x ≤ bitLen y :=
  bitLen_le_iff_lt_two_pow.mpr (Nat.lt_of_le_of_lt h (lt_two_pow_bitLen y))

/-- Taking the minimum with `y` caps bit-length by `bitLen y`. -/
theorem bitLen_min_le_right (x y : Nat) : bitLen (Nat.min x y) ≤ bitLen y :=
  bitLen_mono (Nat.min_le_right x y)

/-- Bit-length of `2 ^ k` is `k + 1`. -/
@[simp] theorem bitLen_two_pow (k : Nat) : bitLen (2 ^ k) = k + 1 := by
  induction k with
  | zero => exact bitLen_one
  | succ k ih =>
      have hpos : 2 ^ (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos (k + 1))
      rw [bitLen_pos hpos, Nat.pow_succ, Nat.mul_div_left _ Nat.zero_lt_two, ih]

/-- Canonical `n`-bit all-ones word `2 ^ n - 1`, used as the unary length parameter for `rwPHP`. -/
def onesWord (n : Nat) : Nat := 2 ^ n - 1

/-- `onesWord n` has exact bit-length `n`. -/
@[simp] theorem bitLen_onesWord (n : Nat) : bitLen (onesWord n) = n := by
  induction n with
  | zero =>
      change bitLen 0 = 0
      exact bitLen_zero
  | succ n ih =>
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have heq : onesWord (n + 1) = 2 * onesWord n + 1 := by
        unfold onesWord
        rw [Nat.pow_succ]
        omega
      rw [heq, bitLen_s1, ih]

/-- Cobham's smash function `x # y = 2 ^ (|x| · |y|)`, generating all polynomial bit-lengths. -/
def smash (x y : Nat) : Nat := 2 ^ (bitLen x * bitLen y)

/-- Bit-length of `smash x y` is `|x| · |y| + 1`. -/
@[simp] theorem bitLen_smash (x y : Nat) : bitLen (smash x y) = bitLen x * bitLen y + 1 :=
  bitLen_two_pow (bitLen x * bitLen y)

/-- `smash` is monotone in both arguments. -/
theorem smash_mono {x₁ x₂ y₁ y₂ : Nat} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    smash x₁ y₁ ≤ smash x₂ y₂ :=
  Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.mul_le_mul (bitLen_mono hx) (bitLen_mono hy))

/-- Monotone polynomial envelope `M ↦ coeff · (M + 1) ^ deg` (`1 ≤ coeff`) over bit-lengths. -/
structure PolyBound where
  coeff : Nat
  deg : Nat
  coeff_pos : 1 ≤ coeff := by omega
  deriving DecidableEq, Repr

/-- Evaluate a polynomial envelope `p` at bit-length `M`. -/
def PolyBound.eval (p : PolyBound) (M : Nat) : Nat :=
  p.coeff * (M + 1) ^ p.deg

/-- Positive lower bound `1 ≤ p.eval M` for every `PolyBound`. -/
theorem PolyBound.eval_pos (p : PolyBound) (M : Nat) : 1 ≤ p.eval M := by
  unfold PolyBound.eval
  have h1 : 1 ≤ (M + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos M)
  have h2 := Nat.mul_le_mul p.coeff_pos h1
  simpa only [Nat.one_mul] using h2

/-- Polynomial envelopes are monotone in `M`. -/
theorem PolyBound.eval_mono (p : PolyBound) {M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    p.eval M₁ ≤ p.eval M₂ :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- Constant polynomial envelope bounding `k` (evaluates to `k + 1`). -/
def PolyBound.const (k : Nat) : PolyBound :=
  ⟨k + 1, 0, Nat.succ_pos k⟩

/-- `PolyBound.const k` evaluates to `k + 1`. -/
@[simp] theorem PolyBound.eval_const (k M : Nat) : (PolyBound.const k).eval M = k + 1 := by
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]

/-- Linear envelope `M ↦ M + 1`. -/
def PolyBound.id : PolyBound :=
  ⟨1, 1, Nat.le_refl 1⟩

/-- `PolyBound.id` evaluates to `M + 1`. -/
@[simp] theorem PolyBound.eval_id (M : Nat) : PolyBound.id.eval M = M + 1 := by
  simp only [PolyBound.id, PolyBound.eval, Nat.pow_one, Nat.one_mul]

/-- Sum envelope dominating `p.eval M + q.eval M`. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, Nat.max p.deg q.deg, by have := p.coeff_pos; omega⟩

/-- `p.add q` dominates `p.eval M + q.eval M`. -/
theorem PolyBound.le_eval_add (p q : PolyBound) (M : Nat) :
    p.eval M + q.eval M ≤ (p.add q).eval M := by
  unfold PolyBound.eval PolyBound.add
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_right (Nat.succ_pos M) (Nat.le_max_left _ _)))
    (Nat.mul_le_mul_left q.coeff (Nat.pow_le_pow_right (Nat.succ_pos M) (Nat.le_max_right _ _)))

/-- Maximum envelope dominating both `p` and `q`. -/
def PolyBound.max (p q : PolyBound) : PolyBound :=
  ⟨Nat.max p.coeff q.coeff, Nat.max p.deg q.deg, Nat.le_trans p.coeff_pos (Nat.le_max_left _ _)⟩

/-- `p.max q` dominates `p.eval M`. -/
theorem PolyBound.le_eval_max_left (p q : PolyBound) (M : Nat) :
    p.eval M ≤ (p.max q).eval M :=
  Nat.mul_le_mul (Nat.le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos M) (Nat.le_max_left _ _))

/-- `p.max q` dominates `q.eval M`. -/
theorem PolyBound.le_eval_max_right (p q : PolyBound) (M : Nat) :
    q.eval M ≤ (p.max q).eval M :=
  Nat.mul_le_mul (Nat.le_max_right _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos M) (Nat.le_max_right _ _))

/-- Product envelope satisfying `(p.mul q).eval M = p.eval M * q.eval M`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg, by
    have h1 := p.coeff_pos; have h2 := q.coeff_pos
    simpa only [Nat.one_mul] using Nat.mul_le_mul h1 h2⟩

/-- `p.mul q` equals `p.eval M * q.eval M`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (M : Nat) :
    (p.mul q).eval M = p.eval M * q.eval M := by
  unfold PolyBound.eval PolyBound.mul
  rw [Nat.pow_add]
  have h1 : p.coeff * q.coeff * ((M + 1) ^ p.deg * (M + 1) ^ q.deg) =
      p.coeff * (M + 1) ^ p.deg * (q.coeff * (M + 1) ^ q.deg) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm q.coeff, ← Nat.mul_assoc]
  exact h1

/-- Composition envelope dominating `p.eval (q.eval M)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg, by
    have h1 := p.coeff_pos
    have h2 : 1 ≤ (q.coeff + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simpa only [Nat.one_mul] using Nat.mul_le_mul h1 h2⟩

/-- `p.comp q` dominates `p.eval (q.eval M)`. -/
theorem PolyBound.le_eval_comp (p q : PolyBound) (M : Nat) :
    p.eval (q.eval M) ≤ (p.comp q).eval M := by
  unfold PolyBound.eval PolyBound.comp
  have hpow_pos : 1 ≤ (M + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos M)
  have hbase : q.coeff * (M + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (M + 1) ^ q.deg := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow_pos _
  have hpow := Nat.pow_le_pow_left hbase p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hmul := Nat.mul_le_mul_left p.coeff hpow
  rwa [← Nat.mul_assoc] at hmul

private theorem sq_le_two_pow : ∀ {t : Nat}, 4 ≤ t → t * t ≤ 2 ^ t := by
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

private theorem lt_two_pow_self (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- **Constructive Polynomial vs. Half-Exponential Domination (`poly_lt_half_exp_eventually`):**
For every polynomial envelope `p`, there is an explicit computable `n ≥ 2` such that
`p.eval n < 2 ^ (n / 2)`. -/
theorem poly_lt_half_exp_eventually (p : PolyBound) :
    ∃ n : Nat, 2 ≤ n ∧ p.eval n < 2 ^ (n / 2) := by
  let t := Nat.max (p.coeff + 1) (Nat.max (2 * (p.deg + 1) + 1) 4)
  let n := 2 * (p.deg + 1) * t
  have ht4 : 4 ≤ t := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have htc : p.coeff < t := by
    have : p.coeff + 1 ≤ t := Nat.le_max_left _ _
    omega
  have htd : 2 * (p.deg + 1) + 1 ≤ t :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hsq : t * t ≤ 2 ^ t := sq_le_two_pow ht4
  have hc_lt : p.coeff < 2 ^ t := Nat.lt_trans htc (lt_two_pow_self t)
  have hn_le : n + 1 ≤ 2 ^ t := by
    have h1 : 2 * (p.deg + 1) * t + 1 ≤ (2 * (p.deg + 1) + 1) * t := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (by omega : 1 ≤ t) _
    have h2 : (2 * (p.deg + 1) + 1) * t ≤ t * t := Nat.mul_le_mul_right t htd
    exact Nat.le_trans (Nat.le_trans h1 h2) hsq
  have hpow_le : (n + 1) ^ p.deg ≤ (2 ^ t) ^ p.deg := Nat.pow_le_pow_left hn_le p.deg
  have hdiv : n / 2 = (p.deg + 1) * t := by
    change (2 * (p.deg + 1) * t) / 2 = (p.deg + 1) * t
    rw [Nat.mul_assoc 2 (p.deg + 1) t, Nat.mul_div_right _ Nat.zero_lt_two]
  have hpow_pos : 0 < (2 ^ t) ^ p.deg := Nat.pos_of_ne_zero (by
    exact Nat.ne_of_gt (Nat.one_le_pow _ _ (Nat.two_pow_pos t)))
  refine ⟨n, ?_, ?_⟩
  · have : 1 ≤ p.deg + 1 := Nat.succ_pos p.deg
    have : 2 * 1 * 4 ≤ n := Nat.mul_le_mul (Nat.mul_le_mul_left 2 this) ht4
    omega
  · unfold PolyBound.eval
    rw [hdiv, Nat.mul_comm (p.deg + 1) t, Nat.pow_mul, Nat.pow_succ, Nat.mul_comm ((2 ^ t) ^ p.deg) (2 ^ t)]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left p.coeff hpow_le)
      (Nat.mul_lt_mul_of_pos_right hc_lt hpow_pos)

/-- Extend a `Fin k → Nat` environment by prepending a value `v` at index `0`. -/
def consEnv {k : Nat} (v : Nat) (ρ : Fin k → Nat) : Fin (k + 1) → Nat :=
  Fin.cases v ρ

/-- Drop index `0` from a `Fin (k + 1) → Nat` environment. -/
def tailEnv {k : Nat} (ρ : Fin (k + 1) → Nat) : Fin k → Nat :=
  fun i => ρ i.succ

/-- Head projection `consEnv v ρ 0 = v`. -/
@[simp] theorem consEnv_zero {k : Nat} (v : Nat) (ρ : Fin k → Nat) :
    consEnv v ρ 0 = v := rfl

/-- Tail projection `consEnv v ρ i.succ = ρ i`. -/
@[simp] theorem consEnv_succ {k : Nat} (v : Nat) (ρ : Fin k → Nat) (i : Fin k) :
    consEnv v ρ i.succ = ρ i := rfl

/-- Dropping the head of `consEnv v ρ` recovers `ρ`. -/
@[simp] theorem tailEnv_consEnv {k : Nat} (v : Nat) (ρ : Fin k → Nat) :
    tailEnv (consEnv v ρ) = ρ := rfl

/-- Maximum value across a `Fin k → Nat` vector (`0` when `k = 0`). -/
def maxVal : ∀ {k : Nat}, (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, xs => Nat.max (xs 0) (maxVal (tailEnv xs))

/-- Every entry `xs i` is bounded by `maxVal xs`. -/
theorem le_maxVal : ∀ {k : Nat} (xs : Fin k → Nat) (i : Fin k), xs i ≤ maxVal xs
  | 0, _, i => Fin.elim0 i
  | _ + 1, xs, i => by
      cases i using Fin.cases with
      | zero => exact Nat.le_max_left _ _
      | succ j => exact Nat.le_trans (le_maxVal (tailEnv xs) j) (Nat.le_max_right _ _)

/-- `maxVal` is bounded by `B` whenever every coordinate is bounded by `B`. -/
theorem maxVal_le : ∀ {k : Nat} {xs : Fin k → Nat} {B : Nat},
    (∀ i : Fin k, xs i ≤ B) → maxVal xs ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h => Nat.max_le.mpr ⟨h 0, maxVal_le (fun j => h j.succ)⟩

/-- `maxVal` is monotone pointwise. -/
theorem maxVal_mono {k : Nat} {xs ys : Fin k → Nat} (h : ∀ i : Fin k, xs i ≤ ys i) :
    maxVal xs ≤ maxVal ys :=
  maxVal_le fun i => Nat.le_trans (h i) (le_maxVal ys i)

/-- Maximum binary bit-length across a `Fin k → Nat` vector (`0` when `k = 0`). -/
def maxBitLen : ∀ {k : Nat}, (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, xs => Nat.max (bitLen (xs 0)) (maxBitLen (tailEnv xs))

/-- Every entry's bit-length is bounded by `maxBitLen xs`. -/
theorem bitLen_le_maxBitLen : ∀ {k : Nat} (xs : Fin k → Nat) (i : Fin k),
    bitLen (xs i) ≤ maxBitLen xs
  | 0, _, i => Fin.elim0 i
  | _ + 1, xs, i => by
      cases i using Fin.cases with
      | zero => exact Nat.le_max_left _ _
      | succ j => exact Nat.le_trans (bitLen_le_maxBitLen (tailEnv xs) j) (Nat.le_max_right _ _)

/-- `maxBitLen xs ≤ B` whenever every entry has bit-length `≤ B`. -/
theorem maxBitLen_le : ∀ {k : Nat} {xs : Fin k → Nat} {B : Nat},
    (∀ i : Fin k, bitLen (xs i) ≤ B) → maxBitLen xs ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h => Nat.max_le.mpr ⟨h 0, maxBitLen_le (fun j => h j.succ)⟩

/-- `bitLen (maxVal xs) = maxBitLen xs` for every input vector. -/
theorem bitLen_maxVal_eq_maxBitLen : ∀ {k : Nat} (xs : Fin k → Nat),
    bitLen (maxVal xs) = maxBitLen xs
  | 0, _ => bitLen_zero
  | _ + 1, xs => by
      apply Nat.le_antisymm
      · simp only [maxVal, maxBitLen]
        rcases Nat.le_total (xs 0) (maxVal (tailEnv xs)) with h | h
        · have hmax : Nat.max (xs 0) (maxVal (tailEnv xs)) = maxVal (tailEnv xs) :=
            Nat.max_eq_right h
          rw [hmax, bitLen_maxVal_eq_maxBitLen (tailEnv xs)]
          exact Nat.le_max_right _ _
        · have hmax : Nat.max (xs 0) (maxVal (tailEnv xs)) = xs 0 :=
            Nat.max_eq_left h
          rw [hmax]
          exact Nat.le_max_left _ _
      · exact maxBitLen_le fun i => bitLen_mono (le_maxVal xs i)

/-- `maxBitLen (tailEnv xs) ≤ maxBitLen xs`. -/
theorem maxBitLen_tailEnv_le {k : Nat} (xs : Fin (k + 1) → Nat) :
    maxBitLen (tailEnv xs) ≤ maxBitLen xs :=
  Nat.le_max_right _ _

/-- `maxBitLen (consEnv v xs) = Nat.max (bitLen v) (maxBitLen xs)`. -/
@[simp] theorem maxBitLen_consEnv {k : Nat} (v : Nat) (xs : Fin k → Nat) :
    maxBitLen (consEnv v xs) = Nat.max (bitLen v) (maxBitLen xs) := rfl

/-! ## Section 2: Genuine Cook `PV₁` & Relativized `PV₁(α)` Function Algebra (`PV1Func`) -/

/-- Relativized oracle family `α = {(f_n, g_n)}_{n ∈ ℕ}` assigning an `rwPHP(n, n + 1)` instance
to each bit-length parameter `n`. -/
structure OracleFamily where
  inst : (n : Nat) → RWPHPInstance n (n + 1)

/-- Canonical default oracle family (used as background on lengths `k ≠ n`). -/
def defaultOracleFamily : OracleFamily where
  inst n :=
    { f := fun x => ⟨x.val, by
        have hx := x.isLt; rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega⟩
      g := fun y => ⟨y.val / 2, by
        have hy : y.val < 2 ^ n * 2 := Nat.lt_of_lt_of_eq y.isLt (Nat.pow_succ 2 n)
        omega⟩ }

/-- Replace length `n` of background family `bg` with a target finite `RWPHPInstance n (n + 1)`. -/
def patchOracle (n : Nat) (bg : OracleFamily) (target : RWPHPInstance n (n + 1)) : OracleFamily where
  inst k := if h : k = n then h ▸ target else bg.inst k

/-- Evaluating `patchOracle` at its patched length `n` returns `target`. -/
@[simp] theorem patchOracle_self (n : Nat) (bg : OracleFamily) (target : RWPHPInstance n (n + 1)) :
    (patchOracle n bg target).inst n = target := by
  simp only [patchOracle, ↓reduceDIte]

/-- Evaluating `patchOracle` at any length `k ≠ n` returns `bg.inst k`. -/
theorem patchOracle_ne {n k : Nat} (hne : k ≠ n) (bg : OracleFamily) (target : RWPHPInstance n (n + 1)) :
    (patchOracle n bg target).inst k = bg.inst k := by
  simp only [patchOracle, hne, ↓reduceDIte]

/-- Evaluate the forward oracle `f_{|a|} : {0,1}^{|a|} → {0,1}^{|a|+1}` on `(a, x)` (truncating `x` mod `2^|a|`). -/
def evalOracleF (α : OracleFamily) (a x : Nat) : Nat :=
  let n := bitLen a
  ((α.inst n).f ⟨x % 2 ^ n, Nat.mod_lt x (Nat.two_pow_pos n)⟩).val

/-- Evaluate the retraction oracle `g_{|a|} : {0,1}^{|a|+1} → {0,1}^{|a|}` on `(a, y)` (truncating `y` mod `2^{|a|+1}`). -/
def evalOracleG (α : OracleFamily) (a y : Nat) : Nat :=
  let n := bitLen a
  ((α.inst n).g ⟨y % 2 ^ (n + 1), Nat.mod_lt y (Nat.two_pow_pos (n + 1))⟩).val

/-- Forward oracle output lies strictly below `2 ^ (|a| + 1)`. -/
theorem evalOracleF_lt (α : OracleFamily) (a x : Nat) :
    evalOracleF α a x < 2 ^ (bitLen a + 1) :=
  ((α.inst (bitLen a)).f _).isLt

/-- Forward oracle output has bit-length at most `|a| + 1`. -/
theorem bitLen_evalOracleF_le (α : OracleFamily) (a x : Nat) :
    bitLen (evalOracleF α a x) ≤ bitLen a + 1 :=
  bitLen_le_iff_lt_two_pow.mpr (evalOracleF_lt α a x)

/-- Halved forward oracle output lies in `{0, 1}^{|a|}` (`≤ onesWord |a|`). -/
theorem half_evalOracleF_le (α : OracleFamily) (a x : Nat) :
    evalOracleF α a x / 2 ≤ onesWord (bitLen a) := by
  have hlt := evalOracleF_lt α a x
  rw [Nat.pow_succ] at hlt
  unfold onesWord
  have hpos : 1 ≤ 2 ^ bitLen a := Nat.one_le_two_pow
  omega

/-- Retraction oracle output lies strictly below `2 ^ |a|`. -/
theorem evalOracleG_lt (α : OracleFamily) (a y : Nat) :
    evalOracleG α a y < 2 ^ bitLen a :=
  ((α.inst (bitLen a)).g _).isLt

/-- Retraction oracle output has bit-length at most `|a|`. -/
theorem bitLen_evalOracleG_le (α : OracleFamily) (a y : Nat) :
    bitLen (evalOracleG α a y) ≤ bitLen a :=
  bitLen_le_iff_lt_two_pow.mpr (evalOracleG_lt α a y)

/-- Retraction oracle output lies in `{0, 1}^{|a|}` (`≤ onesWord |a|`). -/
theorem evalOracleG_le (α : OracleFamily) (a y : Nat) :
    evalOracleG α a y ≤ onesWord (bitLen a) := by
  have hlt := evalOracleG_lt α a y
  unfold onesWord
  have hpos : 1 ≤ 2 ^ bitLen a := Nat.one_le_two_pow
  omega

/-- Genuine Cook `PV₁` / Cobham function algebra over binary natural numbers:
- `withOracle = false`: pure unrelativized Cobham `PV₁` functions (`zero`, `proj`, `s0`, `s1`,
  `half`, `smash`, `cond`, `eqB`, `leB`, `comp`, and limited recursion on notation `lrn`).
- `withOracle = true`: relativized `PV₁(α)` functions extending `PV₁` with `oracleF` and `oracleG`. -/
inductive PV1Func (b : Bool) : Nat → Type
  | zero (k : Nat) : PV1Func b k
  | proj {k : Nat} (i : Fin k) : PV1Func b k
  | s0 : PV1Func b 1
  | s1 : PV1Func b 1
  | half : PV1Func b 1
  | smash : PV1Func b 2
  | cond : PV1Func b 3
  | eqB : PV1Func b 2
  | leB : PV1Func b 2
  | comp {m k : Nat} (g : PV1Func b m) (hs : Fin m → PV1Func b k) : PV1Func b k
  | lrn {k : Nat} (base : PV1Func b k)
      (step0 step1 : PV1Func b (k + 2)) (bound : PV1Func b (k + 1)) : PV1Func b (k + 1)
  | oracleF (hb : b = true) : PV1Func b 2
  | oracleG (hb : b = true) : PV1Func b 2

/-- Embed any unrelativized `PV₁` function (`b = false`) into relativized `PV₁(α)` (`b = true`). -/
def PV1Func.liftRel : ∀ {k : Nat}, PV1Func false k → PV1Func true k
  | _, .zero k => .zero k
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .half => .half
  | _, .smash => .smash
  | _, .cond => .cond
  | _, .eqB => .eqB
  | _, .leB => .leB
  | _, .comp g hs => .comp g.liftRel (fun j => (hs j).liftRel)
  | _, .lrn base step0 step1 bound =>
      .lrn base.liftRel step0.liftRel step1.liftRel bound.liftRel
  | _, .oracleF hb => by cases hb
  | _, .oracleG hb => by cases hb

/-- Cobham limited recursion on binary notation (`LRN`), capped at every bit by `bound cur`. -/
def evalLRN (base : Nat) (step0 step1 : Nat → Nat → Nat) (bound : Nat → Nat) : Nat → Nat
  | 0 => base
  | x + 1 =>
      let cur := x + 1
      let prev := evalLRN base step0 step1 bound (cur / 2)
      let raw := if cur % 2 = 0 then step0 cur prev else step1 cur prev
      Nat.min raw (bound cur)
termination_by x => x
decreasing_by omega

/-- Standard-model semantics of `PV1Func b k` relative to an oracle family `α`. -/
def evalPV1 (α : OracleFamily) {b : Bool} : ∀ {k : Nat}, PV1Func b k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 0
  | _, .proj i, xs => xs i
  | _, .s0, xs => 2 * xs 0
  | _, .s1, xs => 2 * xs 0 + 1
  | _, .half, xs => xs 0 / 2
  | _, .smash, xs => smash (xs 0) (xs 1)
  | _, .cond, xs => if xs 0 = 0 then xs 2 else xs 1
  | _, .eqB, xs => if xs 0 = xs 1 then 1 else 0
  | _, .leB, xs => if xs 0 ≤ xs 1 then 1 else 0
  | _, .comp g hs, xs => evalPV1 α g (fun j => evalPV1 α (hs j) xs)
  | _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      evalLRN
        (evalPV1 α base rest)
        (fun cur prev => evalPV1 α step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalPV1 α step1 (consEnv cur (consEnv prev rest)))
        (fun cur => evalPV1 α bound (consEnv cur rest))
        (xs 0)
  | _, .oracleF _, xs => evalOracleF α (xs 0) (xs 1)
  | _, .oracleG _, xs => evalOracleG α (xs 0) (xs 1)

/-- Pure (oracle-independent) semantics of unrelativized `PV₁` functions (`b = false`). -/
def evalPV1Pure {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) : Nat :=
  evalPV1 defaultOracleFamily f xs

/-- Unrelativized `PV₁` functions are completely invariant under oracle replacement. -/
theorem evalPV1_pure_irrel (α₁ α₂ : OracleFamily) :
    ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
      evalPV1 α₁ f xs = evalPV1 α₂ f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [evalPV1]
      rw [show (fun j => evalPV1 α₁ (hs j) xs) = (fun j => evalPV1 α₂ (hs j) xs) from
        funext fun j => evalPV1_pure_irrel α₁ α₂ (hs j) xs]
      exact evalPV1_pure_irrel α₁ α₂ g _
  | _, .lrn base step0 step1 bound, xs => by
      simp only [evalPV1]
      rw [evalPV1_pure_irrel α₁ α₂ base _,
        show (fun c p => evalPV1 α₁ step0 (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalPV1 α₂ step0 (consEnv c (consEnv p (tailEnv xs)))) from funext fun _ => funext fun _ => evalPV1_pure_irrel α₁ α₂ step0 _,
        show (fun c p => evalPV1 α₁ step1 (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalPV1 α₂ step1 (consEnv c (consEnv p (tailEnv xs)))) from funext fun _ => funext fun _ => evalPV1_pure_irrel α₁ α₂ step1 _,
        show (fun c => evalPV1 α₁ bound (consEnv c (tailEnv xs))) =
          (fun c => evalPV1 α₂ bound (consEnv c (tailEnv xs))) from funext fun _ => evalPV1_pure_irrel α₁ α₂ bound _]
  | _, .oracleF hb, _ | _, .oracleG hb, _ => by cases hb

/-- Lifting an unrelativized `PV₁` function preserves its evaluation under every oracle. -/
theorem evalPV1_liftRel (α : OracleFamily) :
    ∀ {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat),
      evalPV1 α f.liftRel xs = evalPV1Pure f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [PV1Func.liftRel, evalPV1, evalPV1Pure]
      rw [show (fun j => evalPV1 α (hs j).liftRel xs) = (fun j => evalPV1 defaultOracleFamily (hs j) xs) from
        funext fun j => evalPV1_liftRel α (hs j) xs]
      exact evalPV1_liftRel α g _
  | _, .lrn base step0 step1 bound, xs => by
      simp only [PV1Func.liftRel, evalPV1, evalPV1Pure]
      rw [evalPV1_liftRel α base _,
        show (fun c p => evalPV1 α step0.liftRel (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalPV1 defaultOracleFamily step0 (consEnv c (consEnv p (tailEnv xs)))) from funext fun _ => funext fun _ => evalPV1_liftRel α step0 _,
        show (fun c p => evalPV1 α step1.liftRel (consEnv c (consEnv p (tailEnv xs)))) =
          (fun c p => evalPV1 defaultOracleFamily step1 (consEnv c (consEnv p (tailEnv xs)))) from funext fun _ => funext fun _ => evalPV1_liftRel α step1 _,
        show (fun c => evalPV1 α bound.liftRel (consEnv c (tailEnv xs))) =
          (fun c => evalPV1 defaultOracleFamily bound (consEnv c (tailEnv xs))) from funext fun _ => evalPV1_liftRel α bound _]
      rfl
  | _, .oracleF hb, _ | _, .oracleG hb, _ => by cases hb

/-- Fold a `Fin m`-indexed family of `PolyBound`s under `PolyBound.max`. -/
def maxPolyFin : ∀ {m : Nat}, (Fin m → PolyBound) → PolyBound
  | 0, _ => PolyBound.const 0
  | _ + 1, ps => (ps 0).max (maxPolyFin (fun i => ps i.succ))

/-- `maxPolyFin` dominates every element `ps j`. -/
theorem le_eval_maxPolyFin : ∀ {m : Nat} (ps : Fin m → PolyBound) (j : Fin m) (M : Nat),
    (ps j).eval M ≤ (maxPolyFin ps).eval M
  | 0, _, j, _ => Fin.elim0 j
  | _ + 1, ps, j, M => by
      cases j using Fin.cases with
      | zero => exact PolyBound.le_eval_max_left _ _ M
      | succ i =>
          exact Nat.le_trans (le_eval_maxPolyFin (fun k => ps k.succ) i M)
            (PolyBound.le_eval_max_right _ _ M)

/-- Fold a `Fin m`-indexed family of `PolyBound`s under `PolyBound.add`. -/
def sumPolyFin : ∀ {m : Nat}, (Fin m → PolyBound) → PolyBound
  | 0, _ => PolyBound.const 0
  | _ + 1, ps => (ps 0).add (sumPolyFin (fun i => ps i.succ))

/-- Constructive polynomial bit-length upper bound `lenPoly f` for any `f : PV1Func b k`. -/
def lenPoly {b : Bool} : ∀ {k : Nat}, PV1Func b k → PolyBound
  | _, .zero _ => PolyBound.const 0
  | _, .proj _ | _, .s0 | _, .s1 | _, .half | _, .cond | _, .oracleF _ | _, .oracleG _ => PolyBound.id
  | _, .smash => ⟨1, 2, Nat.le_refl 1⟩
  | _, .eqB | _, .leB => PolyBound.const 1
  | _, .comp g hs => (lenPoly g).comp (maxPolyFin (fun j => lenPoly (hs j)))
  | _, .lrn base _ _ bound => (lenPoly base).max (lenPoly bound)

private theorem sq_succ_bound (m : Nat) : m * m + 1 ≤ (m + 1) ^ 2 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- **Polynomial Bit-Length Growth of Relativized `PV₁(α)` (`pv1_rel_poly_bitLen`, `[propext, Quot.sound]`):**
Every `PV1Func b k` satisfies `bitLen (evalPV1 α f xs) ≤ (lenPoly f).eval (maxBitLen xs)`
uniformly over all oracles `α` and inputs `xs`. -/
theorem pv1_rel_poly_bitLen (α : OracleFamily) {b : Bool} :
    ∀ {k : Nat} (f : PV1Func b k) (xs : Fin k → Nat),
      bitLen (evalPV1 α f xs) ≤ (lenPoly f).eval (maxBitLen xs)
  | _, .zero _, _ => by simp only [evalPV1, bitLen_zero, lenPoly, PolyBound.eval_const]; omega
  | _, .proj i, xs => by simp only [evalPV1, lenPoly, PolyBound.eval_id]; exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _)
  | _, .s0, xs => by simp only [evalPV1, lenPoly, PolyBound.eval_id]; exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1)
  | _, .s1, xs => by simp only [evalPV1, bitLen_s1, lenPoly, PolyBound.eval_id]; exact Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1
  | _, .half, xs => by simp only [evalPV1, bitLen_div_two, lenPoly, PolyBound.eval_id]; have := bitLen_le_maxBitLen xs 0; omega
  | _, .smash, xs => by
      simp only [evalPV1, bitLen_smash, lenPoly, PolyBound.eval, Nat.one_mul]
      have hmul := Nat.mul_le_mul (bitLen_le_maxBitLen xs 0) (bitLen_le_maxBitLen xs 1)
      have hsq := sq_succ_bound (maxBitLen xs); omega
  | _, .cond, xs => by
      simp only [evalPV1, lenPoly, PolyBound.eval_id]; split_ifs
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _)
  | _, .eqB, xs | _, .leB, xs => by
      simp only [evalPV1, lenPoly, PolyBound.eval_const]; split_ifs <;> simp only [bitLen_one, bitLen_zero] <;> omega
  | _, .comp g hs, xs => by
      simp only [evalPV1, lenPoly]
      have hys : maxBitLen (fun j => evalPV1 α (hs j) xs) ≤ (maxPolyFin (fun j => lenPoly (hs j))).eval (maxBitLen xs) :=
        maxBitLen_le fun j => Nat.le_trans (pv1_rel_poly_bitLen α (hs j) xs) (le_eval_maxPolyFin (fun j => lenPoly (hs j)) j _)
      exact Nat.le_trans (pv1_rel_poly_bitLen α g _) (Nat.le_trans ((lenPoly g).eval_mono hys) (PolyBound.le_eval_comp _ _ _))
  | _, .lrn base step0 step1 bound, xs => by
      simp only [evalPV1, lenPoly]
      let M := maxBitLen xs; have hrest := maxBitLen_tailEnv_le xs
      cases hx : xs 0 with
      | zero =>
          rw [evalLRN]
          exact Nat.le_trans (pv1_rel_poly_bitLen α base _) (Nat.le_trans ((lenPoly base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ M))
      | succ m =>
          rw [evalLRN]
          have hcurM : maxBitLen (consEnv (m + 1) (tailEnv xs)) ≤ M := by
            rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨hx ▸ bitLen_le_maxBitLen xs 0, hrest⟩
          exact Nat.le_trans (bitLen_min_le_right _ _)
            (Nat.le_trans (pv1_rel_poly_bitLen α bound _) (Nat.le_trans ((lenPoly bound).eval_mono hcurM) (PolyBound.le_eval_max_right _ _ M)))
  | _, .oracleF _, xs => by simp only [evalPV1, lenPoly, PolyBound.eval_id]; exact Nat.le_trans (bitLen_evalOracleF_le α _ _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1)
  | _, .oracleG _, xs => by simp only [evalPV1, lenPoly, PolyBound.eval_id]; exact Nat.le_trans (bitLen_evalOracleG_le α _ _) (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _))

/-- **Polynomial Bit-Length Growth of Pure Cook `PV₁` (`pv1_poly_bitLen`, `[propext, Quot.sound]`):**
Every unrelativized `PV1Func false k` satisfies `|evalPV1Pure f xs| ≤ (lenPoly f).eval (maxBitLen xs)`. -/
theorem pv1_poly_bitLen {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    bitLen (evalPV1Pure f xs) ≤ (lenPoly f).eval (maxBitLen xs) :=
  pv1_rel_poly_bitLen defaultOracleFamily f xs

/-! ### Explicit Step-Complexity Accounting for `PV₁` & `PV₁(α)` -/

/-- Step-counted `LRN` evaluator charging base steps plus per-bit `step`, `bound`, and comparison cost. -/
def stepsLRN (baseSteps : Nat)
    (step0Val step1Val step0Steps step1Steps : Nat → Nat → Nat)
    (boundVal boundSteps : Nat → Nat)
    (baseVal : Nat) : Nat → Nat
  | 0 => baseSteps + 1
  | x + 1 =>
      let cur := x + 1
      let prevVal := evalLRN baseVal step0Val step1Val boundVal (cur / 2)
      let prevSteps := stepsLRN baseSteps step0Val step1Val step0Steps step1Steps boundVal boundSteps baseVal (cur / 2)
      let rawSteps := if cur % 2 = 0 then step0Steps cur prevVal else step1Steps cur prevVal
      prevSteps + rawSteps + boundSteps cur + 1
termination_by x => x
decreasing_by omega

/-- Explicit step cost of evaluating `f : PV1Func b k` on input vector `xs` under oracle `α`,
charging bit-length work on basic operations and full recursive cost on `comp` and `lrn`. -/
def stepsPV1 (α : OracleFamily) {b : Bool} : ∀ {k : Nat}, PV1Func b k → (Fin k → Nat) → Nat
  | _, .zero _, _ => 1
  | _, .proj i, xs => bitLen (xs i) + 1
  | _, .s0, xs => bitLen (xs 0) + 1
  | _, .s1, xs => bitLen (xs 0) + 1
  | _, .half, xs => bitLen (xs 0) + 1
  | _, .smash, xs => bitLen (xs 0) * bitLen (xs 1) + 1
  | _, .cond, xs => bitLen (xs 0) + bitLen (xs 1) + bitLen (xs 2) + 1
  | _, .eqB, xs => bitLen (xs 0) + bitLen (xs 1) + 1
  | _, .leB, xs => bitLen (xs 0) + bitLen (xs 1) + 1
  | _, .comp g hs, xs =>
      sumFin (fun j => stepsPV1 α (hs j) xs) + stepsPV1 α g (fun j => evalPV1 α (hs j) xs) + 1
  | _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      stepsLRN
        (stepsPV1 α base rest)
        (fun cur prev => evalPV1 α step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalPV1 α step1 (consEnv cur (consEnv prev rest)))
        (fun cur prev => stepsPV1 α step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => stepsPV1 α step1 (consEnv cur (consEnv prev rest)))
        (fun cur => evalPV1 α bound (consEnv cur rest))
        (fun cur => stepsPV1 α bound (consEnv cur rest))
        (evalPV1 α base rest)
        (xs 0)
  | _, .oracleF _, xs => bitLen (xs 0) + bitLen (xs 1) + 1
  | _, .oracleG _, xs => bitLen (xs 0) + bitLen (xs 1) + 1

/-- Pure step complexity of an unrelativized `PV₁` function. -/
def stepsPV1Pure {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) : Nat :=
  stepsPV1 defaultOracleFamily f xs

/-- Constructive polynomial step-complexity envelope `stepPoly f` for any `f : PV1Func b k`. -/
def stepPoly {b : Bool} : ∀ {k : Nat}, PV1Func b k → PolyBound
  | _, .zero _ => PolyBound.const 1
  | _, .proj _ => PolyBound.id
  | _, .s0 => PolyBound.id
  | _, .s1 => PolyBound.id
  | _, .half => PolyBound.id
  | _, .smash => ⟨1, 2, Nat.le_refl 1⟩
  | _, .cond => ⟨3, 1, by omega⟩
  | _, .eqB => ⟨2, 1, by omega⟩
  | _, .leB => ⟨2, 1, by omega⟩
  | _, .comp g hs =>
      let argSteps := sumPolyFin (fun j => stepPoly (hs j))
      let argLen := maxPolyFin (fun j => lenPoly (hs j))
      (argSteps.add ((stepPoly g).comp argLen)).add (PolyBound.const 1)
  | _, .lrn base step0 step1 bound =>
      let prevLen := PolyBound.id.max ((lenPoly base).max (lenPoly bound))
      let perBit := (((stepPoly step0).max (stepPoly step1)).comp prevLen).add
        ((stepPoly bound).add (PolyBound.const 1))
      ((stepPoly base).add (PolyBound.const 1)).add (PolyBound.id.mul perBit)
  | _, .oracleF _ => ⟨2, 1, by omega⟩
  | _, .oracleG _ => ⟨2, 1, by omega⟩

private theorem sumFin_le_sumPolyFin :
    ∀ {m : Nat} (f : Fin m → Nat) (ps : Fin m → PolyBound) (M : Nat),
      (∀ j : Fin m, f j ≤ (ps j).eval M) →
      sumFin f ≤ (sumPolyFin ps).eval M := by
  intro m f ps M hf
  induction m with
  | zero =>
      unfold sumFin
      exact Nat.zero_le _
  | succ m ih =>
      -- Unfold `List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ`.
      have hrange : List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ :=
        List.finRange_succ
      have hfold : ∀ (l : List (Fin (m + 1))) (init : Nat),
          l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons a l ihL =>
            intro init
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihL (init + f a), ihL (f a)]
            omega
      have hsum : sumFin f = f 0 + sumFin (fun i : Fin m => f i.succ) := by
        unfold sumFin
        rw [hrange, List.foldl_cons, Nat.zero_add, hfold, List.foldl_map]
      rw [hsum]
      have hsub := ih (fun i => f i.succ) (fun i => ps i.succ) (fun i => hf i.succ)
      exact Nat.le_trans (Nat.add_le_add (hf 0) hsub) (PolyBound.le_eval_add _ _ M)

/-- **Polynomial Step Complexity of Relativized `PV₁(α)` (`pv1_rel_poly_steps`, `[propext, Quot.sound]`):**
Every `PV1Func b k` evaluates in at most `(stepPoly f).eval (maxBitLen xs)` steps uniformly over
all oracles `α` and inputs `xs`. -/
theorem pv1_rel_poly_steps (α : OracleFamily) {b : Bool} :
    ∀ {k : Nat} (f : PV1Func b k) (xs : Fin k → Nat),
      stepsPV1 α f xs ≤ (stepPoly f).eval (maxBitLen xs)
  | _, .zero _, _ => by simp only [stepsPV1, stepPoly, PolyBound.eval_const]; omega
  | _, .proj i, xs => by simp only [stepsPV1, stepPoly, PolyBound.eval_id]; exact Nat.add_le_add_right (bitLen_le_maxBitLen xs i) 1
  | _, .s0, xs | _, .s1, xs | _, .half, xs => by simp only [stepsPV1, stepPoly, PolyBound.eval_id]; exact Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1
  | _, .smash, xs => by
      simp only [stepsPV1, stepPoly, PolyBound.eval, Nat.one_mul]
      have hmul := Nat.mul_le_mul (bitLen_le_maxBitLen xs 0) (bitLen_le_maxBitLen xs 1)
      have hsq := sq_succ_bound (maxBitLen xs); omega
  | _, .cond, xs => by
      simp only [stepsPV1, stepPoly, PolyBound.eval, Nat.pow_one]
      have := bitLen_le_maxBitLen xs 0; have := bitLen_le_maxBitLen xs 1; have := bitLen_le_maxBitLen xs 2; omega
  | _, .eqB, xs | _, .leB, xs | _, .oracleF _, xs | _, .oracleG _, xs => by
      simp only [stepsPV1, stepPoly, PolyBound.eval, Nat.pow_one]
      have := bitLen_le_maxBitLen xs 0; have := bitLen_le_maxBitLen xs 1; omega
  | _, .comp g hs, xs => by
      simp only [stepsPV1, stepPoly]; let M := maxBitLen xs; let ys := fun j => evalPV1 α (hs j) xs
      have hsum := sumFin_le_sumPolyFin (fun j => stepsPV1 α (hs j) xs) (fun j => stepPoly (hs j)) M (fun j => pv1_rel_poly_steps α (hs j) xs)
      have hys : maxBitLen ys ≤ (maxPolyFin (fun j => lenPoly (hs j))).eval M :=
        maxBitLen_le fun j => Nat.le_trans (pv1_rel_poly_bitLen α (hs j) xs) (le_eval_maxPolyFin (fun j => lenPoly (hs j)) j M)
      have hg := Nat.le_trans (pv1_rel_poly_steps α g ys) (Nat.le_trans ((stepPoly g).eval_mono hys) (PolyBound.le_eval_comp _ _ M))
      have h12 := Nat.le_trans (Nat.add_le_add hsum hg) (PolyBound.le_eval_add _ _ M)
      exact Nat.le_trans (Nat.add_le_add h12 (by simp only [PolyBound.eval_const]; omega : 1 ≤ (PolyBound.const 1).eval M)) (PolyBound.le_eval_add _ _ M)
  | _, .lrn base step0 step1 bound, xs => by
      simp only [stepsPV1, stepPoly]; let M := maxBitLen xs; let rest := tailEnv xs
      have hrest : maxBitLen rest ≤ M := maxBitLen_tailEnv_le xs
      let prevLen := PolyBound.id.max ((lenPoly base).max (lenPoly bound))
      let perBit := (((stepPoly step0).max (stepPoly step1)).comp prevLen).add ((stepPoly bound).add (PolyBound.const 1))
      have hbaseStep : stepsPV1 α base rest + 1 ≤ ((stepPoly base).add (PolyBound.const 1)).eval M :=
        Nat.le_trans (Nat.add_le_add (Nat.le_trans (pv1_rel_poly_steps α base rest) ((stepPoly base).eval_mono hrest))
          (by simp only [PolyBound.eval_const]; omega : 1 ≤ (PolyBound.const 1).eval M)) (PolyBound.le_eval_add _ _ M)
      have hgen : ∀ cur : Nat, cur ≤ xs 0 →
          stepsLRN (stepsPV1 α base rest)
            (fun c p => evalPV1 α step0 (consEnv c (consEnv p rest))) (fun c p => evalPV1 α step1 (consEnv c (consEnv p rest)))
            (fun c p => stepsPV1 α step0 (consEnv c (consEnv p rest))) (fun c p => stepsPV1 α step1 (consEnv c (consEnv p rest)))
            (fun c => evalPV1 α bound (consEnv c rest)) (fun c => stepsPV1 α bound (consEnv c rest))
            (evalPV1 α base rest) cur ≤ ((stepPoly base).add (PolyBound.const 1)).eval M + bitLen cur * perBit.eval M := by
        intro cur; induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur; cases cur with
            | zero => rw [stepsLRN, bitLen_zero, Nat.zero_mul, Nat.add_zero]; exact hbaseStep
            | succ m =>
                let c := m + 1; have ih_div := ih (c / 2) (by omega) (by omega)
                have hbit_c : bitLen c = bitLen (c / 2) + 1 := bitLen_pos (by omega)
                let prevV := evalLRN (evalPV1 α base rest)
                  (fun c' p => evalPV1 α step0 (consEnv c' (consEnv p rest)))
                  (fun c' p => evalPV1 α step1 (consEnv c' (consEnv p rest)))
                  (fun c' => evalPV1 α bound (consEnv c' rest)) (c / 2)
                have hprev_bit : bitLen prevV ≤ ((lenPoly base).max (lenPoly bound)).eval M := by
                  dsimp only [prevV]; cases hcd : c / 2 with
                  | zero => rw [evalLRN]; exact Nat.le_trans (pv1_rel_poly_bitLen α base rest) (Nat.le_trans ((lenPoly base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ M))
                  | succ k =>
                      rw [evalLRN]
                      have hkM : maxBitLen (consEnv (k + 1) rest) ≤ M := by
                        rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono (by omega : k + 1 ≤ xs 0)) (bitLen_le_maxBitLen xs 0), hrest⟩
                      exact Nat.le_trans (bitLen_min_le_right _ _) (Nat.le_trans (pv1_rel_poly_bitLen α bound _) (Nat.le_trans ((lenPoly bound).eval_mono hkM) (PolyBound.le_eval_max_right _ _ M)))
                have hcM : maxBitLen (consEnv c rest) ≤ M := by
                  rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0), hrest⟩
                have hprevM : maxBitLen (consEnv c (consEnv prevV rest)) ≤ prevLen.eval M := by
                  rw [maxBitLen_consEnv, maxBitLen_consEnv]
                  have hMle : M ≤ prevLen.eval M := Nat.le_trans (Nat.le_succ M) (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id ((lenPoly base).max (lenPoly bound)) M)
                  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0)) hMle,
                    Nat.max_le.mpr ⟨Nat.le_trans hprev_bit (PolyBound.le_eval_max_right PolyBound.id _ M), Nat.le_trans hrest hMle⟩⟩
                have hrawStep : (if c % 2 = 0 then stepsPV1 α step0 (consEnv c (consEnv prevV rest)) else stepsPV1 α step1 (consEnv c (consEnv prevV rest))) ≤
                    (((stepPoly step0).max (stepPoly step1)).comp prevLen).eval M := by
                  split_ifs
                  · exact Nat.le_trans (pv1_rel_poly_steps α step0 _) (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (Nat.le_trans (((stepPoly step0).max (stepPoly step1)).eval_mono hprevM) (PolyBound.le_eval_comp _ _ M)))
                  · exact Nat.le_trans (pv1_rel_poly_steps α step1 _) (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (Nat.le_trans (((stepPoly step0).max (stepPoly step1)).eval_mono hprevM) (PolyBound.le_eval_comp _ _ M)))
                have hbdStep : stepsPV1 α bound (consEnv c rest) + 1 ≤ ((stepPoly bound).add (PolyBound.const 1)).eval M :=
                  Nat.le_trans (Nat.add_le_add (Nat.le_trans (pv1_rel_poly_steps α bound _) ((stepPoly bound).eval_mono hcM))
                    (by simp only [PolyBound.eval_const]; omega : 1 ≤ (PolyBound.const 1).eval M)) (PolyBound.le_eval_add _ _ M)
                have hbitCost : (if c % 2 = 0 then stepsPV1 α step0 (consEnv c (consEnv prevV rest)) else stepsPV1 α step1 (consEnv c (consEnv prevV rest))) +
                    (stepsPV1 α bound (consEnv c rest) + 1) ≤ perBit.eval M :=
                  Nat.le_trans (Nat.add_le_add hrawStep hbdStep) (PolyBound.le_eval_add _ _ M)
                rw [stepsLRN, hbit_c, Nat.add_mul, Nat.one_mul]
                dsimp only [c, prevV] at hbitCost ih_div ⊢
                omega
      have hbit0 : bitLen (xs 0) ≤ PolyBound.id.eval M := by simp only [PolyBound.eval_id]; exact Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)
      have hmul : bitLen (xs 0) * perBit.eval M ≤ (PolyBound.id.mul perBit).eval M := by rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hbit0
      exact Nat.le_trans (hgen (xs 0) (Nat.le_refl _)) (Nat.le_trans (Nat.add_le_add_left hmul _) (PolyBound.le_eval_add _ _ M))

/-- **Polynomial Step Complexity of Pure Cook `PV₁` (`pv1_poly_steps`, `[propext, Quot.sound]`):**
Every unrelativized `PV1Func false k` evaluates in at most `(stepPoly f).eval (maxBitLen xs)` steps. -/
theorem pv1_poly_steps {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    stepsPV1Pure f xs ≤ (stepPoly f).eval (maxBitLen xs) :=
  pv1_rel_poly_steps defaultOracleFamily f xs

/-! ### Explicit Cobham `PV₁` Constructions: `onesLenFunc` and Monotone `polyBoundFunc` -/

/-- Cobham `PV₁` function computing `onesWord (bitLen x) = 2 ^ |x| - 1` via `lrn`,
giving native `PV₁` domain bounds `x < 2 ^ |a| ↔ x ≤ onesLen(a)`. -/
def onesLenFunc {b : Bool} : PV1Func b 1 :=
  .lrn (.zero 0)
    (.comp .s1 (fun _ => .proj 1))
    (.comp .s1 (fun _ => .proj 1))
    .s1

/-- `onesLenFunc` evaluates to `onesWord (bitLen (xs 0))` under every oracle. -/
theorem evalPV1_onesLenFunc (α : OracleFamily) {b : Bool} (xs : Fin 1 → Nat) :
    evalPV1 α (onesLenFunc (b := b)) xs = onesWord (bitLen (xs 0)) := by
  simp only [onesLenFunc, evalPV1]
  have hgen : ∀ x : Nat,
      evalLRN 0 (fun _ prev => 2 * prev + 1) (fun _ prev => 2 * prev + 1)
        (fun cur => 2 * cur + 1) x = onesWord (bitLen x) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN, bitLen_zero]; rfl
        | succ m =>
            let cur := m + 1
            have hih := ih (cur / 2) (by omega)
            rw [evalLRN]
            change Nat.min (if cur % 2 = 0 then 2 * _ + 1 else 2 * _ + 1) (2 * cur + 1) =
              onesWord (bitLen cur)
            have hite : (if cur % 2 = 0 then
                2 * evalLRN 0 (fun _ prev => 2 * prev + 1) (fun _ prev => 2 * prev + 1)
                  (fun c => 2 * c + 1) (cur / 2) + 1
              else
                2 * evalLRN 0 (fun _ prev => 2 * prev + 1) (fun _ prev => 2 * prev + 1)
                  (fun c => 2 * c + 1) (cur / 2) + 1) =
              2 * onesWord (bitLen (cur / 2)) + 1 := by
              rw [hih]; split_ifs <;> rfl
            rw [hite]
            have hpow_le : 2 ^ (bitLen cur - 1) ≤ cur := two_pow_bitLen_pred_le (Nat.succ_ne_zero m)
            have hbit : bitLen cur = bitLen (cur / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have hones : 2 * onesWord (bitLen (cur / 2)) + 1 = onesWord (bitLen cur) := by
              unfold onesWord
              rw [hbit, Nat.pow_succ]
              have h1 : 1 ≤ 2 ^ bitLen (cur / 2) := Nat.one_le_two_pow
              omega
            rw [hones]
            apply Nat.min_eq_left
            unfold onesWord
            rw [hbit, Nat.pow_succ]
            rw [hbit, Nat.add_sub_cancel] at hpow_le
            omega
  exact hgen (xs 0)

/-- Binary tuple `Fin 2 → α` reducing definitionally on `0` and `1`. -/
def vec2 {α : Type} (a b : α) : Fin 2 → α := fun i => if i.val = 0 then a else b

/-- Ternary tuple `Fin 3 → α` reducing definitionally on `0`, `1`, and `2`. -/
def vec3 {α : Type} (a b c : α) : Fin 3 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- Constructive `PV₁` binary maximum function `(x, y) ↦ max x y`. -/
def max2Func {b : Bool} : PV1Func b 2 :=
  .comp .cond (vec3 (.comp .leB (vec2 (.proj 0) (.proj 1))) (.proj 1) (.proj 0))

/-- `max2Func` evaluates to `Nat.max (xs 0) (xs 1)`. -/
theorem evalPV1_max2Func (α : OracleFamily) {b : Bool} (xs : Fin 2 → Nat) :
    evalPV1 α (max2Func (b := b)) xs = Nat.max (xs 0) (xs 1) := by
  simp only [max2Func, evalPV1, vec2, vec3, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.one_ne_zero, Nat.reduceEqDiff]
  by_cases h : xs 0 ≤ xs 1
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]
    exact (Nat.max_eq_right h).symm
  · simp only [h, ↓reduceIte]
    have hgt : xs 1 ≤ xs 0 := by omega
    exact (Nat.max_eq_left hgt).symm

/-- Constructive `PV₁` `k`-ary maximum function `xs ↦ maxVal xs`. -/
def maxAllFunc {b : Bool} : (k : Nat) → PV1Func b k
  | 0 => .zero 0
  | k + 1 =>
      .comp max2Func (vec2 (.proj 0) (.comp (maxAllFunc k) (fun i => .proj i.succ)))

/-- `maxAllFunc k` evaluates to `maxVal xs`. -/
theorem evalPV1_maxAllFunc (α : OracleFamily) {b : Bool} :
    ∀ {k : Nat} (xs : Fin k → Nat), evalPV1 α (maxAllFunc (b := b) k) xs = maxVal xs
  | 0, _ => rfl
  | k + 1, xs => by
      simp only [maxAllFunc, evalPV1]
      rw [evalPV1_max2Func]
      simp only [vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, evalPV1]
      have hih := evalPV1_maxAllFunc α (b := b) (tailEnv xs)
      change Nat.max (xs 0) (evalPV1 α (maxAllFunc k) (tailEnv xs)) = maxVal xs
      rw [hih]
      rfl

/-- Iterate `s1` (`v ↦ 2 * v + 1`) `n` times on a `PV1Func`. -/
def iterS1 {b : Bool} {k : Nat} : Nat → PV1Func b k → PV1Func b k
  | 0, f => f
  | n + 1, f => .comp .s1 (fun _ => iterS1 n f)

/-- `iterS1 n f` increases bit-length by exactly `n`. -/
theorem bitLen_evalPV1_iterS1 (α : OracleFamily) {b : Bool} {k : Nat} (n : Nat)
    (f : PV1Func b k) (xs : Fin k → Nat) :
    bitLen (evalPV1 α (iterS1 n f) xs) = bitLen (evalPV1 α f xs) + n := by
  induction n with
  | zero => exact (Nat.add_zero _).symm
  | succ n ih =>
      simp only [iterS1, evalPV1, bitLen_s1, ih]
      omega

/-- `iterS1 n f` is monotone whenever `f` is monotone. -/
theorem evalPV1_iterS1_mono (α : OracleFamily) {b : Bool} {k : Nat} (n : Nat)
    {f : PV1Func b k} {xs ys : Fin k → Nat}
    (h : evalPV1 α f xs ≤ evalPV1 α f ys) :
    evalPV1 α (iterS1 n f) xs ≤ evalPV1 α (iterS1 n f) ys := by
  induction n with
  | zero => exact h
  | succ n ih =>
      simp only [iterS1, evalPV1]
      omega

/-- Iterated `smash` function computing a monotone `PV₁` value of bit-length `≥ (|m| + 1) ^ d`. -/
def powSmashFunc {b : Bool} {k : Nat} : Nat → PV1Func b k → PV1Func b k
  | 0, _ => iterS1 1 (.zero k)
  | d + 1, m => .comp .smash (vec2 (powSmashFunc d m) (.comp .s1 (fun _ => m)))

/-- Bit-length lower bound for `powSmashFunc d m`: `(bitLen (eval m xs) + 1) ^ d ≤ bitLen (eval (powSmashFunc d m) xs)`. -/
theorem bitLen_evalPV1_powSmashFunc (α : OracleFamily) {b : Bool} {k : Nat} (d : Nat)
    (m : PV1Func b k) (xs : Fin k → Nat) :
    (bitLen (evalPV1 α m xs) + 1) ^ d ≤ bitLen (evalPV1 α (powSmashFunc d m) xs) := by
  induction d with
  | zero =>
      simp only [powSmashFunc, Nat.pow_zero, bitLen_evalPV1_iterS1, evalPV1, bitLen_zero, Nat.zero_add]
      exact Nat.le_refl 1
  | succ d ih =>
      simp only [powSmashFunc, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero,
        bitLen_smash, bitLen_s1, Nat.pow_succ]
      have hmul := Nat.mul_le_mul_right (bitLen (evalPV1 α m xs) + 1) ih
      omega

/-- `powSmashFunc d m` is monotone whenever `m` is monotone. -/
theorem evalPV1_powSmashFunc_mono (α : OracleFamily) {b : Bool} {k : Nat} (d : Nat)
    {m : PV1Func b k} {xs ys : Fin k → Nat}
    (h : evalPV1 α m xs ≤ evalPV1 α m ys) :
    evalPV1 α (powSmashFunc d m) xs ≤ evalPV1 α (powSmashFunc d m) ys := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
      simp only [powSmashFunc, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      exact smash_mono ih (by omega)

/-- Constructive monotone `PV₁` polynomial upper-bound function `polyBoundFunc k p`:
evaluates to at least `2 ^ (p.eval (maxBitLen xs))`, so it bounds every value of bit-length
`≤ p.eval (maxBitLen xs)` and is monotone in all coordinates. -/
def polyBoundFunc {b : Bool} (k : Nat) (p : PolyBound) : PV1Func b k :=
  .comp .smash (vec2 (iterS1 p.coeff (.zero k)) (powSmashFunc p.deg (maxAllFunc k)))

/-- `polyBoundFunc k p` dominates `2 ^ (p.eval (maxBitLen xs))`. -/
theorem two_pow_le_evalPV1_polyBoundFunc (α : OracleFamily) {b : Bool} (k : Nat) (p : PolyBound)
    (xs : Fin k → Nat) :
    2 ^ (p.eval (maxBitLen xs)) ≤ evalPV1 α (polyBoundFunc (b := b) k p) xs := by
  simp only [polyBoundFunc, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero,
    smash, PolyBound.eval]
  apply Nat.pow_le_pow_right (Nat.le_succ 1)
  rw [bitLen_evalPV1_iterS1, evalPV1, bitLen_zero, Nat.zero_add]
  apply Nat.mul_le_mul_left p.coeff
  have hps := bitLen_evalPV1_powSmashFunc α p.deg (maxAllFunc (b := b) k) xs
  rwa [evalPV1_maxAllFunc, bitLen_maxVal_eq_maxBitLen] at hps

/-- Any value `v` with `bitLen v ≤ p.eval (maxBitLen xs)` satisfies `v ≤ evalPV1 α (polyBoundFunc k p) xs`. -/
theorem le_evalPV1_polyBoundFunc_of_bitLen (α : OracleFamily) {b : Bool} {k : Nat} (p : PolyBound)
    {xs : Fin k → Nat} {v : Nat} (hv : bitLen v ≤ p.eval (maxBitLen xs)) :
    v ≤ evalPV1 α (polyBoundFunc (b := b) k p) xs :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp hv)
    (two_pow_le_evalPV1_polyBoundFunc α k p xs))

/-- `polyBoundFunc k p` is monotone pointwise across all `k` inputs. -/
theorem evalPV1_polyBoundFunc_mono (α : OracleFamily) {b : Bool} {k : Nat} (p : PolyBound)
    {xs ys : Fin k → Nat} (h : ∀ i : Fin k, xs i ≤ ys i) :
    evalPV1 α (polyBoundFunc (b := b) k p) xs ≤ evalPV1 α (polyBoundFunc (b := b) k p) ys := by
  simp only [polyBoundFunc, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
  apply smash_mono (evalPV1_iterS1_mono α p.coeff (f := .zero k) (xs := xs) (ys := ys) (by simp only [evalPV1]; exact Nat.le_refl 0))
  apply evalPV1_powSmashFunc_mono
  rw [evalPV1_maxAllFunc, evalPV1_maxAllFunc]
  exact maxVal_mono h

/-! ## Section 3: Adaptive `QueryTree` Compilation for Relativized `PV₁(α)` Functions -/

/-- Value-returning adaptive oracle query tree over `RWPHPInstance n m`. -/
inductive QueryTree (n m : Nat) (α : Type) : Type
  | ret (v : α) : QueryTree n m α
  | queryF (x : BitWord n) (k : BitWord m → QueryTree n m α) : QueryTree n m α
  | queryG (y : BitWord m) (k : BitWord n → QueryTree n m α) : QueryTree n m α

/-- Execute a `QueryTree` against a finite oracle `inst : RWPHPInstance n m`. -/
def QueryTree.run {n m : Nat} {α : Type} (inst : RWPHPInstance n m) : QueryTree n m α → α
  | .ret v => v
  | .queryF x k => (k (inst.f x)).run inst
  | .queryG y k => (k (inst.g y)).run inst

/-- Worst-case query depth of a `QueryTree`. -/
def QueryTree.depth {n m : Nat} {α : Type} : QueryTree n m α → Nat
  | .ret _ => 0
  | .queryF _ k =>
      1 + ((List.finRange (2 ^ m)).foldl (fun acc y => Nat.max acc (k y).depth) 0)
  | .queryG _ k =>
      1 + ((List.finRange (2 ^ n)).foldl (fun acc x => Nat.max acc (k x).depth) 0)

/-- Post-compose a leaf function on a `QueryTree` without adding queries. -/
def QueryTree.map {n m : Nat} {α β : Type} (h : α → β) : QueryTree n m α → QueryTree n m β
  | .ret v => .ret (h v)
  | .queryF x k => .queryF x (fun y => (k y).map h)
  | .queryG y k => .queryG y (fun x => (k x).map h)

/-- Sequentially compose adaptive query trees (`t >>= k`). -/
def QueryTree.bind {n m : Nat} {α β : Type} :
    QueryTree n m α → (α → QueryTree n m β) → QueryTree n m β
  | .ret v, k => k v
  | .queryF x c, k => .queryF x (fun y => (c y).bind k)
  | .queryG y c, k => .queryG y (fun x => (c x).bind k)

/-- Leaf invariant: every leaf value of a `QueryTree` satisfies `P`. -/
def QueryTree.AllLeaves {n m : Nat} {α : Type} (P : α → Prop) : QueryTree n m α → Prop
  | .ret v => P v
  | .queryF _ k => ∀ y : BitWord m, (k y).AllLeaves P
  | .queryG _ k => ∀ x : BitWord n, (k x).AllLeaves P

/-- Project a `BitWord m`-valued `QueryTree` into `ProbabilisticBoundedArithmeticAPX1.RWPHPDecisionTree n m`. -/
def QueryTree.toRWPHP {n m : Nat} : QueryTree n m (BitWord m) → RWPHPDecisionTree n m
  | .ret y => .output y
  | .queryF x k => .queryF x (fun y => (k y).toRWPHP)
  | .queryG y k => .queryG y (fun x => (k x).toRWPHP)

/-- `QueryTree.map` preserves execution semantics. -/
theorem QueryTree.run_map {n m : Nat} {α β : Type} (inst : RWPHPInstance n m) (h : α → β) :
    ∀ t : QueryTree n m α, (t.map h).run inst = h (t.run inst)
  | .ret _ => rfl
  | .queryF _ k => QueryTree.run_map inst h (k _)
  | .queryG _ k => QueryTree.run_map inst h (k _)

/-- `QueryTree.bind` matches sequential execution. -/
theorem QueryTree.run_bind {n m : Nat} {α β : Type} (inst : RWPHPInstance n m)
    (k : α → QueryTree n m β) :
    ∀ t : QueryTree n m α, (t.bind k).run inst = (k (t.run inst)).run inst
  | .ret _ => rfl
  | .queryF _ c => QueryTree.run_bind inst k (c _)
  | .queryG _ c => QueryTree.run_bind inst k (c _)

/-- `toRWPHP` preserves execution on every `RWPHPInstance n m`. -/
theorem QueryTree.run_toRWPHP {n m : Nat} (inst : RWPHPInstance n m) :
    ∀ t : QueryTree n m (BitWord m), t.toRWPHP.run inst = t.run inst
  | .ret _ => rfl
  | .queryF _ k => QueryTree.run_toRWPHP inst (k _)
  | .queryG _ k => QueryTree.run_toRWPHP inst (k _)

private theorem foldl_max_congr {α : Type} {f g : α → Nat} (h : ∀ x, f x = g x) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc x => Nat.max acc (f x)) init = l.foldl (fun acc x => Nat.max acc (g x)) init
  | [], _ => rfl
  | a :: l, init => by
      simp only [List.foldl_cons, h a]
      exact foldl_max_congr h l _

private theorem foldl_max_add_le {α : Type} {f g : α → Nat} {D : Nat}
    (h : ∀ x, f x ≤ g x + D) :
    ∀ (l : List α) (init₁ init₂ : Nat), init₁ ≤ init₂ + D →
      l.foldl (fun acc x => Nat.max acc (f x)) init₁ ≤
        l.foldl (fun acc x => Nat.max acc (g x)) init₂ + D
  | [], _, _, hi => hi
  | a :: l, init₁, init₂, hi => by
      simp only [List.foldl_cons]
      apply foldl_max_add_le h l
      have ha := h a
      exact Nat.max_le.mpr ⟨Nat.le_trans hi (Nat.add_le_add_right (Nat.le_max_left _ _) D),
        Nat.le_trans ha (Nat.add_le_add_right (Nat.le_max_right _ _) D)⟩

/-- `QueryTree.map` preserves query depth exactly. -/
theorem QueryTree.depth_map {n m : Nat} {α β : Type} (h : α → β) :
    ∀ t : QueryTree n m α, (t.map h).depth = t.depth
  | .ret _ => rfl
  | .queryF _ k => by
      simp only [QueryTree.map, QueryTree.depth]
      rw [foldl_max_congr (fun y => QueryTree.depth_map h (k y))]
  | .queryG _ k => by
      simp only [QueryTree.map, QueryTree.depth]
      rw [foldl_max_congr (fun x => QueryTree.depth_map h (k x))]

/-- `toRWPHP` preserves query depth exactly. -/
theorem QueryTree.depth_toRWPHP {n m : Nat} :
    ∀ t : QueryTree n m (BitWord m), t.toRWPHP.depth = t.depth
  | .ret _ => rfl
  | .queryF _ k => by
      simp only [QueryTree.toRWPHP, RWPHPDecisionTree.depth, QueryTree.depth]
      rw [foldl_max_congr (fun y => QueryTree.depth_toRWPHP (k y))]
  | .queryG _ k => by
      simp only [QueryTree.toRWPHP, RWPHPDecisionTree.depth, QueryTree.depth]
      rw [foldl_max_congr (fun x => QueryTree.depth_toRWPHP (k x))]

/-- Depth bound for `QueryTree.bind` given a uniform depth bound `D` on all reachable leaves. -/
theorem QueryTree.depth_bind_le {n m : Nat} {α β : Type} {P : α → Prop} {D : Nat}
    {k : α → QueryTree n m β} (hk : ∀ v, P v → (k v).depth ≤ D) :
    ∀ {t : QueryTree n m α}, t.AllLeaves P → (t.bind k).depth ≤ t.depth + D
  | .ret v, hp => by
      simp only [QueryTree.bind, QueryTree.depth, Nat.zero_add]
      exact hk v hp
  | .queryF _ c, hp => by
      simp only [QueryTree.bind, QueryTree.depth]
      have hfold := foldl_max_add_le (D := D)
        (fun y => QueryTree.depth_bind_le hk (hp y)) (List.finRange (2 ^ m)) 0 0 (Nat.zero_le _)
      omega
  | .queryG _ c, hp => by
      simp only [QueryTree.bind, QueryTree.depth]
      have hfold := foldl_max_add_le (D := D)
        (fun x => QueryTree.depth_bind_le hk (hp x)) (List.finRange (2 ^ n)) 0 0 (Nat.zero_le _)
      omega

/-- `AllLeaves` propagates through `QueryTree.map`. -/
theorem QueryTree.allLeaves_map {n m : Nat} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {h : α → β} (hh : ∀ v, P v → Q (h v)) :
    ∀ {t : QueryTree n m α}, t.AllLeaves P → (t.map h).AllLeaves Q
  | .ret v, hp => hh v hp
  | .queryF _ _, hp => fun y => QueryTree.allLeaves_map hh (hp y)
  | .queryG _ _, hp => fun x => QueryTree.allLeaves_map hh (hp x)

/-- `AllLeaves` propagates through `QueryTree.bind`. -/
theorem QueryTree.allLeaves_bind {n m : Nat} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {k : α → QueryTree n m β} (hk : ∀ v, P v → (k v).AllLeaves Q) :
    ∀ {t : QueryTree n m α}, t.AllLeaves P → (t.bind k).AllLeaves Q
  | .ret v, hp => hk v hp
  | .queryF _ _, hp => fun y => QueryTree.allLeaves_bind hk (hp y)
  | .queryG _ _, hp => fun x => QueryTree.allLeaves_bind hk (hp x)

/-- `AllLeaves` is monotone in the predicate. -/
theorem QueryTree.allLeaves_mono {n m : Nat} {α : Type} {P Q : α → Prop} (h : ∀ v, P v → Q v) :
    ∀ {t : QueryTree n m α}, t.AllLeaves P → t.AllLeaves Q
  | .ret v, hp => h v hp
  | .queryF _ _, hp => fun y => QueryTree.allLeaves_mono h (hp y)
  | .queryG _ _, hp => fun x => QueryTree.allLeaves_mono h (hp x)

/-- Sequence a `Fin m`-indexed family of `QueryTree`s into a single vector-returning `QueryTree`. -/
def seqTrees {n m' : Nat} : ∀ {m : Nat}, (Fin m → QueryTree n m' Nat) → QueryTree n m' (Fin m → Nat)
  | 0, _ => .ret (fun i => Fin.elim0 i)
  | _ + 1, ts =>
      (ts 0).bind fun v0 =>
        (seqTrees (fun i => ts i.succ)).map fun rest => consEnv v0 rest

/-- `seqTrees` evaluates each component independently on `inst`. -/
theorem seqTrees_run {n m' : Nat} (inst : RWPHPInstance n m') :
    ∀ {m : Nat} (ts : Fin m → QueryTree n m' Nat),
      (seqTrees ts).run inst = fun j => (ts j).run inst
  | 0, _ => funext fun i => Fin.elim0 i
  | _ + 1, ts => by
      simp only [seqTrees, QueryTree.run_bind, QueryTree.run_map, seqTrees_run inst]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => rfl

/-- `seqTrees` preserves per-coordinate leaf bounds. -/
theorem seqTrees_allLeaves {n m' : Nat} :
    ∀ {m : Nat} (ts : Fin m → QueryTree n m' Nat) (P : Fin m → Nat → Prop),
      (∀ j, (ts j).AllLeaves (P j)) →
      (seqTrees ts).AllLeaves (fun ys => ∀ j, P j (ys j))
  | 0, _, _, _ => fun i => Fin.elim0 i
  | _ + 1, ts, P, h => by
      simp only [seqTrees]
      refine QueryTree.allLeaves_bind (fun v0 hv0 => ?_) (h 0)
      refine QueryTree.allLeaves_map (fun rest hrest j => ?_)
        (seqTrees_allLeaves (fun i => ts i.succ) (fun i => P i.succ) (fun i => h i.succ))
      cases j using Fin.cases with
      | zero => exact hv0
      | succ i => exact hrest i

/-- Depth of `seqTrees ts` is bounded by `sumPolyFin ps` whenever `(ts j).depth ≤ (ps j).eval M`. -/
theorem seqTrees_depth_le {n m' : Nat} :
    ∀ {m : Nat} (ts : Fin m → QueryTree n m' Nat) (ps : Fin m → PolyBound) (M : Nat),
      (∀ j, (ts j).depth ≤ (ps j).eval M) →
      (seqTrees ts).depth ≤ (sumPolyFin ps).eval M
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, ts, ps, M, h => by
      simp only [seqTrees, sumPolyFin]
      have hsub := seqTrees_depth_le (fun i => ts i.succ) (fun i => ps i.succ) M (fun i => h i.succ)
      have hbind : ((ts 0).bind fun v0 =>
          (seqTrees (fun i => ts i.succ)).map fun rest => consEnv v0 rest).depth ≤
          (ts 0).depth + (sumPolyFin (fun i => ps i.succ)).eval M := by
        apply QueryTree.depth_bind_le (P := fun _ => True)
        · intro _ _
          rw [QueryTree.depth_map]
          exact hsub
        · clear hsub h
          induction (ts 0) with
          | ret _ => trivial
          | queryF _ _ ih => exact ih
          | queryG _ _ ih => exact ih
      exact Nat.le_trans hbind (Nat.le_trans (Nat.add_le_add_right (h 0) _) (PolyBound.le_eval_add _ _ M))

/-- Compile an `LRN` recursion at concrete `x : Nat` into an adaptive `QueryTree n (n + 1) Nat`. -/
def compileLRNTree (n : Nat) (baseTree : QueryTree n (n + 1) Nat)
    (step0Tree step1Tree : Nat → Nat → QueryTree n (n + 1) Nat)
    (boundTree : Nat → QueryTree n (n + 1) Nat) : Nat → QueryTree n (n + 1) Nat
  | 0 => baseTree
  | x + 1 =>
      let cur := x + 1
      (compileLRNTree n baseTree step0Tree step1Tree boundTree (cur / 2)).bind fun prev =>
        let rawTree := if cur % 2 = 0 then step0Tree cur prev else step1Tree cur prev
        rawTree.bind fun raw =>
          (boundTree cur).map fun bVal => Nat.min raw bVal
termination_by x => x
decreasing_by omega

/-- Constructive polynomial oracle-query upper bound `queryPoly f` for any `f : PV1Func true k`. -/
def queryPoly : ∀ {k : Nat}, PV1Func true k → PolyBound
  | _, .zero _ => PolyBound.const 0
  | _, .proj _ => PolyBound.const 0
  | _, .s0 => PolyBound.const 0
  | _, .s1 => PolyBound.const 0
  | _, .half => PolyBound.const 0
  | _, .smash => PolyBound.const 0
  | _, .cond => PolyBound.const 0
  | _, .eqB => PolyBound.const 0
  | _, .leB => PolyBound.const 0
  | _, .comp g hs =>
      (sumPolyFin (fun j => queryPoly (hs j))).add
        ((queryPoly g).comp (maxPolyFin (fun j => lenPoly (hs j))))
  | _, .lrn base step0 step1 bound =>
      let prevLen := PolyBound.id.max ((lenPoly base).max (lenPoly bound))
      let perBit := (((queryPoly step0).max (queryPoly step1)).comp prevLen).add (queryPoly bound)
      (queryPoly base).add (PolyBound.id.mul perBit)
  | _, .oracleF _ => PolyBound.const 1
  | _, .oracleG _ => PolyBound.const 1

/-- Compile any relativized `PV₁(α)` function `f : PV1Func true k` at target parameter `n`
(with background family `bg` on lengths `≠ n`) and concrete inputs `xs` into an adaptive
`QueryTree n (n + 1) Nat`. -/
def compilePV1Tree (n : Nat) (bg : OracleFamily) :
    ∀ {k : Nat}, PV1Func true k → (Fin k → Nat) → QueryTree n (n + 1) Nat
  | _, .zero _, _ => .ret 0
  | _, .proj i, xs => .ret (xs i)
  | _, .s0, xs => .ret (2 * xs 0)
  | _, .s1, xs => .ret (2 * xs 0 + 1)
  | _, .half, xs => .ret (xs 0 / 2)
  | _, .smash, xs => .ret (smash (xs 0) (xs 1))
  | _, .cond, xs => .ret (if xs 0 = 0 then xs 2 else xs 1)
  | _, .eqB, xs => .ret (if xs 0 = xs 1 then 1 else 0)
  | _, .leB, xs => .ret (if xs 0 ≤ xs 1 then 1 else 0)
  | _, .comp g hs, xs =>
      (seqTrees (fun j => compilePV1Tree n bg (hs j) xs)).bind fun ys =>
        compilePV1Tree n bg g ys
  | _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      compileLRNTree n
        (compilePV1Tree n bg base rest)
        (fun cur prev => compilePV1Tree n bg step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => compilePV1Tree n bg step1 (consEnv cur (consEnv prev rest)))
        (fun cur => compilePV1Tree n bg bound (consEnv cur rest))
        (xs 0)
  | _, .oracleF _, xs =>
      let a := xs 0
      let x := xs 1
      if bitLen a = n then
        .queryF ⟨x % 2 ^ n, Nat.mod_lt x (Nat.two_pow_pos n)⟩ (fun y => .ret y.val)
      else
        .ret (evalOracleF bg a x)
  | _, .oracleG _, xs =>
      let a := xs 0
      let y := xs 1
      if bitLen a = n then
        .queryG ⟨y % 2 ^ (n + 1), Nat.mod_lt y (Nat.two_pow_pos (n + 1))⟩ (fun x => .ret x.val)
      else
        .ret (evalOracleG bg a y)

/-- **Soundness of `compilePV1Tree` (`compilePV1Tree_run`, `[propext, Quot.sound]`):**
Running `compilePV1Tree n bg f xs` against `inst : RWPHPInstance n (n + 1)` yields the exact
result of `evalPV1 (patchOracle n bg inst) f xs`. -/
theorem compilePV1Tree_run (n : Nat) (bg : OracleFamily) (inst : RWPHPInstance n (n + 1)) :
    ∀ {k : Nat} (f : PV1Func true k) (xs : Fin k → Nat),
      (compilePV1Tree n bg f xs).run inst = evalPV1 (patchOracle n bg inst) f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ => rfl
  | _, .comp g hs, xs => by
      simp only [compilePV1Tree, QueryTree.run_bind, seqTrees_run, evalPV1]
      rw [show (fun j => (compilePV1Tree n bg (hs j) xs).run inst) =
        (fun j => evalPV1 (patchOracle n bg inst) (hs j) xs) from funext fun j => compilePV1Tree_run n bg inst (hs j) xs]
      exact compilePV1Tree_run n bg inst g _
  | _, .lrn base step0 step1 bound, xs => by
      simp only [compilePV1Tree, evalPV1]; let rest := tailEnv xs
      have hgen : ∀ x : Nat,
          (compileLRNTree n (compilePV1Tree n bg base rest)
            (fun cur prev => compilePV1Tree n bg step0 (consEnv cur (consEnv prev rest)))
            (fun cur prev => compilePV1Tree n bg step1 (consEnv cur (consEnv prev rest)))
            (fun cur => compilePV1Tree n bg bound (consEnv cur rest)) x).run inst =
          evalLRN (evalPV1 (patchOracle n bg inst) base rest)
            (fun cur prev => evalPV1 (patchOracle n bg inst) step0 (consEnv cur (consEnv prev rest)))
            (fun cur prev => evalPV1 (patchOracle n bg inst) step1 (consEnv cur (consEnv prev rest)))
            (fun cur => evalPV1 (patchOracle n bg inst) bound (consEnv cur rest)) x := by
        intro x; induction x using Nat.strongRecOn with
        | ind x ih =>
            cases x with
            | zero => rw [compileLRNTree, evalLRN]; exact compilePV1Tree_run n bg inst base rest
            | succ m =>
                rw [compileLRNTree, evalLRN, QueryTree.run_bind, ih ((m + 1) / 2) (by omega)]
                dsimp only; rw [QueryTree.run_bind, QueryTree.run_map, compilePV1Tree_run n bg inst bound]
                split_ifs <;> rw [compilePV1Tree_run]
      exact hgen (xs 0)
  | _, .oracleF _, xs => by
      simp only [compilePV1Tree, evalPV1, evalOracleF]; split_ifs with h
      · subst h; simp only [QueryTree.run, patchOracle_self]
      · simp only [QueryTree.run, patchOracle_ne h]
  | _, .oracleG _, xs => by
      simp only [compilePV1Tree, evalPV1, evalOracleG]; split_ifs with h
      · subst h; simp only [QueryTree.run, patchOracle_self]
      · simp only [QueryTree.run, patchOracle_ne h]

private theorem foldl_max_zero {α : Type} : ∀ l : List α, l.foldl (fun acc (_ : α) => Nat.max acc 0) 0 = 0
  | [] => rfl
  | _ :: l => by simpa only [List.foldl_cons, Nat.max_self] using foldl_max_zero l

/-- Every leaf of `compilePV1Tree n bg f xs` satisfies the uniform polynomial bit-length bound
`(lenPoly f).eval (maxBitLen xs)`, AND its query depth is bounded by `(queryPoly f).eval (maxBitLen xs)`. -/
theorem compilePV1Tree_spec (n : Nat) (bg : OracleFamily) :
    ∀ {k : Nat} (f : PV1Func true k) (xs : Fin k → Nat),
      (compilePV1Tree n bg f xs).AllLeaves (fun v => bitLen v ≤ (lenPoly f).eval (maxBitLen xs)) ∧
      (compilePV1Tree n bg f xs).depth ≤ (queryPoly f).eval (maxBitLen xs)
  | _, .zero _, _ => ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, bitLen_zero, lenPoly, PolyBound.eval_const]; omega, Nat.zero_le _⟩
  | _, .proj i, xs => ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, lenPoly, PolyBound.eval_id]; exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _), Nat.zero_le _⟩
  | _, .s0, xs => ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, lenPoly, PolyBound.eval_id]; exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1), Nat.zero_le _⟩
  | _, .s1, xs => ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, bitLen_s1, lenPoly, PolyBound.eval_id]; exact Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1, Nat.zero_le _⟩
  | _, .half, xs => ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, bitLen_div_two, lenPoly, PolyBound.eval_id]; have := bitLen_le_maxBitLen xs 0; omega, Nat.zero_le _⟩
  | _, .smash, xs =>
      ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, bitLen_smash, lenPoly, PolyBound.eval, Nat.one_mul]
          have hmul := Nat.mul_le_mul (bitLen_le_maxBitLen xs 0) (bitLen_le_maxBitLen xs 1)
          have hsq := sq_succ_bound (maxBitLen xs); omega, Nat.zero_le _⟩
  | _, .cond, xs =>
      ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, lenPoly, PolyBound.eval_id]; split_ifs
          · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
          · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _), Nat.zero_le _⟩
  | _, .eqB, _ | _, .leB, _ =>
      ⟨by simp only [compilePV1Tree, QueryTree.AllLeaves, lenPoly, PolyBound.eval_const]; split_ifs <;> simp only [bitLen_one, bitLen_zero] <;> omega, Nat.zero_le _⟩
  | _, .comp g hs, xs => by
      simp only [compilePV1Tree, lenPoly, queryPoly]; let M := maxBitLen xs; let argLen := maxPolyFin (fun j => lenPoly (hs j))
      have hseqL : (seqTrees (fun j => compilePV1Tree n bg (hs j) xs)).AllLeaves (fun ys => maxBitLen ys ≤ argLen.eval M) :=
        QueryTree.allLeaves_mono (fun ys hys => maxBitLen_le fun j => Nat.le_trans (hys j) (le_eval_maxPolyFin (fun j => lenPoly (hs j)) j M))
          (seqTrees_allLeaves _ _ (fun j => (compilePV1Tree_spec n bg (hs j) xs).1))
      have hseqD := seqTrees_depth_le _ (fun j => queryPoly (hs j)) M (fun j => (compilePV1Tree_spec n bg (hs j) xs).2)
      refine ⟨QueryTree.allLeaves_bind (P := fun ys => maxBitLen ys ≤ argLen.eval M)
        (fun ys hys => QueryTree.allLeaves_mono (fun v hv =>
          Nat.le_trans hv (Nat.le_trans ((lenPoly g).eval_mono hys) (PolyBound.le_eval_comp _ _ M))) (compilePV1Tree_spec n bg g ys).1) hseqL, ?_⟩
      have hbind := QueryTree.depth_bind_le (P := fun ys => maxBitLen ys ≤ argLen.eval M)
        (D := ((queryPoly g).comp argLen).eval M)
        (fun ys hys => Nat.le_trans (compilePV1Tree_spec n bg g ys).2 (Nat.le_trans ((queryPoly g).eval_mono hys) (PolyBound.le_eval_comp _ _ M))) hseqL
      exact Nat.le_trans hbind (Nat.le_trans (Nat.add_le_add_right hseqD _) (PolyBound.le_eval_add _ _ M))
  | _, .lrn base step0 step1 bound, xs => by
      simp only [compilePV1Tree, lenPoly, queryPoly]; let M := maxBitLen xs; let rest := tailEnv xs
      have hrest := maxBitLen_tailEnv_le xs; let outLen := (lenPoly base).max (lenPoly bound)
      let prevLen := PolyBound.id.max outLen; let perBit := (((queryPoly step0).max (queryPoly step1)).comp prevLen).add (queryPoly bound)
      have hgen : ∀ cur : Nat, cur ≤ xs 0 →
          (compileLRNTree n (compilePV1Tree n bg base rest)
            (fun c p => compilePV1Tree n bg step0 (consEnv c (consEnv p rest)))
            (fun c p => compilePV1Tree n bg step1 (consEnv c (consEnv p rest)))
            (fun c => compilePV1Tree n bg bound (consEnv c rest)) cur).AllLeaves (fun v => bitLen v ≤ outLen.eval M) ∧
          (compileLRNTree n (compilePV1Tree n bg base rest)
            (fun c p => compilePV1Tree n bg step0 (consEnv c (consEnv p rest)))
            (fun c p => compilePV1Tree n bg step1 (consEnv c (consEnv p rest)))
            (fun c => compilePV1Tree n bg bound (consEnv c rest)) cur).depth ≤ (queryPoly base).eval M + bitLen cur * perBit.eval M := by
        intro cur; induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur; cases cur with
            | zero =>
                rw [compileLRNTree, bitLen_zero, Nat.zero_mul]; obtain ⟨hL, hD⟩ := compilePV1Tree_spec n bg base rest
                exact ⟨QueryTree.allLeaves_mono (fun v hv => Nat.le_trans hv (Nat.le_trans ((lenPoly base).eval_mono hrest) (PolyBound.le_eval_max_left _ _ M))) hL,
                  by rw [Nat.add_zero ((queryPoly base).eval M)]; exact Nat.le_trans hD ((queryPoly base).eval_mono hrest)⟩
            | succ m =>
                let c := m + 1; obtain ⟨ihL, ihD⟩ := ih (c / 2) (by omega) (by omega)
                have hbit_c : bitLen c = bitLen (c / 2) + 1 := bitLen_pos (by omega)
                have hcM : maxBitLen (consEnv c rest) ≤ M := by
                  rw [maxBitLen_consEnv]; exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0), hrest⟩
                obtain ⟨hbL, hbD⟩ := compilePV1Tree_spec n bg bound (consEnv c rest)
                have hbL' := QueryTree.allLeaves_mono (fun v hv => Nat.le_trans hv (Nat.le_trans ((lenPoly bound).eval_mono hcM) (PolyBound.le_eval_max_right (lenPoly base) (lenPoly bound) M))) hbL
                have hbD' := Nat.le_trans hbD ((queryPoly bound).eval_mono hcM)
                have hstepSpec : ∀ prev : Nat, bitLen prev ≤ outLen.eval M →
                    let rawT := if c % 2 = 0 then compilePV1Tree n bg step0 (consEnv c (consEnv prev rest)) else compilePV1Tree n bg step1 (consEnv c (consEnv prev rest))
                    rawT.AllLeaves (fun _ => True) ∧ rawT.depth ≤ (((queryPoly step0).max (queryPoly step1)).comp prevLen).eval M := fun prev hprev => by
                  have hMle : M ≤ prevLen.eval M := Nat.le_trans (Nat.le_succ M) (by simpa only [PolyBound.eval_id] using PolyBound.le_eval_max_left PolyBound.id outLen M)
                  have hprevM : maxBitLen (consEnv c (consEnv prev rest)) ≤ prevLen.eval M := by
                    rw [maxBitLen_consEnv, maxBitLen_consEnv]
                    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hcur) (bitLen_le_maxBitLen xs 0)) hMle,
                      Nat.max_le.mpr ⟨Nat.le_trans hprev (PolyBound.le_eval_max_right PolyBound.id _ M), Nat.le_trans hrest hMle⟩⟩
                  dsimp only; split_ifs
                  · obtain ⟨hL, hD⟩ := compilePV1Tree_spec n bg step0 _
                    exact ⟨QueryTree.allLeaves_mono (fun _ _ => trivial) hL, Nat.le_trans hD (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (Nat.le_trans (((queryPoly step0).max (queryPoly step1)).eval_mono hprevM) (PolyBound.le_eval_comp _ _ M)))⟩
                  · obtain ⟨hL, hD⟩ := compilePV1Tree_spec n bg step1 _
                    exact ⟨QueryTree.allLeaves_mono (fun _ _ => trivial) hL, Nat.le_trans hD (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (Nat.le_trans (((queryPoly step0).max (queryPoly step1)).eval_mono hprevM) (PolyBound.le_eval_comp _ _ M)))⟩
                rw [compileLRNTree]
                refine ⟨QueryTree.allLeaves_bind (fun prev hprev => QueryTree.allLeaves_bind (fun raw _ =>
                  QueryTree.allLeaves_map (Q := fun v => bitLen v ≤ outLen.eval M) (fun bVal hbVal => Nat.le_trans (bitLen_min_le_right raw bVal) hbVal) hbL') (hstepSpec prev hprev).1) ihL, ?_⟩
                have houter := QueryTree.depth_bind_le (P := fun v => bitLen v ≤ outLen.eval M) (D := perBit.eval M)
                  (k := fun prev => (if c % 2 = 0 then compilePV1Tree n bg step0 (consEnv c (consEnv prev rest)) else compilePV1Tree n bg step1 (consEnv c (consEnv prev rest))).bind fun raw =>
                    (compilePV1Tree n bg bound (consEnv c rest)).map fun bVal => Nat.min raw bVal)
                  (fun prev hprev => Nat.le_trans (QueryTree.depth_bind_le (P := fun _ => True) (D := (queryPoly bound).eval M)
                    (k := fun raw => (compilePV1Tree n bg bound (consEnv c rest)).map fun bVal => Nat.min raw bVal)
                    (fun _ _ => by rw [QueryTree.depth_map]; exact hbD') (hstepSpec prev hprev).1)
                    (Nat.le_trans (Nat.add_le_add_right (hstepSpec prev hprev).2 _) (PolyBound.le_eval_add _ _ M))) ihL
                rw [hbit_c, Nat.add_mul, Nat.one_mul]; exact Nat.le_trans houter (by omega)
      obtain ⟨hL, hD⟩ := hgen (xs 0) (Nat.le_refl _)
      have hbit0 : bitLen (xs 0) ≤ PolyBound.id.eval M := by simp only [PolyBound.eval_id]; exact Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)
      have hmul : bitLen (xs 0) * perBit.eval M ≤ (PolyBound.id.mul perBit).eval M := by rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ hbit0
      exact ⟨hL, Nat.le_trans hD (Nat.le_trans (Nat.add_le_add_left hmul _) (PolyBound.le_eval_add _ _ M))⟩
  | _, .oracleF _, xs => by
      simp only [compilePV1Tree, lenPoly, queryPoly, PolyBound.eval_id, PolyBound.eval_const]; split_ifs with h
      · exact ⟨fun y => by simp only [QueryTree.AllLeaves]; have := bitLen_le_iff_lt_two_pow.mpr y.isLt; have := bitLen_le_maxBitLen xs 0; omega,
          by simp only [QueryTree.depth, foldl_max_zero]; omega⟩
      · exact ⟨by simp only [QueryTree.AllLeaves]; exact Nat.le_trans (bitLen_evalOracleF_le bg _ _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1), Nat.zero_le _⟩
  | _, .oracleG _, xs => by
      simp only [compilePV1Tree, lenPoly, queryPoly, PolyBound.eval_id, PolyBound.eval_const]; split_ifs with h
      · exact ⟨fun x => by simp only [QueryTree.AllLeaves]; have := bitLen_le_iff_lt_two_pow.mpr x.isLt; have := bitLen_le_maxBitLen xs 0; omega,
          by simp only [QueryTree.depth, foldl_max_zero]; omega⟩
      · exact ⟨by simp only [QueryTree.AllLeaves]; exact Nat.le_trans (bitLen_evalOracleG_le bg _ _) (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _)), Nat.zero_le _⟩

/-- Polynomial query-depth bound extracted from `compilePV1Tree_spec`. -/
theorem compilePV1Tree_depth (n : Nat) (bg : OracleFamily) {k : Nat} (f : PV1Func true k)
    (xs : Fin k → Nat) :
    (compilePV1Tree n bg f xs).depth ≤ (queryPoly f).eval (maxBitLen xs) :=
  (compilePV1Tree_spec n bg f xs).2

/-- Compile a unary `PV₁(α)` witness function `w : PV1Func true 1` at length `n` (evaluated on
`onesWord n`, which has `bitLen = n`) directly into an `RWPHPDecisionTree n (n + 1)` whose depth
is at most `(queryPoly w).eval n`. -/
def pv1ToRWPHPTree (n : Nat) (bg : OracleFamily) (w : PV1Func true 1) :
    RWPHPDecisionTree n (n + 1) :=
  ((compilePV1Tree n bg w (fun _ => onesWord n)).map
    (fun v => (⟨v % 2 ^ (n + 1), Nat.mod_lt v (Nat.two_pow_pos (n + 1))⟩ : BitWord (n + 1)))).toRWPHP

/-- **Unary `PV₁(α)` → `RWPHPDecisionTree` Theorem (`pv1_func_to_rwphp_tree`, `[propext, Quot.sound]`):**
For any `w : PV1Func true 1` and `n : Nat`, `pv1ToRWPHPTree n bg w` has query depth at most
`(queryPoly w).eval n` and outputs `evalPV1 (patchOracle n bg inst) w (fun _ => onesWord n) % 2^(n+1)`
on every `inst : RWPHPInstance n (n + 1)`. -/
theorem pv1_func_to_rwphp_tree (n : Nat) (bg : OracleFamily) (w : PV1Func true 1) :
    (pv1ToRWPHPTree n bg w).depth ≤ (queryPoly w).eval n ∧
    ∀ inst : RWPHPInstance n (n + 1),
      ((pv1ToRWPHPTree n bg w).run inst).val =
        evalPV1 (patchOracle n bg inst) w (fun _ => onesWord n) % 2 ^ (n + 1) := by
  have hmax : maxBitLen (fun _ : Fin 1 => onesWord n) = n := by
    simp only [maxBitLen, bitLen_onesWord, Nat.max_zero]
  refine ⟨?_, fun inst => ?_⟩
  · unfold pv1ToRWPHPTree
    rw [QueryTree.depth_toRWPHP, QueryTree.depth_map]
    simpa only [hmax] using compilePV1Tree_depth n bg w (fun _ => onesWord n)
  · unfold pv1ToRWPHPTree
    rw [QueryTree.run_toRWPHP, QueryTree.run_map, compilePV1Tree_run]

/-! ## Section 4: `PV₁` / `PV₁(α)` Terms, Formulas, Equational + `PIND` Calculus, & Herbrand Witnessing -/

private theorem forall_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := fun _ h =>
  (List.mem_cons.mp h).elim (· ▸ hx) (hxs _)

private theorem tail_all {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (h : ∀ y ∈ x :: xs, P y) : ∀ y ∈ xs, P y := fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by cases b <;> cases h; rfl

private theorem bool_not_false {b : Bool} (h : (!b) = false) : b = true := by cases b <;> cases h; rfl

/-- Lift a context renaming `r : Fin ctx₁ → Fin ctx₂` under a newly bound variable at index `0`. -/
def liftRen {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) : Fin (ctx₁ + 1) → Fin (ctx₂ + 1) :=
  Fin.cases 0 (fun i => (r i).succ)

/-- First-order terms over the Cobham `PV₁` (`b = false`) or relativized `PV₁(α)` (`b = true`)
function algebra in a context of `ctx` free variables. -/
inductive PV1Term (b : Bool) (ctx : Nat) : Type
  | var (i : Fin ctx) : PV1Term b ctx
  | app {m : Nat} (f : PV1Func b m) (args : Fin m → PV1Term b ctx) : PV1Term b ctx

/-- Evaluate a `PV1Term b ctx` in environment `ρ : Fin ctx → Nat` under oracle family `α`. -/
def evalTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) : PV1Term b ctx → Nat
  | .var i => ρ i
  | .app f args => evalPV1 α f (fun j => evalTerm α ρ (args j))

/-- Rename free variables in a `PV1Term`. -/
def PV1Term.rename {b : Bool} {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    PV1Term b ctx₁ → PV1Term b ctx₂
  | .var i => .var (r i)
  | .app f args => .app f (fun j => (args j).rename r)

/-- Lift a term substitution `σ` under one binder at index `0`. -/
def liftSubst {b : Bool} {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term b ctx₂) :
    Fin (ctx₁ + 1) → PV1Term b (ctx₂ + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- Apply a simultaneous substitution `σ` to a `PV1Term`. -/
def PV1Term.subst {b : Bool} {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term b ctx₂) :
    PV1Term b ctx₁ → PV1Term b ctx₂
  | .var i => σ i
  | .app f args => .app f (fun j => (args j).subst σ)

/-- Single-variable substitution replacing variable `0` by `t` and shifting `i + 1 ↦ i`. -/
def substOne {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : Fin (ctx + 1) → PV1Term b ctx :=
  Fin.cases t PV1Term.var

/-- Compile a `PV1Term b ctx` into an equivalent `ctx`-ary `PV1Func b ctx`. -/
def PV1Term.toFunc {b : Bool} {ctx : Nat} : PV1Term b ctx → PV1Func b ctx
  | .var i => .proj i
  | .app f args => .comp f (fun j => (args j).toFunc)

/-- Compiling a `PV1Term` via `toFunc` preserves standard-model evaluation identically. -/
theorem evalPV1_termToFunc (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term b ctx, evalPV1 α t.toFunc ρ = evalTerm α ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.toFunc, evalPV1, evalTerm]
      have harg : (fun j => evalPV1 α (args j).toFunc ρ) = (fun j => evalTerm α ρ (args j)) :=
        funext fun j => evalPV1_termToFunc α ρ (args j)
      rw [harg]

/-- Evaluating a renamed `PV1Term` equals evaluating in the pulled-back environment. -/
theorem evalTerm_rename (α : OracleFamily) {b : Bool} {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ t : PV1Term b ctx₁, evalTerm α ρ (t.rename r) = evalTerm α (fun i => ρ (r i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, evalTerm]
      have harg : (fun j => evalTerm α ρ ((args j).rename r)) =
          (fun j => evalTerm α (fun i => ρ (r i)) (args j)) :=
        funext fun j => evalTerm_rename α r ρ (args j)
      rw [harg]

/-- Weakening a `PV1Term` by `Fin.succ` ignores the newly prepended variable `v`. -/
theorem evalTerm_weaken (α : OracleFamily) {b : Bool} {ctx : Nat}
    (v : Nat) (ρ : Fin ctx → Nat) (t : PV1Term b ctx) :
    evalTerm α (consEnv v ρ) (t.rename Fin.succ) = evalTerm α ρ t :=
  evalTerm_rename α Fin.succ (consEnv v ρ) t

/-- Evaluating a substituted `PV1Term` equals evaluating in the substituted environment. -/
theorem evalTerm_subst (α : OracleFamily) {b : Bool} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term b ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ t : PV1Term b ctx₁, evalTerm α ρ (t.subst σ) = evalTerm α (fun i => evalTerm α ρ (σ i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, evalTerm]
      have harg : (fun j => evalTerm α ρ ((args j).subst σ)) =
          (fun j => evalTerm α (fun i => evalTerm α ρ (σ i)) (args j)) :=
        funext fun j => evalTerm_subst α σ ρ (args j)
      rw [harg]

/-- Single-variable substitution `substOne s` evaluates variable `0` to `evalTerm α ρ s`. -/
theorem evalTerm_substOne (α : OracleFamily) {b : Bool} {ctx : Nat}
    (ρ : Fin ctx → Nat) (s : PV1Term b ctx) (t : PV1Term b (ctx + 1)) :
    evalTerm α ρ (t.subst (substOne s)) = evalTerm α (consEnv (evalTerm α ρ s) ρ) t := by
  rw [evalTerm_subst]
  have henv : (fun i => evalTerm α ρ (substOne s i)) = consEnv (evalTerm α ρ s) ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [henv]

/-- Constant `0` term in context `ctx`. -/
def zeroTerm {b : Bool} {ctx : Nat} : PV1Term b ctx :=
  .app (.zero 0) (fun i => Fin.elim0 i)

/-- Constant `1` term (`s1 0`) in context `ctx`. -/
def oneTerm {b : Bool} {ctx : Nat} : PV1Term b ctx :=
  .app .s1 (fun _ => zeroTerm)

/-- Binary `0`-bit successor term `s0(t) = 2 * t`. -/
def s0Term {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app .s0 (fun _ => t)

/-- Binary `1`-bit successor term `s1(t) = 2 * t + 1`. -/
def s1Term {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app .s1 (fun _ => t)

/-- Halving term `half(t) = t / 2`. -/
def halfTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app .half (fun _ => t)

/-- Conditional term `if c = 0 then e else t`. -/
def condTerm {b : Bool} {ctx : Nat} (c t e : PV1Term b ctx) : PV1Term b ctx :=
  .app .cond (vec3 c t e)

/-- Minimum term `min(t₁, t₂)` built from `cond` and `leB`. -/
def minTerm {b : Bool} {ctx : Nat} (t₁ t₂ : PV1Term b ctx) : PV1Term b ctx :=
  condTerm (.app .leB (vec2 t₁ t₂)) t₁ t₂

/-- All-ones length bound term `onesLen(t) = 2 ^ |t| - 1`. -/
def onesLenTerm {b : Bool} {ctx : Nat} (t : PV1Term b ctx) : PV1Term b ctx :=
  .app onesLenFunc (fun _ => t)

/-- Forward oracle term `f_{|a|}(x)` in relativized `PV₁(α)`. -/
def oracleFTerm {ctx : Nat} (a x : PV1Term true ctx) : PV1Term true ctx :=
  .app (.oracleF rfl) (vec2 a x)

/-- Retraction oracle term `g_{|a|}(y)` in relativized `PV₁(α)`. -/
def oracleGTerm {ctx : Nat} (a y : PV1Term true ctx) : PV1Term true ctx :=
  .app (.oracleG rfl) (vec2 a y)

/-- Evaluation of the constant-zero term `zeroTerm`. -/
@[simp] theorem evalTerm_zeroTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTerm α ρ (zeroTerm (b := b)) = 0 := rfl

/-- Evaluation of the constant-one term `oneTerm`. -/
@[simp] theorem evalTerm_oneTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTerm α ρ (oneTerm (b := b)) = 1 := rfl

/-- Evaluation of the zero-bit append term `s0Term`. -/
@[simp] theorem evalTerm_s0Term (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (s0Term t) = 2 * evalTerm α ρ t := rfl

/-- Evaluation of the one-bit append term `s1Term`. -/
@[simp] theorem evalTerm_s1Term (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (s1Term t) = 2 * evalTerm α ρ t + 1 := rfl

/-- Evaluation of the binary right-shift term `halfTerm`. -/
@[simp] theorem evalTerm_halfTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (halfTerm t) = evalTerm α ρ t / 2 := rfl

/-- Evaluation of the all-ones length term `onesLenTerm`. -/
@[simp] theorem evalTerm_onesLenTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term b ctx) : evalTerm α ρ (onesLenTerm t) = onesWord (bitLen (evalTerm α ρ t)) :=
  evalPV1_onesLenFunc α _

/-- Evaluation of the forward oracle term `oracleFTerm`. -/
@[simp] theorem evalTerm_oracleFTerm (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a x : PV1Term true ctx) :
    evalTerm α ρ (oracleFTerm a x) = evalOracleF α (evalTerm α ρ a) (evalTerm α ρ x) := by
  simp only [oracleFTerm, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero]

/-- Evaluation of the retraction oracle term `oracleGTerm`. -/
@[simp] theorem evalTerm_oracleGTerm (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a y : PV1Term true ctx) :
    evalTerm α ρ (oracleGTerm a y) = evalOracleG α (evalTerm α ρ a) (evalTerm α ρ y) := by
  simp only [oracleGTerm, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Nat.one_ne_zero]

/-- Evaluation of the minimum term `minTerm`. -/
@[simp] theorem evalTerm_minTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term b ctx) :
    evalTerm α ρ (minTerm t₁ t₂) = Nat.min (evalTerm α ρ t₁) (evalTerm α ρ t₂) := by
  simp only [minTerm, condTerm, evalTerm, evalPV1, vec2, vec3, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  by_cases h : evalTerm α ρ t₁ ≤ evalTerm α ρ t₂
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]
    exact (Nat.min_eq_left h).symm
  · simp only [h, ↓reduceIte]
    have hgt : evalTerm α ρ t₂ ≤ evalTerm α ρ t₁ := by omega
    exact (Nat.min_eq_right hgt).symm

/-- Quantifier-free (`open` / `Σ_0^b`) formulas over `PV1Term b ctx`. -/
inductive PV1QFFormula (b : Bool) (ctx : Nat) : Type
  | bot : PV1QFFormula b ctx
  | top : PV1QFFormula b ctx
  | eq (t₁ t₂ : PV1Term b ctx) : PV1QFFormula b ctx
  | le (t₁ t₂ : PV1Term b ctx) : PV1QFFormula b ctx
  | neg (φ : PV1QFFormula b ctx) : PV1QFFormula b ctx
  | conj (φ ψ : PV1QFFormula b ctx) : PV1QFFormula b ctx
  | disj (φ ψ : PV1QFFormula b ctx) : PV1QFFormula b ctx
  | impl (φ ψ : PV1QFFormula b ctx) : PV1QFFormula b ctx

/-- Boolean evaluation of a quantifier-free `PV₁` / `PV₁(α)` formula in `(α, ρ)`. -/
def evalQF (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) :
    PV1QFFormula b ctx → Bool
  | .bot => false
  | .top => true
  | .eq t₁ t₂ => decide (evalTerm α ρ t₁ = evalTerm α ρ t₂)
  | .le t₁ t₂ => decide (evalTerm α ρ t₁ ≤ evalTerm α ρ t₂)
  | .neg φ => !(evalQF α ρ φ)
  | .conj φ ψ => evalQF α ρ φ && evalQF α ρ ψ
  | .disj φ ψ => evalQF α ρ φ || evalQF α ρ ψ
  | .impl φ ψ => !(evalQF α ρ φ) || evalQF α ρ ψ

/-- Rename free variables in a `PV1QFFormula`. -/
def PV1QFFormula.rename {b : Bool} {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    PV1QFFormula b ctx₁ → PV1QFFormula b ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)

/-- Apply a substitution `σ` to a `PV1QFFormula`. -/
def PV1QFFormula.subst {b : Bool} {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term b ctx₂) :
    PV1QFFormula b ctx₁ → PV1QFFormula b ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)

/-- Evaluating a renamed `PV1QFFormula` equals evaluating in the pulled-back environment. -/
theorem evalQF_rename (α : OracleFamily) {b : Bool} {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ φ : PV1QFFormula b ctx₁, evalQF α ρ (φ.rename r) = evalQF α (fun i => ρ (r i)) φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1QFFormula.rename, evalQF, evalTerm_rename]
  | .le t₁ t₂ => by simp only [PV1QFFormula.rename, evalQF, evalTerm_rename]
  | .neg φ => congrArg Bool.not (evalQF_rename α r ρ φ)
  | .conj φ ψ => congrArg₂ Bool.and (evalQF_rename α r ρ φ) (evalQF_rename α r ρ ψ)
  | .disj φ ψ => congrArg₂ Bool.or (evalQF_rename α r ρ φ) (evalQF_rename α r ρ ψ)
  | .impl φ ψ => congrArg₂ (fun a c => !a || c) (evalQF_rename α r ρ φ) (evalQF_rename α r ρ ψ)

/-- Weakening a `PV1QFFormula` by `Fin.succ` ignores the newly prepended variable `v`. -/
theorem evalQF_weaken (α : OracleFamily) {b : Bool} {ctx : Nat}
    (v : Nat) (ρ : Fin ctx → Nat) (φ : PV1QFFormula b ctx) :
    evalQF α (consEnv v ρ) (φ.rename Fin.succ) = evalQF α ρ φ :=
  evalQF_rename α Fin.succ (consEnv v ρ) φ

/-- Weakening a target matrix `PV1QFFormula b (ctx + 1)` under binder `0` via `liftRen Fin.succ`
ignores variable `1` (`v`) while preserving witness `0` (`y`) and parameters `ρ`. -/
theorem evalQF_weakenTarget (α : OracleFamily) {b : Bool} {ctx : Nat}
    (y v : Nat) (ρ : Fin ctx → Nat) (target : PV1QFFormula b (ctx + 1)) :
    evalQF α (consEnv y (consEnv v ρ)) (target.rename (liftRen Fin.succ)) =
      evalQF α (consEnv y ρ) target := by
  rw [evalQF_rename]
  have henv : (fun i => consEnv y (consEnv v ρ) (liftRen Fin.succ i)) = consEnv y ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [henv]

/-- Evaluating a substituted `PV1QFFormula` equals evaluating in the substituted environment. -/
theorem evalQF_subst (α : OracleFamily) {b : Bool} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term b ctx₂) (ρ : Fin ctx₂ → Nat) :
    ∀ φ : PV1QFFormula b ctx₁, evalQF α ρ (φ.subst σ) = evalQF α (fun i => evalTerm α ρ (σ i)) φ
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by simp only [PV1QFFormula.subst, evalQF, evalTerm_subst]
  | .le t₁ t₂ => by simp only [PV1QFFormula.subst, evalQF, evalTerm_subst]
  | .neg φ => congrArg Bool.not (evalQF_subst α σ ρ φ)
  | .conj φ ψ => congrArg₂ Bool.and (evalQF_subst α σ ρ φ) (evalQF_subst α σ ρ ψ)
  | .disj φ ψ => congrArg₂ Bool.or (evalQF_subst α σ ρ φ) (evalQF_subst α σ ρ ψ)
  | .impl φ ψ => congrArg₂ (fun a c => !a || c) (evalQF_subst α σ ρ φ) (evalQF_subst α σ ρ ψ)

/-- Single-variable substitution `substOne s` in a `PV1QFFormula`. -/
theorem evalQF_substOne (α : OracleFamily) {b : Bool} {ctx : Nat}
    (ρ : Fin ctx → Nat) (s : PV1Term b ctx) (φ : PV1QFFormula b (ctx + 1)) :
    evalQF α ρ (φ.subst (substOne s)) = evalQF α (consEnv (evalTerm α ρ s) ρ) φ := by
  rw [evalQF_subst]
  have henv : (fun i => evalTerm α ρ (substOne s i)) = consEnv (evalTerm α ρ s) ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [henv]

/-- Compile any quantifier-free formula `q : PV1QFFormula b ctx` into its `0 / 1`-valued
characteristic `PV1Func b ctx`. -/
def PV1QFFormula.toFunc {b : Bool} {ctx : Nat} : PV1QFFormula b ctx → PV1Func b ctx
  | .bot => .zero ctx
  | .top => iterS1 1 (.zero ctx)
  | .eq t₁ t₂ => .comp .eqB (vec2 t₁.toFunc t₂.toFunc)
  | .le t₁ t₂ => .comp .leB (vec2 t₁.toFunc t₂.toFunc)
  | .neg φ => .comp .cond (vec3 φ.toFunc (.zero ctx) (iterS1 1 (.zero ctx)))
  | .conj φ ψ => .comp .cond (vec3 φ.toFunc ψ.toFunc (.zero ctx))
  | .disj φ ψ => .comp .cond (vec3 φ.toFunc (iterS1 1 (.zero ctx)) ψ.toFunc)
  | .impl φ ψ => .comp .cond (vec3 φ.toFunc ψ.toFunc (iterS1 1 (.zero ctx)))

/-- `PV1QFFormula.toFunc` computes the exact `0 / 1` indicator of `evalQF`. -/
theorem evalPV1_qfToFunc (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : PV1QFFormula b ctx, evalPV1 α φ.toFunc ρ = if evalQF α ρ φ then 1 else 0
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ => by
      simp only [PV1QFFormula.toFunc, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.one_ne_zero, evalPV1_termToFunc, evalQF]
      by_cases h : evalTerm α ρ t₁ = evalTerm α ρ t₂ <;> simp [h]
  | .le t₁ t₂ => by
      simp only [PV1QFFormula.toFunc, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.one_ne_zero, evalPV1_termToFunc, evalQF]
      by_cases h : evalTerm α ρ t₁ ≤ evalTerm α ρ t₂ <;> simp [h]
  | .neg φ => by
      change (if evalPV1 α φ.toFunc ρ = 0 then 1 else 0) = if (!evalQF α ρ φ) = true then 1 else 0
      rw [evalPV1_qfToFunc]
      cases evalQF α ρ φ <;> rfl
  | .conj φ ψ => by
      change (if evalPV1 α φ.toFunc ρ = 0 then 0 else evalPV1 α ψ.toFunc ρ) =
        if (evalQF α ρ φ && evalQF α ρ ψ) = true then 1 else 0
      rw [evalPV1_qfToFunc, evalPV1_qfToFunc]
      cases evalQF α ρ φ <;> cases evalQF α ρ ψ <;> rfl
  | .disj φ ψ => by
      change (if evalPV1 α φ.toFunc ρ = 0 then evalPV1 α ψ.toFunc ρ else 1) =
        if (evalQF α ρ φ || evalQF α ρ ψ) = true then 1 else 0
      rw [evalPV1_qfToFunc, evalPV1_qfToFunc]
      cases evalQF α ρ φ <;> cases evalQF α ρ ψ <;> rfl
  | .impl φ ψ => by
      change (if evalPV1 α φ.toFunc ρ = 0 then 1 else evalPV1 α ψ.toFunc ρ) =
        if (!evalQF α ρ φ || evalQF α ρ ψ) = true then 1 else 0
      rw [evalPV1_qfToFunc, evalPV1_qfToFunc]
      cases evalQF α ρ φ <;> cases evalQF α ρ ψ <;> rfl

/-- Domain-membership predicate `x ∈ {0, 1}^{|a|}` expressed natively in `PV₁` as `x ≤ onesLen(a)`. -/
def inSmallDom {b : Bool} {ctx : Nat} (x a : PV1Term b ctx) : PV1QFFormula b ctx :=
  .le x (onesLenTerm a)

/-- Domain-membership predicate `y ∈ {0, 1}^{|a| + 1}` expressed natively in `PV₁` as `half(y) ≤ onesLen(a)`. -/
def inLargeDom {b : Bool} {ctx : Nat} (y a : PV1Term b ctx) : PV1QFFormula b ctx :=
  .le (halfTerm y) (onesLenTerm a)

/-- Odd-parity predicate `y % 2 = 1` expressed natively in `PV₁` as `y ≠ s0(half(y))`. -/
def isOddQF {b : Bool} {ctx : Nat} (y : PV1Term b ctx) : PV1QFFormula b ctx :=
  .neg (.eq y (s0Term (halfTerm y)))

/-- `inSmallDom x a` holds iff `evalTerm x < 2 ^ bitLen (evalTerm a)`. -/
theorem evalQF_inSmallDom_iff (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (x a : PV1Term b ctx) :
    evalQF α ρ (inSmallDom x a) = true ↔ evalTerm α ρ x < 2 ^ bitLen (evalTerm α ρ a) := by
  simp only [inSmallDom, evalQF, evalTerm_onesLenTerm, onesWord, decide_eq_true_eq]
  have hpos : 1 ≤ 2 ^ bitLen (evalTerm α ρ a) := Nat.one_le_two_pow
  constructor <;> intro h <;> omega

/-- `inLargeDom y a` holds iff `evalTerm y < 2 ^ (bitLen (evalTerm a) + 1)`. -/
theorem evalQF_inLargeDom_iff (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (y a : PV1Term b ctx) :
    evalQF α ρ (inLargeDom y a) = true ↔ evalTerm α ρ y < 2 ^ (bitLen (evalTerm α ρ a) + 1) := by
  simp only [inLargeDom, evalQF, evalTerm_halfTerm, evalTerm_onesLenTerm, onesWord, decide_eq_true_eq,
    Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ bitLen (evalTerm α ρ a) := Nat.one_le_two_pow
  constructor <;> intro h <;> omega

/-- Quantifier-free matrix of relativized `rwPHP(α)` in context `[y, a]` (`var 0 = y`, `var 1 = a`):
`y ∈ {0, 1}^{|a| + 1} ∧ f_{|a|}(g_{|a|}(y)) ≠ y`. -/
def pv1RwphpBody : PV1QFFormula true 2 :=
  .conj (inLargeDom (.var 0) (.var 1))
    (.neg (.eq (oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0))) (.var 0)))

/-- Defining equations of Cook's `PV₁` (and oracle domain bounds when `b = true`). -/
inductive PV1EqAx (b : Bool) (ctx : Nat) : PV1QFFormula b ctx → Prop
  | zeroAx {k : Nat} (args : Fin k → PV1Term b ctx) :
      PV1EqAx b ctx (.eq (.app (.zero k) args) zeroTerm)
  | projAx {k : Nat} (i : Fin k) (args : Fin k → PV1Term b ctx) :
      PV1EqAx b ctx (.eq (.app (.proj i) args) (args i))
  | halfS0 (t : PV1Term b ctx) :
      PV1EqAx b ctx (.eq (halfTerm (s0Term t)) t)
  | halfS1 (t : PV1Term b ctx) :
      PV1EqAx b ctx (.eq (halfTerm (s1Term t)) t)
  | condZero (t e : PV1Term b ctx) :
      PV1EqAx b ctx (.eq (condTerm zeroTerm t e) e)
  | condNz (c t e : PV1Term b ctx) :
      PV1EqAx b ctx (.impl (.neg (.eq c zeroTerm)) (.eq (condTerm c t e) t))
  | eqBTrue (t₁ t₂ : PV1Term b ctx) :
      PV1EqAx b ctx (.impl (.eq t₁ t₂) (.eq (.app .eqB (vec2 t₁ t₂)) oneTerm))
  | eqBFalse (t₁ t₂ : PV1Term b ctx) :
      PV1EqAx b ctx (.impl (.neg (.eq t₁ t₂)) (.eq (.app .eqB (vec2 t₁ t₂)) zeroTerm))
  | leBTrue (t₁ t₂ : PV1Term b ctx) :
      PV1EqAx b ctx (.impl (.le t₁ t₂) (.eq (.app .leB (vec2 t₁ t₂)) oneTerm))
  | leBFalse (t₁ t₂ : PV1Term b ctx) :
      PV1EqAx b ctx (.impl (.neg (.le t₁ t₂)) (.eq (.app .leB (vec2 t₁ t₂)) zeroTerm))
  | compAx {m k : Nat} (g : PV1Func b m) (hs : Fin m → PV1Func b k) (args : Fin k → PV1Term b ctx) :
      PV1EqAx b ctx (.eq (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args)))
  | lrnBase {k : Nat} (base : PV1Func b k) (step0 step1 : PV1Func b (k + 2))
      (bound : PV1Func b (k + 1)) (ys : Fin k → PV1Term b ctx) :
      PV1EqAx b ctx (.eq (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys))
  | lrnStepEven {k : Nat} (base : PV1Func b k) (step0 step1 : PV1Func b (k + 2))
      (bound : PV1Func b (k + 1)) (x : PV1Term b ctx) (ys : Fin k → PV1Term b ctx) :
      PV1EqAx b ctx
        (.impl (.conj (.neg (.eq x zeroTerm)) (.eq x (s0Term (halfTerm x))))
          (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
            (minTerm (.app step0 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
              (Fin.cases (halfTerm x) ys)) ys)))
              (.app bound (Fin.cases x ys)))))
  | lrnStepOdd {k : Nat} (base : PV1Func b k) (step0 step1 : PV1Func b (k + 2))
      (bound : PV1Func b (k + 1)) (x : PV1Term b ctx) (ys : Fin k → PV1Term b ctx) :
      PV1EqAx b ctx
        (.impl (.conj (.neg (.eq x zeroTerm)) (.neg (.eq x (s0Term (halfTerm x)))))
          (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
            (minTerm (.app step1 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
              (Fin.cases (halfTerm x) ys)) ys)))
              (.app bound (Fin.cases x ys)))))
  | oracleFDom (hb : b = true) (a x : PV1Term b ctx) :
      PV1EqAx b ctx (inLargeDom (.app (.oracleF hb) (vec2 a x)) a)
  | oracleGDom (hb : b = true) (a y : PV1Term b ctx) :
      PV1EqAx b ctx (inSmallDom (.app (.oracleG hb) (vec2 a y)) a)

private theorem evalLRN_succ_arg_eq {b : Bool} {k ctx : Nat} (α : OracleFamily) (ρ : Fin ctx → Nat)
    (base : PV1Func b k) (step0 step1 : PV1Func b (k + 2)) (bound : PV1Func b (k + 1))
    (x : PV1Term b ctx) (ys : Fin k → PV1Term b ctx) {m : Nat} (hxv : evalTerm α ρ x = m + 1) :
    (fun j => evalTerm α ρ (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys) j)) =
      consEnv (m + 1) (consEnv (evalLRN (evalPV1 α base (fun j => evalTerm α ρ (ys j)))
        (fun c p => evalPV1 α step0 (consEnv c (consEnv p (fun j => evalTerm α ρ (ys j)))))
        (fun c p => evalPV1 α step1 (consEnv c (consEnv p (fun j => evalTerm α ρ (ys j)))))
        (fun c => evalPV1 α bound (consEnv c (fun j => evalTerm α ρ (ys j)))) ((m + 1) / 2))
        (fun j => evalTerm α ρ (ys j))) ∧
    (fun j => evalTerm α ρ (Fin.cases x ys j)) = consEnv (m + 1) (fun j => evalTerm α ρ (ys j)) := by
  have hhalf : evalTerm α ρ (Fin.cases (halfTerm x) ys 0) = (m + 1) / 2 := by
    change evalTerm α ρ (halfTerm x) = _; rw [evalTerm_halfTerm, hxv]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · cases j using Fin.cases with
    | zero => exact hxv
    | succ j' =>
      cases j' using Fin.cases with
      | zero =>
          change evalLRN _ _ _ _ (evalTerm α ρ (Fin.cases (halfTerm x) ys 0)) = evalLRN _ _ _ _ ((m + 1) / 2)
          rw [hhalf]; rfl
      | succ _ => rfl
  · cases j using Fin.cases with | zero => exact hxv | succ _ => rfl

/-- Soundness of every `PV1EqAx` defining equation in the standard model under every oracle `α`. -/
theorem pv1EqAx_sound (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : PV1QFFormula b ctx} (hax : PV1EqAx b ctx φ) :
    evalQF α ρ φ = true := by
  cases hax with
  | zeroAx _ | projAx _ _ | compAx _ _ _ => exact decide_eq_true rfl
  | halfS0 _ => exact decide_eq_true (by simp only [evalTerm_halfTerm, evalTerm_s0Term, Nat.mul_div_right _ Nat.zero_lt_two])
  | halfS1 _ => exact decide_eq_true (by simp only [evalTerm_halfTerm, evalTerm_s1Term]; omega)
  | condZero _ _ =>
      exact decide_eq_true (by simp only [condTerm, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, evalTerm_zeroTerm])
  | condNz c _ _ =>
      simp only [evalQF, condTerm, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
      by_cases hc : evalTerm α ρ c = 0 <;> simp [hc]
  | eqBTrue t₁ t₂ | eqBFalse t₁ t₂ =>
      simp only [evalQF, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      by_cases h : evalTerm α ρ t₁ = evalTerm α ρ t₂ <;> simp [h]
  | leBTrue t₁ t₂ | leBFalse t₁ t₂ =>
      simp only [evalQF, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      by_cases h : evalTerm α ρ t₁ ≤ evalTerm α ρ t₂ <;> simp [h]
  | lrnBase _ _ _ _ _ =>
      apply decide_eq_true; simp only [evalTerm, evalPV1]
      change evalLRN _ _ _ _ 0 = _; rw [evalLRN]; rfl
  | lrnStepEven base step0 step1 bound x ys =>
      simp only [evalQF, evalTerm_minTerm, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hx0 : evalTerm α ρ x = 0
      · left; left; simp [hx0]
      · by_cases hev : evalTerm α ρ x = 2 * (evalTerm α ρ x / 2)
        · right; cases hxv : evalTerm α ρ x with
          | zero => exact absurd hxv hx0
          | succ m =>
              have hmod : (m + 1) % 2 = 0 := by omega
              have ⟨h1, h2⟩ := evalLRN_succ_arg_eq α ρ base step0 step1 bound x ys hxv
              change evalLRN _ _ _ _ (evalTerm α ρ (Fin.cases x ys 0)) = Nat.min (evalPV1 α step0 _) (evalPV1 α bound _)
              rw [show evalTerm α ρ (Fin.cases x ys 0) = m + 1 from hxv, evalLRN, h1, h2]
              simp only [hmod, ↓reduceIte]; rfl
        · left; right; exact hev
  | lrnStepOdd base step0 step1 bound x ys =>
      simp only [evalQF, evalTerm_minTerm, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases hx0 : evalTerm α ρ x = 0
      · left; left; simp only [evalTerm_zeroTerm, hx0, decide_true, Bool.not_true]
      · by_cases hev : evalTerm α ρ x = 2 * (evalTerm α ρ x / 2)
        · left; right; change (!decide (evalTerm α ρ x = 2 * (evalTerm α ρ x / 2))) = false
          rw [decide_eq_true hev]; rfl
        · right; cases hxv : evalTerm α ρ x with
          | zero => exact absurd hxv hx0
          | succ m =>
              have hmod : (m + 1) % 2 ≠ 0 := by omega
              have ⟨h1, h2⟩ := evalLRN_succ_arg_eq α ρ base step0 step1 bound x ys hxv
              change evalLRN _ _ _ _ (evalTerm α ρ (Fin.cases x ys 0)) = Nat.min (evalPV1 α step1 _) (evalPV1 α bound _)
              rw [show evalTerm α ρ (Fin.cases x ys 0) = m + 1 from hxv, evalLRN, h1, h2]
              simp only [hmod, ↓reduceIte]; rfl
  | oracleFDom _ _ _ =>
      rw [evalQF_inLargeDom_iff]
      simp only [evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      exact evalOracleF_lt α _ _
  | oracleGDom _ _ _ =>
      rw [evalQF_inSmallDom_iff]
      simp only [evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      exact evalOracleG_lt α _ _

/-- In-place substitution replacing variable `0` by `u` while keeping variables `1..ctx` fixed. -/
def substZeroInPlace {b : Bool} {ctx : Nat} (u : PV1Term b (ctx + 1)) :
    Fin (ctx + 1) → PV1Term b (ctx + 1) :=
  Fin.cases u (fun i => .var i.succ)

/-- Evaluating `φ.subst (substZeroInPlace u)` in `consEnv x ρ` evaluates variable `0` to `evalTerm u`. -/
theorem evalQF_substZeroInPlace (α : OracleFamily) {b : Bool} {ctx : Nat}
    (x : Nat) (ρ : Fin ctx → Nat) (u : PV1Term b (ctx + 1)) (φ : PV1QFFormula b (ctx + 1)) :
    evalQF α (consEnv x ρ) (φ.subst (substZeroInPlace u)) =
      evalQF α (consEnv (evalTerm α (consEnv x ρ) u) ρ) φ := by
  rw [evalQF_subst]
  have henv : (fun i => evalTerm α (consEnv x ρ) (substZeroInPlace u i)) =
      consEnv (evalTerm α (consEnv x ρ) u) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rw [henv]

/-- Gentzen sequent calculus for Cook `PV₁` (`b = false`) and relativized `PV₁(α)` (`b = true`)
with Cobham defining equations (`PV1EqAx`), equality, quantifier-free cut, existential right
introduction (`exR`), and binary-length induction (`pind`) over a `Σ_1^b` search target
`∃ y, target(y, x̄)`. -/
inductive PV1SeqProof (b : Bool) :
    ∀ {ctx : Nat}, List (PV1QFFormula b ctx) → List (PV1QFFormula b ctx) →
      PV1QFFormula b (ctx + 1) → Prop
  | ax {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      φ ∈ Γ → φ ∈ Δ → PV1SeqProof b Γ Δ target
  | eqAx {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      PV1EqAx b ctx φ → PV1SeqProof b Γ (φ :: Δ) target
  | botL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)} :
      .bot ∈ Γ → PV1SeqProof b Γ Δ target
  | topR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)} :
      .top ∈ Δ → PV1SeqProof b Γ Δ target
  | negL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      PV1SeqProof b Γ (φ :: Δ) target → PV1SeqProof b (.neg φ :: Γ) Δ target
  | negR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ : PV1QFFormula b ctx} :
      PV1SeqProof b (φ :: Γ) Δ target → PV1SeqProof b Γ (.neg φ :: Δ) target
  | conjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1SeqProof b (φ :: ψ :: Γ) Δ target → PV1SeqProof b (.conj φ ψ :: Γ) Δ target
  | conjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1SeqProof b Γ (φ :: Δ) target → PV1SeqProof b Γ (ψ :: Δ) target →
      PV1SeqProof b Γ (.conj φ ψ :: Δ) target
  | disjL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1SeqProof b (φ :: Γ) Δ target → PV1SeqProof b (ψ :: Γ) Δ target →
      PV1SeqProof b (.disj φ ψ :: Γ) Δ target
  | disjR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1SeqProof b Γ (φ :: ψ :: Δ) target → PV1SeqProof b Γ (.disj φ ψ :: Δ) target
  | implL {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1SeqProof b Γ (φ :: Δ) target → PV1SeqProof b (ψ :: Γ) Δ target →
      PV1SeqProof b (.impl φ ψ :: Γ) Δ target
  | implR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      {φ ψ : PV1QFFormula b ctx} :
      PV1SeqProof b (φ :: Γ) (ψ :: Δ) target → PV1SeqProof b Γ (.impl φ ψ :: Δ) target
  | cut {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (A : PV1QFFormula b ctx) :
      PV1SeqProof b Γ (A :: Δ) target → PV1SeqProof b (A :: Γ) Δ target →
      PV1SeqProof b Γ Δ target
  | eqRefl {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (t : PV1Term b ctx) :
      PV1SeqProof b Γ (.eq t t :: Δ) target
  | eqSubst {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (t₁ t₂ : PV1Term b ctx) (φ : PV1QFFormula b (ctx + 1)) :
      PV1SeqProof b (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ) target
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      PV1SeqProof b Γ₁ Δ₁ target → PV1SeqProof b Γ₂ Δ₂ target
  | exR {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (t : PV1Term b ctx) :
      PV1SeqProof b Γ (target.subst (substOne t) :: Δ) target →
      PV1SeqProof b Γ Δ target
  | pind {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (φ : PV1QFFormula b (ctx + 1)) (t : PV1Term b ctx) :
      PV1SeqProof b Γ (φ.subst (substOne zeroTerm) :: Δ) target →
      PV1SeqProof b (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1SeqProof b Γ (φ.subst (substOne t) :: Δ) target

/-- Combine two candidate witness terms `w₁, w₂` for `target` via `cond`: pick `w₁` if it
satisfies `target`, else `w₂`. -/
def combineWitnessTerm {b : Bool} {ctx : Nat} (target : PV1QFFormula b (ctx + 1))
    (w₁ w₂ : PV1Term b ctx) : PV1Term b ctx :=
  condTerm (.app target.toFunc (Fin.cases w₁ PV1Term.var)) w₁ w₂

/-- Soundness of `combineWitnessTerm`: returns a valid witness whenever either `w₁` or `w₂` does. -/
theorem evalQF_combineWitnessTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (target : PV1QFFormula b (ctx + 1)) (w₁ w₂ : PV1Term b ctx)
    (h : evalQF α (consEnv (evalTerm α ρ w₁) ρ) target = true ∨
         evalQF α (consEnv (evalTerm α ρ w₂) ρ) target = true) :
    evalQF α (consEnv (evalTerm α ρ (combineWitnessTerm target w₁ w₂)) ρ) target = true := by
  have henv : (fun j => evalTerm α ρ (Fin.cases w₁ PV1Term.var j)) =
      consEnv (evalTerm α ρ w₁) ρ := by
    funext j; cases j using Fin.cases <;> rfl
  have hcond : evalTerm α ρ (combineWitnessTerm target w₁ w₂) =
      if evalQF α (consEnv (evalTerm α ρ w₁) ρ) target = true then
        evalTerm α ρ w₁
      else evalTerm α ρ w₂ := by
    simp only [combineWitnessTerm, condTerm, evalTerm, evalPV1, vec3, Fin.val_zero, Fin.val_one,
      Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, henv, evalPV1_qfToFunc]
    cases evalQF α (consEnv (evalTerm α ρ w₁) ρ) target <;> rfl
  rw [hcond]
  rcases h with h1 | h2
  · simp only [h1, ↓reduceIte]
  · cases h1 : evalQF α (consEnv (evalTerm α ρ w₁) ρ) target with
    | true => simp only [↓reduceIte, h1]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, h2]

/-- Constructive `lrn`-based witness function for `PIND` witnessing: iterates along the binary
prefixes of `x`, preserving any witness already found or invoking `wStep` at the first prefix where
the induction formula fails, capped by the monotone polynomial bound `polyBoundFunc`. -/
def pindWitnessFunc {b : Bool} {ctx : Nat} (target : PV1QFFormula b (ctx + 1))
    (w₀ : PV1Term b ctx) (wStep : PV1Term b (ctx + 1)) : PV1Func b (ctx + 1) :=
  let stepCheck : PV1Func b (ctx + 2) :=
    .comp target.toFunc (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))
  let stepCall : PV1Func b (ctx + 2) :=
    .comp wStep.toFunc (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let stepBody : PV1Func b (ctx + 2) :=
    .comp .cond (vec3 stepCheck (.proj 1) stepCall)
  let boundP : PolyBound := (lenPoly w₀.toFunc).max (lenPoly wStep.toFunc)
  .lrn w₀.toFunc stepBody stepBody (polyBoundFunc (ctx + 1) boundP)

/-- Witness term built by applying `pindWitnessFunc` to `(t, var 0, ..., var (ctx - 1))`. -/
def pindWitnessTerm {b : Bool} {ctx : Nat} (target : PV1QFFormula b (ctx + 1))
    (t w₀ : PV1Term b ctx) (wStep : PV1Term b (ctx + 1)) : PV1Term b ctx :=
  .app (pindWitnessFunc target w₀ wStep) (Fin.cases t PV1Term.var)

/-- **Core `PIND` Witnessing Invariant (`evalQF_pindWitnessTerm`, `[propext, Quot.sound]`):**
Given any predicate `P : Nat → Bool`, if `w₀` witnesses `target` whenever `P 0 = false` and
`wStep(x)` witnesses `target` whenever `P (x / 2) = true` and `P x = false`, then
`pindWitnessTerm target t w₀ wStep` witnesses `target` whenever `P (evalTerm α ρ t) = false`. -/
theorem evalQF_pindWitnessTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (target : PV1QFFormula b (ctx + 1)) (t w₀ : PV1Term b ctx) (wStep : PV1Term b (ctx + 1))
    (P : Nat → Bool)
    (hBase : P 0 = false → evalQF α (consEnv (evalTerm α ρ w₀) ρ) target = true)
    (hStep : ∀ x : Nat, P (x / 2) = true → P x = false →
      evalQF α (consEnv (evalTerm α (consEnv x ρ) wStep) ρ) target = true)
    (ht : P (evalTerm α ρ t) = false) :
    evalQF α (consEnv (evalTerm α ρ (pindWitnessTerm target t w₀ wStep)) ρ) target = true := by
  let boundP : PolyBound := (lenPoly w₀.toFunc).max (lenPoly wStep.toFunc)
  let stepCheck : PV1Func b (ctx + 2) := .comp target.toFunc (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))
  let stepCall : PV1Func b (ctx + 2) := .comp wStep.toFunc (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let stepBody : PV1Func b (ctx + 2) := .comp .cond (vec3 stepCheck (.proj 1) stepCall)
  have hgen : ∀ x : Nat,
      let v := evalPV1 α (pindWitnessFunc target w₀ wStep) (consEnv x ρ)
      v ≤ evalPV1 α (polyBoundFunc (b := b) (ctx + 1) boundP) (consEnv x ρ) ∧
      (evalQF α (consEnv v ρ) target = true ∨ P x = true) := by
    intro x; induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero =>
            have hv_eq : evalPV1 α (pindWitnessFunc target w₀ wStep) (consEnv 0 ρ) = evalTerm α ρ w₀ := by
              simp only [pindWitnessFunc, evalPV1, consEnv_zero, tailEnv_consEnv]; rw [evalLRN, evalPV1_termToFunc]
            rw [hv_eq]
            refine ⟨le_evalPV1_polyBoundFunc_of_bitLen α boundP (by
              rw [← evalPV1_termToFunc]
              exact Nat.le_trans (pv1_rel_poly_bitLen α w₀.toFunc ρ)
                (Nat.le_trans ((lenPoly w₀.toFunc).eval_mono (maxBitLen_tailEnv_le (consEnv 0 ρ))) (PolyBound.le_eval_max_left _ _ _))), ?_⟩
            cases hp0 : P 0 with
            | true => exact Or.inr rfl
            | false => exact Or.inl (hBase hp0)
        | succ m =>
            let cur := m + 1; obtain ⟨hprev_le, hprev_ok⟩ := ih (cur / 2) (by omega)
            have hbound_mono : evalPV1 α (polyBoundFunc (b := b) (ctx + 1) boundP) (consEnv (cur / 2) ρ) ≤
                evalPV1 α (polyBoundFunc (b := b) (ctx + 1) boundP) (consEnv cur ρ) :=
              evalPV1_polyBoundFunc_mono α boundP fun i => by cases i using Fin.cases with | zero => simp only [consEnv_zero]; omega | succ _ => exact Nat.le_refl _
            have hprev_le_cur := Nat.le_trans hprev_le hbound_mono
            have hstep_le_cur : evalTerm α (consEnv cur ρ) wStep ≤ evalPV1 α (polyBoundFunc (b := b) (ctx + 1) boundP) (consEnv cur ρ) :=
              le_evalPV1_polyBoundFunc_of_bitLen α boundP (by
                rw [← evalPV1_termToFunc]; exact Nat.le_trans (pv1_rel_poly_bitLen α wStep.toFunc _) (PolyBound.le_eval_max_right _ _ _))
            let prev := evalPV1 α (pindWitnessFunc target w₀ wStep) (consEnv (cur / 2) ρ)
            have hv_step : evalPV1 α (pindWitnessFunc target w₀ wStep) (consEnv cur ρ) =
                Nat.min (if evalQF α (consEnv prev ρ) target = true then prev else evalTerm α (consEnv cur ρ) wStep)
                  (evalPV1 α (polyBoundFunc (b := b) (ctx + 1) boundP) (consEnv cur ρ)) := by
              simp only [pindWitnessFunc, evalPV1, consEnv_zero, tailEnv_consEnv]; rw [evalLRN]
              have hbody : evalPV1 α stepBody (consEnv cur (consEnv prev ρ)) =
                  if evalQF α (consEnv prev ρ) target = true then prev else evalTerm α (consEnv cur ρ) wStep := by
                have hsc : evalPV1 α stepCheck (consEnv cur (consEnv prev ρ)) = if evalQF α (consEnv prev ρ) target = true then 1 else 0 := by
                  simp only [stepCheck, evalPV1]
                  rw [show (fun j => evalPV1 α (Fin.cases (PV1Func.proj (b := b) 1) (fun i => PV1Func.proj (b := b) i.succ.succ) j)
                    (consEnv cur (consEnv prev ρ))) = consEnv prev ρ from funext fun j => by cases j using Fin.cases <;> rfl, evalPV1_qfToFunc]
                have hcall : evalPV1 α stepCall (consEnv cur (consEnv prev ρ)) = evalTerm α (consEnv cur ρ) wStep := by
                  simp only [stepCall, evalPV1]
                  rw [show (fun j => evalPV1 α (Fin.cases (PV1Func.proj (b := b) 0) (fun i => PV1Func.proj (b := b) i.succ.succ) j)
                    (consEnv cur (consEnv prev ρ))) = consEnv cur ρ from funext fun j => by cases j using Fin.cases <;> rfl, evalPV1_termToFunc]
                simp only [stepBody, evalPV1, vec3, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, hsc, hcall]
                rcases Bool.eq_false_or_eq_true (evalQF α (consEnv prev ρ) target) with h | h <;> rw [h] <;> rfl
              change Nat.min (if cur % 2 = 0 then evalPV1 α stepBody (consEnv cur (consEnv prev ρ)) else evalPV1 α stepBody (consEnv cur (consEnv prev ρ))) _ = _
              by_cases hmod : cur % 2 = 0 <;> simp only [hmod, ↓reduceIte, hbody] <;> rfl
            rw [hv_step]; refine ⟨Nat.min_le_right _ _, ?_⟩
            cases hpt : evalQF α (consEnv prev ρ) target with
            | true =>
                have hmin : Nat.min prev (evalPV1 α (polyBoundFunc (b := b) (ctx + 1) boundP) (consEnv cur ρ)) = prev :=
                  Nat.min_eq_left hprev_le_cur
                simp only [↓reduceIte, hmin, hpt, true_or]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hstep_le_cur]
                have hp_div : P (cur / 2) = true := hprev_ok.resolve_left (by rw [hpt]; decide)
                cases hpc : P cur with
                | true => exact Or.inr rfl
                | false => exact Or.inl (hStep cur hp_div hpc)
  have happ : evalTerm α ρ (pindWitnessTerm target t w₀ wStep) =
      evalPV1 α (pindWitnessFunc target w₀ wStep) (consEnv (evalTerm α ρ t) ρ) := by
    simp only [pindWitnessTerm, evalTerm]
    rw [show (fun j => evalTerm α ρ (Fin.cases t PV1Term.var j)) = consEnv (evalTerm α ρ t) ρ from
      funext fun j => by cases j using Fin.cases <;> rfl]
  rw [happ]; exact (hgen (evalTerm α ρ t)).2.resolve_right (by rw [ht]; decide)

/-- **Herbrand / `∀Σ_1^b` Witnessing Theorem for Genuine `PV₁` & `PV₁(α)` + `PIND`
(`pv1_herbrand_witnessing`, `[propext, Quot.sound]`):**
Every `PV1SeqProof b Γ Δ target` (including `PIND`, equality, Cobham defining equations, and
quantifier-free cuts) constructively yields a SINGLE `PV1Term b ctx` `w` witnessing `target` in
every oracle model `α` and every assignment `ρ` satisfying `Γ` and falsifying `Δ`. -/
theorem pv1_herbrand_witnessing {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
    (π : PV1SeqProof b Γ Δ target) :
    ∃ w : PV1Term b ctx, ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
      (∀ γ ∈ Γ, evalQF α ρ γ = true) →
      (∀ δ ∈ Δ, evalQF α ρ δ = false) →
      evalQF α (consEnv (evalTerm α ρ w) ρ) target = true := by
  induction π with
  | ax h1 h2 => exact ⟨zeroTerm, fun α ρ hΓ hΔ => by have h := (hΓ _ h1).symm.trans (hΔ _ h2); cases h⟩
  | eqAx hax => exact ⟨zeroTerm, fun α ρ _ hΔ => by have h := (pv1EqAx_sound α ρ hax).symm.trans (hΔ _ List.mem_cons_self); cases h⟩
  | botL h => exact ⟨zeroTerm, fun α ρ hΓ _ => by have h' := hΓ _ h; cases h'⟩
  | topR h => exact ⟨zeroTerm, fun α ρ _ hΔ => by have h' := hΔ _ h; cases h'⟩
  | negL _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => hw α ρ (tail_all hΓ) (forall_cons (bool_not_true (hΓ _ List.mem_cons_self)) hΔ)⟩
  | negR _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => hw α ρ (forall_cons (bool_not_false (hΔ _ List.mem_cons_self)) hΓ) (tail_all hΔ)⟩
  | conjL _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => let hc := (Bool.and_eq_true _ _).mp (hΓ _ List.mem_cons_self)
        hw α ρ (forall_cons hc.1 (forall_cons hc.2 (tail_all hΓ))) hΔ⟩
  | conjR _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      rcases Bool.and_eq_false_iff.mp (hΔ _ List.mem_cons_self) with h1 | h2
      · exact Or.inl (hw₁ α ρ hΓ (forall_cons h1 (tail_all hΔ)))
      · exact Or.inr (hw₂ α ρ hΓ (forall_cons h2 (tail_all hΔ)))
  | disjL _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      rcases (Bool.or_eq_true _ _).mp (hΓ _ List.mem_cons_self) with h1 | h2
      · exact Or.inl (hw₁ α ρ (forall_cons h1 (tail_all hΓ)) hΔ)
      · exact Or.inr (hw₂ α ρ (forall_cons h2 (tail_all hΓ)) hΔ)
  | disjR _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => let hd := Bool.or_eq_false_iff.mp (hΔ _ List.mem_cons_self)
        hw α ρ hΓ (forall_cons hd.1 (forall_cons hd.2 (tail_all hΔ)))⟩
  | implL _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      have hi := hΓ _ List.mem_cons_self; simp only [evalQF, Bool.or_eq_true, Bool.not_eq_true'] at hi
      rcases hi with h1 | h2
      · exact Or.inl (hw₁ α ρ (tail_all hΓ) (forall_cons h1 hΔ))
      · exact Or.inr (hw₂ α ρ (forall_cons h2 (tail_all hΓ)) hΔ)
  | implR _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨w, fun α ρ hΓ hΔ => ?_⟩
      have hi := hΔ _ List.mem_cons_self; simp only [evalQF, Bool.or_eq_false_iff, Bool.not_eq_false'] at hi
      exact hw α ρ (forall_cons hi.1 hΓ) (forall_cons hi.2 (tail_all hΔ))
  | cut A _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      cases hA : evalQF α ρ A with
      | false => exact Or.inl (hw₁ α ρ hΓ (forall_cons hA hΔ))
      | true => exact Or.inr (hw₂ α ρ (forall_cons hA hΓ) hΔ)
  | eqRefl _ =>
      exact ⟨zeroTerm, fun α ρ _ hΔ => by have hf := hΔ _ List.mem_cons_self; simp only [evalQF, decide_true] at hf; cases hf⟩
  | eqSubst t₁ t₂ φ =>
      exact ⟨zeroTerm, fun α ρ hΓ hΔ => by
        have heq := decide_eq_true_eq.mp (hΓ _ List.mem_cons_self)
        have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self); have h2 := hΔ _ List.mem_cons_self
        rw [evalQF_substOne, heq] at h1; rw [evalQF_substOne, h1] at h2; cases h2⟩
  | weaken hΓ hΔ _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ h1 h2 => hw α ρ (fun γ h => h1 γ (hΓ γ h)) (fun δ h => h2 δ (hΔ δ h))⟩
  | exR t _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨combineWitnessTerm _ t w, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ t w ?_⟩
      cases ht : evalQF α (consEnv (evalTerm α ρ t) ρ) _ with
      | true => exact Or.inl rfl
      | false => exact Or.inr (hw α ρ hΓ (forall_cons (by rw [evalQF_substOne]; exact ht) hΔ))
  | @pind _ _ _ tgt φ t _ _ ihBase ihStep =>
      rcases ihBase with ⟨w₀, hw₀⟩; rcases ihStep with ⟨wStep, hwStep⟩
      refine ⟨pindWitnessTerm tgt t w₀ wStep, fun α ρ hΓ hΔ => ?_⟩
      refine evalQF_pindWitnessTerm α ρ tgt t w₀ wStep (fun x => evalQF α (consEnv x ρ) φ)
        (fun h0 => hw₀ α ρ hΓ (forall_cons (by rw [evalQF_substOne, evalTerm_zeroTerm]; exact h0) (tail_all hΔ)))
        (fun x hx_div hx_false => by
          have hstep := hwStep α (consEnv x ρ)
            (forall_cons (by rw [evalQF_substZeroInPlace, evalTerm_halfTerm]; exact hx_div)
              (fun _ h => let ⟨γ₀, hγ₀, he⟩ := List.mem_map.mp h; he ▸ by rw [evalQF_weaken]; exact hΓ γ₀ hγ₀))
            (forall_cons hx_false
              (fun _ h => let ⟨δ₀, hδ₀, he⟩ := List.mem_map.mp h; he ▸ by rw [evalQF_weaken]; exact hΔ δ₀ (List.mem_cons_of_mem _ hδ₀)))
          rwa [evalQF_weakenTarget] at hstep)
        (by simpa only [evalQF_substOne] using hΔ _ List.mem_cons_self)

/-- **Standard-Model Soundness of `PV₁` and `PV₁(α)` + `PIND` (`pv1_eq_pind_sound`, `[propext, Quot.sound]`):**
Every derivation in `PV1SeqProof b Γ Δ target` is sound in the standard model `ℕ` under every
oracle family `α`. -/
theorem pv1_eq_pind_sound {b : Bool} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
    (π : PV1SeqProof b Γ Δ target) (α : OracleFamily) (ρ : Fin ctx → Nat)
    (hΓ : ∀ γ ∈ Γ, evalQF α ρ γ = true) (hΔ : ∀ δ ∈ Δ, evalQF α ρ δ = false) :
    ∃ y : Nat, evalQF α (consEnv y ρ) target = true := by
  obtain ⟨w, hw⟩ := pv1_herbrand_witnessing π
  exact ⟨evalTerm α ρ w, hw α ρ hΓ hΔ⟩

/-- Quantifier-free soundness corollary for `PV₁` + `PIND`: if `Γ ⊢ [φ] ∣ ⊥`, then `Γ ⊨ φ`. -/
theorem pv1_qf_pind_sound {b : Bool} {ctx : Nat}
    {Γ : List (PV1QFFormula b ctx)} {φ : PV1QFFormula b ctx}
    (π : PV1SeqProof b Γ [φ] .bot) (α : OracleFamily) (ρ : Fin ctx → Nat)
    (hΓ : ∀ γ ∈ Γ, evalQF α ρ γ = true) :
    evalQF α ρ φ = true := by
  cases hφ : evalQF α ρ φ with
  | true => rfl
  | false =>
      obtain ⟨_, hbot⟩ := pv1_eq_pind_sound π α ρ hΓ (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ; exact hφ)
      cases hbot

private theorem evalOracleF_onesWord (α : OracleFamily) (n x : Nat) (hx : x < 2 ^ n) :
    evalOracleF α (onesWord n) x = ((α.inst n).f ⟨x, hx⟩).val := by
  have hgen : ∀ k : Nat, k = n →
      ((α.inst k).f ⟨x % 2 ^ k, Nat.mod_lt x (Nat.two_pow_pos k)⟩).val = ((α.inst n).f ⟨x, hx⟩).val := by
    intro k hk; subst hk
    exact congrArg (fun u => ((α.inst k).f u).val) (Fin.ext (Nat.mod_eq_of_lt hx))
  exact hgen (bitLen (onesWord n)) (bitLen_onesWord n)

private theorem evalOracleG_onesWord (α : OracleFamily) (n y : Nat) (hy : y < 2 ^ (n + 1)) :
    evalOracleG α (onesWord n) y = ((α.inst n).g ⟨y, hy⟩).val := by
  have hgen : ∀ k : Nat, k = n →
      ((α.inst k).g ⟨y % 2 ^ (k + 1), Nat.mod_lt y (Nat.two_pow_pos (k + 1))⟩).val =
        ((α.inst n).g ⟨y, hy⟩).val := by
    intro k hk; subst hk
    exact congrArg (fun u => ((α.inst k).g u).val) (Fin.ext (Nat.mod_eq_of_lt hy))
  exact hgen (bitLen (onesWord n)) (bitLen_onesWord n)

/-- **Shared Query-Lower-Bound Refutation of Any `PV₁(α)` Witness for `rwPHP(α)`
(`no_pv1_witness_for_rwphp`, `[propext, Quot.sound]`):**
No unary `PV₁(α)` function `w : PV1Func true 1` can witness `pv1RwphpBody` uniformly across all
oracle families `α` and length parameters `a`, proved directly from `pv1_func_to_rwphp_tree`,
`poly_lt_half_exp_eventually`, and `ProbabilisticBoundedArithmeticAPX1.rwphp_half_exp_query_lower_bound`. -/
theorem no_pv1_witness_for_rwphp (w : PV1Func true 1) :
    ¬ (∀ (α : OracleFamily) (a : Nat),
      evalQF α (consEnv (evalPV1 α w (fun _ => a)) (fun _ => a)) pv1RwphpBody = true) := by
  intro hw
  obtain ⟨n, hn2, hpoly_lt⟩ := poly_lt_half_exp_eventually (queryPoly w)
  obtain ⟨hdepth, hrun⟩ := pv1_func_to_rwphp_tree n defaultOracleFamily w
  let T := pv1ToRWPHPTree n defaultOracleFamily w
  have hbud : T.depth < 2 ^ (n / 2) := Nat.lt_of_le_of_lt hdepth hpoly_lt
  obtain ⟨inst, hfail⟩ := rwphp_half_exp_query_lower_bound hn2 (Nat.le_succ n) T hbud
  let α := patchOracle n defaultOracleFamily inst
  have hsat := hw α (onesWord n)
  let y := evalPV1 α w (fun _ => onesWord n)
  have hsat' : evalQF α (consEnv y (fun _ => onesWord n)) pv1RwphpBody = true := hsat
  simp only [pv1RwphpBody, evalQF, Bool.and_eq_true, Bool.not_eq_true'] at hsat'
  have hdom : y < 2 ^ (n + 1) := by
    have h1 := (evalQF_inLargeDom_iff α (consEnv y (fun _ => onesWord n)) (.var 0) (.var 1)).mp hsat'.1
    change y < 2 ^ (bitLen (onesWord n) + 1) at h1
    rwa [bitLen_onesWord] at h1
  have hty : (T.run inst).val = y := by
    rw [hrun inst, Nat.mod_eq_of_lt hdom]
  have hfg_eq : evalTerm α (consEnv y (fun _ : Fin 1 => onesWord n))
      (oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0))) = y := by
    rw [evalTerm_oracleFTerm, evalTerm_oracleGTerm]
    have h0 : evalTerm α (consEnv y (fun _ : Fin 1 => onesWord n)) (.var 0 : PV1Term true 2) = y := rfl
    have h1 : evalTerm α (consEnv y (fun _ : Fin 1 => onesWord n)) (.var 1 : PV1Term true 2) = onesWord n := rfl
    rw [h0, h1, evalOracleG_onesWord α n y hdom]
    have hgy_lt : ((α.inst n).g ⟨y, hdom⟩).val < 2 ^ n := ((α.inst n).g _).isLt
    rw [evalOracleF_onesWord α n _ hgy_lt]
    have heta : (⟨((α.inst n).g ⟨y, hdom⟩).val, hgy_lt⟩ : BitWord n) = (α.inst n).g ⟨y, hdom⟩ := rfl
    rw [heta]
    have hpt : α.inst n = inst := patchOracle_self n defaultOracleFamily inst
    rw [hpt]
    have hy_fin : (⟨y, hdom⟩ : BitWord (n + 1)) = T.run inst := Fin.ext hty.symm
    rw [hy_fin, hfail, hty]
  have hne := hsat'.2
  change decide (evalTerm α (consEnv y (fun _ : Fin 1 => onesWord n))
    (oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0))) = y) = false at hne
  rw [hfg_eq, decide_eq_true rfl] at hne
  cases hne

/-- **Relativized `PV₁(α) + PIND ⊬ rwPHP(α)` (`pv1_unprovable_rwphp`, `[propext, Quot.sound]`):**
Genuine Cook `PV₁(α)` with binary-length induction `PIND` cannot prove the relativized retraction
weak pigeonhole principle `rwPHP(α)`. -/
theorem pv1_unprovable_rwphp : ¬ PV1SeqProof true [] [] pv1RwphpBody := by
  intro π
  obtain ⟨w, hw⟩ := pv1_herbrand_witnessing π
  refine no_pv1_witness_for_rwphp w.toFunc fun α a => ?_
  rw [evalPV1_termToFunc]
  exact hw α (fun _ => a) (fun _ h => nomatch h) (fun _ h => nomatch h)


/-! ## Section 5: Relativized `APX₁(α)` vs. `APC₁(α)` Over Genuine `PV₁(α)` + `PIND` -/

/-- Unified domain membership predicate over genuine `PV₁(α)` terms:
`isLarge = false` checks `x < 2 ^ |a|` (`{0, 1}^{|a|}`); `isLarge = true` checks `x < 2 ^ (|a| + 1)`. -/
def inDom (isLarge : Bool) {ctx : Nat} (x a : PV1Term true ctx) : PV1QFFormula true ctx :=
  if isLarge then inLargeDom x a else inSmallDom x a

/-- Domain bit-width exponent: `|av|` when `isLarge = false`, `|av| + 1` when `isLarge = true`. -/
def domExp (isLarge : Bool) (av : Nat) : Nat :=
  if isLarge then bitLen av + 1 else bitLen av

/-- Characterization of `inDom`: `x` belongs to the domain iff its value is `< 2 ^ domExp isLarge |a|`. -/
theorem evalQF_inDom_iff (isLarge : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (x a : PV1Term true ctx) :
    evalQF α ρ (inDom isLarge x a) = true ↔ evalTerm α ρ x < 2 ^ domExp isLarge (evalTerm α ρ a) := by
  cases isLarge
  · exact evalQF_inSmallDom_iff α ρ x a
  · exact evalQF_inLargeDom_iff α ρ x a

/-- Probabilistic bounded-arithmetic formulas over genuine `PV₁(α)` terms.
`isSurj : Bool` distinguishes `APX₁(α)` approximate counting (`false`) from Jeřábek's `APC₁(α)`
`dWPHP` surjection coverings (`true`); `isLarge : Bool` selects `{0, 1}^{|a|}` (`false`) vs.
`{0, 1}^{|a| + 1}` (`true`). -/
inductive PV1ProbFormula (ctx : Nat) : Type
  | qf (q : PV1QFFormula true ctx) : PV1ProbFormula ctx
  | neg (φ : PV1ProbFormula ctx) : PV1ProbFormula ctx
  | conj (φ ψ : PV1ProbFormula ctx) : PV1ProbFormula ctx
  | disj (φ ψ : PV1ProbFormula ctx) : PV1ProbFormula ctx
  | impl (φ ψ : PV1ProbFormula ctx) : PV1ProbFormula ctx
  | countGe (isSurj isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) (num den : Nat) :
      PV1ProbFormula ctx
  | countLe (isSurj isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) (num den : Nat) :
      PV1ProbFormula ctx
  | countGeProd (isSurj : Bool) (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) (num den : Nat) :
      PV1ProbFormula ctx
  | countLeProd (isSurj : Bool) (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) (num den : Nat) :
      PV1ProbFormula ctx

/-- Finite disjunction `f 0 ∨ f 1 ∨ ... ∨ f (n - 1)` in `PV1ProbFormula ctx`. -/
def probBigDisj {ctx : Nat} : Nat → (Nat → PV1ProbFormula ctx) → PV1ProbFormula ctx
  | 0, _ => .qf .bot
  | n + 1, f => .disj (probBigDisj n f) (f n)

/-- Rename free variables in a `PV1ProbFormula`. -/
def PV1ProbFormula.rename {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → Fin ctx₂) :
    PV1ProbFormula ctx₁ → PV1ProbFormula ctx₂
  | .qf q => .qf (q.rename σ)
  | .neg φ => .neg (φ.rename σ)
  | .conj φ ψ => .conj (φ.rename σ) (ψ.rename σ)
  | .disj φ ψ => .disj (φ.rename σ) (ψ.rename σ)
  | .impl φ ψ => .impl (φ.rename σ) (ψ.rename σ)
  | .countGe s l a q k m => .countGe s l (a.rename σ) (q.rename (liftRen σ)) k m
  | .countLe s l a q k m => .countLe s l (a.rename σ) (q.rename (liftRen σ)) k m
  | .countGeProd s a₁ a₂ r k m =>
      .countGeProd s (a₁.rename σ) (a₂.rename σ) (r.rename (liftRen (liftRen σ))) k m
  | .countLeProd s a₁ a₂ r k m =>
      .countLeProd s (a₁.rename σ) (a₂.rename σ) (r.rename (liftRen (liftRen σ))) k m

/-- Substitute `PV₁(α)` terms into a `PV1ProbFormula`. -/
def PV1ProbFormula.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term true ctx₂) :
    PV1ProbFormula ctx₁ → PV1ProbFormula ctx₂
  | .qf q => .qf (q.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .countGe s l a q k m => .countGe s l (a.subst σ) (q.subst (liftSubst σ)) k m
  | .countLe s l a q k m => .countLe s l (a.subst σ) (q.subst (liftSubst σ)) k m
  | .countGeProd s a₁ a₂ r k m =>
      .countGeProd s (a₁.subst σ) (a₂.subst σ) (r.subst (liftSubst (liftSubst σ))) k m
  | .countLeProd s a₁ a₂ r k m =>
      .countLeProd s (a₁.subst σ) (a₂.subst σ) (r.subst (liftSubst (liftSubst σ))) k m

/-- Compile an `APX₁(α)` formula into `APC₁(α)` by translating approximate-counting atoms
(`isSurj = false`) into Jeřábek `dWPHP` surjection-covering atoms (`isSurj = true`). -/
def compileProbToAPC1 {ctx : Nat} : PV1ProbFormula ctx → PV1ProbFormula ctx
  | .qf q => .qf q
  | .neg φ => .neg (compileProbToAPC1 φ)
  | .conj φ ψ => .conj (compileProbToAPC1 φ) (compileProbToAPC1 ψ)
  | .disj φ ψ => .disj (compileProbToAPC1 φ) (compileProbToAPC1 ψ)
  | .impl φ ψ => .impl (compileProbToAPC1 φ) (compileProbToAPC1 ψ)
  | .countGe _ l a q k m => .countGe true l a q k m
  | .countLe _ l a q k m => .countLe true l a q k m
  | .countGeProd _ a₁ a₂ r k m => .countGeProd true a₁ a₂ r k m
  | .countLeProd _ a₁ a₂ r k m => .countLeProd true a₁ a₂ r k m

/-- `compileProbToAPC1` commutes with variable renaming. -/
theorem compileProbToAPC1_rename {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → Fin ctx₂) :
    ∀ φ : PV1ProbFormula ctx₁, compileProbToAPC1 (φ.rename σ) = (compileProbToAPC1 φ).rename σ
  | .qf _ => rfl
  | .neg φ => congrArg PV1ProbFormula.neg (compileProbToAPC1_rename σ φ)
  | .conj φ ψ => congrArg₂ PV1ProbFormula.conj (compileProbToAPC1_rename σ φ) (compileProbToAPC1_rename σ ψ)
  | .disj φ ψ => congrArg₂ PV1ProbFormula.disj (compileProbToAPC1_rename σ φ) (compileProbToAPC1_rename σ ψ)
  | .impl φ ψ => congrArg₂ PV1ProbFormula.impl (compileProbToAPC1_rename σ φ) (compileProbToAPC1_rename σ ψ)
  | .countGe _ _ _ _ _ _ | .countLe _ _ _ _ _ _ | .countGeProd _ _ _ _ _ _ | .countLeProd _ _ _ _ _ _ => rfl

/-- `compileProbToAPC1` commutes with term substitution. -/
theorem compileProbToAPC1_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term true ctx₂) :
    ∀ φ : PV1ProbFormula ctx₁, compileProbToAPC1 (φ.subst σ) = (compileProbToAPC1 φ).subst σ
  | .qf _ => rfl
  | .neg φ => congrArg PV1ProbFormula.neg (compileProbToAPC1_subst σ φ)
  | .conj φ ψ => congrArg₂ PV1ProbFormula.conj (compileProbToAPC1_subst σ φ) (compileProbToAPC1_subst σ ψ)
  | .disj φ ψ => congrArg₂ PV1ProbFormula.disj (compileProbToAPC1_subst σ φ) (compileProbToAPC1_subst σ ψ)
  | .impl φ ψ => congrArg₂ PV1ProbFormula.impl (compileProbToAPC1_subst σ φ) (compileProbToAPC1_subst σ ψ)
  | .countGe _ _ _ _ _ _ | .countLe _ _ _ _ _ _ | .countGeProd _ _ _ _ _ _ | .countLeProd _ _ _ _ _ _ => rfl

/-- `compileProbToAPC1` distributes over `probBigDisj`. -/
theorem compileProbToAPC1_bigDisj {ctx : Nat} (n : Nat) (f : Nat → PV1ProbFormula ctx) :
    compileProbToAPC1 (probBigDisj n f) = probBigDisj n (fun k => compileProbToAPC1 (f k)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ PV1ProbFormula.disj ih rfl

/-- Unified relativized sequent calculus `PV1ProbProof isAPC Γ Δ target` over genuine
`PV₁(α)` + `PIND`. Setting `isAPC = false` yields `APX₁(α)` (approximate counting without `dWPHP`);
setting `isAPC = true` yields `APC₁(α)` (Jeřábek's `dWPHP(PV₁(α))` coverings + `dwphpElim`). -/
inductive PV1ProbProof (isAPC : Bool) :
    {ctx : Nat} → List (PV1ProbFormula ctx) → List (PV1ProbFormula ctx) →
    PV1QFFormula true (ctx + 1) → Prop
  | ax {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      {φ : PV1ProbFormula ctx} : φ ∈ Γ → φ ∈ Δ → PV1ProbProof isAPC Γ Δ target
  | eqAx {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      {q : PV1QFFormula true ctx} : PV1EqAx true ctx q → PV1ProbProof isAPC Γ (.qf q :: Δ) target
  | botL {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} :
      .qf .bot ∈ Γ → PV1ProbProof isAPC Γ Δ target
  | topR {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} :
      .qf .top ∈ Δ → PV1ProbProof isAPC Γ Δ target
  | negL {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC Γ (φ :: Δ) target → PV1ProbProof isAPC (.neg φ :: Γ) Δ target
  | negR {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC (φ :: Γ) Δ target → PV1ProbProof isAPC Γ (.neg φ :: Δ) target
  | conjL {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ ψ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC (φ :: ψ :: Γ) Δ target → PV1ProbProof isAPC (.conj φ ψ :: Γ) Δ target
  | conjR {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ ψ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC Γ (φ :: Δ) target → PV1ProbProof isAPC Γ (ψ :: Δ) target → PV1ProbProof isAPC Γ (.conj φ ψ :: Δ) target
  | disjL {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ ψ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC (φ :: Γ) Δ target → PV1ProbProof isAPC (ψ :: Γ) Δ target → PV1ProbProof isAPC (.disj φ ψ :: Γ) Δ target
  | disjR {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ ψ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC Γ (φ :: ψ :: Δ) target → PV1ProbProof isAPC Γ (.disj φ ψ :: Δ) target
  | implL {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ ψ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC Γ (φ :: Δ) target → PV1ProbProof isAPC (ψ :: Γ) Δ target → PV1ProbProof isAPC (.impl φ ψ :: Γ) Δ target
  | implR {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} {φ ψ : PV1ProbFormula ctx} :
      PV1ProbProof isAPC (φ :: Γ) (ψ :: Δ) target → PV1ProbProof isAPC Γ (.impl φ ψ :: Δ) target
  | cut {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (A : PV1ProbFormula ctx) :
      PV1ProbProof isAPC Γ (A :: Δ) target → PV1ProbProof isAPC (A :: Γ) Δ target → PV1ProbProof isAPC Γ Δ target
  | qfNegEq {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (q : PV1QFFormula true ctx) :
      PV1ProbProof isAPC (.qf (.neg q) :: Γ) (.neg (.qf q) :: Δ) target
  | qfNegEqInv {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (q : PV1QFFormula true ctx) :
      PV1ProbProof isAPC (.neg (.qf q) :: Γ) (.qf (.neg q) :: Δ) target
  | qfConjEq {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (q₁ q₂ : PV1QFFormula true ctx) :
      PV1ProbProof isAPC (.qf (.conj q₁ q₂) :: Γ) (.conj (.qf q₁) (.qf q₂) :: Δ) target
  | qfConjEqInv {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (q₁ q₂ : PV1QFFormula true ctx) :
      PV1ProbProof isAPC (.conj (.qf q₁) (.qf q₂) :: Γ) (.qf (.conj q₁ q₂) :: Δ) target
  | qfImplEq {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (q₁ q₂ : PV1QFFormula true ctx) :
      PV1ProbProof isAPC (.qf (.impl q₁ q₂) :: Γ) (.impl (.qf q₁) (.qf q₂) :: Δ) target
  | eqRefl {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (t : PV1Term true ctx) :
      PV1ProbProof isAPC Γ (.qf (.eq t t) :: Δ) target
  | eqSubst {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (t₁ t₂ : PV1Term true ctx) (φ : PV1ProbFormula (ctx + 1)) :
      PV1ProbProof isAPC (.qf (.eq t₁ t₂) :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ) target
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) → PV1ProbProof isAPC Γ₁ Δ₁ target → PV1ProbProof isAPC Γ₂ Δ₂ target
  | exR {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)} (t : PV1Term true ctx) :
      PV1ProbProof isAPC Γ (.qf (target.subst (substOne t)) :: Δ) target → PV1ProbProof isAPC Γ Δ target
  | pind {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (φ : PV1ProbFormula (ctx + 1)) (t : PV1Term true ctx) :
      PV1ProbProof isAPC Γ (φ.subst (substOne zeroTerm) :: Δ) target →
      PV1ProbProof isAPC (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC Γ (φ.subst (substOne t) :: Δ) target
  | normBot {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (m : Nat) :
      PV1ProbProof isAPC Γ (.countLe isAPC isLarge a .bot 0 m :: Δ) target
  | normTop {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (m : Nat) :
      PV1ProbProof isAPC Γ (.countGe isAPC isLarge a .top m m :: Δ) target
  | consistency {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) {k₁ k₂ m : Nat}
      (hm : 0 < m) (hlt : k₂ < k₁) :
      PV1ProbProof isAPC (.countGe isAPC isLarge a q k₁ m :: .countLe isAPC isLarge a q k₂ m :: Γ) Δ target
  | consistencyProd {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) {k₁ k₂ m : Nat} (hm : 0 < m) (hlt : k₂ < k₁) :
      PV1ProbProof isAPC (.countGeProd isAPC a₁ a₂ r k₁ m :: .countLeProd isAPC a₁ a₂ r k₂ m :: Γ) Δ target
  | monoGe {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q₁ q₂ : PV1QFFormula true (ctx + 1)) (k m : Nat) :
      PV1ProbProof isAPC (.qf (inDom isLarge (.var 0) (a.rename Fin.succ)) :: .qf q₁ :: Γ.map (·.rename Fin.succ))
        (.qf q₂ :: Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC (.countGe isAPC isLarge a q₁ k m :: Γ) (.countGe isAPC isLarge a q₂ k m :: Δ) target
  | monoLe {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q₁ q₂ : PV1QFFormula true (ctx + 1)) (k m : Nat) :
      PV1ProbProof isAPC (.qf (inDom isLarge (.var 0) (a.rename Fin.succ)) :: .qf q₁ :: Γ.map (·.rename Fin.succ))
        (.qf q₂ :: Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC (.countLe isAPC isLarge a q₂ k m :: Γ) (.countLe isAPC isLarge a q₁ k m :: Δ) target
  | union {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q₁ q₂ : PV1QFFormula true (ctx + 1)) (k₁ k₂ m : Nat) :
      PV1ProbProof isAPC (.countLe isAPC isLarge a q₁ k₁ m :: .countLe isAPC isLarge a q₂ k₂ m :: Γ)
        (.countLe isAPC isLarge a (.disj q₁ q₂) (k₁ + k₂) m :: Δ) target
  | disjoint {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q₁ q₂ : PV1QFFormula true (ctx + 1)) {k₁ k₂ hi m : Nat}
      (hm : 0 < m) (hlt : hi < k₁ + k₂) :
      PV1ProbProof isAPC (.qf (inDom isLarge (.var 0) (a.rename Fin.succ)) :: .qf q₁ :: .qf q₂ ::
        Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC (.countGe isAPC isLarge a q₁ k₁ m :: .countGe isAPC isLarge a q₂ k₂ m ::
        .countLe isAPC isLarge a (.disj q₁ q₂) hi m :: Γ) Δ target
  | complGe {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) {k m : Nat} (hk : k ≤ m) :
      PV1ProbProof isAPC (.countLe isAPC isLarge a q k m :: Γ) (.countGe isAPC isLarge a (.neg q) (m - k) m :: Δ) target
  | complLe {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) {k m : Nat} (hk : k ≤ m) :
      PV1ProbProof isAPC (.countGe isAPC isLarge a (.neg q) (m - k) m :: Γ) (.countLe isAPC isLarge a q k m :: Δ) target
  | fubiniGe {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) (k m : Nat) :
      PV1ProbProof isAPC (.qf (inSmallDom (.var 0) (a₁.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (.countGe isAPC false (a₂.rename Fin.succ) r k m :: Δ.map (·.rename Fin.succ))
        (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC Γ (.countGeProd isAPC a₁ a₂ r k m :: Δ) target
  | fubiniLe {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) (k m : Nat) :
      PV1ProbProof isAPC (.qf (inSmallDom (.var 0) (a₁.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (.countLe isAPC false (a₂.rename Fin.succ) r k m :: Δ.map (·.rename Fin.succ))
        (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC Γ (.countLeProd isAPC a₁ a₂ r k m :: Δ) target
  | fubiniMarkov {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) {k u m : Nat} (hm : 0 < m) (hlt : u < k) :
      PV1ProbProof isAPC (.qf (inSmallDom (.var 0) (a₁.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (.countLe isAPC false (a₂.rename Fin.succ) r u m :: Δ.map (·.rename Fin.succ))
        (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC (.countGeProd isAPC a₁ a₂ r k m :: Γ) Δ target
  | witness {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) {k m : Nat} (hk : 0 < k) (hm : 0 < m) :
      PV1ProbProof isAPC (.qf (inDom isLarge (.var 0) (a.rename Fin.succ)) :: .qf q :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC (.countGe isAPC isLarge a q k m :: Γ) Δ target
  | approxExists {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (isLarge : Bool) (a : PV1Term true ctx) (q : PV1QFFormula true (ctx + 1)) {m : Nat} (hm : 0 < m) :
      PV1ProbProof isAPC Γ
        (probBigDisj (m + 1) (fun k => .conj (.countGe isAPC isLarge a q k m) (.countLe isAPC isLarge a q (k + 1) m)) :: Δ) target
  | largeHalf {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (a : PV1Term true ctx) :
      PV1ProbProof isAPC Γ
        (.conj (.countGe isAPC true a (isOddQF (.var 0)) 1 2) (.countLe isAPC true a (isOddQF (.var 0)) 1 2) :: Δ) target
  | dwphpElim {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (hAPC : isAPC = true) (a : PV1Term true ctx) (F u : PV1Term true (ctx + 1)) :
      PV1ProbProof isAPC
        (.qf (inLargeDom (.var 0) (a.rename Fin.succ)) ::
         .qf (.impl (inSmallDom u (a.rename Fin.succ)) (.neg (.eq (F.subst (substZeroInPlace u)) (.var 0)))) ::
         Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) (target.rename (liftRen Fin.succ)) →
      PV1ProbProof isAPC Γ Δ target

/-- Relativized **`APX₁(α)`** sequent calculus over genuine `PV₁(α)` + `PIND`. -/
abbrev PV1APX1Proof {ctx : Nat} := PV1ProbProof false (ctx := ctx)

/-- Relativized **`APC₁(α)`** sequent calculus over genuine `PV₁(α)` + `PIND` + `dWPHP(PV₁(α))`. -/
abbrev PV1APC1Proof {ctx : Nat} := PV1ProbProof true (ctx := ctx)

private theorem map_rename_compileProb {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → Fin ctx₂)
    (xs : List (PV1ProbFormula ctx₁)) :
    (xs.map compileProbToAPC1).map (·.rename σ) = (xs.map (·.rename σ)).map compileProbToAPC1 := by
  rw [List.map_map, List.map_map]; congr 1; funext x; exact (compileProbToAPC1_rename σ x).symm

/-- **Main Inclusion Theorem (`pv1_apx1_subseteq_apc1`, `[propext, Quot.sound]`):**
Every derivation in `APX₁(α)` over genuine `PV₁(α)` + `PIND` compiles constructively into
`APC₁(α)` (`PV₁(α)` + `PIND` + `dWPHP(PV₁(α))`), preserving the `Σ_1^b` search target identically. -/
theorem pv1_apx1_subseteq_apc1 {ctx : Nat}
    {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
    (π : PV1APX1Proof Γ Δ target) :
    PV1APC1Proof (Γ.map compileProbToAPC1) (Δ.map compileProbToAPC1) target := by
  induction π with
  | ax h1 h2 => exact .ax (List.mem_map.mpr ⟨_, h1, rfl⟩) (List.mem_map.mpr ⟨_, h2, rfl⟩)
  | eqAx hax => exact .eqAx hax
  | botL h => exact .botL (List.mem_map.mpr ⟨_, h, rfl⟩)
  | topR h => exact .topR (List.mem_map.mpr ⟨_, h, rfl⟩)
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut (compileProbToAPC1 A) ih1 ih2
  | qfNegEq q => exact .qfNegEq q
  | qfNegEqInv q => exact .qfNegEqInv q
  | qfConjEq q₁ q₂ => exact .qfConjEq q₁ q₂
  | qfConjEqInv q₁ q₂ => exact .qfConjEqInv q₁ q₂
  | qfImplEq q₁ q₂ => exact .qfImplEq q₁ q₂
  | eqRefl t => exact .eqRefl t
  | eqSubst t₁ t₂ φ => simp only [List.map_cons, compileProbToAPC1, compileProbToAPC1_subst]; exact .eqSubst t₁ t₂ (compileProbToAPC1 φ)
  | weaken h1 h2 _ ih =>
      exact .weaken (fun _ h => let ⟨x, hx, he⟩ := List.mem_map.mp h; he ▸ List.mem_map.mpr ⟨x, h1 x hx, rfl⟩)
        (fun _ h => let ⟨x, hx, he⟩ := List.mem_map.mp h; he ▸ List.mem_map.mpr ⟨x, h2 x hx, rfl⟩) ih
  | exR t _ ih => exact .exR t ih
  | pind φ t _ _ ihB ihS =>
      simp only [List.map_cons, compileProbToAPC1_subst] at ihB ihS ⊢
      rw [← map_rename_compileProb, ← map_rename_compileProb] at ihS; exact .pind (compileProbToAPC1 φ) t ihB ihS
  | normBot l a m => exact .normBot l a m
  | normTop l a m => exact .normTop l a m
  | consistency l a q hm hlt => exact .consistency l a q hm hlt
  | consistencyProd a₁ a₂ r hm hlt => exact .consistencyProd a₁ a₂ r hm hlt
  | monoGe l a q₁ q₂ k m _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .monoGe l a q₁ q₂ k m ih
  | monoLe l a q₁ q₂ k m _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .monoLe l a q₁ q₂ k m ih
  | union l a q₁ q₂ k₁ k₂ m => exact .union l a q₁ q₂ k₁ k₂ m
  | disjoint l a q₁ q₂ hm hlt _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .disjoint l a q₁ q₂ hm hlt ih
  | complGe l a q hk => exact .complGe l a q hk
  | complLe l a q hk => exact .complLe l a q hk
  | fubiniGe a₁ a₂ r k m _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .fubiniGe a₁ a₂ r k m ih
  | fubiniLe a₁ a₂ r k m _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .fubiniLe a₁ a₂ r k m ih
  | fubiniMarkov a₁ a₂ r hm hlt _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .fubiniMarkov a₁ a₂ r hm hlt ih
  | witness l a q hk hm _ ih =>
      simp only [List.map_cons, compileProbToAPC1] at ih ⊢; rw [← map_rename_compileProb, ← map_rename_compileProb] at ih; exact .witness l a q hk hm ih
  | approxExists l a q hm => simp only [List.map_cons, compileProbToAPC1_bigDisj, compileProbToAPC1]; exact .approxExists l a q hm
  | largeHalf a => exact .largeHalf a
  | dwphpElim hAPC _ _ _ _ => cases hAPC

private theorem term_subst_rename_id {b : Bool} {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (σ : Fin ctx₂ → PV1Term b ctx₁)
    (hid : ∀ i : Fin ctx₁, σ (r i) = .var i) :
    ∀ t : PV1Term b ctx₁, (t.rename r).subst σ = t
  | .var i => hid i
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact term_subst_rename_id r σ hid (args j)

private theorem qf_subst_rename_id {b : Bool} {ctx₁ ctx₂ : Nat}
    (r : Fin ctx₁ → Fin ctx₂) (σ : Fin ctx₂ → PV1Term b ctx₁)
    (hid : ∀ i : Fin ctx₁, σ (r i) = .var i) :
    ∀ q : PV1QFFormula b ctx₁, (q.rename r).subst σ = q
  | .bot | .top => rfl
  | .eq t₁ t₂ => congrArg₂ PV1QFFormula.eq (term_subst_rename_id r σ hid t₁) (term_subst_rename_id r σ hid t₂)
  | .le t₁ t₂ => congrArg₂ PV1QFFormula.le (term_subst_rename_id r σ hid t₁) (term_subst_rename_id r σ hid t₂)
  | .neg q => congrArg PV1QFFormula.neg (qf_subst_rename_id r σ hid q)
  | .conj q₁ q₂ => congrArg₂ PV1QFFormula.conj (qf_subst_rename_id r σ hid q₁) (qf_subst_rename_id r σ hid q₂)
  | .disj q₁ q₂ => congrArg₂ PV1QFFormula.disj (qf_subst_rename_id r σ hid q₁) (qf_subst_rename_id r σ hid q₂)
  | .impl q₁ q₂ => congrArg₂ PV1QFFormula.impl (qf_subst_rename_id r σ hid q₁) (qf_subst_rename_id r σ hid q₂)

/-- **`APC₁(α)` Proves `rwPHP(α)` (`pv1_apc1_proves_rwphp`, `[propext, Quot.sound]`):**
Derives `pv1RwphpBody` (`∃ y ∈ {0, 1}^{|a| + 1}, f_{|a|}(g_{|a|}(y)) ≠ y`) directly inside
`PV1APC1Proof` from `dwphpElim` applied to `F(x, a) = oracleF(a, x)` and `u(y, a) = oracleG(a, y)`. -/
theorem pv1_apc1_proves_rwphp : PV1APC1Proof [] [] pv1RwphpBody := by
  let a0 : PV1Term true 1 := .var 0
  let F : PV1Term true 2 := oracleFTerm (.var 1) (.var 0)
  let u : PV1Term true 2 := oracleGTerm (.var 1) (.var 0)
  refine .dwphpElim rfl a0 F u (.exR (.var 0) ?_)
  have hsub : (pv1RwphpBody.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = pv1RwphpBody :=
    qf_subst_rename_id (liftRen Fin.succ) (substOne (.var 0))
      (fun i => by cases i using Fin.cases <;> rfl) pv1RwphpBody
  have hFu : F.subst (substZeroInPlace u) = oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0)) := by
    simp only [F, u, oracleFTerm, oracleGTerm, PV1Term.subst, substZeroInPlace]
    congr 1; funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact Fin.elim0 k
  have ha : a0.rename Fin.succ = (.var 1 : PV1Term true 2) := rfl
  rw [hsub, hFu, ha]
  refine .cut (.conj (.qf (inLargeDom (.var 0) (.var 1)))
    (.qf (.neg (.eq (oracleFTerm (.var 1) (oracleGTerm (.var 1) (.var 0))) (.var 0))))) ?_ (.qfConjEqInv _ _)
  refine .conjR (.ax List.mem_cons_self List.mem_cons_self) ?_
  refine .cut (.impl (.qf (inSmallDom u (.var 1))) (.qf (.neg (.eq (oracleFTerm (.var 1) u) (.var 0))))) ?_ ?_
  · exact .weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) (.qfImplEq _ _)
  · refine .implL ?_ (.ax List.mem_cons_self List.mem_cons_self)
    exact .eqAx (.oracleGDom rfl (.var 1) (.var 0))

/-! ### Unified Semantics (`evalProb`), Standard-Model Soundness & `APX₁(α)` Witnessing -/

private theorem list_filter_ne_length_lt {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∈ l → (l.filter (fun z => !decide (z = a))).length < l.length
  | [], h => nomatch h
  | b :: bs, h => by
      simp only [List.filter_cons, List.length_cons]
      cases hdec : decide (b = a) with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_of_le (List.length_filter_le _ bs)
      | false =>
          have hne : b ≠ a := of_decide_eq_false hdec
          have ha : a ∈ bs := (List.mem_cons.mp h).resolve_left (fun heq => hne heq.symm)
          have hlt := list_filter_ne_length_lt a ha
          simp only [Bool.not_false, ↓reduceIte, List.length_cons]; omega

private theorem list_nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l₂, hnd, hsub => by
      have ha_mem := hsub a List.mem_cons_self
      have hnd_c := List.nodup_cons.mp hnd
      have ih := list_nodup_length_le hnd_c.2 (l₂ := l₂.filter (fun z => !decide (z = a))) fun x hx =>
        List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), by
          have hne : x ≠ a := fun heq => hnd_c.1 (heq ▸ hx)
          rw [decide_eq_false hne]; rfl⟩
      have hlt := list_filter_ne_length_lt a ha_mem
      simp only [List.length_cons]; omega

private theorem approx_interval_exists {c N m : Nat} (hN : 0 < N) (hcle : c ≤ N) :
    ∃ k : Nat, k ≤ m ∧ k * N ≤ c * m ∧ c * m ≤ (k + 1) * N := by
  refine ⟨(c * m) / N, ?_, Nat.div_mul_le_self _ _, ?_⟩
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right m hcle)
  · have hlt := Nat.lt_mul_div_succ (c * m) hN
    rw [Nat.mul_comm N ((c * m) / N + 1)] at hlt
    exact Nat.le_of_lt hlt

private theorem compl_count_iff {c c' N k m : Nat} (hk : k ≤ m) (hadd : c + c' = N) :
    c * m ≤ k * N ↔ (m - k) * N ≤ c' * m := by
  have hsub : (m - k) * N + k * N = m * N := by rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  have htot : c * m + c' * m = N * m := by rw [← Nat.add_mul, hadd]
  have hcomm : N * m = m * N := Nat.mul_comm N m
  constructor <;> intro h <;> omega

/-- Equivalence between Jeřábek's `SurjUpper` covering predicate and exact finite counting
`countPred P * m ≤ k * N` (`[propext, Quot.sound]`). -/
theorem surjUpper_iff_countPred {N m k : Nat} (hN : 0 < N) (hm : 0 < m) (P : Fin N → Bool) :
    SurjUpper P m k ↔ countPred P * m ≤ k * N := by
  constructor
  · rintro ⟨f, hf⟩
    let L : List (Fin N × Fin m) :=
      ((List.finRange N).filter P).flatMap (fun y => (List.finRange m).map (fun j => (y, j)))
    have hnd : L.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun _ _ => (List.nodup_finRange m).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
      refine List.Pairwise.imp ?_ ((List.nodup_finRange N).filter P)
      intro _ _ hne _ hz₁ hz₂
      rcases List.mem_map.mp hz₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp hz₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
    have hlen : L.length = countPred P * m := by
      have hgen : ∀ l : List (Fin N),
          (l.flatMap (fun y => (List.finRange m).map (fun j => (y, j)))).length = l.length * m := by
        intro l; induction l with
        | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
        | cons _ _ ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
              List.length_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact hgen ((List.finRange N).filter P)
    have hle1 := list_nodup_length_le hnd fun z hz => by
      rcases List.mem_flatMap.mp hz with ⟨y, hy, hj⟩; rcases List.mem_map.mp hj with ⟨j, _, rfl⟩
      obtain ⟨u, hu⟩ := hf y (List.mem_filter.mp hy).2 j
      exact List.mem_filterMap.mpr ⟨u, List.mem_finRange u, hu⟩
    have hle2 := List.length_filterMap_le f (List.finRange (k * N))
    rw [hlen] at hle1; rw [List.length_finRange] at hle2
    exact Nat.le_trans hle1 hle2
  · exact (concrete_approx_bounds_of_countPred hN hm P).2

/-- Equivalence between Jeřábek's `SurjLower` covering predicate and exact finite counting
`k ≤ m ∧ k * N ≤ countPred P * m` (`[propext, Quot.sound]`). -/
theorem surjLower_iff_countPred {N m k : Nat} (hN : 0 < N) (hm : 0 < m) (P : Fin N → Bool) :
    SurjLower P m k ↔ k ≤ m ∧ k * N ≤ countPred P * m := by
  constructor
  · intro hlo
    rcases hlo with ⟨hk, g, hg⟩
    have hup : SurjUpper (fun y => !P y) m (m - k) :=
      ⟨g, fun y hy j => hg y (bool_not_true hy) j⟩
    have hmul := (surjUpper_iff_countPred hN hm (fun y => !P y)).mp hup
    have hadd := countPred_add_not P
    have hsub : (m - k) * N + k * N = m * N := by rw [← Nat.add_mul, Nat.sub_add_cancel hk]
    have htot : countPred P * m + countPred (fun y => !P y) * m = N * m := by rw [← Nat.add_mul, hadd]
    have hcomm : N * m = m * N := Nat.mul_comm N m
    exact ⟨hk, by omega⟩
  · rintro ⟨hk, hmul⟩; exact (concrete_approx_bounds_of_countPred hN hm P).1 hmul hk

/-- Exactly half (`2 ^ n`) of all `(n + 1)`-bit words are odd (`y ≠ 2 * (y / 2)`). -/
theorem countPred_odd_two_pow_succ (n : Nat) :
    countPred (fun y : BitWord (n + 1) => decide (y.val ≠ 2 * (y.val / 2))) = 2 ^ n := by
  let P : BitWord (n + 1) → Bool := fun y => decide (y.val ≠ 2 * (y.val / 2))
  let odds : List (BitWord (n + 1)) :=
    (List.finRange (2 ^ n)).map (fun x => ⟨2 * x.val + 1, by have := x.isLt; rw [Nat.pow_succ]; omega⟩)
  have hnd : odds.Nodup := (List.nodup_finRange (2 ^ n)).map fun x₁ x₂ h => by
    have hv : 2 * x₁.val + 1 = 2 * x₂.val + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have h1 : odds.length ≤ ((List.finRange (2 ^ (n + 1))).filter P).length :=
    list_nodup_length_le hnd fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (by dsimp only; omega)⟩
  have h2 : ((List.finRange (2 ^ (n + 1))).filter P).length ≤ odds.length :=
    list_nodup_length_le ((List.nodup_finRange _).filter P) fun y hy => by
      have hne : y.val ≠ 2 * (y.val / 2) := of_decide_eq_true (List.mem_filter.mp hy).2
      have hxlt : y.val / 2 < 2 ^ n := by
        have hylt := y.isLt
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      exact List.mem_map.mpr ⟨⟨y.val / 2, hxlt⟩, List.mem_finRange _, Fin.ext (by dsimp only; omega)⟩
  have hlen : odds.length = 2 ^ n := by simp only [odds, List.length_map, List.length_finRange]
  change ((List.finRange (2 ^ (n + 1))).filter P).length = 2 ^ n
  omega

/-- Whether `1` belongs to the two-point sample support (`true` on `{0, 1}^{|a|+1}` or when `a ≠ 0`). -/
def sampleHasOne (isLarge : Bool) (av : Nat) : Bool := isLarge || decide (av ≠ 0)

/-- Cardinality of the two-point sample support (`2` when `sampleHasOne`, else `1`). -/
def sampleSize (isLarge : Bool) (av : Nat) : Nat := if sampleHasOne isLarge av then 2 else 1

/-- Two-point sample count for boolean values `b0` (at `x = 0`) and `b1` (at `x = 1`). -/
def sampleCount (isLarge : Bool) (av : Nat) (b0 b1 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if sampleHasOne isLarge av then (if b1 then 1 else 0) else 0)

/-- Product sample cardinality `sampleSize false av₁ * sampleSize false av₂`. -/
def sampleSizeProd (av₁ av₂ : Nat) : Nat := sampleSize false av₁ * sampleSize false av₂

/-- Product sample count over `S(av₁) × S(av₂)`. -/
def sampleCountProd (av₁ av₂ : Nat) (b00 b01 b10 b11 : Bool) : Nat :=
  sampleCount false av₂ b00 b01 + (if sampleHasOne false av₁ then sampleCount false av₂ b10 b11 else 0)

/-- Unified decidable (`Bool`-valued) semantics of `PV1ProbFormula ctx`:
- `isSample = false` (`evalProbStdB`): exact standard-model `countPred` ratios over `{0, 1}^{|a|}`,
  matching Jeřábek `SurjLower`/`SurjUpper` via `surjLower_iff_countPred` and `surjUpper_iff_countPred`.
- `isSample = true` (`evalProbSample`): two-point sample measure over `{0, 1}`, validating all of
  `APX₁(α)` while requiring `O(1)` oracle queries per counting atom. -/
def evalProb (isSample : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat) :
    PV1ProbFormula ctx → Bool
  | .qf q => evalQF α ρ q
  | .neg φ => !evalProb isSample α ρ φ
  | .conj φ ψ => evalProb isSample α ρ φ && evalProb isSample α ρ ψ
  | .disj φ ψ => evalProb isSample α ρ φ || evalProb isSample α ρ ψ
  | .impl φ ψ => !evalProb isSample α ρ φ || evalProb isSample α ρ ψ
  | .countGe _ l a q k m =>
      let av := evalTerm α ρ a
      if isSample then
        let c := sampleCount l av (evalQF α (consEnv 0 ρ) q) (evalQF α (consEnv 1 ρ) q)
        decide (k ≤ m ∧ k * sampleSize l av ≤ c * m)
      else
        let n := domExp l av
        let c := countPred (fun x : BitWord n => evalQF α (consEnv x.val ρ) q)
        decide (k ≤ m ∧ k * 2 ^ n ≤ c * m)
  | .countLe _ l a q k m =>
      let av := evalTerm α ρ a
      if isSample then
        let c := sampleCount l av (evalQF α (consEnv 0 ρ) q) (evalQF α (consEnv 1 ρ) q)
        decide (c * m ≤ k * sampleSize l av)
      else
        let n := domExp l av
        let c := countPred (fun x : BitWord n => evalQF α (consEnv x.val ρ) q)
        decide (c * m ≤ k * 2 ^ n)
  | .countGeProd _ a₁ a₂ r k m =>
      let av₁ := evalTerm α ρ a₁; let av₂ := evalTerm α ρ a₂
      if isSample then
        let c := sampleCountProd av₁ av₂
          (evalQF α (consEnv 0 (consEnv 0 ρ)) r) (evalQF α (consEnv 1 (consEnv 0 ρ)) r)
          (evalQF α (consEnv 0 (consEnv 1 ρ)) r) (evalQF α (consEnv 1 (consEnv 1 ρ)) r)
        decide (k ≤ m ∧ k * sampleSizeProd av₁ av₂ ≤ c * m)
      else
        let n₁ := bitLen av₁; let n₂ := bitLen av₂; let h2 := Nat.two_pow_pos n₂
        let c := countPred (fun z : Fin (2 ^ n₁ * 2 ^ n₂) =>
          evalQF α (consEnv (finSnd h2 z).val (consEnv (finFst h2 z).val ρ)) r)
        decide (k ≤ m ∧ k * (2 ^ n₁ * 2 ^ n₂) ≤ c * m)
  | .countLeProd _ a₁ a₂ r k m =>
      let av₁ := evalTerm α ρ a₁; let av₂ := evalTerm α ρ a₂
      if isSample then
        let c := sampleCountProd av₁ av₂
          (evalQF α (consEnv 0 (consEnv 0 ρ)) r) (evalQF α (consEnv 1 (consEnv 0 ρ)) r)
          (evalQF α (consEnv 0 (consEnv 1 ρ)) r) (evalQF α (consEnv 1 (consEnv 1 ρ)) r)
        decide (c * m ≤ k * sampleSizeProd av₁ av₂)
      else
        let n₁ := bitLen av₁; let n₂ := bitLen av₂; let h2 := Nat.two_pow_pos n₂
        let c := countPred (fun z : Fin (2 ^ n₁ * 2 ^ n₂) =>
          evalQF α (consEnv (finSnd h2 z).val (consEnv (finFst h2 z).val ρ)) r)
        decide (c * m ≤ k * (2 ^ n₁ * 2 ^ n₂))

/-- Standard-model (`Bool`-valued) semantics of `PV1ProbFormula`. -/
abbrev evalProbStdB (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat) := evalProb false α ρ

/-- Two-point sample (`Bool`-valued) semantics of `PV1ProbFormula`. -/
abbrev evalProbSample (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat) := evalProb true α ρ

private theorem evalQF_rename_lift {ctx₁ ctx₂ : Nat} (α : OracleFamily)
    (ρ : Fin ctx₂ → Nat) (σ : Fin ctx₁ → Fin ctx₂) (x : Nat) (q : PV1QFFormula true (ctx₁ + 1)) :
    evalQF α (consEnv x ρ) (q.rename (liftRen σ)) = evalQF α (consEnv x (fun i => ρ (σ i))) q := by
  rw [evalQF_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem evalQF_rename_lift2 {ctx₁ ctx₂ : Nat} (α : OracleFamily)
    (ρ : Fin ctx₂ → Nat) (σ : Fin ctx₁ → Fin ctx₂) (x₁ x₂ : Nat) (r : PV1QFFormula true (ctx₁ + 2)) :
    evalQF α (consEnv x₂ (consEnv x₁ ρ)) (r.rename (liftRen (liftRen σ))) =
      evalQF α (consEnv x₂ (consEnv x₁ (fun i => ρ (σ i)))) r := by
  rw [evalQF_rename]; congr 1; funext i
  cases i using Fin.cases with | zero => rfl | succ j => cases j using Fin.cases <;> rfl

private theorem evalQF_subst_lift {ctx₁ ctx₂ : Nat} (α : OracleFamily)
    (ρ : Fin ctx₂ → Nat) (σ : Fin ctx₁ → PV1Term true ctx₂) (x : Nat) (q : PV1QFFormula true (ctx₁ + 1)) :
    evalQF α (consEnv x ρ) (q.subst (liftSubst σ)) =
      evalQF α (consEnv x (fun i => evalTerm α ρ (σ i))) q := by
  rw [evalQF_subst]; congr 1; funext i
  cases i using Fin.cases with | zero => rfl | succ j => exact evalTerm_weaken α x ρ (σ j)

private theorem evalQF_subst_lift2 {ctx₁ ctx₂ : Nat} (α : OracleFamily)
    (ρ : Fin ctx₂ → Nat) (σ : Fin ctx₁ → PV1Term true ctx₂) (x₁ x₂ : Nat) (r : PV1QFFormula true (ctx₁ + 2)) :
    evalQF α (consEnv x₂ (consEnv x₁ ρ)) (r.subst (liftSubst (liftSubst σ))) =
      evalQF α (consEnv x₂ (consEnv x₁ (fun i => evalTerm α ρ (σ i)))) r := by
  rw [evalQF_subst]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => dsimp only [liftSubst, Fin.cases_succ]; rw [evalTerm_weaken, evalTerm_weaken]; rfl

/-- `evalProb` commutes with variable renaming for both standard and sample semantics. -/
theorem evalProb_rename (s : Bool) (α : OracleFamily) {ctx₁ ctx₂ : Nat}
    (ρ : Fin ctx₂ → Nat) (σ : Fin ctx₁ → Fin ctx₂) :
    ∀ φ : PV1ProbFormula ctx₁, evalProb s α ρ (φ.rename σ) = evalProb s α (fun i => ρ (σ i)) φ
  | .qf q => evalQF_rename α σ ρ q
  | .neg φ => congrArg (!·) (evalProb_rename s α ρ σ φ)
  | .conj φ ψ => congrArg₂ (· && ·) (evalProb_rename s α ρ σ φ) (evalProb_rename s α ρ σ ψ)
  | .disj φ ψ => congrArg₂ (· || ·) (evalProb_rename s α ρ σ φ) (evalProb_rename s α ρ σ ψ)
  | .impl φ ψ => congrArg₂ (fun a b => !a || b) (evalProb_rename s α ρ σ φ) (evalProb_rename s α ρ σ ψ)
  | .countGe _ _ a _ _ _ | .countLe _ _ a _ _ _ => by
      have ha : evalTerm α ρ (a.rename σ) = evalTerm α (fun i => ρ (σ i)) a := evalTerm_rename α σ ρ a
      cases s
      · simp only [PV1ProbFormula.rename, evalProb, Bool.false_eq_true, ↓reduceIte]
        rw [ha]; simp only [evalQF_rename_lift]
      · simp only [PV1ProbFormula.rename, evalProb, ↓reduceIte, ha, evalQF_rename_lift]
  | .countGeProd _ a₁ a₂ _ _ _ | .countLeProd _ a₁ a₂ _ _ _ => by
      have ha₁ : evalTerm α ρ (a₁.rename σ) = evalTerm α (fun i => ρ (σ i)) a₁ := evalTerm_rename α σ ρ a₁
      have ha₂ : evalTerm α ρ (a₂.rename σ) = evalTerm α (fun i => ρ (σ i)) a₂ := evalTerm_rename α σ ρ a₂
      cases s
      · simp only [PV1ProbFormula.rename, evalProb, Bool.false_eq_true, ↓reduceIte]
        rw [ha₁, ha₂]; simp only [evalQF_rename_lift2]
      · simp only [PV1ProbFormula.rename, evalProb, ↓reduceIte, ha₁, ha₂, evalQF_rename_lift2]

/-- `evalProb` commutes with term substitution for both standard and sample semantics. -/
theorem evalProb_subst (s : Bool) (α : OracleFamily) {ctx₁ ctx₂ : Nat}
    (ρ : Fin ctx₂ → Nat) (σ : Fin ctx₁ → PV1Term true ctx₂) :
    ∀ φ : PV1ProbFormula ctx₁,
      evalProb s α ρ (φ.subst σ) = evalProb s α (fun i => evalTerm α ρ (σ i)) φ
  | .qf q => evalQF_subst α σ ρ q
  | .neg φ => congrArg (!·) (evalProb_subst s α ρ σ φ)
  | .conj φ ψ => congrArg₂ (· && ·) (evalProb_subst s α ρ σ φ) (evalProb_subst s α ρ σ ψ)
  | .disj φ ψ => congrArg₂ (· || ·) (evalProb_subst s α ρ σ φ) (evalProb_subst s α ρ σ ψ)
  | .impl φ ψ => congrArg₂ (fun a b => !a || b) (evalProb_subst s α ρ σ φ) (evalProb_subst s α ρ σ ψ)
  | .countGe _ _ a _ _ _ | .countLe _ _ a _ _ _ => by
      have ha : evalTerm α ρ (a.subst σ) = evalTerm α (fun i => evalTerm α ρ (σ i)) a := evalTerm_subst α σ ρ a
      cases s
      · simp only [PV1ProbFormula.subst, evalProb, Bool.false_eq_true, ↓reduceIte]
        rw [ha]; simp only [evalQF_subst_lift]
      · simp only [PV1ProbFormula.subst, evalProb, ↓reduceIte, ha, evalQF_subst_lift]
  | .countGeProd _ a₁ a₂ _ _ _ | .countLeProd _ a₁ a₂ _ _ _ => by
      have ha₁ : evalTerm α ρ (a₁.subst σ) = evalTerm α (fun i => evalTerm α ρ (σ i)) a₁ := evalTerm_subst α σ ρ a₁
      have ha₂ : evalTerm α ρ (a₂.subst σ) = evalTerm α (fun i => evalTerm α ρ (σ i)) a₂ := evalTerm_subst α σ ρ a₂
      cases s
      · simp only [PV1ProbFormula.subst, evalProb, Bool.false_eq_true, ↓reduceIte]
        rw [ha₁, ha₂]; simp only [evalQF_subst_lift2]
      · simp only [PV1ProbFormula.subst, evalProb, ↓reduceIte, ha₁, ha₂, evalQF_subst_lift2]

private theorem evalProb_substOne (s : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term true ctx) (φ : PV1ProbFormula (ctx + 1)) :
    evalProb s α ρ (φ.subst (substOne t)) = evalProb s α (consEnv (evalTerm α ρ t) ρ) φ := by
  rw [evalProb_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem evalProb_substZeroInPlace (s : Bool) (α : OracleFamily) {ctx : Nat}
    (ρ : Fin (ctx + 1) → Nat) (u : PV1Term true (ctx + 1)) (φ : PV1ProbFormula (ctx + 1)) :
    evalProb s α ρ (φ.subst (substZeroInPlace u)) =
      evalProb s α (consEnv (evalTerm α ρ u) (tailEnv ρ)) φ := by
  rw [evalProb_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem evalProb_bigDisj_true (s : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (f : Nat → PV1ProbFormula ctx) :
    ∀ {n k : Nat}, k < n → evalProb s α ρ (f k) = true → evalProb s α ρ (probBigDisj n f) = true
  | 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | n + 1, k, hlt, hk => by
      simp only [probBigDisj, evalProb, Bool.or_eq_true]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
      · exact Or.inl (evalProb_bigDisj_true s α ρ f hlt' hk)
      · exact Or.inr hk

private theorem lift_evalProb_list (s : Bool) (α : OracleFamily) {ctx : Nat} (x : Nat) (ρ : Fin ctx → Nat)
    {xs : List (PV1ProbFormula ctx)} {b : Bool} (h : ∀ φ ∈ xs, evalProb s α ρ φ = b) :
    ∀ φ ∈ xs.map (·.rename Fin.succ), evalProb s α (consEnv x ρ) φ = b := fun _ hφ => by
  rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩; rw [evalProb_rename]; exact h ψ hψ

private theorem std_find_bad_or_all {N : Nat} (P : Fin N → Bool) :
    (∃ x : Fin N, P x = true) ∨ (∀ x : Fin N, P x = false) := by
  cases hf : (List.finRange N).find? P with
  | some x => exact Or.inl ⟨x, List.find?_some hf⟩
  | none =>
      refine Or.inr fun x => ?_
      have hn := List.find?_eq_none.mp hf x (List.mem_finRange x)
      cases hp : P x with | false => rfl | true => exact False.elim (hn hp)

private theorem std_inDom_bitWord (l : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term true ctx) (x : BitWord (domExp l (evalTerm α ρ a))) :
    evalQF α (consEnv x.val ρ) (inDom l (.var 0) (a.rename Fin.succ)) = true :=
  (evalQF_inDom_iff l α (consEnv x.val ρ) (.var 0) (a.rename Fin.succ)).mpr
    (by simpa only [evalTerm, consEnv_zero, evalTerm_weaken] using x.isLt)

/-- **Standard-Model Soundness of `APC₁(α)` (`pv1_apc1_sound_standard`, `[propext, Quot.sound]`):**
Every derivation in `PV1ProbProof isAPC Γ Δ target` (both `APX₁(α)` and `APC₁(α)`) is
constructively sound in the standard model over `ℕ` under every oracle family `α`. -/
theorem pv1_apc1_sound_standard {isAPC : Bool} {ctx : Nat}
    {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
    (π : PV1ProbProof isAPC Γ Δ target) :
    ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
      (∀ γ ∈ Γ, evalProbStdB α ρ γ = true) →
      (∀ δ ∈ Δ, evalProbStdB α ρ δ = false) →
      ∃ y : Nat, evalQF α (consEnv y ρ) target = true := by
  induction π with
  | ax h1 h2 => intro α ρ hΓ hΔ; have h := (hΓ _ h1).symm.trans (hΔ _ h2); cases h
  | eqAx hax => intro α ρ _ hΔ; have h := (pv1EqAx_sound α ρ hax).symm.trans (hΔ _ List.mem_cons_self); cases h
  | botL h => intro α ρ hΓ _; have h' := hΓ _ h; cases h'
  | topR h => intro α ρ _ hΔ; have h' := hΔ _ h; cases h'
  | negL _ ih => intro α ρ hΓ hΔ; exact ih α ρ (tail_all hΓ) (forall_cons (bool_not_true (hΓ _ List.mem_cons_self)) hΔ)
  | negR _ ih => intro α ρ hΓ hΔ; exact ih α ρ (forall_cons (bool_not_false (hΔ _ List.mem_cons_self)) hΓ) (tail_all hΔ)
  | conjL _ ih => intro α ρ hΓ hΔ; have hc := (Bool.and_eq_true _ _).mp (hΓ _ List.mem_cons_self); exact ih α ρ (forall_cons hc.1 (forall_cons hc.2 (tail_all hΓ))) hΔ
  | conjR _ _ ih1 ih2 =>
      intro α ρ hΓ hΔ; rcases Bool.and_eq_false_iff.mp (hΔ _ List.mem_cons_self) with h1 | h2
      · exact ih1 α ρ hΓ (forall_cons h1 (tail_all hΔ))
      · exact ih2 α ρ hΓ (forall_cons h2 (tail_all hΔ))
  | disjL _ _ ih1 ih2 =>
      intro α ρ hΓ hΔ; rcases (Bool.or_eq_true _ _).mp (hΓ _ List.mem_cons_self) with h1 | h2
      · exact ih1 α ρ (forall_cons h1 (tail_all hΓ)) hΔ
      · exact ih2 α ρ (forall_cons h2 (tail_all hΓ)) hΔ
  | disjR _ ih => intro α ρ hΓ hΔ; have hd := Bool.or_eq_false_iff.mp (hΔ _ List.mem_cons_self); exact ih α ρ hΓ (forall_cons hd.1 (forall_cons hd.2 (tail_all hΔ)))
  | implL _ _ ih1 ih2 =>
      intro α ρ hΓ hΔ; have hi := hΓ _ List.mem_cons_self; simp only [evalProbStdB, evalProb, Bool.or_eq_true, Bool.not_eq_true'] at hi
      rcases hi with h1 | h2
      · exact ih1 α ρ (tail_all hΓ) (forall_cons h1 hΔ)
      · exact ih2 α ρ (forall_cons h2 (tail_all hΓ)) hΔ
  | implR _ ih =>
      intro α ρ hΓ hΔ; have hi := hΔ _ List.mem_cons_self; simp only [evalProbStdB, evalProb, Bool.or_eq_false_iff, Bool.not_eq_false'] at hi
      exact ih α ρ (forall_cons hi.1 hΓ) (forall_cons hi.2 (tail_all hΔ))
  | cut A _ _ ih1 ih2 =>
      intro α ρ hΓ hΔ; cases hA : evalProbStdB α ρ A with
      | false => exact ih1 α ρ hΓ (forall_cons hA hΔ)
      | true => exact ih2 α ρ (forall_cons hA hΓ) hΔ
  | qfNegEq _ | qfNegEqInv _ | qfConjEq _ _ | qfConjEqInv _ _ | qfImplEq _ _ =>
      intro α ρ hΓ hΔ; have h1 := hΓ _ List.mem_cons_self; have h2 := hΔ _ List.mem_cons_self
      simp only [evalProbStdB, evalProb, evalQF] at h1 h2; rw [h1] at h2; cases h2
  | eqRefl _ => intro α ρ _ hΔ; have h := hΔ _ List.mem_cons_self; simp only [evalProbStdB, evalProb, evalQF, decide_true] at h; cases h
  | eqSubst t₁ t₂ φ =>
      intro α ρ hΓ hΔ; have heq := of_decide_eq_true (hΓ _ List.mem_cons_self)
      have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self); have h2 := hΔ _ List.mem_cons_self
      simp only [evalProbStdB, evalProbSample, evalProb_substOne] at h1 h2; rw [heq] at h1; rw [h1] at h2; cases h2
  | weaken h1 h2 _ ih => intro α ρ hΓ hΔ; exact ih α ρ (fun γ h => hΓ γ (h1 γ h)) (fun δ h => hΔ δ (h2 δ h))
  | @exR _ _ _ tgt t _ ih =>
      intro α ρ hΓ hΔ; cases ht : evalQF α (consEnv (evalTerm α ρ t) ρ) tgt with
      | true => exact ⟨evalTerm α ρ t, ht⟩
      | false => exact ih α ρ hΓ (forall_cons (by simpa only [evalProbStdB, evalProb, evalQF_substOne] using ht) hΔ)
  | @pind _ _ _ tgt φ t _ _ ihB ihS =>
      intro α ρ hΓ hΔ
      have htF : evalProbStdB α (consEnv (evalTerm α ρ t) ρ) φ = false := by simpa only [evalProbStdB, evalProbSample, evalProb_substOne] using hΔ _ List.mem_cons_self
      have hrec : ∀ x : Nat, evalProbStdB α (consEnv x ρ) φ = false → ∃ y : Nat, evalQF α (consEnv y ρ) tgt = true := by
        intro x; induction x using Nat.strongRecOn with
        | ind x ih =>
            intro hxF; cases x with
            | zero => exact ihB α ρ hΓ (forall_cons (by simpa only [evalProbStdB, evalProbSample, evalProb_substOne, evalTerm_zeroTerm] using hxF) (tail_all hΔ))
            | succ m =>
                cases hhalf : evalProbStdB α (consEnv ((m + 1) / 2) ρ) φ with
                | false => exact ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by omega)) hhalf
                | true =>
                    have hpre : evalProbStdB α (consEnv (m + 1) ρ) (φ.subst (substZeroInPlace (halfTerm (.var 0)))) = true := by
                      simp only [evalProbStdB, evalProbSample, evalProb_substZeroInPlace]
                      simpa only [evalTerm_halfTerm, evalTerm, consEnv_zero, tailEnv_consEnv] using hhalf
                    obtain ⟨y, hy⟩ := ihS α (consEnv (m + 1) ρ) (forall_cons hpre (lift_evalProb_list false α (m + 1) ρ hΓ))
                      (forall_cons hxF (lift_evalProb_list false α (m + 1) ρ (tail_all hΔ)))
                    exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      exact hrec (evalTerm α ρ t) htF
  | normBot l a m =>
      intro α ρ _ hΔ; have h := hΔ _ List.mem_cons_self
      simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, evalQF, countPred_false, Nat.zero_mul, Nat.zero_le, decide_true] at h; cases h
  | normTop l a m =>
      intro α ρ _ hΔ; have h := hΔ _ List.mem_cons_self
      simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, evalQF, countPred_true, Nat.le_refl, true_and, Nat.mul_comm, decide_true] at h; cases h
  | consistency l a q hm hlt =>
      intro α ρ hΓ _
      have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have h2 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim (Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right (Nat.le_trans h1.2 h2) (Nat.two_pow_pos _)) hlt)
  | consistencyProd a₁ a₂ r hm hlt =>
      intro α ρ hΓ _
      have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have h2 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim (Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right (Nat.le_trans h1.2 h2) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) hlt)
  | monoGe l a q₁ q₂ k m _ ih =>
      intro α ρ hΓ hΔ; let n := domExp l (evalTerm α ρ a)
      let P₁ : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q₁; let P₂ : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q₂
      rcases std_find_bad_or_all (fun x : BitWord n => P₁ x && !P₂ x) with ⟨x, hx⟩ | hall
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord l α ρ a x) (forall_cons hx.1 (lift_evalProb_list false α x.val ρ (tail_all hΓ))))
          (forall_cons hx.2 (lift_evalProb_list false α x.val ρ (tail_all hΔ)))
        exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      · exfalso
        have himp : ∀ x : BitWord n, P₁ x = true → P₂ x = true := fun x hx => by have := hall x; cases h2 : P₂ x <;> simp_all
        have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
        have htrue : evalProbStdB α ρ (.countGe isAPC l a q₂ k m) = true := by
          simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]; exact decide_eq_true ⟨h1.1, Nat.le_trans h1.2 (Nat.mul_le_mul_right m (countPred_mono himp))⟩
        have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | monoLe l a q₁ q₂ k m _ ih =>
      intro α ρ hΓ hΔ; let n := domExp l (evalTerm α ρ a)
      let P₁ : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q₁; let P₂ : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q₂
      rcases std_find_bad_or_all (fun x : BitWord n => P₁ x && !P₂ x) with ⟨x, hx⟩ | hall
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord l α ρ a x) (forall_cons hx.1 (lift_evalProb_list false α x.val ρ (tail_all hΓ))))
          (forall_cons hx.2 (lift_evalProb_list false α x.val ρ (tail_all hΔ)))
        exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      · exfalso
        have himp : ∀ x : BitWord n, P₁ x = true → P₂ x = true := fun x hx => by have := hall x; cases h2 : P₂ x <;> simp_all
        have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
        have htrue : evalProbStdB α ρ (.countLe isAPC l a q₁ k m) = true := by
          simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]; exact decide_eq_true (Nat.le_trans (Nat.mul_le_mul_right m (countPred_mono himp)) h1)
        have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | union l a q₁ q₂ k₁ k₂ m =>
      intro α ρ hΓ hΔ; exfalso
      have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have h2 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      let n := domExp l (evalTerm α ρ a)
      have hle : countPred (fun x : BitWord n => evalQF α (consEnv x.val ρ) (.disj q₁ q₂)) * m ≤ (k₁ + k₂) * 2 ^ n := by
        calc _ ≤ (_ + _) * m := Nat.mul_le_mul_right m (countPred_or_le (fun x : BitWord n => evalQF α (consEnv x.val ρ) q₁) (fun x : BitWord n => evalQF α (consEnv x.val ρ) q₂))
          _ = _ * m + _ * m := Nat.add_mul _ _ _
          _ ≤ k₁ * 2 ^ n + k₂ * 2 ^ n := Nat.add_le_add h1 h2
          _ = (k₁ + k₂) * 2 ^ n := (Nat.add_mul _ _ _).symm
      have htrue : evalProbStdB α ρ (.countLe isAPC l a (.disj q₁ q₂) (k₁ + k₂) m) = true := by simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]; exact decide_eq_true hle
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | @disjoint _ _ _ _ l a q₁ q₂ k₁ k₂ hi m hm hlt _ ih =>
      intro α ρ hΓ hΔ; let n := domExp l (evalTerm α ρ a)
      let P₁ : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q₁; let P₂ : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q₂
      rcases std_find_bad_or_all (fun x : BitWord n => P₁ x && P₂ x) with ⟨x, hx⟩ | hall
      · have hs := (Bool.and_eq_true _ _).mp hx
        obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord l α ρ a x) (forall_cons hs.1 (forall_cons hs.2
            (lift_evalProb_list false α x.val ρ (tail_all (tail_all (tail_all hΓ))))))) (lift_evalProb_list false α x.val ρ hΔ)
        exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      · exfalso
        have hdisj : ∀ x : BitWord n, Bool.not (P₁ x && P₂ x) = true := fun x => by rw [hall x]; rfl
        have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
        have h2 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have h3 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hle : (k₁ + k₂) * 2 ^ n ≤ hi * 2 ^ n := by
          calc (k₁ + k₂) * 2 ^ n = k₁ * 2 ^ n + k₂ * 2 ^ n := Nat.add_mul _ _ _
            _ ≤ countPred P₁ * m + countPred P₂ * m := Nat.add_le_add h1.2 h2.2
            _ = (countPred P₁ + countPred P₂) * m := (Nat.add_mul _ _ _).symm
            _ = countPred (fun x => P₁ x || P₂ x) * m := by rw [countPred_or_disjoint hdisj]
            _ ≤ hi * 2 ^ n := h3
        exact Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos n)) hlt
  | @complGe _ _ _ _ l a q k m hk =>
      intro α ρ hΓ hΔ; exfalso; let n := domExp l (evalTerm α ρ a)
      have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have htrue : evalProbStdB α ρ (.countGe isAPC l a (.neg q) (m - k) m) = true := by
        simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]
        exact decide_eq_true ⟨Nat.sub_le m k, (compl_count_iff hk (countPred_add_not (fun x : BitWord n => evalQF α (consEnv x.val ρ) q))).mp h1⟩
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | @complLe _ _ _ _ l a q k m hk =>
      intro α ρ hΓ hΔ; exfalso; let n := domExp l (evalTerm α ρ a)
      have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have htrue : evalProbStdB α ρ (.countLe isAPC l a q k m) = true := by
        simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]
        exact decide_eq_true ((compl_count_iff hk (countPred_add_not (fun x : BitWord n => evalQF α (consEnv x.val ρ) q))).mpr h1.2)
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | fubiniGe a₁ a₂ r k m _ ih =>
      intro α ρ hΓ hΔ; let n₁ := bitLen (evalTerm α ρ a₁); let n₂ := bitLen (evalTerm α ρ a₂)
      let h1 := Nat.two_pow_pos n₁; let h2 := Nat.two_pow_pos n₂
      let P : BitWord n₁ → BitWord n₂ → Bool := fun x₁ x₂ => evalQF α (consEnv x₂.val (consEnv x₁.val ρ)) r
      rcases std_find_bad_or_all (fun x : BitWord n₁ => !evalProbStdB α (consEnv x.val ρ) (.countGe isAPC false (a₂.rename Fin.succ) r k m)) with ⟨x, hx⟩ | hall
      · obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord false α ρ a₁ x) (lift_evalProb_list false α x.val ρ hΓ))
          (forall_cons (bool_not_true hx) (lift_evalProb_list false α x.val ρ (tail_all hΔ)))
        exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      · exfalso
        have hall' : ∀ x : BitWord n₁, k ≤ m ∧ k * 2 ^ n₂ ≤ countPred (P x) * m := fun x => by
          have hdec := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, domExp] using bool_not_false (hall x))
          rw [evalTerm_weaken] at hdec; exact hdec
        have hprod : k ≤ m ∧ k * (2 ^ n₁ * 2 ^ n₂) ≤ countPred (fun z : Fin (2 ^ n₁ * 2 ^ n₂) => P (finFst h2 z) (finSnd h2 z)) * m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · have hk0 := Nat.eq_zero_of_le_zero (hall' ⟨0, h1⟩).1; subst hk0; exact ⟨Nat.le_refl 0, by rw [Nat.zero_mul]; exact Nat.zero_le _⟩
          · exact (surjLower_iff_countPred (Nat.mul_pos h1 h2) hm _).mp (surjLower_prod h1 h2 fun x => (surjLower_iff_countPred h2 hm (P x)).mpr (hall' x))
        have htrue : evalProbStdB α ρ (.countGeProd isAPC a₁ a₂ r k m) = true := by simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]; exact decide_eq_true hprod
        have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | fubiniLe a₁ a₂ r k m _ ih =>
      intro α ρ hΓ hΔ; let n₁ := bitLen (evalTerm α ρ a₁); let n₂ := bitLen (evalTerm α ρ a₂)
      let h1 := Nat.two_pow_pos n₁; let h2 := Nat.two_pow_pos n₂
      let P : BitWord n₁ → BitWord n₂ → Bool := fun x₁ x₂ => evalQF α (consEnv x₂.val (consEnv x₁.val ρ)) r
      rcases std_find_bad_or_all (fun x : BitWord n₁ => !evalProbStdB α (consEnv x.val ρ) (.countLe isAPC false (a₂.rename Fin.succ) r k m)) with ⟨x, hx⟩ | hall
      · obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord false α ρ a₁ x) (lift_evalProb_list false α x.val ρ hΓ))
          (forall_cons (bool_not_true hx) (lift_evalProb_list false α x.val ρ (tail_all hΔ)))
        exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      · exfalso
        have hall' : ∀ x : BitWord n₁, countPred (P x) * m ≤ k * 2 ^ n₂ := fun x => by
          have hdec := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, domExp] using bool_not_false (hall x))
          rw [evalTerm_weaken] at hdec; exact hdec
        have hprod : countPred (fun z : Fin (2 ^ n₁ * 2 ^ n₂) => P (finFst h2 z) (finSnd h2 z)) * m ≤ k * (2 ^ n₁ * 2 ^ n₂) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · rw [Nat.mul_zero]; exact Nat.zero_le _
          · exact (surjUpper_iff_countPred (Nat.mul_pos h1 h2) hm _).mp (surjUpper_prod h2 fun x => (surjUpper_iff_countPred h2 hm (P x)).mpr (hall' x))
        have htrue : evalProbStdB α ρ (.countLeProd isAPC a₁ a₂ r k m) = true := by simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte]; exact decide_eq_true hprod
        have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | @fubiniMarkov _ _ _ _ a₁ a₂ r k u m hm hlt _ ih =>
      intro α ρ hΓ hΔ; let n₁ := bitLen (evalTerm α ρ a₁); let n₂ := bitLen (evalTerm α ρ a₂)
      let h1 := Nat.two_pow_pos n₁; let h2 := Nat.two_pow_pos n₂
      let P : BitWord n₁ → BitWord n₂ → Bool := fun x₁ x₂ => evalQF α (consEnv x₂.val (consEnv x₁.val ρ)) r
      rcases std_find_bad_or_all (fun x : BitWord n₁ => !evalProbStdB α (consEnv x.val ρ) (.countLe isAPC false (a₂.rename Fin.succ) r u m)) with ⟨x, hx⟩ | hall
      · obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord false α ρ a₁ x) (lift_evalProb_list false α x.val ρ (tail_all hΓ)))
          (forall_cons (bool_not_true hx) (lift_evalProb_list false α x.val ρ hΔ))
        exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
      · exfalso
        have hlo : SurjLower (fun z : Fin (2 ^ n₁ * 2 ^ n₂) => P (finFst h2 z) (finSnd h2 z)) m k :=
          (surjLower_iff_countPred (Nat.mul_pos h1 h2) hm _).mpr (of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self))
        have hslices : ∀ x : BitWord n₁, SurjUpper (P x) m u := fun x => by
          have hdec := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, domExp] using bool_not_false (hall x))
          rw [evalTerm_weaken] at hdec; exact (surjUpper_iff_countPred h2 hm (P x)).mpr hdec
        exact surjLower_prod_markov_of_dwphp dwphpCoveringPrinciple_holds h1 h2 hm hlo hlt hslices
  | witness l a q hk hm _ ih =>
      intro α ρ hΓ hΔ; let n := domExp l (evalTerm α ρ a); let P : BitWord n → Bool := fun x => evalQF α (consEnv x.val ρ) q
      have h1 := of_decide_eq_true (by simpa only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have hpos : 0 < countPred P := by
        have hmul := Nat.lt_of_lt_of_le (Nat.mul_pos hk (Nat.two_pow_pos n)) h1.2
        rcases Nat.eq_zero_or_pos (countPred P) with hz | hp
        · rw [hz, Nat.zero_mul] at hmul; exact False.elim (Nat.lt_irrefl 0 hmul)
        · exact hp
      obtain ⟨x, hx⟩ := exists_of_countPred_pos hpos
      obtain ⟨y, hy⟩ := ih α (consEnv x.val ρ) (forall_cons (std_inDom_bitWord l α ρ a x) (forall_cons hx (lift_evalProb_list false α x.val ρ (tail_all hΓ))))
        (lift_evalProb_list false α x.val ρ hΔ)
      exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩
  | @approxExists _ _ _ _ l a q m hm =>
      intro α ρ _ hΔ; exfalso; let n := domExp l (evalTerm α ρ a)
      obtain ⟨k, hk_le, hlo, hhi⟩ := approx_interval_exists (Nat.two_pow_pos n) (countPred_le (fun x : BitWord n => evalQF α (consEnv x.val ρ) q)) (m := m)
      have hconj : evalProbStdB α ρ (.conj (.countGe isAPC l a q k m) (.countLe isAPC l a q (k + 1) m)) = true := by
        simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]; exact ⟨decide_eq_true ⟨hk_le, hlo⟩, decide_eq_true hhi⟩
      have h := (evalProb_bigDisj_true false α ρ (fun j => .conj (.countGe isAPC l a q j m) (.countLe isAPC l a q (j + 1) m)) (Nat.lt_succ_of_le hk_le) hconj).symm.trans (hΔ _ List.mem_cons_self); cases h
  | @largeHalf c _ _ _ a =>
      intro α ρ _ hΔ; exfalso; let n := bitLen (evalTerm α ρ a); let oddQ : PV1QFFormula true (c + 1) := isOddQF (.var 0)
      have hpred : (fun y : BitWord (n + 1) => evalQF α (consEnv y.val ρ) oddQ) = (fun y : BitWord (n + 1) => decide (y.val ≠ 2 * (y.val / 2))) := by
        funext y; simp only [oddQ, isOddQF, evalQF, evalTerm_s0Term, evalTerm_halfTerm, evalTerm, consEnv_zero]
        exact Bool.eq_iff_iff.mpr (by simp only [Bool.not_eq_true', decide_eq_true_eq]; exact decide_eq_false_iff_not)
      have hcnt : countPred (fun y : BitWord (n + 1) => evalQF α (consEnv y.val ρ) oddQ) = 2 ^ n := by rw [hpred]; exact countPred_odd_two_pow_succ n
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have htrue : evalProbStdB α ρ (.conj (.countGe isAPC true a oddQ 1 2) (.countLe isAPC true a oddQ 1 2)) = true := by
        simp only [evalProbStdB, evalProb, Bool.false_eq_true, ↓reduceIte, domExp, Bool.and_eq_true]
        exact ⟨decide_eq_true ⟨by omega, by change 1 * 2 ^ (n + 1) ≤ countPred (fun y : BitWord (n + 1) => evalQF α (consEnv y.val ρ) oddQ) * 2; rw [hcnt, hpow]; omega⟩,
          decide_eq_true (by change countPred (fun y : BitWord (n + 1) => evalQF α (consEnv y.val ρ) oddQ) * 2 ≤ 1 * 2 ^ (n + 1); rw [hcnt, hpow]; omega)⟩
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | dwphpElim _ a F u _ ih =>
      intro α ρ hΓ hΔ; let n := bitLen (evalTerm α ρ a)
      have hlt : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
      let Fhat : BitWord n → Option (BitWord (n + 1)) := fun x =>
        let v := evalTerm α (consEnv x.val ρ) F; if hv : v < 2 ^ (n + 1) then some ⟨v, hv⟩ else none
      obtain ⟨y0, hy0⟩ := finite_no_option_surjection_of_lt hlt Fhat
      have himpl : evalQF α (consEnv y0.val ρ) (.impl (inSmallDom u (a.rename Fin.succ)) (.neg (.eq (F.subst (substZeroInPlace u)) (.var 0)))) = true := by
        simp only [evalQF, Bool.or_eq_true, Bool.not_eq_true']
        cases hu : evalQF α (consEnv y0.val ρ) (inSmallDom u (a.rename Fin.succ)) with
        | false => exact Or.inl rfl
        | true =>
            right
            have hu_lt : evalTerm α (consEnv y0.val ρ) u < 2 ^ n := by
              simpa only [evalTerm_weaken] using (evalQF_inSmallDom_iff α (consEnv y0.val ρ) u (a.rename Fin.succ)).mp hu
            have hFu_eq : evalTerm α (consEnv y0.val ρ) (F.subst (substZeroInPlace u)) = evalTerm α (consEnv (evalTerm α (consEnv y0.val ρ) u) ρ) F := by
              rw [evalTerm_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
            exact decide_eq_false fun heq => by
              rw [hFu_eq] at heq
              exact hy0 ⟨evalTerm α (consEnv y0.val ρ) u, hu_lt⟩
                (by dsimp only [Fhat]; rw [dite_eq_left (heq.symm ▸ y0.isLt)]; exact congrArg some (Fin.ext heq))
      obtain ⟨y, hy⟩ := ih α (consEnv y0.val ρ) (forall_cons (std_inDom_bitWord true α ρ a y0) (forall_cons himpl (lift_evalProb_list false α y0.val ρ hΓ)))
        (lift_evalProb_list false α y0.val ρ hΔ)
      exact ⟨y, by simpa only [evalQF_weakenTarget] using hy⟩

private theorem sampleSize_pos (l : Bool) (av : Nat) : 0 < sampleSize l av := by
  dsimp only [sampleSize]; split <;> omega

private theorem sampleCount_le_size (l : Bool) (av : Nat) (b0 b1 : Bool) :
    sampleCount l av b0 b1 ≤ sampleSize l av := by
  dsimp only [sampleCount, sampleSize]; cases sampleHasOne l av <;> cases b0 <;> cases b1 <;> decide

private theorem sampleCount_add_not (l : Bool) (av : Nat) (b0 b1 : Bool) :
    sampleCount l av b0 b1 + sampleCount l av (!b0) (!b1) = sampleSize l av := by
  dsimp only [sampleCount, sampleSize]; cases sampleHasOne l av <;> cases b0 <;> cases b1 <;> decide

private theorem sampleCount_mono (l : Bool) (av : Nat) {b0 b1 c0 c1 : Bool}
    (h0 : b0 = true → c0 = true) (h1 : sampleHasOne l av = true → b1 = true → c1 = true) :
    sampleCount l av b0 b1 ≤ sampleCount l av c0 c1 := by
  dsimp only [sampleCount]
  cases hhas : sampleHasOne l av <;> cases b0 <;> cases c0 <;> cases b1 <;> cases c1 <;>
    first | decide | exact False.elim (Bool.false_ne_true (h0 rfl)) | exact False.elim (Bool.false_ne_true (h1 hhas rfl))

private theorem sampleCount_or_le (l : Bool) (av : Nat) (b0 b1 c0 c1 : Bool) :
    sampleCount l av (b0 || c0) (b1 || c1) ≤ sampleCount l av b0 b1 + sampleCount l av c0 c1 := by
  dsimp only [sampleCount]
  cases sampleHasOne l av <;> cases b0 <;> cases c0 <;> cases b1 <;> cases c1 <;> decide

private theorem sampleCount_or_disjoint (l : Bool) (av : Nat) (b0 b1 c0 c1 : Bool)
    (h0 : ¬ (b0 = true ∧ c0 = true)) (h1 : ¬ (sampleHasOne l av = true ∧ b1 = true ∧ c1 = true)) :
    sampleCount l av (b0 || c0) (b1 || c1) = sampleCount l av b0 b1 + sampleCount l av c0 c1 := by
  dsimp only [sampleCount]
  cases hhas : sampleHasOne l av <;> cases b0 <;> cases c0 <;> cases b1 <;> cases c1 <;>
    first | rfl | exact False.elim (h0 ⟨rfl, rfl⟩) | exact False.elim (h1 ⟨hhas, rfl, rfl⟩)

private theorem sample_inDom_zero (l : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term true ctx) :
    evalQF α (consEnv 0 ρ) (inDom l (.var 0) (a.rename Fin.succ)) = true :=
  (evalQF_inDom_iff l α (consEnv 0 ρ) (.var 0) (a.rename Fin.succ)).mpr
    (by simp only [evalTerm, consEnv_zero, evalTerm_weaken]; exact Nat.two_pow_pos _)

private theorem sample_inDom_one (l : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term true ctx) (h1 : sampleHasOne l (evalTerm α ρ a) = true) :
    evalQF α (consEnv 1 ρ) (inDom l (.var 0) (a.rename Fin.succ)) = true :=
  (evalQF_inDom_iff l α (consEnv 1 ρ) (.var 0) (a.rename Fin.succ)).mpr (by
    simp only [evalTerm, consEnv_zero, evalTerm_weaken]
    cases l
    · have hne : evalTerm α ρ a ≠ 0 := by simp only [sampleHasOne, Bool.false_or, decide_eq_true_eq] at h1; exact h1
      simp only [domExp, Bool.false_eq_true, ↓reduceIte]; rw [bitLen_pos hne, Nat.pow_succ]
      have := Nat.two_pow_pos (bitLen (evalTerm α ρ a / 2)); omega
    · simp only [domExp, ↓reduceIte]; rw [Nat.pow_succ]; have := Nat.two_pow_pos (bitLen (evalTerm α ρ a)); omega)

private def sampleCombine01 {ctx : Nat} (target : PV1QFFormula true (ctx + 1))
    (w : PV1Term true (ctx + 1)) : PV1Term true ctx :=
  combineWitnessTerm target (w.subst (substOne zeroTerm)) (w.subst (substOne oneTerm))

private theorem evalQF_sampleCombine01 (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (target : PV1QFFormula true (ctx + 1)) (w : PV1Term true (ctx + 1))
    (h : evalQF α (consEnv (evalTerm α (consEnv 0 ρ) w) (consEnv 0 ρ)) (target.rename (liftRen Fin.succ)) = true ∨
         evalQF α (consEnv (evalTerm α (consEnv 1 ρ) w) (consEnv 1 ρ)) (target.rename (liftRen Fin.succ)) = true) :
    evalQF α (consEnv (evalTerm α ρ (sampleCombine01 target w)) ρ) target = true := by
  refine evalQF_combineWitnessTerm α ρ target _ _ ?_
  rw [evalTerm_substOne, evalTerm_substOne, evalTerm_zeroTerm, evalTerm_oneTerm]
  simpa only [evalQF_weakenTarget] using h

private theorem sample_split_01 (l : Bool) (α : OracleFamily) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a : PV1Term true ctx) {target : PV1QFFormula true (ctx + 1)} (w : PV1Term true (ctx + 1))
    (b0 b1 : Bool)
    (h0 : b0 = true → evalQF α (consEnv (evalTerm α (consEnv 0 ρ) w) (consEnv 0 ρ)) (target.rename (liftRen Fin.succ)) = true)
    (h1 : sampleHasOne l (evalTerm α ρ a) = true → b1 = true →
      evalQF α (consEnv (evalTerm α (consEnv 1 ρ) w) (consEnv 1 ρ)) (target.rename (liftRen Fin.succ)) = true)
    (hnone : b0 = false → (sampleHasOne l (evalTerm α ρ a) = true → b1 = false) → False) :
    evalQF α (consEnv (evalTerm α ρ (sampleCombine01 target w)) ρ) target = true := by
  cases hb0 : b0 with
  | true => exact evalQF_sampleCombine01 α ρ target w (Or.inl (h0 hb0))
  | false =>
      cases hh1 : sampleHasOne l (evalTerm α ρ a) with
      | false => exact False.elim (hnone hb0 fun h => by rw [hh1] at h; cases h)
      | true =>
          cases hb1 : b1 with
          | true => exact evalQF_sampleCombine01 α ρ target w (Or.inr (h1 hh1 hb1))
          | false => exact False.elim (hnone hb0 fun _ => hb1)

private theorem sample_fubini_ge_false {ctx : Nat} (α : OracleFamily) (ρ : Fin ctx → Nat)
    (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) (k m : Nat)
    (ht0 : evalProbSample α (consEnv 0 ρ) (.countGe false false (a₂.rename Fin.succ) r k m) = true)
    (ht1 : sampleHasOne false (evalTerm α ρ a₁) = true →
      evalProbSample α (consEnv 1 ρ) (.countGe false false (a₂.rename Fin.succ) r k m) = true) :
    evalProbSample α ρ (.countGeProd false a₁ a₂ r k m) = true := by
  have hd0 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte, evalTerm_weaken] using ht0)
  cases hh1 : sampleHasOne false (evalTerm α ρ a₁) with
  | false =>
      simp only [evalProbSample, evalProb, ↓reduceIte, sampleCountProd, sampleSizeProd, sampleSize, hh1,
        Bool.false_eq_true, Nat.add_zero, Nat.one_mul]; exact decide_eq_true hd0
  | true =>
      have hd1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte, evalTerm_weaken] using ht1 hh1)
      simp only [evalProbSample, evalProb, ↓reduceIte, sampleCountProd, sampleSizeProd, sampleSize, hh1]
      refine decide_eq_true ⟨hd0.1, ?_⟩
      have hmul : k * (2 * sampleSize false (evalTerm α ρ a₂)) = k * sampleSize false (evalTerm α ρ a₂) + k * sampleSize false (evalTerm α ρ a₂) := by
        rw [Nat.mul_left_comm, Nat.two_mul]
      rw [show (if sampleHasOne false (evalTerm α ρ a₂) = true then 2 else 1) = sampleSize false (evalTerm α ρ a₂) from rfl, hmul, Nat.add_mul]
      exact Nat.add_le_add hd0.2 hd1.2

private theorem sample_fubini_le_false {ctx : Nat} (α : OracleFamily) (ρ : Fin ctx → Nat)
    (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) (k m : Nat)
    (ht0 : evalProbSample α (consEnv 0 ρ) (.countLe false false (a₂.rename Fin.succ) r k m) = true)
    (ht1 : sampleHasOne false (evalTerm α ρ a₁) = true →
      evalProbSample α (consEnv 1 ρ) (.countLe false false (a₂.rename Fin.succ) r k m) = true) :
    evalProbSample α ρ (.countLeProd false a₁ a₂ r k m) = true := by
  have hd0 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte, evalTerm_weaken] using ht0)
  cases hh1 : sampleHasOne false (evalTerm α ρ a₁) with
  | false =>
      simp only [evalProbSample, evalProb, ↓reduceIte, sampleCountProd, sampleSizeProd, sampleSize, hh1,
        Bool.false_eq_true, Nat.add_zero, Nat.one_mul]; exact decide_eq_true hd0
  | true =>
      have hd1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte, evalTerm_weaken] using ht1 hh1)
      simp only [evalProbSample, evalProb, ↓reduceIte, sampleCountProd, sampleSizeProd, sampleSize, hh1]
      refine decide_eq_true ?_
      have hmul : k * (2 * sampleSize false (evalTerm α ρ a₂)) = k * sampleSize false (evalTerm α ρ a₂) + k * sampleSize false (evalTerm α ρ a₂) := by
        rw [Nat.mul_left_comm, Nat.two_mul]
      rw [show (if sampleHasOne false (evalTerm α ρ a₂) = true then 2 else 1) = sampleSize false (evalTerm α ρ a₂) from rfl, hmul, Nat.add_mul]
      exact Nat.add_le_add hd0 hd1

private theorem sample_fubini_markov_contra {ctx : Nat} (α : OracleFamily) (ρ : Fin ctx → Nat)
    (a₁ a₂ : PV1Term true ctx) (r : PV1QFFormula true (ctx + 2)) {k u m : Nat} (hlt : u < k)
    (hprod : evalProbSample α ρ (.countGeProd false a₁ a₂ r k m) = true)
    (ht0 : evalProbSample α (consEnv 0 ρ) (.countLe false false (a₂.rename Fin.succ) r u m) = true)
    (ht1 : sampleHasOne false (evalTerm α ρ a₁) = true →
      evalProbSample α (consEnv 1 ρ) (.countLe false false (a₂.rename Fin.succ) r u m) = true) : False := by
  have hlo := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hprod)
  have hd0 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte, evalTerm_weaken] using ht0)
  cases hh1 : sampleHasOne false (evalTerm α ρ a₁) with
  | false =>
      simp only [sampleCountProd, sampleSizeProd, sampleSize, hh1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.one_mul] at hlo
      exact Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right (Nat.le_trans hlo.2 hd0) (sampleSize_pos false _)) hlt
  | true =>
      have hd1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte, evalTerm_weaken] using ht1 hh1)
      simp only [sampleCountProd, sampleSizeProd, sampleSize, hh1, ↓reduceIte] at hlo
      have hpos := Nat.mul_pos (by omega : 0 < 2) (sampleSize_pos false (evalTerm α ρ a₂))
      let c0 := sampleCount false (evalTerm α ρ a₂) (evalQF α (consEnv 0 (consEnv 0 ρ)) r) (evalQF α (consEnv 1 (consEnv 0 ρ)) r)
      let c1 := sampleCount false (evalTerm α ρ a₂) (evalQF α (consEnv 0 (consEnv 1 ρ)) r) (evalQF α (consEnv 1 (consEnv 1 ρ)) r)
      have hsum : (c0 + c1) * m ≤ u * (2 * sampleSize false (evalTerm α ρ a₂)) := by
        rw [Nat.add_mul]
        have hle : c0 * m + c1 * m ≤ u * sampleSize false (evalTerm α ρ a₂) + u * sampleSize false (evalTerm α ρ a₂) := Nat.add_le_add hd0 hd1
        have heq : u * sampleSize false (evalTerm α ρ a₂) + u * sampleSize false (evalTerm α ρ a₂) = u * (2 * sampleSize false (evalTerm α ρ a₂)) := by
          rw [Nat.mul_left_comm, Nat.two_mul]
        rwa [heq] at hle
      rw [show (if sampleHasOne false (evalTerm α ρ a₂) = true then 2 else 1) = sampleSize false (evalTerm α ρ a₂) from rfl] at hlo
      exact Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right (Nat.le_trans hlo.2 hsum) hpos) hlt

/-- **`APX₁(α)` Herbrand Witnessing Theorem (`pv1_apx1_herbrand_witnessing`, `[propext, Quot.sound]`):**
Every `APX₁(α)` derivation over genuine `PV₁(α)` + `PIND` yields an explicit `PV₁(α)` witness term
`w : PV1Term true ctx` (with polynomial bit-length growth, step complexity, and oracle query depth)
that satisfies `target` whenever `Γ` holds and `Δ` fails under the two-point sample semantics. -/
theorem pv1_apx1_herbrand_witnessing {ctx : Nat}
    {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
    (π : PV1APX1Proof Γ Δ target) :
    ∃ w : PV1Term true ctx, ∀ (α : OracleFamily) (ρ : Fin ctx → Nat),
      (∀ γ ∈ Γ, evalProbSample α ρ γ = true) →
      (∀ δ ∈ Δ, evalProbSample α ρ δ = false) →
      evalQF α (consEnv (evalTerm α ρ w) ρ) target = true := by
  induction π with
  | ax h1 h2 => exact ⟨zeroTerm, fun α ρ hΓ hΔ => by have h := (hΓ _ h1).symm.trans (hΔ _ h2); cases h⟩
  | eqAx hax => exact ⟨zeroTerm, fun α ρ _ hΔ => by have h := (pv1EqAx_sound α ρ hax).symm.trans (hΔ _ List.mem_cons_self); cases h⟩
  | botL h => exact ⟨zeroTerm, fun α ρ hΓ _ => by have h' := hΓ _ h; cases h'⟩
  | topR h => exact ⟨zeroTerm, fun α ρ _ hΔ => by have h' := hΔ _ h; cases h'⟩
  | negL _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => hw α ρ (tail_all hΓ) (forall_cons (bool_not_true (hΓ _ List.mem_cons_self)) hΔ)⟩
  | negR _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => hw α ρ (forall_cons (bool_not_false (hΔ _ List.mem_cons_self)) hΓ) (tail_all hΔ)⟩
  | conjL _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => let hc := (Bool.and_eq_true _ _).mp (hΓ _ List.mem_cons_self)
        hw α ρ (forall_cons hc.1 (forall_cons hc.2 (tail_all hΓ))) hΔ⟩
  | conjR _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      rcases Bool.and_eq_false_iff.mp (hΔ _ List.mem_cons_self) with h1 | h2
      · exact Or.inl (hw₁ α ρ hΓ (forall_cons h1 (tail_all hΔ)))
      · exact Or.inr (hw₂ α ρ hΓ (forall_cons h2 (tail_all hΔ)))
  | disjL _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      rcases (Bool.or_eq_true _ _).mp (hΓ _ List.mem_cons_self) with h1 | h2
      · exact Or.inl (hw₁ α ρ (forall_cons h1 (tail_all hΓ)) hΔ)
      · exact Or.inr (hw₂ α ρ (forall_cons h2 (tail_all hΓ)) hΔ)
  | disjR _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => let hd := Bool.or_eq_false_iff.mp (hΔ _ List.mem_cons_self)
        hw α ρ hΓ (forall_cons hd.1 (forall_cons hd.2 (tail_all hΔ)))⟩
  | implL _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      have hi := hΓ _ List.mem_cons_self; simp only [evalProbSample, evalProb, Bool.or_eq_true, Bool.not_eq_true'] at hi
      rcases hi with h1 | h2
      · exact Or.inl (hw₁ α ρ (tail_all hΓ) (forall_cons h1 hΔ))
      · exact Or.inr (hw₂ α ρ (forall_cons h2 (tail_all hΓ)) hΔ)
  | implR _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨w, fun α ρ hΓ hΔ => ?_⟩
      have hi := hΔ _ List.mem_cons_self; simp only [evalProbSample, evalProb, Bool.or_eq_false_iff, Bool.not_eq_false'] at hi
      exact hw α ρ (forall_cons hi.1 hΓ) (forall_cons hi.2 (tail_all hΔ))
  | cut A _ _ ih1 ih2 =>
      rcases ih1 with ⟨w₁, hw₁⟩; rcases ih2 with ⟨w₂, hw₂⟩
      refine ⟨combineWitnessTerm _ w₁ w₂, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ w₁ w₂ ?_⟩
      cases hA : evalProbSample α ρ A with
      | false => exact Or.inl (hw₁ α ρ hΓ (forall_cons hA hΔ))
      | true => exact Or.inr (hw₂ α ρ (forall_cons hA hΓ) hΔ)
  | qfNegEq _ | qfNegEqInv _ | qfConjEq _ _ | qfConjEqInv _ _ | qfImplEq _ _ =>
      exact ⟨zeroTerm, fun α ρ hΓ hΔ => by
        have h1 := hΓ _ List.mem_cons_self; have h2 := hΔ _ List.mem_cons_self
        simp only [evalProbSample, evalProb, evalQF] at h1 h2; rw [h1] at h2; cases h2⟩
  | eqRefl _ =>
      exact ⟨zeroTerm, fun α ρ _ hΔ => by
        have h := hΔ _ List.mem_cons_self; simp only [evalProbSample, evalProb, evalQF, decide_true] at h; cases h⟩
  | eqSubst t₁ t₂ φ =>
      exact ⟨zeroTerm, fun α ρ hΓ hΔ => by
        have heq := of_decide_eq_true (hΓ _ List.mem_cons_self)
        have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self); have h2 := hΔ _ List.mem_cons_self
        simp only [evalProbStdB, evalProbSample, evalProb_substOne] at h1 h2; rw [heq] at h1; rw [h1] at h2; cases h2⟩
  | weaken h1 h2 _ ih =>
      rcases ih with ⟨w, hw⟩
      exact ⟨w, fun α ρ hΓ hΔ => hw α ρ (fun γ h => hΓ γ (h1 γ h)) (fun δ h => hΔ δ (h2 δ h))⟩
  | exR t _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨combineWitnessTerm _ t w, fun α ρ hΓ hΔ => evalQF_combineWitnessTerm α ρ _ t w ?_⟩
      cases ht : evalQF α (consEnv (evalTerm α ρ t) ρ) _ with
      | true => exact Or.inl rfl
      | false => exact Or.inr (hw α ρ hΓ (forall_cons (by simpa only [evalProbSample, evalProb, evalQF_substOne] using ht) hΔ))
  | @pind _ _ _ tgt φ t _ _ ihB ihS =>
      rcases ihB with ⟨w₀, hw₀⟩; rcases ihS with ⟨wStep, hwStep⟩
      refine ⟨pindWitnessTerm tgt t w₀ wStep, fun α ρ hΓ hΔ => ?_⟩
      refine evalQF_pindWitnessTerm α ρ tgt t w₀ wStep (fun x => evalProbSample α (consEnv x ρ) φ)
        (fun h0 => hw₀ α ρ hΓ (forall_cons (by simpa only [evalProbStdB, evalProbSample, evalProb_substOne, evalTerm_zeroTerm] using h0) (tail_all hΔ)))
        (fun x hhalf hx => by
          have hpre : evalProbSample α (consEnv x ρ) (φ.subst (substZeroInPlace (halfTerm (.var 0)))) = true := by
            simp only [evalProbStdB, evalProbSample, evalProb_substZeroInPlace]
            simpa only [evalTerm_halfTerm, evalTerm, consEnv_zero, tailEnv_consEnv] using hhalf
          have hy := hwStep α (consEnv x ρ)
            (forall_cons hpre (lift_evalProb_list true α x ρ hΓ))
            (forall_cons hx (lift_evalProb_list true α x ρ (tail_all hΔ)))
          simpa only [evalQF_weakenTarget] using hy)
        (by simpa only [evalProbStdB, evalProbSample, evalProb_substOne] using hΔ _ List.mem_cons_self)
  | normBot l a m =>
      exact ⟨zeroTerm, fun α ρ _ hΔ => by
        have hc : sampleCount l (evalTerm α ρ a) false false = 0 := by
          dsimp only [sampleCount]; cases sampleHasOne l (evalTerm α ρ a) <;> rfl
        have htrue : evalProbSample α ρ (.countLe false l a .bot 0 m) = true := by
          simp only [evalProbSample, evalProb, ↓reduceIte, evalQF, hc, Nat.zero_mul, Nat.zero_le, decide_true]
        have h := hΔ _ List.mem_cons_self; rw [htrue] at h; cases h⟩
  | normTop l a m =>
      exact ⟨zeroTerm, fun α ρ _ hΔ => by
        have hc : sampleCount l (evalTerm α ρ a) true true = sampleSize l (evalTerm α ρ a) := by
          dsimp only [sampleCount, sampleSize]; cases sampleHasOne l (evalTerm α ρ a) <;> rfl
        have htrue : evalProbSample α ρ (.countGe false l a .top m m) = true := by
          simp only [evalProbSample, evalProb, ↓reduceIte, evalQF, hc, Nat.le_refl, Nat.mul_comm, true_and, decide_true]
        have h := hΔ _ List.mem_cons_self; rw [htrue] at h; cases h⟩
  | consistency l a q hm hlt =>
      exact ⟨zeroTerm, fun α ρ hΓ _ => by
        have h1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
        have h2 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact False.elim (Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right (Nat.le_trans h1.2 h2) (sampleSize_pos l _)) hlt)⟩
  | consistencyProd a₁ a₂ r hm hlt =>
      exact ⟨zeroTerm, fun α ρ hΓ _ => by
        have h1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
        have h2 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact False.elim (Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right (Nat.le_trans h1.2 h2)
          (Nat.mul_pos (sampleSize_pos false _) (sampleSize_pos false _))) hlt)⟩
  | monoGe l a q₁ q₂ k m _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 l α ρ a w
        (evalQF α (consEnv 0 ρ) q₁ && !evalQF α (consEnv 0 ρ) q₂)
        (evalQF α (consEnv 1 ρ) q₁ && !evalQF α (consEnv 1 ρ) q₂)
        (fun h0 => by
          have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h0
          exact hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero l α ρ a) (forall_cons ha (lift_evalProb_list true α 0 ρ (tail_all hΓ))))
            (forall_cons (bool_not_true hb) (lift_evalProb_list true α 0 ρ (tail_all hΔ))))
        (fun hh1 h1 => by
          have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h1
          exact hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one l α ρ a hh1) (forall_cons ha (lift_evalProb_list true α 1 ρ (tail_all hΓ))))
            (forall_cons (bool_not_true hb) (lift_evalProb_list true α 1 ρ (tail_all hΔ))))
        (fun h0 h1 => by
          have hcnt : sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₁) (evalQF α (consEnv 1 ρ) q₁) ≤
              sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₂) (evalQF α (consEnv 1 ρ) q₂) :=
            sampleCount_mono l (evalTerm α ρ a)
              (fun hb => by cases hc : evalQF α (consEnv 0 ρ) q₂ with | true => rfl | false => rw [hb, hc] at h0; cases h0)
              (fun hh hb => by have h1' := h1 hh; cases hc : evalQF α (consEnv 1 ρ) q₂ with | true => rfl | false => rw [hb, hc] at h1'; cases h1')
          have ha1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
          have htrue : evalProbSample α ρ (.countGe false l a q₂ k m) = true := by
            simp only [evalProbSample, evalProb, ↓reduceIte]; exact decide_eq_true ⟨ha1.1, Nat.le_trans ha1.2 (Nat.mul_le_mul_right m hcnt)⟩
          have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd)⟩
  | monoLe l a q₁ q₂ k m _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 l α ρ a w
        (evalQF α (consEnv 0 ρ) q₁ && !evalQF α (consEnv 0 ρ) q₂)
        (evalQF α (consEnv 1 ρ) q₁ && !evalQF α (consEnv 1 ρ) q₂)
        (fun h0 => by
          have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h0
          exact hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero l α ρ a) (forall_cons ha (lift_evalProb_list true α 0 ρ (tail_all hΓ))))
            (forall_cons (bool_not_true hb) (lift_evalProb_list true α 0 ρ (tail_all hΔ))))
        (fun hh1 h1 => by
          have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h1
          exact hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one l α ρ a hh1) (forall_cons ha (lift_evalProb_list true α 1 ρ (tail_all hΓ))))
            (forall_cons (bool_not_true hb) (lift_evalProb_list true α 1 ρ (tail_all hΔ))))
        (fun h0 h1 => by
          have hcnt : sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₁) (evalQF α (consEnv 1 ρ) q₁) ≤
              sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₂) (evalQF α (consEnv 1 ρ) q₂) :=
            sampleCount_mono l (evalTerm α ρ a)
              (fun hb => by cases hc : evalQF α (consEnv 0 ρ) q₂ with | true => rfl | false => rw [hb, hc] at h0; cases h0)
              (fun hh hb => by have h1' := h1 hh; cases hc : evalQF α (consEnv 1 ρ) q₂ with | true => rfl | false => rw [hb, hc] at h1'; cases h1')
          have ha1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
          have htrue : evalProbSample α ρ (.countLe false l a q₁ k m) = true := by
            simp only [evalProbSample, evalProb, ↓reduceIte]; exact decide_eq_true (Nat.le_trans (Nat.mul_le_mul_right m hcnt) ha1)
          have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd)⟩
  | union l a q₁ q₂ k₁ k₂ m =>
      refine ⟨zeroTerm, fun α ρ hΓ hΔ => ?_⟩; exfalso
      have h1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have h2 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hor := sampleCount_or_le l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₁)
        (evalQF α (consEnv 1 ρ) q₁) (evalQF α (consEnv 0 ρ) q₂) (evalQF α (consEnv 1 ρ) q₂)
      have hle : sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) (.disj q₁ q₂))
            (evalQF α (consEnv 1 ρ) (.disj q₁ q₂)) * m ≤ (k₁ + k₂) * sampleSize l (evalTerm α ρ a) := by
        calc _ ≤ (_ + _) * m := Nat.mul_le_mul_right m hor
          _ = _ * m + _ * m := Nat.add_mul _ _ _
          _ ≤ k₁ * sampleSize l (evalTerm α ρ a) + k₂ * sampleSize l (evalTerm α ρ a) := Nat.add_le_add h1 h2
          _ = (k₁ + k₂) * sampleSize l (evalTerm α ρ a) := (Nat.add_mul _ _ _).symm
      have htrue : evalProbSample α ρ (.countLe false l a (.disj q₁ q₂) (k₁ + k₂) m) = true := by
        simp only [evalProbSample, evalProb, ↓reduceIte]; exact decide_eq_true hle
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | @disjoint _ _ _ _ l a q₁ q₂ k₁ k₂ hi m hm hlt _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 l α ρ a w
        (evalQF α (consEnv 0 ρ) q₁ && evalQF α (consEnv 0 ρ) q₂)
        (evalQF α (consEnv 1 ρ) q₁ && evalQF α (consEnv 1 ρ) q₂)
        (fun h0 => by
          have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h0
          exact hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero l α ρ a) (forall_cons ha (forall_cons hb
            (lift_evalProb_list true α 0 ρ (tail_all (tail_all (tail_all hΓ))))))) (lift_evalProb_list true α 0 ρ hΔ))
        (fun hh1 h1 => by
          have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp h1
          exact hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one l α ρ a hh1) (forall_cons ha (forall_cons hb
            (lift_evalProb_list true α 1 ρ (tail_all (tail_all (tail_all hΓ))))))) (lift_evalProb_list true α 1 ρ hΔ))
        (fun h0 h1 => by
          have heq := sampleCount_or_disjoint l (evalTerm α ρ a)
            (evalQF α (consEnv 0 ρ) q₁) (evalQF α (consEnv 1 ρ) q₁)
            (evalQF α (consEnv 0 ρ) q₂) (evalQF α (consEnv 1 ρ) q₂)
            (fun ⟨ha, hb⟩ => by rw [ha, hb] at h0; cases h0)
            (fun ⟨hh, ha, hb⟩ => by have h1' := h1 hh; rw [ha, hb] at h1'; cases h1')
          have ha1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
          have ha2 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have ha3 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hle : (k₁ + k₂) * sampleSize l (evalTerm α ρ a) ≤ hi * sampleSize l (evalTerm α ρ a) := by
            calc (k₁ + k₂) * sampleSize l (evalTerm α ρ a) = k₁ * sampleSize l (evalTerm α ρ a) + k₂ * sampleSize l (evalTerm α ρ a) := Nat.add_mul _ _ _
              _ ≤ sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₁) (evalQF α (consEnv 1 ρ) q₁) * m +
                  sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₂) (evalQF α (consEnv 1 ρ) q₂) * m := Nat.add_le_add ha1.2 ha2.2
              _ = (sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₁) (evalQF α (consEnv 1 ρ) q₁) +
                   sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q₂) (evalQF α (consEnv 1 ρ) q₂)) * m := (Nat.add_mul _ _ _).symm
              _ = sampleCount l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) (.disj q₁ q₂)) (evalQF α (consEnv 1 ρ) (.disj q₁ q₂)) * m := by rw [← heq]; rfl
              _ ≤ hi * sampleSize l (evalTerm α ρ a) := ha3
          exact Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right hle (sampleSize_pos l _)) hlt)⟩
  | @complGe _ _ _ _ l a q k m hk =>
      refine ⟨zeroTerm, fun α ρ hΓ hΔ => ?_⟩; exfalso
      have h1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have hadd := sampleCount_add_not l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q) (evalQF α (consEnv 1 ρ) q)
      have htrue : evalProbSample α ρ (.countGe false l a (.neg q) (m - k) m) = true := by
        simp only [evalProbSample, evalProb, ↓reduceIte]; exact decide_eq_true ⟨Nat.sub_le m k, (compl_count_iff hk hadd).mp h1⟩
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | @complLe _ _ _ _ l a q k m hk =>
      refine ⟨zeroTerm, fun α ρ hΓ hΔ => ?_⟩; exfalso
      have h1 := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
      have hadd := sampleCount_add_not l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q) (evalQF α (consEnv 1 ρ) q)
      have htrue : evalProbSample α ρ (.countLe false l a q k m) = true := by
        simp only [evalProbSample, evalProb, ↓reduceIte]; exact decide_eq_true ((compl_count_iff hk hadd).mpr h1.2)
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | fubiniGe a₁ a₂ r k m _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 false α ρ a₁ w
        (!evalProbSample α (consEnv 0 ρ) (.countGe false false (a₂.rename Fin.succ) r k m))
        (!evalProbSample α (consEnv 1 ρ) (.countGe false false (a₂.rename Fin.succ) r k m))
        (fun h0 => hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero false α ρ a₁) (lift_evalProb_list true α 0 ρ hΓ))
          (forall_cons (bool_not_true h0) (lift_evalProb_list true α 0 ρ (tail_all hΔ))))
        (fun hh1 h1 => hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one false α ρ a₁ hh1) (lift_evalProb_list true α 1 ρ hΓ))
          (forall_cons (bool_not_true h1) (lift_evalProb_list true α 1 ρ (tail_all hΔ))))
        (fun h0 h1 => by
          have ht := sample_fubini_ge_false α ρ a₁ a₂ r k m (bool_not_false h0) (fun hh => bool_not_false (h1 hh))
          have hd := hΔ _ List.mem_cons_self; rw [ht] at hd; cases hd)⟩
  | fubiniLe a₁ a₂ r k m _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 false α ρ a₁ w
        (!evalProbSample α (consEnv 0 ρ) (.countLe false false (a₂.rename Fin.succ) r k m))
        (!evalProbSample α (consEnv 1 ρ) (.countLe false false (a₂.rename Fin.succ) r k m))
        (fun h0 => hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero false α ρ a₁) (lift_evalProb_list true α 0 ρ hΓ))
          (forall_cons (bool_not_true h0) (lift_evalProb_list true α 0 ρ (tail_all hΔ))))
        (fun hh1 h1 => hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one false α ρ a₁ hh1) (lift_evalProb_list true α 1 ρ hΓ))
          (forall_cons (bool_not_true h1) (lift_evalProb_list true α 1 ρ (tail_all hΔ))))
        (fun h0 h1 => by
          have ht := sample_fubini_le_false α ρ a₁ a₂ r k m (bool_not_false h0) (fun hh => bool_not_false (h1 hh))
          have hd := hΔ _ List.mem_cons_self; rw [ht] at hd; cases hd)⟩
  | @fubiniMarkov _ _ _ _ a₁ a₂ r k u m hm hlt _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 false α ρ a₁ w
        (!evalProbSample α (consEnv 0 ρ) (.countLe false false (a₂.rename Fin.succ) r u m))
        (!evalProbSample α (consEnv 1 ρ) (.countLe false false (a₂.rename Fin.succ) r u m))
        (fun h0 => hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero false α ρ a₁) (lift_evalProb_list true α 0 ρ (tail_all hΓ)))
          (forall_cons (bool_not_true h0) (lift_evalProb_list true α 0 ρ hΔ)))
        (fun hh1 h1 => hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one false α ρ a₁ hh1) (lift_evalProb_list true α 1 ρ (tail_all hΓ)))
          (forall_cons (bool_not_true h1) (lift_evalProb_list true α 1 ρ hΔ)))
        (fun h0 h1 => sample_fubini_markov_contra α ρ a₁ a₂ r hlt (hΓ _ List.mem_cons_self) (bool_not_false h0) (fun hh => bool_not_false (h1 hh)))⟩
  | witness l a q hk hm _ ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨sampleCombine01 _ w, fun α ρ hΓ hΔ => sample_split_01 l α ρ a w
        (evalQF α (consEnv 0 ρ) q) (evalQF α (consEnv 1 ρ) q)
        (fun h0 => hw α (consEnv 0 ρ) (forall_cons (sample_inDom_zero l α ρ a) (forall_cons h0 (lift_evalProb_list true α 0 ρ (tail_all hΓ))))
          (lift_evalProb_list true α 0 ρ hΔ))
        (fun hh1 h1 => hw α (consEnv 1 ρ) (forall_cons (sample_inDom_one l α ρ a hh1) (forall_cons h1 (lift_evalProb_list true α 1 ρ (tail_all hΓ))))
          (lift_evalProb_list true α 1 ρ hΔ))
        (fun h0 h1 => by
          have hlo := of_decide_eq_true (by simpa only [evalProbSample, evalProb, ↓reduceIte] using hΓ _ List.mem_cons_self)
          cases hh1 : sampleHasOne l (evalTerm α ρ a) with
          | false => simp only [sampleCount, sampleSize, h0, hh1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mul, Nat.mul_one] at hlo; omega
          | true =>
              have hf1 := h1 hh1
              simp only [sampleCount, sampleSize, h0, hf1, hh1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_mul] at hlo; omega)⟩
  | @approxExists _ _ _ _ l a q m hm =>
      refine ⟨zeroTerm, fun α ρ _ hΔ => ?_⟩; exfalso
      obtain ⟨k, hk_le, hlo, hhi⟩ := approx_interval_exists (sampleSize_pos l (evalTerm α ρ a))
        (sampleCount_le_size l (evalTerm α ρ a) (evalQF α (consEnv 0 ρ) q) (evalQF α (consEnv 1 ρ) q)) (m := m)
      have hconj : evalProbSample α ρ (.conj (.countGe false l a q k m) (.countLe false l a q (k + 1) m)) = true := by
        simp only [evalProbSample, evalProb, ↓reduceIte, Bool.and_eq_true]
        exact ⟨decide_eq_true ⟨hk_le, hlo⟩, decide_eq_true hhi⟩
      have hdisj := evalProb_bigDisj_true true α ρ
        (fun j => .conj (.countGe false l a q j m) (.countLe false l a q (j + 1) m))
        (Nat.lt_succ_of_le hk_le) hconj
      have h := hdisj.symm.trans (hΔ _ List.mem_cons_self); cases h
  | @largeHalf c _ _ _ a =>
      refine ⟨zeroTerm, fun α ρ _ hΔ => ?_⟩; exfalso
      let oddQ : PV1QFFormula true (c + 1) := isOddQF (.var 0)
      have h0 : evalQF α (consEnv 0 ρ) oddQ = false := by
        simp only [oddQ, isOddQF, evalQF, evalTerm_s0Term, evalTerm_halfTerm, evalTerm, consEnv_zero]
        exact congrArg (!·) (decide_eq_true (rfl : 0 = 2 * (0 / 2)))
      have h1 : evalQF α (consEnv 1 ρ) oddQ = true := by
        simp only [oddQ, isOddQF, evalQF, evalTerm_s0Term, evalTerm_halfTerm, evalTerm, consEnv_zero]
        exact congrArg (!·) (decide_eq_false (by omega : 1 ≠ 2 * (1 / 2)))
      have htrue : evalProbSample α ρ
          (.conj (.countGe false true a oddQ 1 2) (.countLe false true a oddQ 1 2)) = true := by
        simp only [evalProbSample, evalProb, h0, h1, sampleCount, sampleSize, sampleHasOne, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_one, Nat.one_mul, Nat.le_refl,
          decide_true, Bool.and_self]
        decide
      have hd := hΔ _ List.mem_cons_self; rw [htrue] at hd; cases hd
  | dwphpElim hAPC _ _ _ _ => cases hAPC

/-- **Main Unprovability & Separation Theorem (`pv1_apx1_unprovable_rwphp`, `[propext, Quot.sound]`):**
Relativized `APX₁(α)` over genuine Cook `PV₁(α)` + `PIND` CANNOT prove the relativized retraction
weak pigeonhole principle `rwPHP(α)`. Combined with `pv1_apx1_subseteq_apc1` and
`pv1_apc1_proves_rwphp`, this establishes the strict separation `APX₁(α) ⊊ APC₁(α)` over genuine
`PV₁(α)` + `PIND` syntax. -/
theorem pv1_apx1_unprovable_rwphp : ¬ PV1APX1Proof [] [] pv1RwphpBody := by
  intro π
  obtain ⟨w, hw⟩ := pv1_apx1_herbrand_witnessing π
  refine no_pv1_witness_for_rwphp w.toFunc fun α a => ?_
  rw [evalPV1_termToFunc]
  exact hw α (fun _ => a) (fun _ h => nomatch h) (fun _ h => nomatch h)

/-! ## Section 6: Unified Master Synthesis (`[propext, Quot.sound]`) -/

/-- **Master Synthesis Theorem (`pv1_bounded_arithmetic_synthesis`, `[propext, Quot.sound]`):**
Collects all core constructive results of this module in a single axiom-clean theorem:
1. Polynomial bit-length growth for every pure Cook `PV₁` function (`pv1_poly_bitLen`);
2. Polynomial step complexity for every pure Cook `PV₁` function (`pv1_poly_steps`);
3. Standard-model soundness of `PV₁` + `PIND` equational/quantifier-free sequents (`pv1_eq_pind_sound`);
4. Polynomial-query decision-tree extraction for relativized `PV₁(α)` (`pv1_func_to_rwphp_tree`);
5. Relativized `PV₁(α) + PIND ⊬ rwPHP(α)` (`pv1_unprovable_rwphp`);
6. Constructive inclusion `APX₁(α) ⊆ APC₁(α)` over genuine `PV₁(α)` + `PIND` (`pv1_apx1_subseteq_apc1`);
7. Standard-model soundness of `APC₁(α)` (`pv1_apc1_sound_standard`);
8. Strict separation `APC₁(α) ⊢ rwPHP(α)` (`pv1_apc1_proves_rwphp`) and
   `APX₁(α) ⊬ rwPHP(α)` (`pv1_apx1_unprovable_rwphp`);
9. Unconditional choice-free totality of `rwPHP` on every finite instance (`rwphp_total_choice_free`).

**Scope note:** All unprovability and separation results are relativized (`PV₁(α)`, `APX₁(α)`,
`APC₁(α)`) in the explicit sequent calculi defined in Sections 4–5; no unrelativized complexity
separations are claimed. -/
theorem pv1_bounded_arithmetic_synthesis :
    (∀ {k : Nat} (f : PV1Func false k),
      ∃ p : PolyBound, ∀ xs : Fin k → Nat, bitLen (evalPV1Pure f xs) ≤ p.eval (maxBitLen xs)) ∧
    (∀ {k : Nat} (f : PV1Func false k),
      ∃ p : PolyBound, ∀ xs : Fin k → Nat, stepsPV1Pure f xs ≤ p.eval (maxBitLen xs)) ∧
    (∀ {b : Bool} {ctx : Nat} {Γ Δ : List (PV1QFFormula b ctx)} {target : PV1QFFormula b (ctx + 1)}
      (_ : PV1SeqProof b Γ Δ target) (α : OracleFamily) (ρ : Fin ctx → Nat),
      (∀ γ ∈ Γ, evalQF α ρ γ = true) → (∀ δ ∈ Δ, evalQF α ρ δ = false) →
      ∃ y : Nat, evalQF α (consEnv y ρ) target = true) ∧
    (∀ (f : PV1Func true 1), ∃ p : PolyBound, ∀ n : Nat,
      ∃ T : RWPHPDecisionTree n (n + 1), T.depth ≤ p.eval n ∧
        ∀ inst : RWPHPInstance n (n + 1),
          (T.run inst).val = evalPV1 (patchOracle n defaultOracleFamily inst) f (fun _ => onesWord n) % 2 ^ (n + 1)) ∧
    (¬ PV1SeqProof true [] [] pv1RwphpBody) ∧
    (∀ {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)},
      PV1APX1Proof Γ Δ target →
      PV1APC1Proof (Γ.map compileProbToAPC1) (Δ.map compileProbToAPC1) target) ∧
    (∀ {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)}
      (_ : PV1APC1Proof Γ Δ target) (α : OracleFamily) (ρ : Fin ctx → Nat),
      (∀ γ ∈ Γ, evalProbStdB α ρ γ = true) → (∀ δ ∈ Δ, evalProbStdB α ρ δ = false) →
      ∃ y : Nat, evalQF α (consEnv y ρ) target = true) ∧
    PV1APC1Proof [] [] pv1RwphpBody ∧
    (¬ PV1APX1Proof [] [] pv1RwphpBody) ∧
    (∀ {n m : Nat}, n < m → ∀ inst : RWPHPInstance n m, ∃ y : BitWord m, inst.f (inst.g y) ≠ y) :=
  ⟨fun f => ⟨lenPoly f, pv1_poly_bitLen f⟩,
   fun f => ⟨stepPoly f, pv1_poly_steps f⟩,
   fun π α ρ hΓ hΔ => pv1_eq_pind_sound π α ρ hΓ hΔ,
   fun f => ⟨queryPoly f, fun n => ⟨pv1ToRWPHPTree n defaultOracleFamily f, pv1_func_to_rwphp_tree n defaultOracleFamily f⟩⟩,
   pv1_unprovable_rwphp,
   fun π => pv1_apx1_subseteq_apc1 π,
   fun π α ρ hΓ hΔ => pv1_apc1_sound_standard π α ρ hΓ hΔ,
   pv1_apc1_proves_rwphp,
   pv1_apx1_unprovable_rwphp,
   fun hnm inst => rwphp_total_choice_free hnm inst⟩

end PNP.PV1BoundedArithmetic
