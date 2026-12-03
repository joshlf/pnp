/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.HardnessVsRandomnessNW
import PNP.BFNWSubexpDerandomizationCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Impagliazzo–Wigderson (2001) Uniform Average-Case Derandomization Core

This module formalizes the uniform average-case derandomization framework and the
constructive probabilistic Nisan–Wigderson distinguisher-to-predictor reduction from
Russell Impagliazzo and Avi Wigderson, *Randomness vs. Time: Derandomization under a
Uniform Assumption* (JCSS 63(4):672–688, 2001; preliminary FOCS 1998), using exact finite
counting over `B2Circuit` and `allFinVecs` (zero measure theory).

## Main Results

1. **Samplable Distributions and Average-Case Error (`SamplableDist`, `avgErrCount`,
   `AvgErrAtMost`, `HeurIoSubexpDerandBPP`):**
   - Models finite samplable input distributions `D : SamplableDist r n` mapping `r` uniform
     coins to `n`-bit inputs, circuit-implemented samplers (`CircuitSampler`), and polynomial
     samplable families (`UniformSamplerFamily`, `IsPolySamplable`).
   - Defines exact finite-counting average-case error `avgErrCount D f g` and its rational-free
     threshold predicates `AvgErrAtMost` (`≤ 1 / invEps`) and `AvgErrExceeds` (`> 1 / invEps`),
     with symmetry, triangle inequality, monotonicity, and worst-case implication.
   - Defines `HeurIoSubexpDerandBPP` and proves `ioSubexpDerandomizes_implies_heurIoSubexp`:
     worst-case infinitely-often subexponential derandomization from
     `PNP.BFNWSubexpDerandomizationCore` implies average-case derandomization over every
     samplable distribution.

2. **Failing-Simulation-to-Distinguisher Extraction and Reverse Markov (`derandBPP_error_implies_distinguish`,
   `bpp_avgErr_yields_distinguisher_density`, `markov_distinguisher_half_density`):**
   - Proves that on every input `x` where `derandBPP n d m G C x ≠ L x`, fixing the prefix `x`
     in the `BPP` circuit `C` produces an `m`-input circuit `fixPrefixB2Circuit n m C x` of
     size `≤ C.size` distinguishing `G(U_d)` from `U_m` with advantage `≥ 1/6`.
   - Proves the exact finite reverse-Markov density theorem: whenever the average distinguishing
     advantage over `x ~ D` is `≥ 1 / invEps`, at least a `1 / (2 * invEps)` fraction of sampler
     coins `w` yield a distinguisher with advantage `≥ 1 / (2 * invEps)`.
   - Combines both to show that failing average-case `BPP` simulation (`> 1 / invEps` error over
     `D`) yields a `> 1 / invEps` density of `1/6`-distinguishers `T_x` (and average advantage
     `≥ 1 / (6 * invEps)`).

3. **Uniformized Probabilistic NW Next-Bit Predictor Learning (`nw_uniform_random_coins_predictor_density`,
   `iw01_uniform_nw_predictor_learning`, `prob_fail_trials_pow`):**
   - Upgrades the non-uniform existence proof of `HardnessVsRandomnessNW` to an exact quantitative
     density bound over uniformly random learning coins `(w, r₀, z₀)`: scanning the `2m` pairs
     `(i, flip) ∈ Fin m × Bool`, a random coin triple `(w, r₀, z₀)` yields a well-formed `ℓ`-input
     `B2Circuit` of size `≤ C.size + 3 * m * 2 ^ a` approximating `f` on `≥ 1/2 + 1 / (12 * m)`
     of `{0,1}^ℓ` with probability at least `1 / (6 * m * invEps)`.
   - Proves exact oracle-substitution congruence (`nw_reconstruction_circuit_oracle_congr`) so
     oracle queries to `f` can be answered by any exact circuit `oracle` (such as a downward
     self-reduction from level `k - 1`).
   - Proves exact independent-trial amplification (`prob_fail_trials_pow` and
     `prob_fail_trials_exp_decay`): `s * invP` independent trials reduce failure probability
     from `≤ 1 - 1 / invP` to `≤ 2 ^ (-s)`.

**Scope.** All counting, sampler, distinguisher, and predictor-learning bounds are proved over
finite Boolean circuits (`B2Circuit`) with explicit counting parameters. Uniform Turing-machine
time-complexity bounds are recorded separately in downstream modules.
-/

namespace PNP.IW01UniformAvgCaseDerandCore

open PNP.HardnessVsRandomnessNW
open PNP.BFNWSubexpDerandomizationCore
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)

/-! ## Section 1: Finite List-Counting Helpers -/

section ListHelpers

private theorem allFinVecs_ne_nil' (n : Nat) : allFinVecs n ≠ [] := by
  intro hnil
  have h := congrArg List.length hnil
  rw [allFinVecs_length, List.length_nil] at h
  have := Nat.one_le_two_pow (n := n)
  omega

private theorem list_sum_const' {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega

private theorem list_sum_add' {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem list_sum_mul_left' {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_filter_bool' {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun x => if p x then (1 : Nat) else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x <;> simp [Nat.add_comm]

private theorem list_sum_ite_const' {α : Type} (xs : List α) (p : α → Bool) (c : Nat) :
    (xs.map fun x => if p x then c else 0).sum = (xs.filter p).length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x with
      | true => simp [Nat.add_mul, Nat.add_comm]
      | false => simp

private theorem list_sum_le_sum' {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_sum_split_filter' {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    (xs.map f).sum = ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p x with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega

private theorem list_filter_not_length' {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter (fun x => !p x)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega

private theorem list_filter_mono' {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have htail := ih fun y hy hp => h y (List.mem_cons_of_mem x hy) hp
      simp only [List.filter_cons]
      cases hp : p x with
      | true =>
          have hq := h x List.mem_cons_self hp
          simp only [hq, ↓reduceIte, List.length_cons]
          omega
      | false =>
          cases q x with
          | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact htail

private theorem list_filter_or_le' {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter (fun x => p x || q x)).length ≤
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases p x <;> cases q x <;>
        simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        omega

private theorem swap_double_sum' {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sum_add']

private theorem flatMap_filter_length' {α β : Type} (xs : List α) (ys : List β)
    (P : α × β → Bool) :
    ((xs.flatMap fun x => ys.map fun y => (x, y)).filter P).length =
      (xs.map fun x => (ys.filter (fun y => P (x, y))).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]
      apply congrArg (· + _)
      rw [List.filter_map, List.length_map]
      rfl

private theorem flatMap_length' {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap fun x => ys.map fun y => (x, y)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        ih, Nat.succ_mul]
      omega

private theorem bernoulli_nat_pow (u : Nat) :
    ∀ k : Nat, 1 ≤ k → u ^ k + k * u ^ (k - 1) ≤ (u + 1) ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := bernoulli_nat_pow u (k + 1) (by omega)
      have hmul : (u + 1) * (u ^ (k + 1) + (k + 1) * u ^ k) ≤ (u + 1) * (u + 1) ^ (k + 1) :=
        Nat.mul_le_mul_left (u + 1) ih
      have hpow : (u + 1) ^ (k + 2) = (u + 1) * (u + 1) ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpowu : u ^ (k + 2) = u * u ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpowu1 : u ^ (k + 1) = u * u ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hexp : u ^ (k + 2) + (k + 2) * u ^ (k + 1) ≤
          (u + 1) * (u ^ (k + 1) + (k + 1) * u ^ k) := by
        rw [hpowu]
        calc u * u ^ (k + 1) + (k + 2) * u ^ (k + 1)
            = (u + 1) * u ^ (k + 1) + (k + 1) * u ^ (k + 1) := by ring
          _ = (u + 1) * u ^ (k + 1) + u * ((k + 1) * u ^ k) := by rw [hpowu1]; ring
          _ ≤ (u + 1) * u ^ (k + 1) + (u + 1) * ((k + 1) * u ^ k) := by
                exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ u)) _
          _ = (u + 1) * (u ^ (k + 1) + (k + 1) * u ^ k) := by ring
      exact Nat.le_trans hexp hmul

/-- Elementary rational-free exponential decay inequality: for every `invP ≥ 1`,
`2 * (invP - 1) ^ invP ≤ invP ^ invP`. -/
theorem two_mul_pred_pow_le (invP : Nat) (hP : 1 ≤ invP) :
    2 * (invP - 1) ^ invP ≤ invP ^ invP := by
  cases invP with
  | zero => omega
  | succ u =>
      simp only [Nat.add_sub_cancel]
      cases u with
      | zero => simp
      | succ v =>
          have h1 := bernoulli_nat_pow (v + 1) (v + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h1
          have h2 : (v + 1) * (v + 1) ^ v = (v + 1) ^ (v + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have h3 : 2 * (v + 1) ^ (v + 1) ≤ (v + 2) ^ (v + 1) := by
            rw [h2] at h1
            have hadd : (v + 1) ^ (v + 1) + (v + 1) ^ (v + 1) = 2 * (v + 1) ^ (v + 1) := by ring
            have hstep : (v + 1 + 1) ^ (v + 1) = (v + 2) ^ (v + 1) := rfl
            omega
          have h4 := Nat.mul_le_mul_left (v + 2) h3
          have hpow : (v + 2) ^ (v + 2) = (v + 2) * (v + 2) ^ (v + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have hpow1 : (v + 1) ^ (v + 2) = (v + 1) * (v + 1) ^ (v + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, hpow1]
          have hle : 2 * ((v + 1) * (v + 1) ^ (v + 1)) ≤ (v + 2) * (2 * (v + 1) ^ (v + 1)) := by
            have : 2 * ((v + 1) * (v + 1) ^ (v + 1)) = (v + 1) * (2 * (v + 1) ^ (v + 1)) := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ (Nat.le_succ (v + 1))
          exact Nat.le_trans hle h4

end ListHelpers

/-! ## Section 2: Samplable Distributions and Average-Case Error -/

section SamplableDistributions

/-- A finite samplable distribution `D` over `{0,1}^n` using `r` uniform random coins:
samples `D.sample w` for uniform `w : Fin r → Bool`. -/
structure SamplableDist (r n : Nat) where
  sample : (Fin r → Bool) → (Fin n → Bool)

/-- The canonical uniform distribution on `{0,1}^n` using `n` coins. -/
def uniformDist (n : Nat) : SamplableDist n n :=
  ⟨id⟩

/-- A `B2Circuit`-implemented sampler generating `n`-bit inputs from `r` uniform random coins. -/
structure CircuitSampler (r n : Nat) where
  bits : Fin n → B2Circuit
  wf : ∀ i : Fin n, (bits i).WellFormed
  vc : ∀ i : Fin n, (bits i).varCount = r

/-- The samplable distribution induced by a `CircuitSampler`. -/
def CircuitSampler.toDist {r n : Nat} (S : CircuitSampler r n) : SamplableDist r n :=
  ⟨fun w i => evalB2Fin (S.bits i) w⟩

/-- Total gate count across all `n` output bit circuits of a `CircuitSampler`. -/
def CircuitSampler.totalSize {r n : Nat} (S : CircuitSampler r n) : Nat :=
  ((List.finRange n).map fun i => (S.bits i).size).sum

/-- Polynomial upper bound predicate `f n ≤ c * (n + 1) ^ d` for all `n`. -/
def IsPolyBounded (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ d

/-- An ensemble of samplable distributions indexed by input length `n`, recording both
coin complexity `coins n` and sampler circuit size `sizeBound n`. -/
structure UniformSamplerFamily where
  coins : Nat → Nat
  dist : (n : Nat) → SamplableDist (coins n) n
  sizeBound : Nat → Nat

/-- A sampler family is efficiently (polynomially) samplable when both its coin count and
circuit size bound are polynomially bounded in `n`. -/
def IsPolySamplable (F : UniformSamplerFamily) : Prop :=
  IsPolyBounded F.coins ∧ IsPolyBounded F.sizeBound

/-- Exact number of sampler coins `w ∈ {0,1}^r` on which `f (D.sample w) ≠ g (D.sample w)`. -/
def avgErrCount {r n : Nat} (D : SamplableDist r n)
    (f g : (Fin n → Bool) → Bool) : Nat :=
  ((allFinVecs r).filter (fun w => f (D.sample w) != g (D.sample w))).length

/-- Rational-free average-case error upper bound:
`Pr_{w ~ U_r}[f (D.sample w) ≠ g (D.sample w)] ≤ 1 / invEps`, expressed as
`invEps * avgErrCount D f g ≤ 2 ^ r`. -/
def AvgErrAtMost {r n : Nat} (D : SamplableDist r n)
    (f g : (Fin n → Bool) → Bool) (invEps : Nat) : Prop :=
  invEps * avgErrCount D f g ≤ 2 ^ r

/-- Rational-free average-case error exceedance:
`Pr_{w ~ U_r}[f (D.sample w) ≠ g (D.sample w)] > 1 / invEps`, expressed as
`2 ^ r < invEps * avgErrCount D f g`. -/
def AvgErrExceeds {r n : Nat} (D : SamplableDist r n)
    (f g : (Fin n → Bool) → Bool) (invEps : Nat) : Prop :=
  2 ^ r < invEps * avgErrCount D f g

/-- `AvgErrExceeds` is the exact negation of `AvgErrAtMost`. -/
theorem avgErrExceeds_iff_not_atMost {r n : Nat} (D : SamplableDist r n)
    (f g : (Fin n → Bool) → Bool) (invEps : Nat) :
    AvgErrExceeds D f g invEps ↔ ¬ AvgErrAtMost D f g invEps := by
  simp only [AvgErrExceeds, AvgErrAtMost, Nat.not_le]

/-- `avgErrCount D f g` is always bounded above by `2 ^ r`. -/
theorem avgErrCount_le {r n : Nat} (D : SamplableDist r n)
    (f g : (Fin n → Bool) → Bool) :
    avgErrCount D f g ≤ 2 ^ r := by
  calc avgErrCount D f g ≤ (allFinVecs r).length := List.length_filter_le _ _
    _ = 2 ^ r := allFinVecs_length r

/-- Symmetry of average-case error count. -/
theorem avgErrCount_symm {r n : Nat} (D : SamplableDist r n)
    (f g : (Fin n → Bool) → Bool) :
    avgErrCount D f g = avgErrCount D g f := by
  unfold avgErrCount
  apply congrArg List.length
  apply List.filter_congr
  intro w _
  cases f (D.sample w) <;> cases g (D.sample w) <;> rfl

/-- Triangle inequality for average-case error count over any samplable distribution `D`. -/
theorem avgErrCount_triangle {r n : Nat} (D : SamplableDist r n)
    (f g h : (Fin n → Bool) → Bool) :
    avgErrCount D f h ≤ avgErrCount D f g + avgErrCount D g h := by
  unfold avgErrCount
  refine Nat.le_trans ?_ (list_filter_or_le' (allFinVecs r)
    (fun w => f (D.sample w) != g (D.sample w))
    (fun w => g (D.sample w) != h (D.sample w)))
  refine list_filter_mono' (allFinVecs r) fun w _ hne => ?_
  cases hf : f (D.sample w) <;> cases hg : g (D.sample w) <;> cases hh : h (D.sample w) <;>
    simp_all

/-- Pointwise equality implies zero average-case error over every distribution `D`. -/
theorem avgErrCount_eq_zero_of_eq {r n : Nat} (D : SamplableDist r n)
    {f g : (Fin n → Bool) → Bool} (heq : ∀ x, f x = g x) :
    avgErrCount D f g = 0 := by
  unfold avgErrCount
  have hnil : (allFinVecs r).filter (fun w => f (D.sample w) != g (D.sample w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w _
    simp [heq (D.sample w)]
  rw [hnil, List.length_nil]

/-- Worst-case correctness implies `AvgErrAtMost` for every distribution `D` and every
inverse-error threshold `invEps`. -/
theorem avgErrAtMost_of_worst_case {r n : Nat} (D : SamplableDist r n)
    {f g : (Fin n → Bool) → Bool} (heq : ∀ x, f x = g x) (invEps : Nat) :
    AvgErrAtMost D f g invEps := by
  unfold AvgErrAtMost
  rw [avgErrCount_eq_zero_of_eq D heq, Nat.mul_zero]
  exact Nat.zero_le _

/-- Monotonicity of `AvgErrAtMost` in the inverse-error threshold. -/
theorem avgErrAtMost_mono {r n : Nat} {D : SamplableDist r n}
    {f g : (Fin n → Bool) → Bool} {invEps invEps' : Nat}
    (hle : invEps' ≤ invEps) (h : AvgErrAtMost D f g invEps) :
    AvgErrAtMost D f g invEps' :=
  Nat.le_trans (Nat.mul_le_mul_right _ hle) h

/-- Average-case deterministic simulation of a randomized `BPP` circuit `C` for `L` over
distribution `D` using generator `G` with error at most `1 / invEps`. -/
def AvgCaseSimBPPAt (n r d m : Nat) (D : SamplableDist r n)
    (G : (Fin d → Bool) → (Fin m → Bool)) (C : B2Circuit)
    (L : (Fin n → Bool) → Bool) (invEps : Nat) : Prop :=
  AvgErrAtMost D (derandBPP n d m G C) L invEps

/-- Infinitely-often subexponential average-case derandomization (`Heur-i.o.-DTIME(2^{m^{1/k}})`):
for infinitely many block lengths `q^{2k}`, a single seed-length `q^2` generator simulates every
size-`sz(q^{2k})` total `BPP` circuit on every samplable distribution `D` to within error
`1 / invEps`. -/
def HeurIoSubexpDerandBPP (k : Nat) (sz : Nat → Nat) : Prop :=
  ∀ q₀ : Nat, ∃ q : Nat, q₀ ≤ q ∧ (q ^ 2) ^ k = q ^ (2 * k) ∧
    ∀ m : Nat, 1 ≤ m → m ≤ q ^ (2 * k) →
      ∃ G : (Fin (q ^ 2) → Bool) → (Fin m → Bool),
        ∀ (n r invEps : Nat) (D : SamplableDist r n) (C : B2Circuit)
          (L : (Fin n → Bool) → Bool),
          C.size ≤ sz (q ^ (2 * k)) →
          IsPromiseBPPCircuit n m C (fun _ => True) L →
          AvgCaseSimBPPAt n r (q ^ 2) m D G C L invEps

/-- **Worst-case implies average-case derandomization (`ioSubexpDerandomizes_implies_heurIoSubexp`):**
Infinitely-often worst-case subexponential derandomization from
`PNP.BFNWSubexpDerandomizationCore` immediately implies `HeurIoSubexpDerandBPP` over every
samplable distribution `D` and every inverse-error threshold `invEps`. -/
theorem ioSubexpDerandomizes_implies_heurIoSubexp {k : Nat} {sz : Nat → Nat}
    (hWorst : IoSubexpDerandomizes k sz) :
    HeurIoSubexpDerandBPP k sz := by
  intro q₀
  obtain ⟨q, hq₀, hpow, hG⟩ := hWorst q₀
  refine ⟨q, hq₀, hpow, fun m hm1 hm => ?_⟩
  obtain ⟨G, hGspec⟩ := hG m hm1 hm
  refine ⟨G, fun n r invEps D C L hCsz hBPP => ?_⟩
  exact avgErrAtMost_of_worst_case D (fun x => hGspec n C (fun _ => True) L hCsz hBPP x trivial) invEps

end SamplableDistributions

/-! ## Section 3: Failing Simulation to Distinguisher Extraction and Reverse Markov -/

section DistinguisherExtraction

/-- Upper bound `distinguishGap d m G D ≤ 2 ^ d * 2 ^ m`. -/
theorem distinguishGap_le (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) :
    distinguishGap d m G D ≤ 2 ^ d * 2 ^ m := by
  have hg : genAcceptCount d m G D ≤ 2 ^ d := by
    calc genAcceptCount d m G D ≤ (allFinVecs d).length := List.length_filter_le _ _
      _ = 2 ^ d := allFinVecs_length d
  have hu : acceptCount m D ≤ 2 ^ m := by
    calc acceptCount m D ≤ (allFinVecs m).length := List.length_filter_le _ _
      _ = 2 ^ m := allFinVecs_length m
  have hgm : genAcceptCount d m G D * 2 ^ m ≤ 2 ^ d * 2 ^ m :=
    Nat.mul_le_mul_right (2 ^ m) hg
  have hud : acceptCount m D * 2 ^ d ≤ 2 ^ d * 2 ^ m := by
    rw [Nat.mul_comm (2 ^ d)]
    exact Nat.mul_le_mul_right (2 ^ d) hu
  unfold distinguishGap
  dsimp only
  split_ifs <;> omega

/-- Pointwise soundness of `derandBPP`: if `fixPrefixB2Circuit n m C x` fails to distinguish
`G(U_d)` from `U_m` with advantage `≥ 1/6`, then `derandBPP n d m G C x = L x`. -/
theorem derandBPP_eq_of_not_distinguish {n d m : Nat}
    {G : (Fin d → Bool) → (Fin m → Bool)} {C : B2Circuit}
    {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C prom L) {x : Fin n → Bool} (hx : prom x)
    (hNoDist : ¬ DistinguishesWithInvAdv d m G (evalB2Fin (fixPrefixB2Circuit n m C x)) 6) :
    derandBPP n d m G C x = L x := by
  obtain ⟨hCwf, hCvc, hgap⟩ := hBPP
  obtain ⟨_, _, _, hCx_ev⟩ := fixPrefixB2Circuit_spec hCwf hCvc x
  have hlt_gap : 6 * distinguishGap d m G (fun r => evalB2Fin C (appendFinVec x r)) <
      2 ^ d * 2 ^ m := by
    have hfun : evalB2Fin (fixPrefixB2Circuit n m C x) =
        fun r => evalB2Fin C (appendFinVec x r) := funext hCx_ev
    rw [hfun] at hNoDist
    dsimp only [DistinguishesWithInvAdv] at hNoDist
    omega
  let u := acceptCount m (fun r => evalB2Fin C (appendFinVec x r))
  let g := genAcceptCount d m G (fun r => evalB2Fin C (appendFinVec x r))
  have hdiff : (u * 2 ^ d ≤ g * 2 ^ m → 6 * (g * 2 ^ m - u * 2 ^ d) < 2 ^ d * 2 ^ m) ∧
      (¬ u * 2 ^ d ≤ g * 2 ^ m → 6 * (u * 2 ^ d - g * 2 ^ m) < 2 ^ d * 2 ^ m) := by
    dsimp only [distinguishGap] at hlt_gap
    constructor <;> intro h <;> simpa [u, g, h] using hlt_gap
  dsimp only [derandBPP]
  cases hLx : L x with
  | true =>
      have hu : 2 * 2 ^ m ≤ 3 * u := (hgap x hx).1 hLx
      have h1 := Nat.mul_le_mul_right (2 ^ d) hu
      rw [Nat.mul_assoc 2, Nat.mul_comm (2 ^ m) (2 ^ d), Nat.mul_assoc 3] at h1
      have hg : 2 ^ d * 2 ^ m < 2 * g * 2 ^ m := by
        have h2g : 2 * g * 2 ^ m = 2 * (g * 2 ^ m) := Nat.mul_assoc 2 g _
        by_cases hle : u * 2 ^ d ≤ g * 2 ^ m
        · omega
        · have := hdiff.2 hle; omega
      exact decide_eq_true (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hg))
  | false =>
      have hu : 3 * u ≤ 2 ^ m := (hgap x hx).2 hLx
      have h1 := Nat.mul_le_mul_right (2 ^ d) hu
      rw [Nat.mul_assoc 3, Nat.mul_comm (2 ^ m) (2 ^ d)] at h1
      have hg : 2 * g * 2 ^ m < 2 ^ d * 2 ^ m := by
        have h2g : 2 * g * 2 ^ m = 2 * (g * 2 ^ m) := Nat.mul_assoc 2 g _
        by_cases hle : u * 2 ^ d ≤ g * 2 ^ m
        · have := hdiff.1 hle; omega
        · omega
      exact decide_eq_false (by have := Nat.lt_of_mul_lt_mul_right hg; omega)

/-- **Pointwise Error-to-Distinguisher Lemma (`derandBPP_error_implies_distinguish`):**
Whenever `derandBPP n d m G C x ≠ L x` for a promise-`BPP` circuit `C`, the fixed-input circuit
`T_x := fixPrefixB2Circuit n m C x` distinguishes `G(U_d)` from `U_m` with advantage at least
`1/6`. -/
theorem derandBPP_error_implies_distinguish {n d m : Nat}
    {G : (Fin d → Bool) → (Fin m → Bool)} {C : B2Circuit}
    {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C prom L) {x : Fin n → Bool} (hx : prom x)
    (herr : derandBPP n d m G C x ≠ L x) :
    DistinguishesWithInvAdv d m G (evalB2Fin (fixPrefixB2Circuit n m C x)) 6 := by
  by_contra hNoDist
  exact herr (derandBPP_eq_of_not_distinguish hBPP hx hNoDist)

/-- Decidable Boolean check for `DistinguishesWithInvAdv`. -/
def isDistinguisherBool (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (T : (Fin m → Bool) → Bool) (invEps : Nat) : Bool :=
  decide (2 ^ d * 2 ^ m ≤ invEps * distinguishGap d m G T)

/-- `isDistinguisherBool = true` iff `DistinguishesWithInvAdv` holds. -/
theorem isDistinguisherBool_eq_true_iff (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (T : (Fin m → Bool) → Bool) (invEps : Nat) :
    isDistinguisherBool d m G T invEps = true ↔ DistinguishesWithInvAdv d m G T invEps := by
  simp [isDistinguisherBool, DistinguishesWithInvAdv]

/-- **Failing Average-Case `BPP` Simulation Yields a Dense Distinguisher Family
(`bpp_avgErr_yields_distinguisher_density`):**
If `derandBPP n d m G C` errs on more than a `1 / invEps` fraction of inputs `x ~ D`, then
more than a `1 / invEps` fraction of sampler coins `w ∈ {0,1}^r` yield a well-formed `m`-input
circuit `T_w := fixPrefixB2Circuit n m C (D.sample w)` of size `≤ C.size` that distinguishes
`G(U_d)` from `U_m` with advantage `≥ 1/6`. -/
theorem bpp_avgErr_yields_distinguisher_density {n r d m invEps : Nat}
    {D : SamplableDist r n} {G : (Fin d → Bool) → (Fin m → Bool)}
    {C : B2Circuit} {L : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C (fun _ => True) L)
    (hFail : AvgErrExceeds D (derandBPP n d m G C) L invEps) :
    2 ^ r < invEps *
      ((allFinVecs r).filter (fun w =>
        isDistinguisherBool d m G (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w))) 6)).length ∧
    ∀ w : Fin r → Bool,
      let Tw := fixPrefixB2Circuit n m C (D.sample w)
      Tw.WellFormed ∧ Tw.varCount = m ∧ Tw.size ≤ C.size := by
  refine ⟨?_, fun w => ?_⟩
  · have hmono : avgErrCount D (derandBPP n d m G C) L ≤
        ((allFinVecs r).filter (fun w =>
          isDistinguisherBool d m G
            (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w))) 6)).length := by
      refine list_filter_mono' (allFinVecs r) fun w _ hne => ?_
      rw [isDistinguisherBool_eq_true_iff]
      have herr : derandBPP n d m G C (D.sample w) ≠ L (D.sample w) := by
        intro heq
        simp [heq] at hne
      exact derandBPP_error_implies_distinguish hBPP trivial herr
    exact Nat.lt_of_lt_of_le hFail (Nat.mul_le_mul_left invEps hmono)
  · obtain ⟨h1, h2, h3, _⟩ := fixPrefixB2Circuit_spec hBPP.1 hBPP.2.1 (D.sample w)
    exact ⟨h1, h2, h3⟩

/-- **Exact Finite Reverse-Markov Distinguisher Density (`markov_distinguisher_half_density`):**
If a family of tests `T_x` achieves average distinguishing advantage `≥ 1 / invEps` over `x ~ D`
(i.e. `2 ^ r * (2 ^ d * 2 ^ m) ≤ invEps * ∑_{w} distinguishGap d m G (T (D.sample w))`),
then at least a `1 / (2 * invEps)` fraction of sampler coins `w ∈ {0,1}^r` satisfy
`DistinguishesWithInvAdv d m G (T (D.sample w)) (2 * invEps)` (advantage `≥ 1 / (2 * invEps)`). -/
theorem markov_distinguisher_half_density {n r d m invEps : Nat}
    (D : SamplableDist r n) (G : (Fin d → Bool) → (Fin m → Bool))
    (T : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (hAvg : 2 ^ r * (2 ^ d * 2 ^ m) ≤
      invEps * ((allFinVecs r).map fun w => distinguishGap d m G (T (D.sample w))).sum) :
    2 ^ r ≤ (2 * invEps) *
      ((allFinVecs r).filter (fun w =>
        isDistinguisherBool d m G (T (D.sample w)) (2 * invEps))).length := by
  let M := 2 ^ d * 2 ^ m
  let p : (Fin r → Bool) → Bool :=
    fun w => isDistinguisherBool d m G (T (D.sample w)) (2 * invEps)
  let g : (Fin r → Bool) → Nat := fun w => distinguishGap d m G (T (D.sample w))
  have hMpos : 0 < M := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos m)
  have hsplit := list_sum_split_filter' (allFinVecs r) p (fun w => 2 * invEps * g w)
  have hmul : ((allFinVecs r).map (fun w => 2 * invEps * g w)).sum =
      2 * invEps * ((allFinVecs r).map g).sum :=
    list_sum_mul_left' (2 * invEps) (allFinVecs r) g
  have hgood_ub : (((allFinVecs r).filter p).map (fun w => 2 * invEps * g w)).sum ≤
      ((allFinVecs r).filter p).length * (2 * invEps * M) := by
    calc (((allFinVecs r).filter p).map (fun w => 2 * invEps * g w)).sum
        ≤ (((allFinVecs r).filter p).map (fun _ => 2 * invEps * M)).sum :=
          list_sum_le_sum' _ fun w _ => Nat.mul_le_mul_left _ (distinguishGap_le d m G _)
      _ = ((allFinVecs r).filter p).length * (2 * invEps * M) := list_sum_const' _ _
  have hbad_ub : (((allFinVecs r).filter (fun w => !p w)).map (fun w => 2 * invEps * g w)).sum ≤
      ((allFinVecs r).filter (fun w => !p w)).length * M := by
    calc (((allFinVecs r).filter (fun w => !p w)).map (fun w => 2 * invEps * g w)).sum
        ≤ (((allFinVecs r).filter (fun w => !p w)).map (fun _ => M)).sum := by
          refine list_sum_le_sum' _ fun w hw => ?_
          have hnot : p w = false := by
            have := (List.mem_filter.mp hw).2
            cases hp : p w <;> simp_all
          have hlt : ¬ (M ≤ 2 * invEps * g w) := by
            intro hle
            have : p w = true := by
              dsimp only [p, isDistinguisherBool]
              exact decide_eq_true hle
            rw [this] at hnot
            cases hnot
          exact Nat.le_of_lt (Nat.lt_of_not_ge hlt)
      _ = ((allFinVecs r).filter (fun w => !p w)).length * M := list_sum_const' _ _
  have hbad_le : ((allFinVecs r).filter (fun w => !p w)).length ≤ 2 ^ r := by
    calc ((allFinVecs r).filter (fun w => !p w)).length ≤ (allFinVecs r).length :=
          List.length_filter_le _ _
      _ = 2 ^ r := allFinVecs_length r
  have hbad_ub' : (((allFinVecs r).filter (fun w => !p w)).map (fun w => 2 * invEps * g w)).sum ≤
      2 ^ r * M := Nat.le_trans hbad_ub (Nat.mul_le_mul_right M hbad_le)
  have hlhs : 2 * (2 ^ r * M) ≤ 2 * invEps * ((allFinVecs r).map g).sum := by
    calc 2 * (2 ^ r * M) ≤ 2 * (invEps * ((allFinVecs r).map g).sum) := Nat.mul_le_mul_left 2 hAvg
      _ = 2 * invEps * ((allFinVecs r).map g).sum := by ring
  have hcomb : 2 * (2 ^ r * M) ≤ ((allFinVecs r).filter p).length * (2 * invEps * M) + 2 ^ r * M := by
    calc 2 * (2 ^ r * M) ≤ 2 * invEps * ((allFinVecs r).map g).sum := hlhs
      _ = ((allFinVecs r).map (fun w => 2 * invEps * g w)).sum := hmul.symm
      _ = (((allFinVecs r).filter p).map (fun w => 2 * invEps * g w)).sum +
          (((allFinVecs r).filter (fun w => !p w)).map (fun w => 2 * invEps * g w)).sum := hsplit
      _ ≤ ((allFinVecs r).filter p).length * (2 * invEps * M) + 2 ^ r * M :=
          Nat.add_le_add hgood_ub hbad_ub'
  have hsub : 2 ^ r * M ≤ ((2 * invEps) * ((allFinVecs r).filter p).length) * M := by
    have hrearr : ((allFinVecs r).filter p).length * (2 * invEps * M) =
        ((2 * invEps) * ((allFinVecs r).filter p).length) * M := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hsub hMpos

/-- Failing average-case `BPP` simulation (`> 1 / invEps` error over `D`) implies average
distinguishing advantage at least `1 / (6 * invEps)` over `x ~ D`. -/
theorem bpp_avgErr_implies_avg_distinguishGap {n r d m invEps : Nat}
    {D : SamplableDist r n} {G : (Fin d → Bool) → (Fin m → Bool)}
    {C : B2Circuit} {L : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C (fun _ => True) L)
    (hFail : AvgErrExceeds D (derandBPP n d m G C) L invEps) :
    2 ^ r * (2 ^ d * 2 ^ m) ≤
      (6 * invEps) * ((allFinVecs r).map fun w =>
        distinguishGap d m G (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w)))).sum := by
  let p : (Fin r → Bool) → Bool := fun w =>
    isDistinguisherBool d m G (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w))) 6
  let g : (Fin r → Bool) → Nat := fun w =>
    distinguishGap d m G (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w)))
  have hdens := (bpp_avgErr_yields_distinguisher_density hBPP hFail).1
  have hpt : ∀ w ∈ allFinVecs r, (if p w then 2 ^ d * 2 ^ m else 0) ≤ 6 * g w := by
    intro w _
    cases hp : p w with
    | false => exact Nat.zero_le _
    | true =>
        simp only [↓reduceIte]
        exact (isDistinguisherBool_eq_true_iff d m G _ 6).mp hp
  have hsum_le := list_sum_le_sum' (allFinVecs r) hpt
  rw [list_sum_ite_const', list_sum_mul_left'] at hsum_le
  have h1 := Nat.mul_le_mul_right (2 ^ d * 2 ^ m) (Nat.le_of_lt hdens)
  have h2 := Nat.mul_le_mul_left invEps hsum_le
  have hassoc : invEps * (6 * ((allFinVecs r).map g).sum) =
      (6 * invEps) * ((allFinVecs r).map g).sum := by ring
  have hassoc2 : invEps * ((allFinVecs r).filter p).length * (2 ^ d * 2 ^ m) =
      invEps * (((allFinVecs r).filter p).length * (2 ^ d * 2 ^ m)) := by ring
  rw [hassoc2] at h1
  rw [hassoc] at h2
  exact Nat.le_trans h1 h2

end DistinguisherExtraction

/-! ## Section 4: Uniformized Probabilistic NW Next-Bit Predictor Learning -/

section UniformNWLearning

/-- Upper bound `agreeCount ℓ g f ≤ 2 ^ ℓ`. -/
theorem agreeCount_le (ℓ : Nat) (g f : (Fin ℓ → Bool) → Bool) :
    agreeCount ℓ g f ≤ 2 ^ ℓ := by
  calc agreeCount ℓ g f ≤ (allFinVecs ℓ).length := List.length_filter_le _ _
    _ = 2 ^ ℓ := allFinVecs_length ℓ

private theorem flipBit_involutive' {m : Nat} (i : Fin m) (r : Fin m → Bool) :
    flipBit (flipBit r i) i = r := by
  funext j
  dsimp only [flipBit]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem hybridCount_zero' (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) :
    hybridCount d m G D 0 = acceptCount m D * 2 ^ d := by
  unfold hybridCount acceptCount
  have hhyb : ∀ z, (fun r => D (hybridVec G 0 z r)) = D := fun z => by
    funext r
    have : hybridVec G 0 z r = r := by funext j; simp [hybridVec]
    rw [this]
  simp only [hhyb, list_sum_const', allFinVecs_length, Nat.mul_comm]

private theorem hybridCount_full' (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) :
    hybridCount d m G D m = genAcceptCount d m G D * 2 ^ m := by
  unfold hybridCount genAcceptCount
  have hstep : ∀ z : Fin d → Bool,
      ((allFinVecs m).filter (fun r => D (hybridVec G m z r))).length =
        if D (G z) then 2 ^ m else 0 := by
    intro z
    have hhyb : ∀ r, hybridVec G m z r = G z := fun r =>
      funext fun j => by simp [hybridVec, j.isLt]
    simp only [hhyb]
    cases D (G z) <;> simp [allFinVecs_length]
  simp only [hstep]
  exact list_sum_ite_const' (allFinVecs d) (fun z => D (G z)) (2 ^ m)

private theorem hybridCount_neg' (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) (k : Nat) :
    hybridCount d m G (fun y => !D y) k + hybridCount d m G D k = 2 ^ d * 2 ^ m := by
  unfold hybridCount
  rw [← list_sum_add']
  have hper : ∀ z : Fin d → Bool,
      ((allFinVecs m).filter (fun r => !D (hybridVec G k z r))).length +
      ((allFinVecs m).filter (fun r => D (hybridVec G k z r))).length = 2 ^ m := by
    intro z
    have h := list_filter_not_length' (allFinVecs m) (fun r => D (hybridVec G k z r))
    rw [allFinVecs_length] at h
    exact h
  have hmap : ((allFinVecs d).map fun z =>
      ((allFinVecs m).filter (fun r => !D (hybridVec G k z r))).length +
      ((allFinVecs m).filter (fun r => D (hybridVec G k z r))).length) =
      (allFinVecs d).map (fun _ => 2 ^ m) :=
    List.map_congr_left fun z _ => hper z
  rw [hmap, list_sum_const', allFinVecs_length]

private theorem hybridVec_succ_flipBit' {d m : Nat} (G : (Fin d → Bool) → (Fin m → Bool))
    (i : Fin m) (z : Fin d → Bool) (r : Fin m → Bool) :
    hybridVec G (i.val + 1) z (flipBit r i) = hybridVec G (i.val + 1) z r := by
  funext j
  dsimp only [hybridVec, flipBit]
  by_cases hlt : j.val < i.val + 1
  · simp [hlt]
  · have hne : j ≠ i := fun h => hlt (by rw [h]; exact Nat.lt_succ_self _)
    simp [hlt, hne]

private theorem yao_pointwise_pair_id' {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D' : (Fin m → Bool) → Bool)
    (i : Fin m) (z : Fin d → Bool) (r : Fin m → Bool) :
    let u0 := hybridVec G i.val z r
    let u1 := hybridVec G i.val z (flipBit r i)
    let v0 := hybridVec G (i.val + 1) z r
    let v1 := hybridVec G (i.val + 1) z (flipBit r i)
    let p0 := ((if D' u0 then r i else !(r i)) == G z i)
    let p1 := ((if D' u1 then (flipBit r i) i else !((flipBit r i) i)) == G z i)
    ((if p0 then (1 : Nat) else 0) + (if p1 then 1 else 0)) +
      ((if D' u0 then 1 else 0) + (if D' u1 then 1 else 0)) =
      1 + ((if D' v0 then 1 else 0) + (if D' v1 then 1 else 0)) := by
  dsimp only
  rw [hybridVec_succ_flipBit' G i z r, show flipBit r i i = !(r i) by simp [flipBit]]
  have hhyb_eq : ∀ r' : Fin m → Bool, r' i = G z i → (∀ j ≠ i, r' j = r j) →
      hybridVec G i.val z r' = hybridVec G (i.val + 1) z r := fun r' hi hne => by
    funext j; dsimp only [hybridVec]
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceIte, Nat.lt_succ_of_lt hlt]
    · by_cases heq : j.val = i.val
      · have hj : j = i := Fin.ext heq; subst hj
        simp only [hlt, ↓reduceIte, Nat.lt_succ_self, hi]
      · have hne' : j ≠ i := fun h => heq (congrArg Fin.val h)
        simp only [hlt, ↓reduceIte, show ¬ j.val < i.val + 1 by omega, hne j hne']
  by_cases hri : r i = G z i
  · rw [hhyb_eq r hri (fun _ _ => rfl), hri]
    cases D' (hybridVec G (i.val + 1) z r) <;>
      cases D' (hybridVec G i.val z (flipBit r i)) <;> cases G z i <;> rfl
  · have hri' : r i = !(G z i) := by
      cases hr : r i <;> cases hg : G z i <;> simp only [hr, hg] at hri <;>
        first | exact absurd True.intro hri | simp only [Bool.not_false, Bool.not_true]
    have hf_eq : flipBit r i i = G z i := by simp only [flipBit, ↓reduceIte, hri', Bool.not_not]
    rw [hhyb_eq (flipBit r i) hf_eq (fun j hne => by simp only [flipBit, hne, ↓reduceIte]), hri']
    cases D' (hybridVec G i.val z r) <;>
      cases D' (hybridVec G (i.val + 1) z r) <;> cases G z i <;> rfl

private theorem yao_step_count' {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool) (flip : Bool)
    (i : Fin m) :
    let D' : (Fin m → Bool) → Bool := fun y => xor (D y) flip
    let predTotal :=
      ((allFinVecs d).map fun z =>
        ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length).sum
    2 * predTotal + 2 * hybridCount d m G D' i.val =
      2 ^ d * 2 ^ m + 2 * hybridCount d m G D' (i.val + 1) := by
  intro D' predTotal
  have hper_z : ∀ z : Fin d → Bool,
      2 * ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length +
        2 * ((allFinVecs m).filter (fun r => D' (hybridVec G i.val z r))).length =
        2 ^ m + 2 * ((allFinVecs m).filter (fun r => D' (hybridVec G (i.val + 1) z r))).length := by
    intro z
    have hinv : ∀ p : (Fin m → Bool) → Bool,
        ((allFinVecs m).filter (fun r => p (flipBit r i))).length =
        ((allFinVecs m).filter p).length :=
      filter_length_involution (allFinVecs_nodup m) (mem_allFinVecs m)
        (fun r => flipBit r i) (flipBit_involutive' i)
    have hsum_eq :
        ((allFinVecs m).map fun r =>
          ((if nextBitPred D flip i r (G z) == G z i then (1 : Nat) else 0) +
           (if nextBitPred D flip i (flipBit r i) (G z) == G z i then 1 else 0)) +
          ((if D' (hybridVec G i.val z r) then 1 else 0) +
           (if D' (hybridVec G i.val z (flipBit r i)) then 1 else 0))).sum =
        ((allFinVecs m).map fun r =>
          1 + ((if D' (hybridVec G (i.val + 1) z r) then (1 : Nat) else 0) +
               (if D' (hybridVec G (i.val + 1) z (flipBit r i)) then 1 else 0))).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro r _
      exact yao_pointwise_pair_id' G D' i z r
    rw [list_sum_add', list_sum_add', list_sum_add',
      list_sum_filter_bool', list_sum_filter_bool', list_sum_filter_bool', list_sum_filter_bool',
      hinv (fun r => nextBitPred D flip i r (G z) == G z i),
      hinv (fun r => D' (hybridVec G i.val z r))] at hsum_eq
    rw [list_sum_add', list_sum_const', allFinVecs_length, Nat.mul_one,
      list_sum_add', list_sum_filter_bool', list_sum_filter_bool',
      hinv (fun r => D' (hybridVec G (i.val + 1) z r))] at hsum_eq
    omega
  have hsum_z :
      ((allFinVecs d).map fun z =>
        2 * ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length +
        2 * ((allFinVecs m).filter (fun r => D' (hybridVec G i.val z r))).length).sum =
      ((allFinVecs d).map fun z =>
        2 ^ m +
        2 * ((allFinVecs m).filter (fun r => D' (hybridVec G (i.val + 1) z r))).length).sum := by
    apply congrArg List.sum; exact List.map_congr_left fun z _ => hper_z z
  rw [list_sum_add', list_sum_mul_left', list_sum_mul_left', list_sum_add', list_sum_const',
    allFinVecs_length, list_sum_mul_left'] at hsum_z
  exact hsum_z

private theorem telescope_finRange' (m : Nat) (h : Nat → Int) :
    ((List.finRange m).map fun i => h (i.val + 1) - h i.val).sum = h m - h 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hmap : ((List.finRange k).map Fin.castSucc).map (fun i => h (i.val + 1) - h i.val) =
          (List.finRange k).map (fun i => h (i.val + 1) - h i.val) := by
        rw [List.map_map]; rfl
      rw [List.map_map] at hmap
      rw [List.map_map, hmap, ih]
      simp only [Fin.val_last]
      omega

/-- **Quantitative Yao Hybrid Sum Bound (`yao_expected_prediction_sum`):**
There exist a hybrid index `i : Fin m` and polarity `flip : Bool` such that the total next-bit
prediction accuracy summed over all pairs `(r₀, z) ∈ {0,1}^m × {0,1}^d` exceeds half by at
least `distinguishGap d m G D / m`. -/
theorem yao_expected_prediction_sum {d m : Nat} (hm : 1 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool) :
    ∃ (i : Fin m) (flip : Bool),
      m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D ≤
        2 * m *
          ((allFinVecs m).map fun r₀ =>
            ((allFinVecs d).filter (fun z => nextBitPred D flip i r₀ (G z) == G z i)).length).sum := by
  have hHm := hybridCount_full' d m G D
  have hH0 := hybridCount_zero' d m G D
  have hfin_ne : List.finRange m ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_finRange, List.length_nil] at this; omega
  have hex_step : ∃ (flip : Bool) (i : Fin m),
      (distinguishGap d m G D : Int) ≤
        (m : Int) * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
          (hybridCount d m G (fun y => xor (D y) flip) i.val : Int)) := by
    have havg : ∀ flip : Bool, ∃ i : Fin m,
        (hybridCount d m G (fun y => xor (D y) flip) m : Int) -
          (hybridCount d m G (fun y => xor (D y) flip) 0 : Int) ≤
        (m : Int) * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
          (hybridCount d m G (fun y => xor (D y) flip) i.val : Int)) := fun flip => by
      let hF : Nat → Int := fun k => (hybridCount d m G (fun y => xor (D y) flip) k : Int)
      obtain ⟨i, _, hi⟩ := exists_mem_int_mul_ge_sum (List.finRange m) hfin_ne
        (fun i => hF (i.val + 1) - hF i.val)
      rw [telescope_finRange' m hF, List.length_finRange] at hi
      exact ⟨i, hi⟩
    by_cases hug : acceptCount m D * 2 ^ d ≤ genAcceptCount d m G D * 2 ^ m
    · obtain ⟨i, hi⟩ := havg false
      have hD : (fun y => xor (D y) false) = D := funext fun y => Bool.xor_false (D y)
      refine ⟨false, i, ?_⟩
      dsimp only [distinguishGap]; simp only [hug, ↓reduceIte]
      rw [hD] at hi ⊢; rw [hHm, hH0] at hi; omega
    · obtain ⟨i, hi⟩ := havg true
      have hD : (fun y => xor (D y) true) = fun y => !D y := funext fun y => Bool.xor_true (D y)
      have hnm := hybridCount_neg' d m G D m; have hn0 := hybridCount_neg' d m G D 0
      refine ⟨true, i, ?_⟩
      dsimp only [distinguishGap]; simp only [hug, ↓reduceIte]
      rw [hD] at hi ⊢; rw [hHm] at hnm; rw [hH0] at hn0; omega
  obtain ⟨flip, i, hstep⟩ := hex_step
  have hy := yao_step_count' G D flip i
  dsimp only at hy
  let predTotal :=
    ((allFinVecs d).map fun z =>
      ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length).sum
  have hpred_swap : predTotal =
      ((allFinVecs m).map fun r =>
        ((allFinVecs d).filter (fun z => nextBitPred D flip i r (G z) == G z i)).length).sum := by
    dsimp only [predTotal]
    simp only [← list_sum_filter_bool']
    exact swap_double_sum' (allFinVecs d) (allFinVecs m)
      (fun z r => if nextBitPred D flip i r (G z) == G z i then 1 else 0)
  refine ⟨i, flip, ?_⟩
  rw [← hpred_swap]
  have hhy_int : (2 : Int) * (predTotal : Int) =
      (2 ^ d * 2 ^ m : Int) +
        2 * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
             (hybridCount d m G (fun y => xor (D y) flip) i.val : Int)) := by
    have : (2 * predTotal + 2 * hybridCount d m G (fun y => xor (D y) flip) i.val : Int) =
        (2 ^ d * 2 ^ m + 2 * hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) := by
      exact_mod_cast hy
    omega
  have h1m : (m : Int) * ((2 : Int) * (predTotal : Int)) =
      ((m * 2 ^ d * 2 ^ m : Nat) : Int) +
        2 * ((m : Int) * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
                          (hybridCount d m G (fun y => xor (D y) flip) i.val : Int))) := by
    rw [hhy_int, Int.mul_add, Int.mul_left_comm (m : Int) 2]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.mul_assoc]
  have hlhs : ((m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D : Nat) : Int) ≤
      (2 * m : Int) * (predTotal : Int) := by
    rw [Int.mul_comm (2 : Int) (m : Int), Int.mul_assoc, h1m, Nat.cast_add, Nat.cast_mul]; omega
  exact_mod_cast hlhs

private theorem swapSlice_count_eq' {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (Q : (Fin d → Bool) → Bool) :
    ((allFinVecs d).map fun z_out =>
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum =
    2 ^ ℓ * ((allFinVecs d).filter Q).length := by
  let pairs : List ((Fin d → Bool) × (Fin ℓ → Bool)) :=
    (allFinVecs d).flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    refine List.nodup_flatMap.mpr ⟨fun z _ =>
      (allFinVecs_nodup ℓ).map (fun x₁ x₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (allFinVecs_nodup d).pairwise_of_forall_ne ?_
    intro z₁ _ z₂ _ hne p hp₁ hp₂
    obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨x₂, _, h2⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj h2).1.symm
  have hpairs_mem : ∀ p : (Fin d → Bool) × (Fin ℓ → Bool), p ∈ pairs := by
    rintro ⟨z, x⟩
    exact List.mem_flatMap.mpr ⟨z, mem_allFinVecs d z, List.mem_map.mpr ⟨x, mem_allFinVecs ℓ x, rfl⟩⟩
  let σ : (Fin d → Bool) × (Fin ℓ → Bool) → (Fin d → Bool) × (Fin ℓ → Bool) :=
    fun p => (mergeSeed A p.1 p.2, restrictBit A p.1)
  have hσ_inv : ∀ p, σ (σ p) = p := by
    rintro ⟨z, x⟩
    dsimp only [σ]
    exact Prod.ext (mergeSeed_restrictBit_inv hA z x) (restrictBit_mergeSeed hA z x)
  have hinv := filter_length_involution hpairs_nodup hpairs_mem σ hσ_inv (fun p => Q p.1)
  have hlhs : (pairs.filter (fun p => Q (σ p).1)).length =
      ((allFinVecs d).map fun z_out =>
        ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum :=
    flatMap_filter_length' (allFinVecs d) (allFinVecs ℓ) (fun p => Q (mergeSeed A p.1 p.2))
  have hrhs : (pairs.filter (fun p => Q p.1)).length =
      2 ^ ℓ * ((allFinVecs d).filter Q).length := by
    rw [flatMap_filter_length' (allFinVecs d) (allFinVecs ℓ) (fun p => Q p.1)]
    have hstep : ∀ z : Fin d → Bool,
        ((allFinVecs ℓ).filter (fun _ => Q z)).length = if Q z then 2 ^ ℓ else 0 := fun z => by
      cases Q z <;> simp [allFinVecs_length]
    simp only [hstep]
    rw [list_sum_ite_const', Nat.mul_comm]
  rw [← hlhs, hinv, hrhs]

/-- Exact sum of `agreeCount` of `nw_reconstruction_circuit` over all outside-seed choices `z₀`. -/
theorem nw_slice_swap_agree_sum {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (flip : Bool) (i : Fin m) (r₀ : Fin m → Bool) :
    ((allFinVecs d).map fun z₀ =>
      agreeCount ℓ (evalB2Fin (nw_reconstruction_circuit S f D flip i r₀ z₀)) f).sum =
    2 ^ ℓ * ((allFinVecs d).filter (fun z =>
      nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length := by
  let Q : (Fin d → Bool) → Bool :=
    fun z => nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i
  have hmap : ((allFinVecs d).map fun z₀ =>
      agreeCount ℓ (evalB2Fin (nw_reconstruction_circuit S f D flip i r₀ z₀)) f) =
      ((allFinVecs d).map fun z₀ =>
        ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by
    apply List.map_congr_left
    intro z₀ _
    obtain ⟨_, _, _, hCeval⟩ := nw_reconstruction_circuit_spec hDes f hDwf hDvc flip i r₀ z₀
    dsimp only [agreeCount, Q]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    rw [hCeval x]
    dsimp only [nwGen]
    rw [restrictBit_mergeSeed (hDes.1 i) z₀ x]
  rw [hmap]
  exact swapSlice_count_eq' (hDes.1 i) Q

/-- Decidable check that a circuit `C` achieves agreement `≥ 1/2 + 1 / invBias` with `f`. -/
def isGoodApproxBool (ℓ invBias : Nat) (C : B2Circuit) (f : (Fin ℓ → Bool) → Bool) : Bool :=
  decide (invBias * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * invBias * agreeCount ℓ (evalB2Fin C) f)

/-- `isGoodApproxBool = true` iff the exact rational-free agreement inequality holds. -/
theorem isGoodApproxBool_eq_true_iff (ℓ invBias : Nat) (C : B2Circuit)
    (f : (Fin ℓ → Bool) → Bool) :
    isGoodApproxBool ℓ invBias C f = true ↔
      invBias * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * invBias * agreeCount ℓ (evalB2Fin C) f := by
  simp [isGoodApproxBool]

/-- **Oracle-Substitution Congruence (`nw_reconstruction_circuit_oracle_congr`):**
Replacing the truth-table function `f` by any pointwise-equal oracle `oracle` (such as a
downward self-reduction evaluated using a previously learned circuit `C_{k-1}`) produces
the exact same reconstruction circuit. -/
theorem nw_reconstruction_circuit_oracle_congr {m d ℓ : Nat}
    (S : Fin m → Finset (Fin d)) {f oracle : (Fin ℓ → Bool) → Bool}
    (hEq : ∀ x, oracle x = f x) (D : B2Circuit) (flip : Bool) (i : Fin m)
    (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    nw_reconstruction_circuit S oracle D flip i r₀ z₀ =
      nw_reconstruction_circuit S f D flip i r₀ z₀ := by
  have hfun : oracle = f := funext hEq
  rw [hfun]

private theorem reverse_markov_agree_density {α : Type} (xs : List α) (g : α → Nat)
    (L K : Nat) (hL : 0 < L)
    (hle : ∀ x ∈ xs, g x ≤ L)
    (havg : (K + 2) * L * xs.length ≤ 2 * K * (xs.map g).sum) :
    xs.length ≤ K * (xs.filter (fun x => decide ((2 * K) * L + 2 * L ≤ 2 * (2 * K) * g x))).length := by
  let p : α → Bool := fun x => decide ((2 * K) * L + 2 * L ≤ 2 * (2 * K) * g x)
  let N := xs.length
  let G := (xs.filter p).length
  let B := (xs.filter (fun x => !p x)).length
  have hGB : B + G = N := list_filter_not_length' xs p
  have hsplit := list_sum_split_filter' xs p (fun x => 4 * K * g x)
  have hmul : (xs.map (fun x => 4 * K * g x)).sum = 4 * K * (xs.map g).sum :=
    list_sum_mul_left' (4 * K) xs g
  have hgood_ub : ((xs.filter p).map (fun x => 4 * K * g x)).sum ≤ G * (4 * K * L) := by
    calc ((xs.filter p).map (fun x => 4 * K * g x)).sum
        ≤ ((xs.filter p).map (fun _ => 4 * K * L)).sum :=
          list_sum_le_sum' _ fun x hx => Nat.mul_le_mul_left _ (hle x (List.mem_filter.mp hx).1)
      _ = G * (4 * K * L) := list_sum_const' _ _
  have hbad_ub : ((xs.filter (fun x => !p x)).map (fun x => 4 * K * g x)).sum ≤
      B * ((2 * K + 2) * L) := by
    calc ((xs.filter (fun x => !p x)).map (fun x => 4 * K * g x)).sum
        ≤ ((xs.filter (fun x => !p x)).map (fun _ => (2 * K + 2) * L)).sum := by
          refine list_sum_le_sum' _ fun x hx => ?_
          have hpf : p x = false := by
            have := (List.mem_filter.mp hx).2
            cases hp : p x <;> simp_all
          have hlt : ¬ ((2 * K) * L + 2 * L ≤ 2 * (2 * K) * g x) := by
            intro hge
            have : p x = true := decide_eq_true hge
            rw [this] at hpf; cases hpf
          have h1 : 4 * K * g x = 2 * (2 * K) * g x := by ring
          have h2 : (2 * K + 2) * L = (2 * K) * L + 2 * L := by ring
          omega
      _ = B * ((2 * K + 2) * L) := list_sum_const' _ _
  have hlhs : (2 * K + 4) * L * N ≤ 4 * K * (xs.map g).sum := by
    have h2 := Nat.mul_le_mul_left 2 havg
    have hl : 2 * ((K + 2) * L * N) = (2 * K + 4) * L * N := by ring
    have hr : 2 * (2 * K * (xs.map g).sum) = 4 * K * (xs.map g).sum := by ring
    dsimp only [N] at hl ⊢
    rw [hl, hr] at h2
    exact h2
  have hcomb : (2 * K + 4) * L * N ≤ G * (4 * K * L) + B * ((2 * K + 2) * L) := by
    calc (2 * K + 4) * L * N ≤ 4 * K * (xs.map g).sum := hlhs
      _ = (xs.map (fun x => 4 * K * g x)).sum := hmul.symm
      _ = ((xs.filter p).map (fun x => 4 * K * g x)).sum +
          ((xs.filter (fun x => !p x)).map (fun x => 4 * K * g x)).sum := hsplit
      _ ≤ G * (4 * K * L) + B * ((2 * K + 2) * L) := Nat.add_le_add hgood_ub hbad_ub
  have hstep : G * (4 * K * L) + B * ((2 * K + 2) * L) ≤
      (2 * K + 2) * L * N + G * (2 * K * L) := by
    have hN : (2 * K + 2) * L * N = G * ((2 * K + 2) * L) + B * ((2 * K + 2) * L) := by
      rw [← hGB]; ring
    rw [hN]
    have hG : G * (4 * K * L) ≤ G * ((2 * K + 2) * L) + G * (2 * K * L) := by
      have : G * ((2 * K + 2) * L) + G * (2 * K * L) = G * (4 * K * L) + G * (2 * L) := by ring
      omega
    omega
  have hfin : 2 * L * N ≤ (K * G) * (2 * L) := by
    have h1 : (2 * K + 4) * L * N = (2 * K + 2) * L * N + 2 * L * N := by ring
    have h2 : G * (2 * K * L) = (K * G) * (2 * L) := by ring
    omega
  have h2L : 0 < 2 * L := by omega
  have hfin' : N * (2 * L) ≤ (K * G) * (2 * L) := by
    rw [Nat.mul_comm N (2 * L)]; exact hfin
  exact Nat.le_of_mul_le_mul_right hfin' h2L

/-- **Uniformized Probabilistic NW Predictor Density (`nw_uniform_random_coins_predictor_density`):**
If `D` distinguishes `nwGen S f (U_d)` from `U_m` with advantage `≥ 1 / invEps` (`m ≥ 1`), then
there exist `i : Fin m` and `flip : Bool` such that at least a `1 / (invEps * m)` fraction of
uniformly random coin pairs `(r₀, z₀) ∈ {0,1}^m × {0,1}^d` make
`nw_reconstruction_circuit S f D flip i r₀ z₀` achieve agreement `≥ 1/2 + 1 / (2 * invEps * m)`
with `f` (with size `≤ D.size + 3 * m * 2 ^ a`). -/
theorem nw_uniform_random_coins_predictor_density {m d ℓ a invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (hDist : DistinguishesWithInvAdv d m (nwGen S f) (evalB2Fin D) invEps) :
    ∃ (i : Fin m) (flip : Bool),
      let pairs := (allFinVecs m).flatMap fun r₀ => (allFinVecs d).map fun z₀ => (r₀, z₀)
      2 ^ m * 2 ^ d ≤ (invEps * m) *
        (pairs.filter fun p =>
          isGoodApproxBool ℓ (2 * invEps * m)
            (nw_reconstruction_circuit S f D flip i p.1 p.2) f).length := by
  obtain ⟨i, flip, hyao⟩ := yao_expected_prediction_sum hm (nwGen S f) (evalB2Fin D)
  refine ⟨i, flip, ?_⟩
  let pairs := (allFinVecs m).flatMap fun r₀ => (allFinVecs d).map fun z₀ => (r₀, z₀)
  let g : (Fin m → Bool) × (Fin d → Bool) → Nat := fun p =>
    agreeCount ℓ (evalB2Fin (nw_reconstruction_circuit S f D flip i p.1 p.2)) f
  have hplen : pairs.length = 2 ^ m * 2 ^ d := by
    dsimp only [pairs]
    rw [flatMap_length', allFinVecs_length, allFinVecs_length]
  have hsum_pairs : (pairs.map g).sum =
      2 ^ ℓ * ((allFinVecs m).map fun r₀ =>
        ((allFinVecs d).filter (fun z =>
          nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length).sum := by
    have hflat : ∀ (xs : List (Fin m → Bool)),
        ((xs.flatMap fun r₀ => (allFinVecs d).map fun z₀ => (r₀, z₀)).map g).sum =
        (xs.map fun r₀ => ((allFinVecs d).map fun z₀ => g (r₀, z₀)).sum).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons r₀ rs ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih, List.map_map]
          rfl
    dsimp only [pairs]
    rw [hflat (allFinVecs m)]
    have hinner : ((allFinVecs m).map fun r₀ => ((allFinVecs d).map fun z₀ => g (r₀, z₀)).sum) =
        ((allFinVecs m).map fun r₀ =>
          2 ^ ℓ * ((allFinVecs d).filter (fun z =>
            nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length) :=
      List.map_congr_left fun r₀ _ => nw_slice_swap_agree_sum hDes f hDwf hDvc flip i r₀
    rw [hinner, list_sum_mul_left']
  have havg : ((invEps * m) + 2) * 2 ^ ℓ * pairs.length ≤ 2 * (invEps * m) * (pairs.map g).sum := by
    dsimp only [DistinguishesWithInvAdv] at hDist
    have h1 := Nat.mul_le_mul_left invEps hyao
    have h2 := Nat.mul_le_mul_left 2 hDist
    have hpred : (invEps * m + 2) * (2 ^ d * 2 ^ m) ≤
        2 * (invEps * m) * ((allFinVecs m).map fun r₀ =>
          ((allFinVecs d).filter (fun z =>
            nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length).sum := by
      have ha1 : invEps * (m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m (nwGen S f) (evalB2Fin D)) =
          invEps * m * (2 ^ d * 2 ^ m) + 2 * (invEps * distinguishGap d m (nwGen S f) (evalB2Fin D)) := by
        ring
      have ha2 : (invEps * m + 2) * (2 ^ d * 2 ^ m) =
          invEps * m * (2 ^ d * 2 ^ m) + 2 * (2 ^ d * 2 ^ m) := by ring
      have ha3 : invEps * (2 * m * ((allFinVecs m).map fun r₀ =>
          ((allFinVecs d).filter (fun z =>
            nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length).sum) =
          2 * (invEps * m) * ((allFinVecs m).map fun r₀ =>
            ((allFinVecs d).filter (fun z =>
              nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length).sum := by
        ring
      omega
    have h3 := Nat.mul_le_mul_right (2 ^ ℓ) hpred
    rw [hplen, hsum_pairs]
    have hl : (invEps * m + 2) * 2 ^ ℓ * (2 ^ m * 2 ^ d) =
        (invEps * m + 2) * (2 ^ d * 2 ^ m) * 2 ^ ℓ := by ring
    have hr : 2 * (invEps * m) * (2 ^ ℓ * ((allFinVecs m).map fun r₀ =>
        ((allFinVecs d).filter (fun z =>
          nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length).sum) =
        2 * (invEps * m) * ((allFinVecs m).map fun r₀ =>
          ((allFinVecs d).filter (fun z =>
            nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i)).length).sum *
          2 ^ ℓ := by ring
    rw [hl, hr]
    exact h3
  have hres := reverse_markov_agree_density pairs g (2 ^ ℓ) (invEps * m) (Nat.two_pow_pos ℓ)
    (fun p _ => agreeCount_le ℓ _ f) havg
  rw [hplen] at hres
  have hfilt : (pairs.filter fun p =>
        decide (2 * (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (2 * (invEps * m)) * g p)) =
      (pairs.filter fun p =>
        isGoodApproxBool ℓ (2 * invEps * m)
          (nw_reconstruction_circuit S f D flip i p.1 p.2) f) := by
    apply List.filter_congr
    intro p _
    dsimp only [isGoodApproxBool, g]
    rw [Nat.mul_assoc 2 invEps m]
  rw [hfilt] at hres
  exact hres

/-- Constructive candidate circuit emitted by the uniformized probabilistic NW predictor
learner on sampled input `x`, hybrid choice `(i, flip)`, random suffix `r₀`, outside seed `z₀`,
and oracle access `oracle` to `f`. -/
def uniformNWLearnCandidate {n m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (oracle : (Fin ℓ → Bool) → Bool) (C : B2Circuit) (x : Fin n → Bool)
    (flip : Bool) (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) : B2Circuit :=
  nw_reconstruction_circuit S oracle (fixPrefixB2Circuit n m C x) flip i r₀ z₀

/-- Deterministic `2m`-element candidate list produced by the uniform NW predictor learner for
a single random coin triple `(w, r₀, z₀)` by scanning all `(i, flip) ∈ Fin m × Bool`. -/
def uniformNWLearnList {n r m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (oracle : (Fin ℓ → Bool) → Bool) (D : SamplableDist r n) (C : B2Circuit)
    (w : Fin r → Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) : List B2Circuit :=
  (List.finRange m).flatMap fun i =>
    [uniformNWLearnCandidate S oracle C (D.sample w) false i r₀ z₀,
     uniformNWLearnCandidate S oracle C (D.sample w) true i r₀ z₀]

/-- `uniformNWLearnList` produces exactly `2 * m` candidate circuits. -/
theorem uniformNWLearnList_length {n r m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (oracle : (Fin ℓ → Bool) → Bool) (D : SamplableDist r n) (C : B2Circuit)
    (w : Fin r → Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    (uniformNWLearnList S oracle D C w r₀ z₀).length = 2 * m := by
  unfold uniformNWLearnList
  have hlen : ∀ xs : List (Fin m),
      (xs.flatMap fun i =>
        [uniformNWLearnCandidate S oracle C (D.sample w) false i r₀ z₀,
         uniformNWLearnCandidate S oracle C (D.sample w) true i r₀ z₀]).length = 2 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i is ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
  rw [hlen, List.length_finRange]

/-- Every circuit in `uniformNWLearnList` is well-formed on `ℓ` inputs and has size at most
`C.size + 3 * m * 2 ^ a`. -/
theorem uniformNWLearnList_mem_spec {n r m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hDes : IsNWDesign m d ℓ a S) (oracle : (Fin ℓ → Bool) → Bool)
    (D : SamplableDist r n) {C : B2Circuit} (hCwf : C.WellFormed) (hCvc : C.varCount = n + m)
    (w : Fin r → Bool) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool)
    {C' : B2Circuit} (hmem : C' ∈ uniformNWLearnList S oracle D C w r₀ z₀) :
    C'.WellFormed ∧ C'.varCount = ℓ ∧ C'.size ≤ C.size + 3 * m * 2 ^ a := by
  unfold uniformNWLearnList at hmem
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hmem
  obtain ⟨hTwf, hTvc, hTsz, _⟩ := fixPrefixB2Circuit_spec hCwf hCvc (D.sample w)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · obtain ⟨h1, h2, h3, _⟩ := nw_reconstruction_circuit_spec hDes oracle hTwf hTvc false i r₀ z₀
    exact ⟨h1, h2, Nat.le_trans h3 (Nat.add_le_add_right hTsz _)⟩
  · obtain ⟨h1, h2, h3, _⟩ := nw_reconstruction_circuit_spec hDes oracle hTwf hTvc true i r₀ z₀
    exact ⟨h1, h2, Nat.le_trans h3 (Nat.add_le_add_right hTsz _)⟩

/-- **Uniformized Probabilistic NW Predictor Learning Theorem (`iw01_uniform_nw_predictor_learning`):**
Suppose `S` is an `(ℓ, a)`-design (`m ≥ 1`), `C` is a total `BPP` circuit deciding `L`,
`oracle` agrees pointwise with `f`, and `derandBPP n d m (nwGen S f) C` fails on more than a
`1 / invEps` fraction of inputs `x ~ D`. Then over uniformly random learning coins
`(w, r₀, z₀) ∈ {0,1}^r × {0,1}^m × {0,1}^d`, with probability at least `1 / (6 * m * invEps)`,
the `2m`-element candidate list `uniformNWLearnList S oracle D C w r₀ z₀` contains a
well-formed `ℓ`-input `B2Circuit` of size `≤ C.size + 3 * m * 2 ^ a` agreeing with `f` on at
least `1/2 + 1 / (12 * m)` of `{0,1}^ℓ`. -/
theorem iw01_uniform_nw_predictor_learning {n r m d ℓ a invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    {f oracle : (Fin ℓ → Bool) → Bool} (hOr : ∀ x, oracle x = f x)
    {D : SamplableDist r n} {C : B2Circuit} {L : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C (fun _ => True) L)
    (hFail : AvgErrExceeds D (derandBPP n d m (nwGen S f) C) L invEps) :
    let allCoins := (allFinVecs r).flatMap fun w =>
      (allFinVecs m).flatMap fun r₀ =>
        (allFinVecs d).map fun z₀ => (w, (r₀, z₀))
    2 ^ r * (2 ^ m * 2 ^ d) ≤ (6 * m * invEps) *
      (allCoins.filter fun t =>
        (uniformNWLearnList S oracle D C t.1 t.2.1 t.2.2).any
          (fun C' => isGoodApproxBool ℓ (12 * m) C' f)).length := by
  dsimp only
  let pairs := (allFinVecs m).flatMap fun r₀ => (allFinVecs d).map fun z₀ => (r₀, z₀)
  let P : (Fin r → Bool) × ((Fin m → Bool) × (Fin d → Bool)) → Bool := fun t =>
    (uniformNWLearnList S oracle D C t.1 t.2.1 t.2.2).any
      (fun C' => isGoodApproxBool ℓ (12 * m) C' f)
  have hflat : ((allFinVecs r).flatMap fun w =>
      (allFinVecs m).flatMap fun r₀ =>
        (allFinVecs d).map fun z₀ => (w, (r₀, z₀))) =
      ((allFinVecs r).flatMap fun w => pairs.map fun p => (w, p)) := by
    apply List.flatMap_congr
    intro w _
    dsimp only [pairs]
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro r₀ _
    rw [List.map_map]
    rfl
  rw [hflat, flatMap_filter_length' (allFinVecs r) pairs P]
  let isDistW : (Fin r → Bool) → Bool := fun w =>
    isDistinguisherBool d m (nwGen S f)
      (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w))) 6
  have hdens := (bpp_avgErr_yields_distinguisher_density hBPP hFail).1
  have hperW : ∀ w ∈ allFinVecs r,
      (if isDistW w then 2 ^ m * 2 ^ d else 0) ≤
        (6 * m) * (pairs.filter fun p => P (w, p)).length := by
    intro w _
    cases hw : isDistW w with
    | false => exact Nat.zero_le _
    | true =>
        simp only [↓reduceIte]
        have hDist : DistinguishesWithInvAdv d m (nwGen S f)
            (evalB2Fin (fixPrefixB2Circuit n m C (D.sample w))) 6 :=
          (isDistinguisherBool_eq_true_iff d m (nwGen S f) _ 6).mp hw
        obtain ⟨hTwf, hTvc, _, _⟩ := fixPrefixB2Circuit_spec hBPP.1 hBPP.2.1 (D.sample w)
        obtain ⟨i, flip, hrz⟩ := nw_uniform_random_coins_predictor_density hm
          hDes f hTwf hTvc hDist
        refine Nat.le_trans hrz (Nat.mul_le_mul_left (6 * m) ?_)
        refine list_filter_mono' pairs fun p _ hp => ?_
        dsimp only [P]
        rw [List.any_eq_true]
        refine ⟨uniformNWLearnCandidate S oracle C (D.sample w) flip i p.1 p.2, ?_, ?_⟩
        · unfold uniformNWLearnList
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          cases flip <;> simp
        · dsimp only [uniformNWLearnCandidate]
          rw [nw_reconstruction_circuit_oracle_congr S hOr]
          simpa [show 2 * 6 * m = 12 * m by ring] using hp
  have hsum := list_sum_le_sum' (allFinVecs r) hperW
  rw [list_sum_ite_const', list_sum_mul_left'] at hsum
  have h1 := Nat.mul_le_mul_right (2 ^ m * 2 ^ d) (Nat.le_of_lt hdens)
  have h2 := Nat.mul_le_mul_left invEps hsum
  have hl : invEps * ((allFinVecs r).filter isDistW).length * (2 ^ m * 2 ^ d) =
      invEps * (((allFinVecs r).filter isDistW).length * (2 ^ m * 2 ^ d)) := by ring
  have hr : invEps * (6 * m * ((allFinVecs r).map fun w =>
      (pairs.filter fun p => P (w, p)).length).sum) =
      6 * m * invEps * ((allFinVecs r).map fun w =>
        (pairs.filter fun p => P (w, p)).length).sum := by ring
  rw [hl] at h1
  rw [hr] at h2
  exact Nat.le_trans h1 h2

/-! ## Section 5: Exact Independent-Trial Failure Amplification -/

/-- Exact count of `t`-tuples whose every coordinate lies in a bad subset `B ⊆ U`. -/
theorem card_all_bad_tuples {U : Type*} [Fintype U] [DecidableEq U]
    (B : Finset U) (t : Nat) :
    (Finset.univ.filter (fun ys : Fin t → U => ∀ i : Fin t, ys i ∈ B)).card =
      B.card ^ t := by
  have heq : Finset.univ.filter (fun ys : Fin t → U => ∀ i : Fin t, ys i ∈ B) =
      Fintype.piFinset (fun _ : Fin t => B) := by
    ext ys
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Independent-Trial Power Decay (`prob_fail_trials_pow`):**
If a single trial succeeds with probability at least `1 / invP` (so `invP * |B| ≤ (invP - 1) * |U|`
for the bad set `B`), then `t` independent trials all fail with probability at most
`((invP - 1) / invP) ^ t`. -/
theorem prob_fail_trials_pow {U : Type*} [Fintype U] [DecidableEq U]
    (B : Finset U) (invP t : Nat)
    (hSingle : invP * B.card ≤ (invP - 1) * Fintype.card U) :
    invP ^ t *
      (Finset.univ.filter (fun ys : Fin t → U => ∀ i : Fin t, ys i ∈ B)).card ≤
      (invP - 1) ^ t * Fintype.card (Fin t → U) := by
  rw [card_all_bad_tuples, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left hSingle t

/-- **Exponential Decay via `s * invP` Independent Trials (`prob_fail_trials_exp_decay`):**
Repeating a procedure with single-trial success probability `≥ 1 / invP` (`invP ≥ 1`)
independently `s * invP` times reduces the all-fail probability to at most `2 ^ (-s)`. -/
theorem prob_fail_trials_exp_decay {U : Type*} [Fintype U] [DecidableEq U]
    (B : Finset U) (invP s : Nat) (hP : 1 ≤ invP)
    (hSucc : Fintype.card U ≤ invP * (Fintype.card U - B.card)) :
    2 ^ s *
      (Finset.univ.filter (fun ys : Fin (s * invP) → U => ∀ i, ys i ∈ B)).card ≤
      Fintype.card (Fin (s * invP) → U) := by
  have hB_le : B.card ≤ Fintype.card U := Finset.card_le_univ B
  have hSingle : invP * B.card ≤ (invP - 1) * Fintype.card U := by
    have hsub : invP * (Fintype.card U - B.card) = invP * Fintype.card U - invP * B.card :=
      Nat.mul_sub_left_distrib invP _ _
    have hmul_le : invP * B.card ≤ invP * Fintype.card U := Nat.mul_le_mul_left invP hB_le
    have hpred : (invP - 1) * Fintype.card U + Fintype.card U = invP * Fintype.card U := by
      cases invP with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    omega
  have hpow := prob_fail_trials_pow B invP (s * invP) hSingle
  have hdecay : 2 ^ s * (invP - 1) ^ (s * invP) ≤ invP ^ (s * invP) := by
    rw [Nat.mul_comm s invP, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pred_pow_le invP hP) s
  have hpos : 0 < invP ^ (s * invP) := pow_pos (by omega) _
  have hcomb : invP ^ (s * invP) *
      (2 ^ s * (Finset.univ.filter (fun ys : Fin (s * invP) → U => ∀ i, ys i ∈ B)).card) ≤
      invP ^ (s * invP) * Fintype.card (Fin (s * invP) → U) := by
    calc invP ^ (s * invP) *
          (2 ^ s * (Finset.univ.filter (fun ys : Fin (s * invP) → U => ∀ i, ys i ∈ B)).card)
        = 2 ^ s * (invP ^ (s * invP) *
            (Finset.univ.filter (fun ys : Fin (s * invP) → U => ∀ i, ys i ∈ B)).card) := by ring
      _ ≤ 2 ^ s * ((invP - 1) ^ (s * invP) * Fintype.card (Fin (s * invP) → U)) :=
          Nat.mul_le_mul_left _ hpow
      _ = (2 ^ s * (invP - 1) ^ (s * invP)) * Fintype.card (Fin (s * invP) → U) := by ring
      _ ≤ invP ^ (s * invP) * Fintype.card (Fin (s * invP) → U) :=
          Nat.mul_le_mul_right _ hdecay
  exact Nat.le_of_mul_le_mul_left hcomb hpos

end UniformNWLearning

end PNP.IW01UniformAvgCaseDerandCore
