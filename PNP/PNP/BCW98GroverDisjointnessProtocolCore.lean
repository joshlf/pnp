/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCW98QuantumQueryToCommSimCore
import PNP.GPWQueryToCommClassLiftingCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Exact Grover Search and the `O(√n log n)` Quantum Disjointness Protocol

This module proves Grover's quantum search algorithm exactly in the real orthogonal model of
`PNP.BCW98QuantumQueryToCommSimCore`, extends it to an unknown number of marked items by the
Boyer–Brassard–Høyer–Tapp exponential schedule, and composes the result with the BCW compiler to
obtain the Buhrman–Cleve–Wigderson (STOC '98) quantum protocol for set disjointness.

## Contents

1. **Two-dimensional Grover dynamics (`grover_search_exact_angle`).** With `t` marked items among
   `N` and `θ = arcsin √(t/N)`, after `k` iterations of `D ∘ O_z` (diffusion `D = 2|s⟩⟨s| - I` about
   the uniform state `|s⟩`) the amplitude is `sin((2k+1)θ)/√t` on every marked item and
   `cos((2k+1)θ)/√(N-t)` on every unmarked item. The verified Grover algorithm
   `groverAlg hN j T` (`j` iterations, a verification query, `T` queries in total) accepts with
   probability exactly `sin²((2j+1)θ)`; it never accepts when `t = 0`.
2. **Known number of marked items (`grover_known_count`).** For `1 ≤ t ≤ N/2`, `⌊π/(4θ)⌋`
   iterations succeed with probability at least `1 - t/N ≥ 1/2`.
3. **Averaging identity.** `4 sin(2θ) ∑_{j<M} sin²((2j+1)θ) = 2M sin(2θ) - sin(4Mθ)`, so a uniformly
   random iteration count below `M` succeeds with probability at least `1/4` once `M sin(2θ) ≥ 1`.
4. **Unknown number of marked items (`bbht_search`).** For `L = ⌈log₄ N⌉`, running each scale
   `M = 2^ℓ` (`ℓ ≤ L`) four times and accepting if any run finds a marked item gives a one-sided
   search algorithm with error at most `1/3` and at most `8 · 2^L` queries, where
   `(8 · 2^L)² ≤ 256 N`.
5. **BCW disjointness protocol (`bcw_quantum_disjointness_ub`).** Composing with the `AND`
   gadget yields a quantum protocol for `INTERSECT_N` with one-sided error `1/3` and for
   `DISJ_N` (always accepting disjoint inputs) with error `1/3`, both communicating
   `2T(⌈log₂ N⌉ + 1)` qubits with `T² ≤ 256 N`, that is `O(√N log N)` qubits.

## Honest scope notes

- The model has real amplitudes (see the core module).
- The `k`-threshold intersection variant mentioned by Buhrman, Cleve, and Wigderson is not
  formalized here.

## References

- Lov K. Grover (1996), *A fast quantum mechanical algorithm for database search*, 28th ACM
  STOC, pp. 212–219, `doi:10.1145/237814.237866`.
- Michel Boyer, Gilles Brassard, Peter Høyer, and Alain Tapp (1998), *Tight bounds on quantum
  searching*, Fortschritte der Physik 46(4–5):493–505.
- Harry Buhrman, Richard Cleve, and Avi Wigderson (1998), *Quantum vs. classical communication
  and computation*, 30th ACM STOC, pp. 63–68, `doi:10.1145/276698.276713`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCW98GroverDisjointnessProtocolCore

open scoped BigOperators
open PNP.BCW98QuantumQueryToCommSimCore
open PNP.GPWQueryToCommClassLiftingCore (disjFn intersectFn)

/-! ## Section 1: Two-dimensional Grover dynamics -/

variable {N : Nat}

/-- Number of marked items `t = |{i : z i = true}|`. -/
def markedCount (z : Fin N → Bool) : Nat :=
  (Finset.univ.filter fun i => z i = true).card

/-- The marked count is at most `N`. -/
theorem markedCount_le (z : Fin N → Bool) : markedCount z ≤ N := by
  unfold markedCount
  calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := by simp

/-- A two-valued sum: `∑_i (if z i then p else q) = t p + (N - t) q`. -/
theorem sum_ite_marked (z : Fin N → Bool) (p q : ℝ) :
    ∑ i, (if z i = true then p else q) =
      (markedCount z : ℝ) * p + ((N : ℝ) - markedCount z) * q := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i => z i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have h' : ((Finset.univ.filter fun i => ¬ z i = true).card : ℝ) =
      (N : ℝ) - markedCount z := by
    unfold markedCount
    have hc := congrArg (Nat.cast (R := ℝ)) h
    push_cast at hc
    linarith
  rw [h']
  rfl

/-- The Grover angle `θ = arcsin √(t/N)`. -/
noncomputable def groverAngle (z : Fin N → Bool) : ℝ :=
  Real.arcsin (Real.sqrt ((markedCount z : ℝ) / N))

/-- The uniform state `(1/√N, …, 1/√N)` on `Fin N`. -/
noncomputable def uniformVec (N : Nat) : QState (Fin N) :=
  fun _ => 1 / Real.sqrt N

/-- One Grover iteration on `Fin N`: the phase oracle followed by inversion about the mean. -/
noncomputable def groverIter (z : Fin N → Bool) (φ : QState (Fin N)) : QState (Fin N) :=
  fun i => 2 * ((∑ j, sgn (z j) * φ j) / N) - sgn (z i) * φ i

/-- The Grover state after `k` iterations. -/
noncomputable def groverVec (z : Fin N → Bool) : Nat → QState (Fin N)
  | 0 => uniformVec N
  | k + 1 => groverIter z (groverVec z k)

/-- Trigonometric data of the Grover angle: `sin θ = √t/√N`, `cos θ = √(N-t)/√N`. -/
theorem groverAngle_sin_cos (hN : 0 < N) (z : Fin N → Bool) :
    Real.sin (groverAngle z) = Real.sqrt (markedCount z) / Real.sqrt N ∧
    Real.cos (groverAngle z) = Real.sqrt (N - markedCount z) / Real.sqrt N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : (0 : ℝ) ≤ markedCount z := by positivity
  have htN : (markedCount z : ℝ) ≤ N := by exact_mod_cast markedCount_le z
  have hfrac0 : 0 ≤ (markedCount z : ℝ) / N := div_nonneg ht0 hNr.le
  have hfrac1 : (markedCount z : ℝ) / N ≤ 1 := (div_le_one hNr).mpr htN
  have hs0 : 0 ≤ Real.sqrt ((markedCount z : ℝ) / N) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt ((markedCount z : ℝ) / N) ≤ 1 := Real.sqrt_le_one.mpr hfrac1
  constructor
  · rw [groverAngle, Real.sin_arcsin (by linarith) hs1, Real.sqrt_div ht0]
  · rw [groverAngle, Real.cos_arcsin, Real.sq_sqrt hfrac0]
    have : 1 - (markedCount z : ℝ) / N = ((N : ℝ) - markedCount z) / N := by
      field_simp
    rw [this, Real.sqrt_div (by linarith)]

/-- Double-angle data: `cos 2θ = 1 - 2t/N` and `sin 2θ = 2√t√(N-t)/N`. -/
theorem groverAngle_double (hN : 0 < N) (z : Fin N → Bool) :
    Real.cos (2 * groverAngle z) = 1 - 2 * markedCount z / N ∧
    Real.sin (2 * groverAngle z) =
      2 * Real.sqrt (markedCount z) * Real.sqrt (N - markedCount z) / N := by
  obtain ⟨hs, hc⟩ := groverAngle_sin_cos hN z
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htN : (markedCount z : ℝ) ≤ N := by exact_mod_cast markedCount_le z
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hNr.le
  have hsqN0 : Real.sqrt (N : ℝ) ≠ 0 := by positivity
  have hsu : Real.sqrt ((N : ℝ) - markedCount z) ^ 2 = N - markedCount z :=
    Real.sq_sqrt (by linarith)
  constructor
  · rw [Real.cos_two_mul, hc, div_pow, hsu, hsqN]
    field_simp
    ring
  · rw [Real.sin_two_mul, hs, hc]
    field_simp
    rw [hsqN]

/-- **Exact Grover rotation (`grover_search_exact_angle`).** After `k` Grover iterations the
state takes one value `a` on marked items and one value `b` on unmarked items, with
`√t · a = sin((2k+1)θ)` and `√(N-t) · b = cos((2k+1)θ)`: each iteration rotates by `2θ`. -/
theorem grover_search_exact_angle (hN : 0 < N) (z : Fin N → Bool) : ∀ k : Nat, ∃ a b : ℝ,
    (∀ i, groverVec z k i = if z i = true then a else b) ∧
    Real.sqrt (markedCount z) * a = Real.sin ((2 * (k : ℝ) + 1) * groverAngle z) ∧
    Real.sqrt (N - markedCount z) * b = Real.cos ((2 * (k : ℝ) + 1) * groverAngle z) := by
  obtain ⟨hs, hc⟩ := groverAngle_sin_cos hN z
  obtain ⟨hc2, hs2⟩ := groverAngle_double hN z
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htN : (markedCount z : ℝ) ≤ N := by exact_mod_cast markedCount_le z
  have hst : Real.sqrt (markedCount z : ℝ) ^ 2 = markedCount z := Real.sq_sqrt (by positivity)
  have hsu : Real.sqrt ((N : ℝ) - markedCount z) ^ 2 = N - markedCount z :=
    Real.sq_sqrt (by linarith)
  intro k
  induction k with
  | zero =>
    refine ⟨1 / Real.sqrt N, 1 / Real.sqrt N, fun i => by simp [groverVec, uniformVec], ?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hs]
      ring
    · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hc]
      ring
  | succ k ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := ih
    set t : ℝ := (markedCount z : ℝ)
    set st := Real.sqrt t
    set su := Real.sqrt ((N : ℝ) - t)
    set m : ℝ := (t * -a + ((N : ℝ) - t) * b) / N
    refine ⟨2 * m + a, 2 * m - b, ?_, ?_, ?_⟩
    · intro i
      have hsum : ∑ j, sgn (z j) * groverVec z k j = t * -a + ((N : ℝ) - t) * b := by
        have e : ∀ j, sgn (z j) * groverVec z k j = if z j = true then -a else b := by
          intro j; rw [hab j]; cases z j <;> simp [sgn]
        simp only [e]
        exact sum_ite_marked z (-a) b
      change 2 * ((∑ j, sgn (z j) * groverVec z k j) / N) - sgn (z i) * groverVec z k i = _
      rw [hsum, hab i]
      cases z i <;> simp [sgn, m]
    · have harg : (2 * ((k + 1 : Nat) : ℝ) + 1) * groverAngle z =
          (2 * (k : ℝ) + 1) * groverAngle z + 2 * groverAngle z := by push_cast; ring
      rw [harg, Real.sin_add, ← ha, ← hb, hc2, hs2]
      simp only [m]
      linear_combination (-(2 * st * b / N)) * hsu
    · have harg : (2 * ((k + 1 : Nat) : ℝ) + 1) * groverAngle z =
          (2 * (k : ℝ) + 1) * groverAngle z + 2 * groverAngle z := by push_cast; ring
      rw [harg, Real.cos_add, ← ha, ← hb, hc2, hs2]
      simp only [m]
      have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNr.ne'
      linear_combination (2 * su * a / N) * hst + 2 * su * b * hNinv

/-- The marked probability mass after `k` Grover iterations is `sin²((2k+1)θ)`. -/
theorem grover_marked_mass (hN : 0 < N) (z : Fin N → Bool) (k : Nat) :
    ∑ i, (if z i = true then groverVec z k i ^ 2 else 0) =
      Real.sin ((2 * (k : ℝ) + 1) * groverAngle z) ^ 2 := by
  obtain ⟨a, b, hab, ha, -⟩ := grover_search_exact_angle hN z k
  have hst : Real.sqrt (markedCount z : ℝ) ^ 2 = markedCount z := Real.sq_sqrt (by positivity)
  have e : ∀ i, (if z i = true then groverVec z k i ^ 2 else 0) =
      if z i = true then a ^ 2 else 0 := by
    intro i; rw [hab i]; split_ifs <;> rfl
  simp only [e]
  rw [sum_ite_marked z (a ^ 2) 0, ← ha, mul_pow, hst]
  ring

/-! ## Section 2: Grover's algorithm in the query model -/

/-- The uniform state on index register `Fin N` with answer bit `0`. -/
noncomputable def uniformG (N : Nat) : QState (Fin N × Bool) :=
  fun p => if p.2 then 0 else 1 / Real.sqrt N

/-- Embed an index-register state with answer bit `0`. -/
def embG (φ : QState (Fin N)) : QState (Fin N × Bool) :=
  fun p => if p.2 then 0 else φ p.1

/-- The uniform state is the embedded uniform vector. -/
theorem uniformG_eq : uniformG N = embG (uniformVec N) := rfl

/-- The uniform state is a unit vector. -/
theorem normSq_uniformG (hN : 0 < N) : normSq (uniformG N) = 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hNr.le
  unfold normSq uniformG
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, hsq]
  field_simp

/-- Inversion about the mean on embedded states. -/
theorem reflect_embG (hN : 0 < N) (f : QState (Fin N)) :
    (OrthOp.reflect (uniformG N) (normSq_uniformG hN)).apply (embG f) =
      embG (fun i => 2 * ((∑ j, f j) / N) - f i) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  have hsq0 : Real.sqrt (N : ℝ) ≠ 0 := by positivity
  have hinner : qInner (uniformG N) (embG f) = (∑ j, f j) / Real.sqrt N := by
    unfold qInner uniformG embG
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  funext p
  rcases p with ⟨i, c⟩
  rw [OrthOp.apply_reflect, hinner]
  cases c
  · simp only [uniformG, embG, Bool.false_eq_true, ↓reduceIte]
    field_simp
    rw [Real.sq_sqrt hNr.le]
    ring
  · simp [uniformG, embG]

/-- The Grover phase oracle on embedded states. -/
theorem oracle_embG (z : Fin N → Bool) (f : QState (Fin N)) :
    (oracleOp z fun p : Fin N × Bool => some p.1).apply (embG f) =
      embG (fun i => sgn (z i) * f i) := by
  funext p
  rcases p with ⟨i, c⟩
  rw [oracleOp, OrthOp.apply_signPhase]
  cases c <;> simp [embG, qbit]

/-- A query with no query index acts as the identity. -/
theorem oracle_none {S : Type*} [Fintype S] [DecidableEq S] (z : Fin N → Bool) (v : QState S) :
    (oracleOp z fun _ : S => (none : Option (Fin N))).apply v = v := by
  funext p
  rw [oracleOp, OrthOp.apply_signPhase]
  simp [qbit, sgn]

/-- The operator applied before step `t` of Grover's algorithm (ignoring the final Hadamards):
state preparation at `t = 0`, inversion about the mean for `1 ≤ t ≤ j`, and the identity after. -/
noncomputable def groverPre (hN : 0 < N) (j t : Nat) : OrthOp (Fin N × Bool) :=
  if t = 0 then OrthOp.prepOp (⟨0, hN⟩, false) (uniformG N)
  else if t ≤ j then OrthOp.reflect (uniformG N) (normSq_uniformG hN) else OrthOp.id _

/-- Hadamard on the answer bit. -/
noncomputable def hadC (N : Nat) : OrthOp (Fin N × Bool) :=
  OrthOp.onSnd OrthOp.hadamard

/-- Grover's algorithm with `j` iterations, padded to `T > j` queries, whose last query reads the
input bit at the measured index into the answer bit (via Hadamards and a controlled query). -/
noncomputable def groverAlg (hN : 0 < N) (j T : Nat) : QQueryAlg N (Fin N × Bool) where
  queries := T
  start := (⟨0, hN⟩, false)
  ops t := if t = T then hadC N else
    (if t + 1 = T then hadC N else OrthOp.id _).comp (groverPre hN j t)
  qry t p := if t < j then some p.1 else if t + 1 = T then (if p.2 then some p.1 else none) else none
  accept p := p.2

/-- Before the last step, Grover operators are the `groverPre` operators. -/
theorem groverAlg_ops_mid (hN : 0 < N) (j T t : Nat) (h : t + 1 < T) :
    (groverAlg hN j T).ops t = (OrthOp.id _).comp (groverPre hN j t) := by
  have h1 : t ≠ T := by omega
  have h2 : t + 1 ≠ T := by omega
  simp [groverAlg, h1, h2]

/-- Grover query locations during the iterations. -/
theorem groverAlg_qry_lt (hN : 0 < N) (j T t : Nat) (h : t < j) :
    (groverAlg hN j T).qry t = fun p => some p.1 := by
  funext p; simp [groverAlg, h]

/-- Grover query locations during padding. -/
theorem groverAlg_qry_pad (hN : 0 < N) (j T t : Nat) (h1 : ¬ t < j) (h2 : t + 1 ≠ T) :
    (groverAlg hN j T).qry t = fun _ => none := by
  funext p; simp [groverAlg, h1, h2]

/-- States before the final Hadamards: `j` Grover iterations, then idling. -/
theorem groverAlg_pre (hN : 0 < N) (j T : Nat) (z : Fin N → Bool) :
    ∀ t, t < T → (groverPre hN j t).apply ((groverAlg hN j T).chi z t) =
      embG (groverVec z (min t j)) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [QQueryAlg.chi_zero]
    change (groverPre hN j 0).apply (basisState (⟨0, hN⟩, false)) = _
    simp only [groverPre, ↓reduceIte, Nat.zero_min]
    rw [OrthOp.prepOp_basis _ _ (normSq_uniformG hN)]
    rfl
  | succ t ih =>
    intro ht
    rw [QQueryAlg.chi_succ, groverAlg_ops_mid hN j T t ht, OrthOp.apply_comp, OrthOp.apply_id,
      ih (by omega)]
    by_cases htj : t < j
    · rw [groverAlg_qry_lt hN j T t htj, oracle_embG]
      have h1 : t + 1 ≠ 0 := by omega
      have h2 : t + 1 ≤ j := htj
      simp only [groverPre, h1, h2, ↓reduceIte]
      rw [Nat.min_eq_left (Nat.le_of_lt htj), reflect_embG hN, Nat.min_eq_left h2]
      rfl
    · rw [groverAlg_qry_pad hN j T t htj (by omega), oracle_none]
      have h1 : t + 1 ≠ 0 := by omega
      have h2 : ¬ t + 1 ≤ j := by omega
      simp only [groverPre, h1, h2, ↓reduceIte, OrthOp.apply_id]
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- **Grover acceptance probability.** With `j < T`, `groverAlg hN j T` accepts with probability
exactly `sin²((2j+1)θ)` where `θ = arcsin √(t/N)`. -/
theorem groverAlg_acceptProb (hN : 0 < N) (j T : Nat) (hjT : j < T) (z : Fin N → Bool) :
    (groverAlg hN j T).acceptProb z = Real.sin ((2 * (j : ℝ) + 1) * groverAngle z) ^ 2 := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hpre := groverAlg_pre hN j (T' + 1) z T' (by omega)
  rw [Nat.min_eq_right (by omega)] at hpre
  set φ := groverVec z j
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : Real.sqrt 2 ≠ 0 := by positivity
  have hops : (groverAlg hN j (T' + 1)).ops T' = (hadC N).comp (groverPre hN j T') := by
    have h1 : T' ≠ T' + 1 := by omega
    simp [groverAlg, h1]
  have hqry : (groverAlg hN j (T' + 1)).qry T' = fun p => if p.2 then some p.1 else none := by
    have h1 : ¬ T' < j := by omega
    funext p; simp [groverAlg, h1]
  have hH : ∀ (v : QState (Fin N × Bool)) i c, (hadC N).apply v (i, c) =
      (v (i, false) + sgn c * v (i, true)) / Real.sqrt 2 := by
    intro v i c; rw [hadC, OrthOp.apply_onSnd, OrthOp.apply_hadamard]
  have hu1 : ∀ i c, (hadC N).apply (embG φ) (i, c) = φ i / Real.sqrt 2 := by
    intro i c; rw [hH]; simp [embG]
  have hchiT : ∀ i c, (groverAlg hN j (T' + 1)).chi z (T' + 1) (i, c) =
      sgn (c && z i) * (φ i / Real.sqrt 2) := by
    intro i c
    rw [QQueryAlg.chi_succ, hops, OrthOp.apply_comp, hpre, hqry, oracleOp,
      OrthOp.apply_signPhase, hu1]
    cases c <;> simp [qbit]
  have hfinal : ∀ i, (groverAlg hN j (T' + 1)).finalState z (i, true) =
      if z i = true then φ i else 0 := by
    intro i
    have hT : (groverAlg hN j (T' + 1)).ops (T' + 1) = hadC N := by simp [groverAlg]
    unfold QQueryAlg.finalState
    change ((groverAlg hN j (T' + 1)).ops (T' + 1)).apply
      ((groverAlg hN j (T' + 1)).chi z (T' + 1)) (i, true) = _
    rw [hT, hH, hchiT, hchiT]
    have e : ∀ s : ℝ, (1 * (φ i / Real.sqrt 2) + -1 * (s * (φ i / Real.sqrt 2))) / Real.sqrt 2 =
        φ i * (1 - s) / 2 := fun s => by
      rw [show 1 * (φ i / Real.sqrt 2) + -1 * (s * (φ i / Real.sqrt 2)) =
        φ i * (1 - s) / Real.sqrt 2 by ring, div_div, h2]
    simp only [sgn, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    split_ifs <;> ring
  unfold QQueryAlg.acceptProb accMass
  rw [Fintype.sum_prod_type, ← grover_marked_mass hN z j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have hacc : ∀ c, (groverAlg hN j (T' + 1)).accept (i, c) = c := fun _ => rfl
  simp only [hacc, ↓reduceIte, Bool.false_eq_true, add_zero, hfinal]
  split_ifs <;> first | rfl | simp

/-- Grover's algorithm never accepts when nothing is marked. -/
theorem groverAlg_acceptProb_zero (hN : 0 < N) (j T : Nat) (hjT : j < T) (z : Fin N → Bool)
    (h0 : markedCount z = 0) : (groverAlg hN j T).acceptProb z = 0 := by
  rw [groverAlg_acceptProb hN j T hjT, groverAngle, h0]
  simp

/-! ## Section 3: Known number of marked items -/

/-- **Grover search with a known number of marked items.** If `1 ≤ t` and `2t ≤ N`, then
`j = ⌊π/(4θ)⌋` iterations (`j + 1` queries including verification) find a marked item with
probability at least `1 - t/N ≥ 1/2`. -/
theorem grover_known_count (hN : 0 < N) (z : Fin N → Bool) (ht1 : 1 ≤ markedCount z)
    (ht2 : 2 * markedCount z ≤ N) :
    1 - (markedCount z : ℝ) / N ≤
        (groverAlg hN ⌊Real.pi / (4 * groverAngle z)⌋₊ (⌊Real.pi / (4 * groverAngle z)⌋₊ + 1)).acceptProb z ∧
      (1 : ℝ) / 2 ≤
        (groverAlg hN ⌊Real.pi / (4 * groverAngle z)⌋₊ (⌊Real.pi / (4 * groverAngle z)⌋₊ + 1)).acceptProb z := by
  set θ := groverAngle z with hθ
  set j := ⌊Real.pi / (4 * θ)⌋₊
  obtain ⟨hs, hc⟩ := groverAngle_sin_cos hN z
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ht1r : (1 : ℝ) ≤ markedCount z := by exact_mod_cast ht1
  have ht2r : 2 * (markedCount z : ℝ) ≤ N := by exact_mod_cast ht2
  have hθpos : 0 < θ := by
    rw [hθ, groverAngle, Real.arcsin_pos]
    exact Real.sqrt_pos.mpr (div_pos (by linarith) hNr)
  have hθle : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have h4θ : 0 < 4 * θ := by linarith
  have hfl : (j : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (div_nonneg Real.pi_pos.le h4θ.le)
  have hfl2 : Real.pi / (4 * θ) < j + 1 := Nat.lt_floor_add_one _
  have hA : 4 * θ * j ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hfl h4θ.le
    rwa [mul_div_cancel₀ _ h4θ.ne'] at this
  have hB : Real.pi < 4 * θ * (j + 1) := by
    have := mul_lt_mul_of_pos_left hfl2 h4θ
    rwa [mul_div_cancel₀ _ h4θ.ne'] at this
  set X := (2 * (j : ℝ) + 1) * θ
  have hdev : |X - Real.pi / 2| ≤ θ := by
    rw [abs_le]; constructor <;> nlinarith
  have hsinX : Real.cos θ ≤ Real.sin X := by
    rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs (X - Real.pi / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hdev
  have hcos0 : 0 ≤ Real.cos θ := by rw [hc]; positivity
  have hcos2 : Real.cos θ ^ 2 = 1 - (markedCount z : ℝ) / N := by
    have htN : (markedCount z : ℝ) ≤ N := by exact_mod_cast markedCount_le z
    rw [hc, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hNr.le]
    field_simp
  have hprob := groverAlg_acceptProb hN j (j + 1) (Nat.lt_succ_self j) z
  rw [hprob]
  have hmain : 1 - (markedCount z : ℝ) / N ≤ Real.sin X ^ 2 := by
    rw [← hcos2]; exact pow_le_pow_left₀ hcos0 hsinX 2
  refine ⟨hmain, ?_⟩
  have : (1 : ℝ) / 2 ≤ 1 - (markedCount z : ℝ) / N := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hNr]; linarith
  linarith

/-! ## Section 4: Averaging over a random number of iterations -/

/-- **Averaging identity.** `4 sin(2θ) ∑_{j<M} sin²((2j+1)θ) = 2M sin(2θ) - sin(4Mθ)`. -/
theorem grover_avg_identity (θ : ℝ) : ∀ M : Nat,
    4 * Real.sin (2 * θ) * ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 =
      2 * M * Real.sin (2 * θ) - Real.sin (4 * M * θ)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, grover_avg_identity θ M,
      Real.sin_sq_eq_half_sub ((2 * (M : ℝ) + 1) * θ)]
    have h2 := Real.sin_sub_sin ((4 * (M : ℝ) + 4) * θ) (4 * M * θ)
    rw [show ((4 * (M : ℝ) + 4) * θ - 4 * M * θ) / 2 = 2 * θ by ring,
      show ((4 * (M : ℝ) + 4) * θ + 4 * M * θ) / 2 = 2 * ((2 * M + 1) * θ) by ring] at h2
    push_cast
    rw [show 4 * ((M : ℝ) + 1) * θ = (4 * M + 4) * θ by ring]
    linear_combination h2

/-- A uniformly random iteration count below `M` succeeds with probability at least `1/4` once
`M sin(2θ) ≥ 1`. -/
theorem grover_avg_ge_quarter (θ : ℝ) (M : Nat) (hs : 0 < Real.sin (2 * θ))
    (hM : 1 ≤ M * Real.sin (2 * θ)) :
    (M : ℝ) / 4 ≤ ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 := by
  have h := grover_avg_identity θ M
  have hle := Real.sin_le_one (4 * M * θ)
  have key : 0 ≤ Real.sin (2 * θ) *
      (4 * ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 - M) := by
    nlinarith
  have := (mul_nonneg_iff_of_pos_left hs).mp key
  linarith

/-! ## Section 5: Unknown number of marked items (exponential schedule) -/

/-- Summing an indicator over `Fin R` restricts to an initial range. -/
theorem sum_fin_ite_lt (R M : Nat) (h : M ≤ R) (g : Nat → ℝ) :
    ∑ r : Fin R, (if r.1 < M then g r.1 else 0) = ∑ j ∈ Finset.range M, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < M then g j else 0) R, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Weights of the uniform superposition over the first `2^ℓ` of `2^L` iteration counts. -/
noncomputable def scaleW (L ℓ : Nat) : QState (Fin (2 ^ L)) :=
  fun r => if r.1 < 2 ^ ℓ then 1 / Real.sqrt (2 ^ ℓ) else 0

/-- Squared weights. -/
theorem scaleW_sq (L ℓ : Nat) (r : Fin (2 ^ L)) :
    scaleW L ℓ r ^ 2 = if r.1 < 2 ^ ℓ then 1 / (2 : ℝ) ^ ℓ else 0 := by
  unfold scaleW
  split_ifs
  · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  · simp

/-- The scale weights form a unit vector when `ℓ ≤ L`. -/
theorem normSq_scaleW {L ℓ : Nat} (h : ℓ ≤ L) : normSq (scaleW L ℓ) = 1 := by
  unfold normSq
  simp only [scaleW_sq]
  rw [sum_fin_ite_lt _ _ (Nat.pow_le_pow_right (by norm_num) h) (fun _ => 1 / (2 : ℝ) ^ ℓ)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- Scale `ℓ` of the exponential schedule: a uniform superposition over Grover algorithms with
`j < 2^ℓ` iterations, each padded to `2^ℓ` queries. -/
noncomputable def scaleAlg (hN : 0 < N) (L ℓ : Nat) : QQueryAlg N (Fin (2 ^ L) × (Fin N × Bool)) :=
  QQueryAlg.mixW (by positivity) (scaleW L ℓ) (2 ^ ℓ) (⟨0, hN⟩, false)
    fun r => groverAlg hN (if r.1 < 2 ^ ℓ then r.1 else 0) (2 ^ ℓ)

/-- Acceptance probability of scale `ℓ`: the average of `sin²((2j+1)θ)` over `j < 2^ℓ`. -/
theorem scaleAlg_acceptProb (hN : 0 < N) {L ℓ : Nat} (h : ℓ ≤ L) (z : Fin N → Bool) :
    (scaleAlg hN L ℓ).acceptProb z =
      (∑ j ∈ Finset.range (2 ^ ℓ), Real.sin ((2 * (j : ℝ) + 1) * groverAngle z) ^ 2) / 2 ^ ℓ := by
  unfold scaleAlg
  refine (QQueryAlg.mixW_acceptProb _ (scaleW L ℓ) (normSq_scaleW h) (2 ^ ℓ)
    ((⟨0, hN⟩ : Fin N), false) _
    (fun _ => rfl) (fun _ => rfl) z).trans ?_
  have e : ∀ r : Fin (2 ^ L), scaleW L ℓ r ^ 2 *
      (groverAlg hN (if r.1 < 2 ^ ℓ then r.1 else 0) (2 ^ ℓ)).acceptProb z =
      if r.1 < 2 ^ ℓ then Real.sin ((2 * ((r.1 : Nat) : ℝ) + 1) * groverAngle z) ^ 2 / 2 ^ ℓ
      else 0 := by
    intro r
    rw [scaleW_sq]
    split_ifs with hr
    · rw [groverAlg_acceptProb hN _ _ hr]; ring
    · ring
  simp only [e]
  rw [sum_fin_ite_lt _ _ (Nat.pow_le_pow_right (by norm_num) h)
    (fun j => Real.sin ((2 * (j : ℝ) + 1) * groverAngle z) ^ 2 / 2 ^ ℓ), Finset.sum_div]

/-- Sequential OR composition of the first `k + 1` algorithms of a family: the query counts add
up and the failure probabilities multiply. -/
theorem exists_orChain {G : Type} [Fintype G] [DecidableEq G] (B : Nat → QQueryAlg N G) :
    ∀ k : Nat, ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : QQueryAlg N S),
      A.queries = ∑ m ∈ Finset.range (k + 1), (B m).queries ∧
      ∀ z, 1 - A.acceptProb z = ∏ m ∈ Finset.range (k + 1), (1 - (B m).acceptProb z)
  | 0 => ⟨G, inferInstance, inferInstance, B 0, by simp, fun z => by simp⟩
  | k + 1 => by
    obtain ⟨S, hF, hD, A, hq, hp⟩ := exists_orChain B k
    refine ⟨G × S, inferInstance, inferInstance, QQueryAlg.orComp (B (k + 1)) A, ?_, fun z => ?_⟩
    · rw [QQueryAlg.orComp_queries, hq, Finset.sum_range_succ (n := k + 1)]
      ring
    · rw [QQueryAlg.orComp_acceptProb, Finset.prod_range_succ (n := k + 1), ← hp z]
      ring

/-- Query count of four repetitions of each scale `0, …, K - 1`. -/
theorem sum_pow_div_four (K : Nat) :
    ∑ m ∈ Finset.range (4 * K), (2 : Nat) ^ (m / 4) + 4 = 4 * 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 4 * (K + 1) = 4 * K + 3 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show (4 * K + 3) / 4 = K by omega, show (4 * K + 2) / 4 = K by omega,
      show (4 * K + 1) / 4 = K by omega, show (4 * K) / 4 = K by omega, pow_succ]
    omega

/-- Grouping a product over four repetitions of each scale. -/
theorem prod_div_four (f : Nat → ℝ) (K : Nat) :
    ∏ m ∈ Finset.range (4 * K), f (m / 4) = ∏ ℓ ∈ Finset.range K, f ℓ ^ 4 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 4 * (K + 1) = 4 * K + 3 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ (n := K)]
    rw [show (4 * K + 3) / 4 = K by omega, show (4 * K + 2) / 4 = K by omega,
      show (4 * K + 1) / 4 = K by omega, show (4 * K) / 4 = K by omega, ih]
    ring

/-- `4^⌈log₄ N⌉ ≤ 4N` for `N ≥ 1`. -/
theorem four_pow_clog_le (hN : 0 < N) : 4 ^ Nat.clog 4 N ≤ 4 * N := by
  rcases Nat.lt_or_ge 1 N with h | h
  · have hpos : 0 < Nat.clog 4 N := Nat.clog_pos (by norm_num) h
    have hlt := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 4 N = c + 1 := ⟨Nat.clog 4 N - 1, by omega⟩
    rw [hc] at hlt ⊢
    simp only [Nat.pred_succ] at hlt
    rw [pow_succ]
    omega
  · have : N = 1 := by omega
    subst this
    simp

/-- The search predicate: some item is marked. -/
def searchFn (z : Fin N → Bool) : Bool :=
  decide (0 < markedCount z)

/-- **Unknown-cardinality Grover search (BBHT exponential schedule).** For `L = ⌈log₄ N⌉` there
is a quantum query algorithm with at most `8 · 2^L` queries that never accepts when no item is
marked and accepts with probability at least `2/3` when some item is marked. -/
theorem bbht_search (hN : 0 < N) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : QQueryAlg N S),
      A.queries ≤ 8 * 2 ^ Nat.clog 4 N ∧ A.ComputesOneSided searchFn (1 / 3) := by
  set L := Nat.clog 4 N
  obtain ⟨S, hF, hD, A, hq, hp⟩ := exists_orChain (fun m => scaleAlg hN L (m / 4)) (4 * (L + 1) - 1)
  have hk : 4 * (L + 1) - 1 + 1 = 4 * (L + 1) := by omega
  rw [hk] at hq hp
  refine ⟨S, hF, hD, A, ?_, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [hq]
    have h := sum_pow_div_four (L + 1)
    have hq' : ∑ m ∈ Finset.range (4 * (L + 1)), (scaleAlg hN L (m / 4)).queries =
        ∑ m ∈ Finset.range (4 * (L + 1)), (2 : Nat) ^ (m / 4) := rfl
    rw [hq', pow_succ] at *
    omega
  · -- No marked item: every scale rejects with certainty.
    have h0 : markedCount z = 0 := by
      unfold searchFn at hz; simpa using hz
    have hθ : groverAngle z = 0 := by simp [groverAngle, h0]
    have hscale : ∀ m ∈ Finset.range (4 * (L + 1)), 1 - (scaleAlg hN L (m / 4)).acceptProb z = 1 := by
      intro m hm
      have hmL : m / 4 ≤ L := by simp only [Finset.mem_range] at hm; omega
      rw [scaleAlg_acceptProb hN hmL, hθ]
      simp
    have := hp z
    rw [Finset.prod_congr rfl hscale, Finset.prod_const_one] at this
    linarith
  · -- Some marked item: one scale succeeds with probability at least `1/4`.
    have ht1 : 1 ≤ markedCount z := by
      have : 0 < markedCount z := by simpa [searchFn] using hz
      omega
    obtain ⟨hs, hc⟩ := groverAngle_sin_cos hN z
    obtain ⟨-, hs2⟩ := groverAngle_double hN z
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have ht1r : (1 : ℝ) ≤ markedCount z := by exact_mod_cast ht1
    have htN : (markedCount z : ℝ) ≤ N := by exact_mod_cast markedCount_le z
    have hgood : ∃ ℓ, ℓ ≤ L ∧ 1 / 4 ≤ (scaleAlg hN L ℓ).acceptProb z := by
      by_cases h34 : 4 * (markedCount z : ℝ) ≤ 3 * N
      · refine ⟨L, le_rfl, ?_⟩
        rw [scaleAlg_acceptProb hN le_rfl]
        have hst : 0 < Real.sqrt (markedCount z : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hsu : 0 < Real.sqrt ((N : ℝ) - markedCount z) := Real.sqrt_pos.mpr (by linarith)
        have hspos : 0 < Real.sin (2 * groverAngle z) := by rw [hs2]; positivity
        have h4L : (N : ℝ) ≤ (2 : ℝ) ^ L * 2 ^ L := by
          have : N ≤ 4 ^ L := Nat.le_pow_clog (by norm_num) N
          rw [← mul_pow]; norm_num; exact_mod_cast this
        have h4t : (N : ℝ) ≤ 4 * markedCount z * (N - markedCount z) := by nlinarith
        have hsq : 1 ≤ ((2 : ℝ) ^ L * Real.sin (2 * groverAngle z)) ^ 2 := by
          rw [mul_pow, hs2, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
            Real.sq_sqrt (by linarith), ← mul_div_assoc, le_div_iff₀ (by positivity)]
          have hL2 : (N : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 := by rw [sq]; exact h4L
          have := mul_le_mul hL2 h4t hNr.le (by positivity)
          nlinarith
        have hx0 : 0 ≤ (2 : ℝ) ^ L * Real.sin (2 * groverAngle z) := by positivity
        have hM : 1 ≤ ((2 ^ L : Nat) : ℝ) * Real.sin (2 * groverAngle z) := by
          push_cast
          nlinarith [hsq, hx0]
        have h := grover_avg_ge_quarter (groverAngle z) (2 ^ L) hspos hM
        push_cast at h
        rw [le_div_iff₀ (by positivity)]
        linarith
      · refine ⟨0, Nat.zero_le _, ?_⟩
        rw [scaleAlg_acceptProb hN (Nat.zero_le _)]
        simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
          zero_add, one_mul, div_one, hs, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt hNr.le]
        rw [le_div_iff₀ hNr]
        linarith
    obtain ⟨ℓ, hℓ, hp4⟩ := hgood
    have hprod := hp z
    rw [prod_div_four (fun ℓ => 1 - (scaleAlg hN L ℓ).acceptProb z) (L + 1)] at hprod
    have hmem : ℓ ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ hmem] at hprod
    have hq0 : ∀ ℓ', 0 ≤ 1 - (scaleAlg hN L ℓ').acceptProb z := fun ℓ' => by
      linarith [QQueryAlg.acceptProb_le_one (scaleAlg hN L ℓ') z]
    have hq1 : ∀ ℓ', 1 - (scaleAlg hN L ℓ').acceptProb z ≤ 1 := fun ℓ' => by
      linarith [QQueryAlg.acceptProb_nonneg (scaleAlg hN L ℓ') z]
    have hrest : ∏ x ∈ (Finset.range (L + 1)).erase ℓ,
        (1 - (scaleAlg hN L x).acceptProb z) ^ 4 ≤ 1 :=
      Finset.prod_le_one₀ (fun x _ => pow_nonneg (hq0 x) 4)
        (fun x _ => pow_le_one₀ (hq0 x) (hq1 x))
    have hrest0 : 0 ≤ ∏ x ∈ (Finset.range (L + 1)).erase ℓ,
        (1 - (scaleAlg hN L x).acceptProb z) ^ 4 :=
      Finset.prod_nonneg fun x _ => pow_nonneg (hq0 x) 4
    have hpow : (1 - (scaleAlg hN L ℓ).acceptProb z) ^ 4 ≤ (3 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (hq0 ℓ) (by linarith) 4
    have hfail : 1 - A.acceptProb z ≤ (3 / 4 : ℝ) ^ 4 := by
      rw [hprod]
      calc _ ≤ (1 - (scaleAlg hN L ℓ).acceptProb z) ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (hq0 ℓ) 4)
        _ ≤ (3 / 4 : ℝ) ^ 4 := by rw [mul_one]; exact hpow
    norm_num at hfail ⊢
    linarith

/-- The BBHT query count satisfies `(8 · 2^L)² ≤ 256 N`, that is `O(√N)` queries. -/
theorem bbht_queries_sq_le (hN : 0 < N) : (8 * 2 ^ Nat.clog 4 N) ^ 2 ≤ 256 * N := by
  have h := four_pow_clog_le hN
  have : (8 * 2 ^ Nat.clog 4 N) ^ 2 = 64 * 4 ^ Nat.clog 4 N := by
    rw [mul_pow, ← pow_mul, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2]
    norm_num
  rw [this]
  omega

/-! ## Section 6: The BCW disjointness protocol -/

/-- Searching `z = x ∧ y` decides set intersection. -/
theorem searchFn_and (x y : Fin N → Bool) :
    searchFn (fun i => x i && y i) = intersectFn N x y := by
  unfold searchFn intersectFn disjFn markedCount
  have key : ((List.finRange N).all fun i => !(x i && y i)) = true ↔
      (Finset.univ.filter fun i => (x i && y i) = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Finset.mem_univ]
    exact forall_congr' fun i => by cases x i <;> cases y i <;> simp
  by_cases h : (Finset.univ.filter fun i => (x i && y i) = true).card = 0
  · have h2 := key.mpr h
    rw [h, h2]
    rfl
  · have h2 : ((List.finRange N).all fun i => !(x i && y i)) = false := by
      cases hh : ((List.finRange N).all fun i => !(x i && y i)) with
      | false => rfl
      | true => exact absurd (key.mp hh) h
    simp only [h2, Bool.not_false, decide_eq_true_eq]
    omega

/-- **BCW intersection protocol.** For `N ≥ 1` there is a quantum protocol for `INTERSECT_N`
with one-sided error `1/3` that communicates `2T(⌈log₂ N⌉ + 1)` qubits with `T² ≤ 256 N`. -/
theorem bcw_quantum_intersection_ub (hN : 0 < N) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (P : QCommProtocol (Fin N → Bool) (Fin N → Bool) S (BCWChan N) Unit) (T : Nat),
      P.ComputesOneSided (intersectFn N) (1 / 3) ∧
      P.totalQubits = 2 * T * (Nat.clog 2 N + 1) ∧ T ^ 2 ≤ 256 * N := by
  obtain ⟨S, hF, hD, A, hq, hA⟩ := bbht_search hN
  refine ⟨S, hF, hD, bcwCompile hN (· && ·) A, A.queries, ?_,
    (bcw_query_to_comm_simulation hN _ A).2.1, ?_⟩
  · have h := bcw_preserves_oneSided hN (· && ·) A hA
    have hf : (fun x y : Fin N → Bool => searchFn fun i => x i && y i) = intersectFn N := by
      funext x y; exact searchFn_and x y
    rwa [hf] at h
  · exact le_trans (Nat.pow_le_pow_left hq 2) (bbht_queries_sq_le hN)

/-- **BCW disjointness protocol (`bcw_quantum_disjointness_ub`).** For `N ≥ 1` there is a quantum
protocol for `DISJ_N` with error at most `1/3` that accepts every disjoint pair with certainty and
communicates `2T(⌈log₂ N⌉ + 1)` qubits with `T² ≤ 256 N`, that is `O(√N log N)` qubits. -/
theorem bcw_quantum_disjointness_ub (hN : 0 < N) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (P : QCommProtocol (Fin N → Bool) (Fin N → Bool) S (BCWChan N) Unit) (T : Nat),
      P.ComputesWithError (disjFn N) (1 / 3) ∧
      (∀ x y, disjFn N x y = true → P.acceptProb x y = 1) ∧
      P.totalQubits = 2 * T * (Nat.clog 2 N + 1) ∧ T ^ 2 ≤ 256 * N := by
  obtain ⟨S, hF, hD, P, T, hP, hcost, hT⟩ := bcw_quantum_intersection_ub hN
  refine ⟨S, hF, hD, P.negate, T, fun x y => ⟨fun hd => ?_, fun hd => ?_⟩, fun x y hd => ?_,
    hcost, hT⟩
  · rw [QCommProtocol.negate_acceptProb, (hP x y).1 (by simp [intersectFn, hd])]
    norm_num
  · rw [QCommProtocol.negate_acceptProb]
    have := (hP x y).2 (by simp [intersectFn, hd])
    linarith
  · rw [QCommProtocol.negate_acceptProb, (hP x y).1 (by simp [intersectFn, hd])]
    norm_num

end PNP.BCW98GroverDisjointnessProtocolCore
