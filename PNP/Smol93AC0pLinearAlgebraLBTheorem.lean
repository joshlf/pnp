/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smol93ExactModAndMajDegreeCore
import Mathlib.Data.Rat.Defs

/-!
# Smolensky (1993) `AC⁰[p]` Circuit Lower Bounds, Universal `MAJ_n` Theorem, & Sharpness Contrasts

This module assembles the flagship theorems of Roman Smolensky (*On representations by low-degree
polynomials*, *Proceedings of the 34th Annual IEEE Symposium on Foundations of Computer Science
(FOCS '93)*, pp. 130–138, 1993, `doi:10.1109/sfcs.1993.366874`), together with a self-contained
Razborov–Smolensky randomized low-degree `𝔽_p` polynomial approximation theorem for unbounded
fan-in `AC⁰[p]` DAG circuits and exact sharpness/characteristic-contrast witnesses:

1. **Flagship Polynomial-Approximation Lower Bounds (`Section 1`):**
   - `smol93_maj_universal_field_approx_lb`: Over every field `F` of arbitrary characteristic
     (including `𝔽_2`), bundles the agreement ceiling `|S| ≤ binomSum n (d + ⌊n/2⌋)`, exact
     binomial tail `binomSum n (⌈n/2⌉ - 1 - d) ≤ |Sᶜ|`, central-binomial gap, `1/2 - 1/(2c)`
     quantitative error fraction bound, and exact degree lower bound `⌈n/2⌉ ≤ d`.
   - `smol93_mod_q_approx_lb_over_fp`: Over `ZMod p` (`p` prime) for any `q ≥ 2` not a power of
     `p` (in particular every prime `q ≠ p`, plus dedicated `PARITY` over `𝔽_3` and `MOD_3` over
     `𝔽_2` corollaries), bundles the exact binomial-sum error bound, quantitative `Ω_q(1)` error
     fraction bound, and exact degree lower bound `n - (q - 2) ≤ d`.
2. **Self-Contained `AC⁰[p]` DAG Circuits & Razborov–Smolensky Approximation (`Section 2`):**
   - Defines acyclic `AC⁰[p]` DAG circuits `AC0pDagCircuit n p` with unbounded fan-in `bigOr`,
     `bigAnd`, `modP`, `not`, and `const` gates, exact `size` and `depth`.
   - Proves `ac0pDag_razborov_smolensky_approx`: for every prime `p` and error parameter `ℓ ≥ 1`,
     every `AC0pDagCircuit n p` admits a deterministic multilinear polynomial
     `P ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ C.depth)` disagreeing with `C` on at most
     `C.size * 2^n / p^ℓ` inputs (via Fermat's Little Theorem in `ZMod p`, exact single-gate
     hyperplane counting, union bound over `C.size` gates, and Fubini averaging over the finite
     seed space).
3. **Exponential `2^{Ω(n^{1/(2h)})}` `AC⁰[p]` Circuit Lower Bounds (`Section 3`):**
   - `smol93_prob_poly_to_ac0p_circuit_lb`: combines Razborov–Smolensky approximation with
     Smolensky's Hilbert-function bounds to prove `p^ℓ ≤ 4 * S` for `MAJ_n` whenever
     `4 * (2 * (ℓ * (p - 1))^h + 1)^2 ≤ n + 1` (for EVERY prime `p`, including `p = 2`!), and
     `p^ℓ ≤ 4 * 2^(q - 2) * S` for `MOD_q` (`p ≠ q` primes) whenever
     `4 * ((ℓ * (p - 1))^h + 2)^2 ≤ n - (q - 2) + 1`, plus super-polynomial impossibility
     corollaries `smol93_maj_not_in_poly_size_ac0p` and `smol93_modQ_not_in_poly_size_ac0p`.
4. **Sharpness & Characteristic Contrasts (`Section 4`):**
   - `smol93_maj3_exact_deg2_over_f2`: `MAJ_3 = x_0 x_1 + x_1 x_2 + x_0 x_2` has exact degree
     `2 = ⌈3/2⌉` over `ZMod 2`, proving sharpness of Smolensky's `⌈n/2⌉` bound.
   - `smol93_maj3_exact_deg3_over_rat`: `MAJ_3 = x_0 x_1 + x_1 x_2 + x_0 x_2 - 2 x_0 x_1 x_2`
     has exact degree `3` (and cannot be represented in degree `≤ 2`) over `ℚ`.
   - `smol93_parity_deg1_collapse_over_f2`: `PARITY_n = ∑ x_i` collapses to degree `1` over
     `ZMod 2`, contrasting sharply with exact degree `n` over every field of characteristic `≠ 2`.
-/

namespace PNP.Smol93AC0pLinearAlgebraLBTheorem

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore

/-! ## Section 1: Flagship Polynomial-Approximation Lower Bounds -/

/-- **Smolensky (1993) Flagship Theorem 1 — Characteristic-Independent `MAJ_n` Lower Bound:**
Over EVERY field `F` (characteristic `0` or any prime `p`, including `𝔽_2`), every polynomial
`P ∈ PolyLe F n d` agreeing with `MAJ_n` on `S ⊆ Cube n` satisfies:
1. `|S| ≤ binomSum n (d + n / 2)` and `2^n - binomSum n (d + n / 2) ≤ |Sᶜ|`,
2. Exact binomial tail: if `d < (n + 1) / 2`, then `binomSum n ((n + 1) / 2 - 1 - d) ≤ |Sᶜ|`,
3. Central-binomial gap: `2^n ≤ 2 * |Sᶜ| + (2d + 1) * C(n, ⌊n/2⌋)`,
4. Quantitative error fraction: for every `c` with `c^2 * (2d + 1)^2 ≤ n + 1`,
   `(c - 1) * 2^n ≤ 2 * c * |Sᶜ|` (error `≥ 1/2 - 1/(2c)`),
5. Exact representation degree: if `∀ x, P x = majFun F n x`, then `(n + 1) / 2 ≤ d`. -/
theorem smol93_maj_universal_field_approx_lb (F : Type*) [Field F] {n d : Nat}
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = majFun F n x) :
    S.card ≤ binomSum n (d + n / 2) ∧
    2 ^ n - binomSum n (d + n / 2) ≤ Sᶜ.card ∧
    (d < (n + 1) / 2 → binomSum n ((n + 1) / 2 - 1 - d) ≤ Sᶜ.card) ∧
    2 ^ n ≤ 2 * Sᶜ.card + (2 * d + 1) * Nat.choose n (n / 2) ∧
    (∀ c : Nat, c ^ 2 * (2 * d + 1) ^ 2 ≤ n + 1 → (c - 1) * 2 ^ n ≤ 2 * c * Sᶜ.card) ∧
    ((∀ x : Cube n, P x = majFun F n x) → (n + 1) / 2 ≤ d) := by
  have h12 := smol93_maj_agree_and_error_bound F P hP S hagree
  refine ⟨h12.1, h12.2, ?_, ?_, ?_, ?_⟩
  · intro hd
    exact smol93_maj_error_binom_tail F hd P hP S hagree
  · exact smol93_maj_error_central_gap F P hP S hagree
  · intro c hc
    exact smol93_maj_error_fraction_ge F hc P hP S hagree
  · intro hexact
    exact smol93_maj_exact_degree_lb F P hP hexact

/-- **Smolensky (1993) Flagship Theorem 2 — Coprime Prime-Modulus `MOD_q` Over `𝔽_p`:**
For distinct primes `p ≠ q` and `q - 2 ≤ n`, every polynomial `P ∈ PolyLe (ZMod p) n d` agreeing
with `MOD_q` on `S ⊆ Cube n` satisfies:
1. `2^(n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ |Sᶜ|`,
2. Quantitative error fraction: for every `c` with `c^2 * (d + 2)^2 ≤ n - (q - 2) + 1`,
   `(c - 1) * 2^n ≤ 2 * c * 2^(q - 2) * |Sᶜ|`,
3. Exact representation degree: if `∀ x, P x = modQFun (ZMod p) q n x`, then `n - (q - 2) ≤ d`. -/
theorem smol93_mod_q_approx_lb_over_fp {p q n d : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hn : q - 2 ≤ n)
    (P : FuncSpace (ZMod p) n) (hP : P ∈ PolyLe (ZMod p) n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = modQFun (ZMod p) q n x) :
    2 ^ (n - (q - 2)) - binomSum (n - (q - 2)) ((n - (q - 2) + d) / 2) ≤ Sᶜ.card ∧
    (∀ c : Nat, c ^ 2 * (d + 2) ^ 2 ≤ n - (q - 2) + 1 →
      (c - 1) * 2 ^ n ≤ 2 * c * 2 ^ (q - 2) * Sᶜ.card) ∧
    ((∀ x : Cube n, P x = modQFun (ZMod p) q n x) → n - (q - 2) ≤ d) := by
  have hndiv : ¬ p ∣ q := by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hne hpq
  have hqF : (q : ZMod p) ≠ 0 := fun h0 => hndiv ((ZMod.natCast_eq_zero_iff q p).mp h0)
  refine ⟨?_, ?_, ?_⟩
  · exact smol93_modQ_approx_lb (ZMod p) hq.two_le hn hq.two_le (dvd_refl q) hqF P hP S hagree
  · intro c hc
    exact smol93_modQ_error_fraction_ge (ZMod p) hq.two_le hn hq.two_le (dvd_refl q) hqF hc
      P hP S hagree
  · intro hexact
    exact smol93_modQ_exact_degree_lb (ZMod p) hq.two_le hn hq.two_le (dvd_refl q) hqF
      P hP hexact

/-! ## Section 2: Self-Contained `AC⁰[p]` DAG Circuits & Razborov–Smolensky Approximation -/

/-- A single unbounded-fan-in `AC⁰[p]` gate referencing strictly earlier wires in `Fin m`
(`const`, `not`, `bigOr`, `bigAnd`, or `modP` returning `true` iff `p ∤ #{w ∈ ws | wire(w) = true}`). -/
inductive AC0pGateOp (m : Nat) where
  -- Constant Boolean gate (`false` or `true`).
  | const (b : Bool)
  -- Unary negation gate.
  | not (w : Fin m)
  -- Unbounded-fan-in disjunction over a finset of earlier wires.
  | bigOr (ws : Finset (Fin m))
  -- Unbounded-fan-in conjunction over a finset of earlier wires.
  | bigAnd (ws : Finset (Fin m))
  -- Unbounded-fan-in `MOD_p` gate returning `true` iff `p ∤ #{w ∈ ws | wire(w) = true}`.
  | modP (ws : Finset (Fin m))

/-- An acyclic unbounded-fan-in `AC⁰[p]` DAG circuit on `n` Boolean inputs with `numGates` internal
gates (`gates i` reads only wires `< n + i.val`) and output wire `output : Fin (n + numGates)`. -/
structure AC0pDagCircuit (n p : Nat) where
  -- Number of internal gates (`size`).
  numGates : Nat
  -- Gate operations, where gate `i` reads only wires `< n + i.val`.
  gates : (i : Fin numGates) → AC0pGateOp (n + i.val)
  -- Output wire index (either an input wire `< n` or an internal gate wire).
  output : Fin (n + numGates)

/-- Circuit size (number of internal gates). -/
def AC0pDagCircuit.size {n p : Nat} (C : AC0pDagCircuit n p) : Nat :=
  C.numGates

/-- Evaluate wire `w` of an `AC0pDagCircuit n p` on input `x : Cube n`. -/
def AC0pDagCircuit.evalWire {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) : Bool :=
  if h : w.val < n then
    x ⟨w.val, h⟩
  else
    let i : Fin C.numGates := ⟨w.val - n, by omega⟩
    match C.gates i with
    | .const b => b
    | .not u => !(C.evalWire x ⟨u.val, by omega⟩)
    | .bigOr ws => decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
    | .bigAnd ws => decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
    | .modP ws => decide ((ws.filter (fun u => C.evalWire x ⟨u.val, by omega⟩ = true)).card % p ≠ 0)
termination_by w.val

/-- Evaluate the output wire of an `AC0pDagCircuit n p` on input `x : Cube n`. -/
def AC0pDagCircuit.eval {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n) : Bool :=
  C.evalWire x C.output

/-- Depth of wire `w` (counting `bigOr`, `bigAnd`, and `modP` layers; `const` and `not` add `0`). -/
def AC0pDagCircuit.wireDepth {n p : Nat} (C : AC0pDagCircuit n p)
    (w : Fin (n + C.numGates)) : Nat :=
  if _ : w.val < n then
    0
  else
    let i : Fin C.numGates := ⟨w.val - n, by omega⟩
    match C.gates i with
    | .const _ => 0
    | .not u => C.wireDepth ⟨u.val, by omega⟩
    | .bigOr ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
    | .bigAnd ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
    | .modP ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
termination_by w.val

/-- Depth of an `AC0pDagCircuit n p` (depth of its output wire). -/
def AC0pDagCircuit.depth {n p : Nat} (C : AC0pDagCircuit n p) : Nat :=
  C.wireDepth C.output

/-- Finite random seed space assigning `ℓ` independent linear-combination coefficient vectors
in `Fin (n + S) → ZMod p` to each of the `S` gates. -/
abbrev SeedSpace (p n S ℓ : Nat) := Fin S → Fin ℓ → Fin (n + S) → ZMod p

/-- Fermat's Little Theorem indicator in `ZMod p`: `a^(p - 1) = if a = 0 then 0 else 1`. -/
theorem zmod_pow_pred_eq_ite {p : Nat} [Fact p.Prime] (a : ZMod p) :
    a ^ (p - 1) = if a = 0 then 0 else 1 := by
  by_cases ha : a = 0
  · subst ha
    have hpos : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    simp [zero_pow hpos]
  · simp [ha, ZMod.pow_card_sub_one_eq_one ha]

/-- Sum of `boolToField (ZMod p)` indicators equals the cardinality modulo `p`, so raising to
`p - 1` computes `MOD_p` exactly. -/
theorem zmod_modP_pow_exact {p : Nat} [Fact p.Prime] {ι : Type*}
    (ws : Finset ι) (f : ι → Bool) :
    (∑ u ∈ ws, boolToField (ZMod p) (f u)) ^ (p - 1) =
      boolToField (ZMod p) (decide ((ws.filter (fun u => f u = true)).card % p ≠ 0)) := by
  have hsum : (∑ u ∈ ws, boolToField (ZMod p) (f u)) =
      ((ws.filter (fun u => f u = true)).card : ZMod p) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    cases f u <;> simp
  rw [hsum, zmod_pow_pred_eq_ite]
  by_cases hdiv : (ws.filter (fun u => f u = true)).card % p = 0
  · have h0 : ((ws.filter (fun u => f u = true)).card : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_iff_mod_eq_zero.mpr hdiv)
    simp [hdiv, h0]
  · have hne : ((ws.filter (fun u => f u = true)).card : ZMod p) ≠ 0 := fun h0 =>
      hdiv (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp h0))
    simp [hdiv, hne]

/-- Razborov–Smolensky randomized polynomial assigned to wire `w` under seed `ω`. -/
def AC0pDagCircuit.approxWire {n p ℓ : Nat} (C : AC0pDagCircuit n p)
    (ω : SeedSpace p n C.numGates ℓ) (w : Fin (n + C.numGates)) : FuncSpace (ZMod p) n :=
  if h : w.val < n then
    fun x => boolToField (ZMod p) (x ⟨w.val, h⟩)
  else
    let i : Fin C.numGates := ⟨w.val - n, by omega⟩
    match C.gates i with
    | .const b => fun _ => boolToField (ZMod p) b
    | .not u => 1 - C.approxWire ω ⟨u.val, by omega⟩
    | .modP ws => (∑ u ∈ ws, C.approxWire ω ⟨u.val, by omega⟩) ^ (p - 1)
    | .bigOr ws =>
        1 - ∏ t : Fin ℓ,
          (1 - (∑ u ∈ ws, (ω i t ⟨u.val, by omega⟩) • C.approxWire ω ⟨u.val, by omega⟩) ^ (p - 1))
    | .bigAnd ws =>
        ∏ t : Fin ℓ,
          (1 - (∑ u ∈ ws,
            (ω i t ⟨u.val, by omega⟩) • (1 - C.approxWire ω ⟨u.val, by omega⟩)) ^ (p - 1))
termination_by w.val

/-- Degree bound for every wire's Razborov–Smolensky polynomial:
`approxWire C ω w ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ wireDepth C w)`. -/
theorem AC0pDagCircuit.approxWire_mem_polyLe {n p ℓ : Nat} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : AC0pDagCircuit n p) (ω : SeedSpace p n C.numGates ℓ) (w : Fin (n + C.numGates)) :
    C.approxWire ω w ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ C.wireDepth w) := by
  induction hw : w.val using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    unfold AC0pDagCircuit.approxWire AC0pDagCircuit.wireDepth
    split_ifs with hlt
    · simp only [pow_zero]
      exact coord_mem_polyLe (ZMod p) ⟨w.val, hlt⟩
    · dsimp only
      have hi_lt : w.val - n < C.numGates := by omega
      have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
      have hbase : 1 ≤ ℓ * (p - 1) := by simpa using Nat.mul_le_mul hℓ hp1
      cases hg : C.gates ⟨w.val - n, hi_lt⟩ with
      | const b =>
        simp only [pow_zero]
        exact const_mem_polyLe (ZMod p) n 1 (boolToField (ZMod p) b)
      | not u =>
        have hu_lt : u.val < m := by have := u.isLt; dsimp only at this; omega
        have ihu := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
        exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _) ihu
      | modP ws =>
        let dmax := ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
        let D := (ℓ * (p - 1)) ^ dmax
        have hsum_mem : (∑ u ∈ ws, C.approxWire ω ⟨u.val, by omega⟩) ∈ PolyLe (ZMod p) n D := by
          apply Submodule.sum_mem
          intro u hu
          have hu_lt : u.val < m := by have := u.isLt; dsimp only at this; omega
          have ihu := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
          have hd_le : C.wireDepth ⟨u.val, by omega⟩ ≤ dmax :=
            Finset.le_sup (f := fun u : Fin (n + (w.val - n)) => C.wireDepth ⟨u.val, by omega⟩) hu
          exact polyLe_mono (ZMod p) (Nat.pow_le_pow_right hbase hd_le) ihu
        have hpow_mem := polyLe_pow_mem (ZMod p) hsum_mem (p - 1)
        have hdeg_le : (p - 1) * D ≤ (ℓ * (p - 1)) ^ (1 + dmax) := by
          rw [Nat.add_comm 1 dmax, pow_succ, Nat.mul_comm D]
          have h1 : p - 1 ≤ ℓ * (p - 1) := Nat.le_mul_of_pos_left (p - 1) hℓ
          exact Nat.mul_le_mul_right D h1
        exact polyLe_mono (ZMod p) hdeg_le hpow_mem
      | bigOr ws =>
        let dmax := ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
        let D := (ℓ * (p - 1)) ^ dmax
        have hfac : ∀ t : Fin ℓ,
            (1 - (∑ u ∈ ws, (ω ⟨w.val - n, hi_lt⟩ t ⟨u.val, by omega⟩) •
              C.approxWire ω ⟨u.val, by omega⟩) ^ (p - 1)) ∈ PolyLe (ZMod p) n ((p - 1) * D) := by
          intro t
          have hsum_mem : (∑ u ∈ ws, (ω ⟨w.val - n, hi_lt⟩ t ⟨u.val, by omega⟩) •
              C.approxWire ω ⟨u.val, by omega⟩) ∈ PolyLe (ZMod p) n D := by
            apply Submodule.sum_mem
            intro u hu
            have hu_lt : u.val < m := by have := u.isLt; dsimp only at this; omega
            have ihu := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
            have hd_le : C.wireDepth ⟨u.val, by omega⟩ ≤ dmax :=
              Finset.le_sup (f := fun u : Fin (n + (w.val - n)) => C.wireDepth ⟨u.val, by omega⟩) hu
            exact Submodule.smul_mem _ _ (polyLe_mono (ZMod p) (Nat.pow_le_pow_right hbase hd_le) ihu)
          exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _) (polyLe_pow_mem (ZMod p) hsum_mem (p - 1))
        have hprod := polyLe_prod_mem (ZMod p) (Finset.univ : Finset (Fin ℓ))
          (fun t => 1 - (∑ u ∈ ws, (ω ⟨w.val - n, hi_lt⟩ t ⟨u.val, by omega⟩) •
            C.approxWire ω ⟨u.val, by omega⟩) ^ (p - 1))
          (fun _ => (p - 1) * D)
          (fun t _ => hfac t)
        have hsum_deg : (∑ _t : Fin ℓ, (p - 1) * D) = (ℓ * (p - 1)) ^ (1 + dmax) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [Nat.add_comm 1 dmax, pow_succ]
          ring
        rw [hsum_deg] at hprod
        exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _) hprod
      | bigAnd ws =>
        let dmax := ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
        let D := (ℓ * (p - 1)) ^ dmax
        have hfac : ∀ t : Fin ℓ,
            (1 - (∑ u ∈ ws, (ω ⟨w.val - n, hi_lt⟩ t ⟨u.val, by omega⟩) •
              (1 - C.approxWire ω ⟨u.val, by omega⟩)) ^ (p - 1)) ∈
              PolyLe (ZMod p) n ((p - 1) * D) := by
          intro t
          have hsum_mem : (∑ u ∈ ws, (ω ⟨w.val - n, hi_lt⟩ t ⟨u.val, by omega⟩) •
              (1 - C.approxWire ω ⟨u.val, by omega⟩)) ∈ PolyLe (ZMod p) n D := by
            apply Submodule.sum_mem
            intro u hu
            have hu_lt : u.val < m := by have := u.isLt; dsimp only at this; omega
            have ihu := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
            have hd_le : C.wireDepth ⟨u.val, by omega⟩ ≤ dmax :=
              Finset.le_sup (f := fun u : Fin (n + (w.val - n)) => C.wireDepth ⟨u.val, by omega⟩) hu
            have hle_mem := polyLe_mono (ZMod p) (Nat.pow_le_pow_right hbase hd_le) ihu
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n D) hle_mem)
          exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _) (polyLe_pow_mem (ZMod p) hsum_mem (p - 1))
        have hprod := polyLe_prod_mem (ZMod p) (Finset.univ : Finset (Fin ℓ))
          (fun t => 1 - (∑ u ∈ ws, (ω ⟨w.val - n, hi_lt⟩ t ⟨u.val, by omega⟩) •
            (1 - C.approxWire ω ⟨u.val, by omega⟩)) ^ (p - 1))
          (fun _ => (p - 1) * D)
          (fun t _ => hfac t)
        have hsum_deg : (∑ _t : Fin ℓ, (p - 1) * D) = (ℓ * (p - 1)) ^ (1 + dmax) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [Nat.add_comm 1 dmax, pow_succ]
          ring
        rw [hsum_deg] at hprod
        exact hprod

/-- Idealized single-gate evaluation plugging the true Boolean wire values into gate `i`'s
randomized polynomial formula using local coins `r : Fin ℓ → Fin (n + C.numGates) → ZMod p`. -/
def AC0pDagCircuit.idealGateVal {n p ℓ : Nat} (C : AC0pDagCircuit n p)
    (i : Fin C.numGates) (r : Fin ℓ → Fin (n + C.numGates) → ZMod p) (x : Cube n) : ZMod p :=
  match C.gates i with
  | .const b => boolToField (ZMod p) b
  | .not u => 1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)
  | .modP ws => (∑ u ∈ ws, boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) ^ (p - 1)
  | .bigOr ws =>
      1 - ∏ t : Fin ℓ,
        (1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
          boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) ^ (p - 1))
  | .bigAnd ws =>
      ∏ t : Fin ℓ,
        (1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
          (1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩))) ^ (p - 1))

/-- If every gate's idealized local polynomial matches its true Boolean output on `x`, then
every wire `w` satisfies `approxWire C ω w x = boolToField (ZMod p) (evalWire C x w)`. -/
theorem AC0pDagCircuit.approxWire_eq_of_ideal_all {n p ℓ : Nat} (C : AC0pDagCircuit n p)
    (ω : SeedSpace p n C.numGates ℓ) (x : Cube n)
    (hgood : ∀ i : Fin C.numGates,
      C.idealGateVal i (ω i) x = boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩)) :
    ∀ w : Fin (n + C.numGates),
      C.approxWire ω w x = boolToField (ZMod p) (C.evalWire x w) := by
  intro w
  induction hw : w.val using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases hlt : w.val < n
    · unfold AC0pDagCircuit.approxWire AC0pDagCircuit.evalWire
      simp [hlt]
    · have hi_lt : w.val - n < C.numGates := by omega
      let i : Fin C.numGates := ⟨w.val - n, hi_lt⟩
      have hw_eq : w = ⟨n + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hgi := hgood i
      rw [← hw_eq] at hgi
      rw [← hgi]
      unfold AC0pDagCircuit.approxWire AC0pDagCircuit.idealGateVal
      simp only [hlt, ↓reduceDIte]
      dsimp only [i]
      cases hg : C.gates ⟨w.val - n, hi_lt⟩ with
      | const b => rfl
      | not u =>
        have hu_lt : u.val < m := by have := u.isLt; dsimp only at this; omega
        have ihu := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
        simp [ihu]
      | modP ws =>
        simp only [Pi.pow_apply, Finset.sum_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        have hu_lt : u.val < m := by have := u.isLt; omega
        exact ih u.val hu_lt ⟨u.val, by omega⟩ rfl
      | bigOr ws =>
        simp only [Pi.sub_apply, Pi.one_apply, Finset.prod_apply, Pi.pow_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        have hu_lt : u.val < m := by have := u.isLt; omega
        rw [ih u.val hu_lt ⟨u.val, by omega⟩ rfl]
      | bigAnd ws =>
        simp only [Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Finset.prod_congr rfl
        intro t _
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        have hu_lt : u.val < m := by have := u.isLt; omega
        rw [ih u.val hu_lt ⟨u.val, by omega⟩ rfl]

/-- Single-trial hyperplane counting over `ZMod p`: if a vector `v : Fin M → ZMod p` has a
coordinate `j₀` with `v j₀ = 1`, then exactly `1 / p` of all rows `row : Fin M → ZMod p`
satisfy `∑ j ∈ s, row j * v j = 0` (whenever `j₀ ∈ s`). -/
theorem hyperplane_zero_card {p M : Nat} [Fact p.Prime] (s : Finset (Fin M))
    (v : Fin M → ZMod p) (j₀ : Fin M) (hj₀ : j₀ ∈ s) (hv0 : v j₀ = 1) :
    p * (Finset.univ.filter (fun row : Fin M → ZMod p => ∑ j ∈ s, row j * v j = 0)).card =
      Fintype.card (Fin M → ZMod p) := by
  let rest := {j : Fin M // j ≠ j₀}
  have hbij : (Finset.univ.filter (fun row : Fin M → ZMod p => ∑ j ∈ s, row j * v j = 0)).card =
      Fintype.card (rest → ZMod p) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun row _ => fun j : rest => row j.1)
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hEq
      have hsum₁ : ∑ j ∈ s, r₁ j * v j = 0 := (Finset.mem_filter.mp hr₁).2
      have hsum₂ : ∑ j ∈ s, r₂ j * v j = 0 := (Finset.mem_filter.mp hr₂).2
      funext j
      by_cases hj : j = j₀
      · subst j
        rw [← Finset.add_sum_erase s _ hj₀, hv0, mul_one] at hsum₁ hsum₂
        have htail : ∑ k ∈ s.erase j₀, r₁ k * v k = ∑ k ∈ s.erase j₀, r₂ k * v k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
          have hrk : r₁ k = r₂ k := congrFun hEq ⟨k, hne⟩
          rw [hrk]
        rw [htail] at hsum₁
        have hdiff : r₁ j₀ - r₂ j₀ = 0 := by
          calc r₁ j₀ - r₂ j₀ = (r₁ j₀ + ∑ k ∈ s.erase j₀, r₂ k * v k) -
                (r₂ j₀ + ∑ k ∈ s.erase j₀, r₂ k * v k) := by ring
            _ = 0 - 0 := by rw [hsum₁, hsum₂]
            _ = 0 := sub_self 0
        exact sub_eq_zero.mp hdiff
      · exact congrFun hEq ⟨j, hj⟩
    · intro f _
      let row : Fin M → ZMod p := fun j =>
        if h : j = j₀ then -(∑ k ∈ s.erase j₀, (if hk : k = j₀ then 0 else f ⟨k, hk⟩) * v k)
        else f ⟨j, h⟩
      refine ⟨row, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Finset.add_sum_erase s _ hj₀, hv0, mul_one]
        have hrow0 : row j₀ = -(∑ k ∈ s.erase j₀,
            (if hk : k = j₀ then 0 else f ⟨k, hk⟩) * v k) := by simp [row]
        have htail : ∑ k ∈ s.erase j₀, row k * v k =
            ∑ k ∈ s.erase j₀, (if hk : k = j₀ then 0 else f ⟨k, hk⟩) * v k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
          simp [row, hne]
        rw [hrow0, htail, neg_add_cancel]
      · funext ⟨j, hj⟩
        simp [row, hj]
  rw [hbij]
  have hcard_rest : Fintype.card rest + 1 = M := by
    have h1 : Fintype.card rest = (Finset.univ.erase j₀).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext j
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < M := Nat.pos_of_ne_zero fun hM => by subst hM; exact Fin.elim0 j₀
    omega
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  calc p * p ^ Fintype.card rest
      = p ^ (Fintype.card rest + 1) := by rw [pow_succ, mul_comm]
    _ = p ^ M := by rw [hcard_rest]

/-- Multi-trial (`ℓ`-independent) hyperplane counting over `ZMod p`: exactly `1 / p^ℓ` of all
matrices `r : Fin ℓ → Fin M → ZMod p` kill a nonzero binary vector simultaneously in all `ℓ` rows. -/
theorem multi_hyperplane_zero_card {p M ℓ : Nat} [Fact p.Prime] (s : Finset (Fin M))
    (v : Fin M → ZMod p) (j₀ : Fin M) (hj₀ : j₀ ∈ s) (hv0 : v j₀ = 1) :
    p ^ ℓ * (Finset.univ.filter
      (fun r : Fin ℓ → Fin M → ZMod p => ∀ t : Fin ℓ, ∑ j ∈ s, r t j * v j = 0)).card =
      Fintype.card (Fin ℓ → Fin M → ZMod p) := by
  let BadRow : Finset (Fin M → ZMod p) :=
    Finset.univ.filter (fun row : Fin M → ZMod p => ∑ j ∈ s, row j * v j = 0)
  have hpi : (Finset.univ.filter
      (fun r : Fin ℓ → Fin M → ZMod p => ∀ t : Fin ℓ, ∑ j ∈ s, r t j * v j = 0)).card =
      BadRow.card ^ ℓ := by
    have hEq : Finset.univ.filter
        (fun r : Fin ℓ → Fin M → ZMod p => ∀ t : Fin ℓ, ∑ j ∈ s, r t j * v j = 0) =
        Fintype.piFinset (fun _ : Fin ℓ => BadRow) := by
      ext r
      simp [BadRow, Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset]
    simp
  rw [hpi, ← mul_pow, hyperplane_zero_card s v j₀ hj₀ hv0]
  conv_rhs => rw [Fintype.card_fun, Fintype.card_fin]

/-- Unfolding `AC0pDagCircuit.evalWire` at an internal gate wire `w` with index `i`. -/
theorem AC0pDagCircuit.evalWire_gate {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) (hnw : ¬ w.val < n)
    (i : Fin C.numGates) (hi : i = ⟨w.val - n, by omega⟩) :
    C.evalWire x w =
      match C.gates i with
      | .const b => b
      | .not u => !(C.evalWire x ⟨u.val, by omega⟩)
      | .bigOr ws => decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
      | .bigAnd ws => decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
      | .modP ws => decide ((ws.filter (fun u => C.evalWire x ⟨u.val, by omega⟩ = true)).card % p ≠ 0) := by
  subst hi
  conv_lhs => unfold AC0pDagCircuit.evalWire
  simp only [hnw, ↓reduceDIte]

/-- Exact single-gate error bound: for every gate `i` and input `x`, at most a `1 / p^ℓ` fraction
of local coin choices `r` fail to match the true Boolean output of gate `i`. -/
theorem AC0pDagCircuit.single_gate_bad_seed_card {n p ℓ : Nat} [Fact p.Prime]
    (C : AC0pDagCircuit n p) (i : Fin C.numGates) (x : Cube n) :
    p ^ ℓ * (Finset.univ.filter (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
      C.idealGateVal i r x ≠ boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card ≤
      Fintype.card (Fin ℓ → Fin (n + C.numGates) → ZMod p) := by
  have heval_i := C.evalWire_gate x ⟨n + i.val, by omega⟩ (by simp) i
    (Fin.ext (Nat.add_sub_cancel_left n i.val).symm)
  rw [heval_i]
  unfold AC0pDagCircuit.idealGateVal
  cases hg : C.gates i with
  | const b =>
    simp
  | not u =>
    have hnot : 1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩) =
        boolToField (ZMod p) (!(C.evalWire x ⟨u.val, by omega⟩)) :=
      (boolToField_not (ZMod p) _).symm
    simp [hnot]
  | modP ws =>
    have hmod := zmod_modP_pow_exact (p := p) ws (fun u => C.evalWire x ⟨u.val, by omega⟩)
    simp [hmod]
  | bigOr ws =>
    by_cases hex : ∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true
    · rcases hex with ⟨u₀, hu₀, htrue₀⟩
      have hdec : decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true) = true :=
        decide_eq_true ⟨u₀, hu₀, htrue₀⟩
      simp only [hdec, boolToField_true]
      let s : Finset (Fin (n + C.numGates)) := ws.image (fun u => ⟨u.val, by omega⟩)
      let v : Fin (n + C.numGates) → ZMod p := fun w => boolToField (ZMod p) (C.evalWire x w)
      have hsum_eq : ∀ (r : Fin ℓ → Fin (n + C.numGates) → ZMod p) (t : Fin ℓ),
          (∑ u ∈ ws, r t ⟨u.val, by omega⟩ * boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) =
          ∑ w ∈ s, r t w * v w := by
        intro r t
        symm
        apply Finset.sum_image
        intro a _ b _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      have hsub : Finset.univ.filter (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
          (1 - ∏ t : Fin ℓ, (1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) ^ (p - 1))) ≠ 1) ⊆
          Finset.univ.filter (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
            ∀ t : Fin ℓ, ∑ w ∈ s, r t w * v w = 0) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        intro t
        by_contra hnz
        apply hr
        have hfac0 : 1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) ^ (p - 1) = 0 := by
          rw [hsum_eq r t, zmod_pow_pred_eq_ite]
          simp [hnz]
        rw [Finset.prod_eq_zero (Finset.mem_univ t) hfac0, sub_zero]
      have hj₀ : (⟨u₀.val, by omega⟩ : Fin (n + C.numGates)) ∈ s :=
        Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩
      have hv0 : v ⟨u₀.val, by omega⟩ = 1 := by simp [v, htrue₀]
      calc p ^ ℓ * _ ≤ p ^ ℓ * (Finset.univ.filter
              (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
                ∀ t : Fin ℓ, ∑ w ∈ s, r t w * v w = 0)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ = Fintype.card (Fin ℓ → Fin (n + C.numGates) → ZMod p) :=
            multi_hyperplane_zero_card s v ⟨u₀.val, by omega⟩ hj₀ hv0
    · have hdec : decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true) = false :=
        decide_eq_false hex
      simp only [hdec, boolToField_false]
      have hall0 : ∀ r : Fin ℓ → Fin (n + C.numGates) → ZMod p,
          (1 - ∏ t : Fin ℓ, (1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) ^ (p - 1))) = 0 := by
        intro r
        have hinner : ∀ t : Fin ℓ,
            (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
              boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) = 0 := by
          intro t
          apply Finset.sum_eq_zero
          intro u hu
          have hf : C.evalWire x ⟨u.val, by omega⟩ = false :=
            Bool.eq_false_iff.mpr fun ht => hex ⟨u, hu, ht⟩
          rw [hf, boolToField_false, mul_zero]
        have hpos : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
        simp [hinner, zero_pow hpos]
      simp [hall0]
  | bigAnd ws =>
    by_cases hall : ∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true
    · have hdec : decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true) = true :=
        decide_eq_true hall
      simp only [hdec, boolToField_true]
      have hall1 : ∀ r : Fin ℓ → Fin (n + C.numGates) → ZMod p,
          (∏ t : Fin ℓ, (1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            (1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩))) ^ (p - 1))) = 1 := by
        intro r
        have hinner : ∀ t : Fin ℓ,
            (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
              (1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩))) = 0 := by
          intro t
          apply Finset.sum_eq_zero
          intro u hu
          rw [hall u hu, boolToField_true, sub_self, mul_zero]
        have hpos : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
        simp [hinner, zero_pow hpos]
      simp [hall1]
    · have hdec : decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true) = false :=
        decide_eq_false hall
      simp only [hdec, boolToField_false]
      push Not at hall
      rcases hall with ⟨u₀, hu₀, hne₀⟩
      have hfalse₀ : C.evalWire x ⟨u₀.val, by omega⟩ = false := Bool.eq_false_iff.mpr hne₀
      let s : Finset (Fin (n + C.numGates)) := ws.image (fun u => ⟨u.val, by omega⟩)
      let v : Fin (n + C.numGates) → ZMod p := fun w => 1 - boolToField (ZMod p) (C.evalWire x w)
      have hsum_eq : ∀ (r : Fin ℓ → Fin (n + C.numGates) → ZMod p) (t : Fin ℓ),
          (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            (1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩))) =
          ∑ w ∈ s, r t w * v w := by
        intro r t
        symm
        apply Finset.sum_image
        intro a _ b _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      have hsub : Finset.univ.filter (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
          (∏ t : Fin ℓ, (1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            (1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩))) ^ (p - 1))) ≠ 0) ⊆
          Finset.univ.filter (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
            ∀ t : Fin ℓ, ∑ w ∈ s, r t w * v w = 0) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        intro t
        by_contra hnz
        apply hr
        have hfac0 : 1 - (∑ u ∈ ws, r t ⟨u.val, by omega⟩ *
            (1 - boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩))) ^ (p - 1) = 0 := by
          rw [hsum_eq r t, zmod_pow_pred_eq_ite]
          simp [hnz]
        exact Finset.prod_eq_zero (Finset.mem_univ t) hfac0
      have hj₀ : (⟨u₀.val, by omega⟩ : Fin (n + C.numGates)) ∈ s :=
        Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩
      have hv0 : v ⟨u₀.val, by omega⟩ = 1 := by simp [v, hfalse₀]
      calc p ^ ℓ * _ ≤ p ^ ℓ * (Finset.univ.filter
              (fun r : Fin ℓ → Fin (n + C.numGates) → ZMod p =>
                ∀ t : Fin ℓ, ∑ w ∈ s, r t w * v w = 0)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ = Fintype.card (Fin ℓ → Fin (n + C.numGates) → ZMod p) :=
            multi_hyperplane_zero_card s v ⟨u₀.val, by omega⟩ hj₀ hv0

/-- Lifting a single-coordinate subset count from the `i`-th factor of `SeedSpace` to the full
product space `SeedSpace p n S ℓ`. -/
theorem card_filter_proj_seedSpace {p n S ℓ : Nat} [Fact p.Prime] (i : Fin S)
    (P : (Fin ℓ → Fin (n + S) → ZMod p) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun ω : SeedSpace p n S ℓ => P (ω i))).card *
      Fintype.card (Fin ℓ → Fin (n + S) → ZMod p) =
      (Finset.univ.filter P).card * Fintype.card (SeedSpace p n S ℓ) := by
  let A := Fin ℓ → Fin (n + S) → ZMod p
  let rest := {j : Fin S // j ≠ i}
  have hcard_l : (Finset.univ.filter (fun ω : Fin S → A => P (ω i))).card =
      (Finset.univ.filter P).card * Fintype.card (rest → A) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_bij (fun ω _ => (ω i, fun j : rest => ω j.1))
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ hEq
      have h1 : ω₁ i = ω₂ i := congrArg Prod.fst hEq
      have h2 : (fun j : rest => ω₁ j.1) = (fun j : rest => ω₂ j.1) := congrArg Prod.snd hEq
      funext j
      by_cases hj : j = i
      · subst hj; exact h1
      · exact congrFun h2 ⟨j, hj⟩
    · rintro ⟨a, f⟩ haf
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at haf
      refine ⟨fun j => if h : j = i then a else f ⟨j, h⟩, ?_, ?_⟩
      · simp [haf]
      · apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj]
  have hcard_all : Fintype.card (Fin S → A) = Fintype.card A * Fintype.card (rest → A) := by
    have hrest : Fintype.card rest + 1 = S := by
      have h1 : Fintype.card rest = (Finset.univ.erase i).card := by
        rw [Fintype.card_subtype]; congr 1; ext j; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hpos : 0 < S := Nat.pos_of_ne_zero fun hS => by subst hS; exact Fin.elim0 i
      omega
    have hA : Fintype.card (Fin S → A) = Fintype.card A ^ S := by
      rw [Fintype.card_fun, Fintype.card_fin]
    have hR : Fintype.card (rest → A) = Fintype.card A ^ Fintype.card rest :=
      Fintype.card_fun
    calc Fintype.card (Fin S → A)
        = Fintype.card A ^ S := hA
      _ = Fintype.card A ^ (Fintype.card rest + 1) := congrArg (Fintype.card A ^ ·) hrest.symm
      _ = Fintype.card A * Fintype.card A ^ Fintype.card rest := by rw [pow_succ, mul_comm]
      _ = Fintype.card A * Fintype.card (rest → A) := by rw [hR]
  change (Finset.univ.filter (fun ω : Fin S → A => P (ω i))).card * Fintype.card A =
    (Finset.univ.filter P).card * Fintype.card (Fin S → A)
  rw [hcard_l, hcard_all]
  ring

/-- **Razborov–Smolensky Deterministic Low-Degree `𝔽_p` Polynomial Approximation for `AC⁰[p]` DAGs:**
For any prime `p`, error parameter `ℓ ≥ 1`, and `AC0pDagCircuit n p` of size `S` and depth `h`,
there exists a deterministic polynomial `P ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ C.depth)`
whose error set against `C.eval` satisfies `p^ℓ * |errSet| ≤ C.size * 2^n`. -/
theorem ac0pDag_razborov_smolensky_approx {n p ℓ : Nat} [Fact p.Prime] (hℓ : 1 ≤ ℓ)
    (C : AC0pDagCircuit n p) :
    ∃ P ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ C.depth),
      p ^ ℓ * (errSet P (fun x => boolToField (ZMod p) (C.eval x))).card ≤ C.size * 2 ^ n := by
  let Ω := SeedSpace p n C.numGates ℓ
  let A := Fin ℓ → Fin (n + C.numGates) → ZMod p
  have hA_pos : 0 < Fintype.card A := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
    have hp := (Fact.out : p.Prime).pos
    positivity
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_fun]
    exact Nat.pow_pos hA_pos
  have hpoint : ∀ x : Cube n,
      p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
        C.approxWire ω C.output x ≠ boolToField (ZMod p) (C.eval x))).card ≤
        C.size * Fintype.card Ω := by
    intro x
    have hsub : Finset.univ.filter (fun ω : Ω =>
        C.approxWire ω C.output x ≠ boolToField (ZMod p) (C.eval x)) ⊆
        Finset.univ.biUnion (fun i : Fin C.numGates =>
          Finset.univ.filter (fun ω : Ω =>
            C.idealGateVal i (ω i) x ≠
              boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      by_contra hall
      push Not at hall
      exact hω (C.approxWire_eq_of_ideal_all ω x hall C.output)
    have hunion : (Finset.univ.filter (fun ω : Ω =>
        C.approxWire ω C.output x ≠ boolToField (ZMod p) (C.eval x))).card ≤
        ∑ i : Fin C.numGates, (Finset.univ.filter (fun ω : Ω =>
          C.idealGateVal i (ω i) x ≠
            boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hgate : ∀ i : Fin C.numGates,
        p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
          C.idealGateVal i (ω i) x ≠
            boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card ≤
          Fintype.card Ω := by
      intro i
      have hproj := card_filter_proj_seedSpace (p := p) (n := n) (S := C.numGates) (ℓ := ℓ) i
        (fun r => C.idealGateVal i r x ≠
          boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))
      have hsingle := C.single_gate_bad_seed_card (ℓ := ℓ) i x
      have hmul : (p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
          C.idealGateVal i (ω i) x ≠
            boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card) * Fintype.card A ≤
          Fintype.card Ω * Fintype.card A := by
        calc (p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
                C.idealGateVal i (ω i) x ≠
                  boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card) *
              Fintype.card A
            = p ^ ℓ * ((Finset.univ.filter (fun ω : Ω =>
                C.idealGateVal i (ω i) x ≠
                  boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card *
              Fintype.card A) := by ring
          _ = p ^ ℓ * ((Finset.univ.filter (fun r : A =>
                C.idealGateVal i r x ≠
                  boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card *
              Fintype.card Ω) := by rw [hproj]
          _ = (p ^ ℓ * (Finset.univ.filter (fun r : A =>
                C.idealGateVal i r x ≠
                  boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card) *
              Fintype.card Ω := by ring
          _ ≤ Fintype.card A * Fintype.card Ω := Nat.mul_le_mul_right _ hsingle
          _ = Fintype.card Ω * Fintype.card A := by ring
      exact Nat.le_of_mul_le_mul_right hmul hA_pos
    calc p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
            C.approxWire ω C.output x ≠ boolToField (ZMod p) (C.eval x))).card
        ≤ p ^ ℓ * ∑ i : Fin C.numGates, (Finset.univ.filter (fun ω : Ω =>
            C.idealGateVal i (ω i) x ≠
              boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card :=
          Nat.mul_le_mul_left _ hunion
      _ = ∑ i : Fin C.numGates, p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
            C.idealGateVal i (ω i) x ≠
              boolToField (ZMod p) (C.evalWire x ⟨n + i.val, by omega⟩))).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _i : Fin C.numGates, Fintype.card Ω := Finset.sum_le_sum fun i _ => hgate i
      _ = C.size * Fintype.card Ω := by simp [AC0pDagCircuit.size]
  have hfubini : ∑ ω : Ω, (errSet (C.approxWire ω C.output)
        (fun x => boolToField (ZMod p) (C.eval x))).card =
      ∑ x : Cube n, (Finset.univ.filter (fun ω : Ω =>
        C.approxWire ω C.output x ≠ boolToField (ZMod p) (C.eval x))).card := by
    simp only [errSet, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_bound : ∑ ω : Ω, p ^ ℓ * (errSet (C.approxWire ω C.output)
        (fun x => boolToField (ZMod p) (C.eval x))).card ≤
      Fintype.card Ω * (C.size * 2 ^ n) := by
    rw [← Finset.mul_sum, hfubini, Finset.mul_sum]
    calc ∑ x : Cube n, p ^ ℓ * (Finset.univ.filter (fun ω : Ω =>
            C.approxWire ω C.output x ≠ boolToField (ZMod p) (C.eval x))).card
        ≤ ∑ _x : Cube n, C.size * Fintype.card Ω := Finset.sum_le_sum fun x _ => hpoint x
      _ = 2 ^ n * (C.size * Fintype.card Ω) := by
          simp [Fintype.card_bool, Fintype.card_fin]
      _ = Fintype.card Ω * (C.size * 2 ^ n) := by ring
  have hnonempty : (Finset.univ : Finset Ω).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hΩ_pos)
  have hex_good : ∃ ω : Ω,
      p ^ ℓ * (errSet (C.approxWire ω C.output)
        (fun x => boolToField (ZMod p) (C.eval x))).card ≤ C.size * 2 ^ n := by
    by_contra hall
    push Not at hall
    have hgt : Fintype.card Ω * (C.size * 2 ^ n) <
        ∑ ω : Ω, p ^ ℓ * (errSet (C.approxWire ω C.output)
          (fun x => boolToField (ZMod p) (C.eval x))).card := by
      calc Fintype.card Ω * (C.size * 2 ^ n)
          = ∑ _ω : Ω, (C.size * 2 ^ n) := by simp
        _ < ∑ ω : Ω, p ^ ℓ * (errSet (C.approxWire ω C.output)
              (fun x => boolToField (ZMod p) (C.eval x))).card :=
            Finset.sum_lt_sum_of_nonempty hnonempty fun ω _ => hall ω
    omega
  rcases hex_good with ⟨ω, hω⟩
  exact ⟨C.approxWire ω C.output, C.approxWire_mem_polyLe hℓ ω C.output, hω⟩

/-! ## Section 3: Exponential `2^{Ω(n^{1/(2h)})}` `AC⁰[p]` Circuit Lower Bounds -/

/-- **Smolensky (1993) Flagship Theorem 3a — Exponential `AC⁰[p]` Lower Bound for `MAJ_n`:**
For EVERY prime `p` (including `p = 2`!), any `AC0pDagCircuit n p` of depth `≤ h` and size `≤ S`
computing `MAJ_n` satisfies `p^ℓ ≤ 4 * S` for every `ℓ ≥ 1` with
`4 * (2 * (ℓ * (p - 1))^h + 1)^2 ≤ n + 1` (yielding `S = 2^{Ω(n^{1/(2h)})}`). -/
theorem smol93_prob_poly_to_ac0p_maj_circuit_lb {p n h S ℓ : Nat} [Fact p.Prime]
    (hℓ : 1 ≤ ℓ) (hn : 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1)
    (C : AC0pDagCircuit n p) (hdepth : C.depth ≤ h) (hsize : C.size ≤ S)
    (hcomp : ∀ x : Cube n, C.eval x = majBool n x) :
    p ^ ℓ ≤ 4 * S := by
  obtain ⟨P, hPdeg, hPerr⟩ := ac0pDag_razborov_smolensky_approx hℓ C
  have hbase : 1 ≤ ℓ * (p - 1) := by
    simpa using Nat.mul_le_mul hℓ (show 1 ≤ p - 1 by have := (Fact.out : p.Prime).two_le; omega)
  have hPdeg' : P ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ h) :=
    polyLe_mono (ZMod p) (Nat.pow_le_pow_right hbase hdepth) hPdeg
  have hfun : (fun x : Cube n => boolToField (ZMod p) (C.eval x)) = majFun (ZMod p) n := by
    funext x; simp [majFun, hcomp x]
  rw [hfun] at hPerr
  let Ag := agreeSet P (majFun (ZMod p) n)
  have hagree : ∀ x ∈ Ag, P x = majFun (ZMod p) n x := fun x hx => (Finset.mem_filter.mp hx).2
  have hlb := smol93_maj_quarter_error (ZMod p) hn P hPdeg' Ag hagree
  rw [← errSet_eq_compl_agreeSet] at hlb
  have hcomb : 2 ^ n * p ^ ℓ ≤ 2 ^ n * (4 * S) := by
    calc 2 ^ n * p ^ ℓ ≤ 4 * (errSet P (majFun (ZMod p) n)).card * p ^ ℓ :=
            Nat.mul_le_mul_right _ hlb
      _ = 4 * (p ^ ℓ * (errSet P (majFun (ZMod p) n)).card) := by ring
      _ ≤ 4 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 4 hPerr
      _ ≤ 4 * (S * 2 ^ n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hsize)
      _ = 2 ^ n * (4 * S) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

/-- **Smolensky (1993) Flagship Theorem 3b — Exponential `AC⁰[p]` Lower Bound for `MOD_q`:**
For distinct primes `p ≠ q`, any `AC0pDagCircuit n p` of depth `≤ h` and size `≤ S` computing
`MOD_q` (with `q - 2 ≤ n`) satisfies `p^ℓ ≤ 4 * 2^(q - 2) * S` for every `ℓ ≥ 1` with
`4 * ((ℓ * (p - 1))^h + 2)^2 ≤ n - (q - 2) + 1` (yielding `S = 2^{Ω_q(n^{1/(2h)})}`). -/
theorem smol93_prob_poly_to_ac0p_modq_circuit_lb {p q n h S ℓ : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hnq : q - 2 ≤ n)
    (hℓ : 1 ≤ ℓ) (hn : 4 * ((ℓ * (p - 1)) ^ h + 2) ^ 2 ≤ n - (q - 2) + 1)
    (C : AC0pDagCircuit n p) (hdepth : C.depth ≤ h) (hsize : C.size ≤ S)
    (hcomp : ∀ x : Cube n, C.eval x = modQBool q n x) :
    p ^ ℓ ≤ 4 * 2 ^ (q - 2) * S := by
  obtain ⟨P, hPdeg, hPerr⟩ := ac0pDag_razborov_smolensky_approx hℓ C
  have hbase : 1 ≤ ℓ * (p - 1) := by
    simpa using Nat.mul_le_mul hℓ (show 1 ≤ p - 1 by have := (Fact.out : p.Prime).two_le; omega)
  have hPdeg' : P ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ h) :=
    polyLe_mono (ZMod p) (Nat.pow_le_pow_right hbase hdepth) hPdeg
  have hfun : (fun x : Cube n => boolToField (ZMod p) (C.eval x)) = modQFun (ZMod p) q n := by
    funext x; simp [modQFun, hcomp x]
  rw [hfun] at hPerr
  let Ag := agreeSet P (modQFun (ZMod p) q n)
  have hagree : ∀ x ∈ Ag, P x = modQFun (ZMod p) q n x := fun x hx => (Finset.mem_filter.mp hx).2
  have hlb := (smol93_mod_q_approx_lb_over_fp hq hne hnq P hPdeg' Ag hagree).2.1 2 hn
  simp only [Nat.reduceSub, one_mul] at hlb
  rw [← errSet_eq_compl_agreeSet] at hlb
  have hcomb : 2 ^ n * p ^ ℓ ≤ 2 ^ n * (4 * 2 ^ (q - 2) * S) := by
    calc 2 ^ n * p ^ ℓ
        ≤ (2 * 2 * 2 ^ (q - 2) * (errSet P (modQFun (ZMod p) q n)).card) * p ^ ℓ :=
            Nat.mul_le_mul_right _ hlb
      _ = 4 * 2 ^ (q - 2) * (p ^ ℓ * (errSet P (modQFun (ZMod p) q n)).card) := by ring
      _ ≤ 4 * 2 ^ (q - 2) * (C.size * 2 ^ n) := Nat.mul_le_mul_left _ hPerr
      _ ≤ 4 * 2 ^ (q - 2) * (S * 2 ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsize)
      _ = 2 ^ n * (4 * 2 ^ (q - 2) * S) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

/-- **Combined Flagship Theorem 3 (`smol93_prob_poly_to_ac0p_circuit_lb`):**
Bundles both the universal `MAJ_n` exponential `AC⁰[p]` lower bound (for every prime `p`,
including `p = 2`) and the distinct-prime `MOD_q` exponential `AC⁰[p]` lower bound (`p ≠ q`). -/
theorem smol93_prob_poly_to_ac0p_circuit_lb {p : Nat} [Fact p.Prime] :
    (∀ {n h S ℓ : Nat}, 1 ≤ ℓ → 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1 →
      ∀ (C : AC0pDagCircuit n p), C.depth ≤ h → C.size ≤ S →
      (∀ x : Cube n, C.eval x = majBool n x) → p ^ ℓ ≤ 4 * S) ∧
    (∀ {q n h S ℓ : Nat}, q.Prime → p ≠ q → q - 2 ≤ n → 1 ≤ ℓ →
      4 * ((ℓ * (p - 1)) ^ h + 2) ^ 2 ≤ n - (q - 2) + 1 →
      ∀ (C : AC0pDagCircuit n p), C.depth ≤ h → C.size ≤ S →
      (∀ x : Cube n, C.eval x = modQBool q n x) → p ^ ℓ ≤ 4 * 2 ^ (q - 2) * S) :=
  ⟨fun hℓ hn C hd hs hc => smol93_prob_poly_to_ac0p_maj_circuit_lb hℓ hn C hd hs hc,
   fun hq hne hnq hℓ hn C hd hs hc =>
     smol93_prob_poly_to_ac0p_modq_circuit_lb hq hne hnq hℓ hn C hd hs hc⟩

/-- Elementary exponential-beats-polynomial helper: for any constant `A` and exponent `e`,
there exists `ℓ ≥ 1` such that `A * (ℓ + 1)^e < 2^ℓ`. -/
theorem exists_pow_two_gt_poly (A e : Nat) :
    ∃ ℓ : Nat, 1 ≤ ℓ ∧ A * (ℓ + 1) ^ e < 2 ^ ℓ := by
  let s := A + e + 2
  have hs2 : 2 ≤ s := by omega
  let ℓ := (e + 1) * 2 ^ (s + 2)
  have hℓ1 : 1 ≤ ℓ := by
    have : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow _ _ (by decide)
    simpa using Nat.mul_le_mul (show 1 ≤ e + 1 by omega) this
  refine ⟨ℓ, hℓ1, ?_⟩
  have hlin_pow : ∀ k : Nat, 2 ≤ k → 2 * k + 3 ≤ 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1; decide
      · have ih' := ih (by omega)
        have hpos : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ]; omega
        rw [pow_succ]
        omega
  have hlt_pow : ℓ + 1 ≤ 2 ^ (2 ^ (s + 1)) := by
    have h1 : e + 1 ≤ 2 ^ s := by
      have := Nat.lt_two_pow_self (n := s)
      omega
    have h2 : s + (s + 2) + 1 ≤ 2 ^ (s + 1) := by
      have := hlin_pow s hs2
      omega
    calc ℓ + 1 = (e + 1) * 2 ^ (s + 2) + 1 := rfl
      _ ≤ 2 ^ s * 2 ^ (s + 2) + 2 ^ s * 2 ^ (s + 2) := by
          have hmul : (e + 1) * 2 ^ (s + 2) ≤ 2 ^ s * 2 ^ (s + 2) := Nat.mul_le_mul_right _ h1
          have hpos : 1 ≤ 2 ^ s * 2 ^ (s + 2) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
          omega
      _ = 2 ^ (s + (s + 2) + 1) := by rw [← pow_add, pow_succ]; ring
      _ ≤ 2 ^ (2 ^ (s + 1)) := Nat.pow_le_pow_right (by decide) h2
  have hA_le : A < 2 ^ (2 ^ (s + 1)) := by
    have h1 : A < 2 ^ s := lt_trans (by omega) (Nat.lt_two_pow_self (n := s))
    have h2 : s ≤ 2 ^ (s + 1) := le_of_lt (lt_trans (by omega) (Nat.lt_two_pow_self (n := s + 1)))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  have hmain : A * (ℓ + 1) ^ e < (2 ^ (2 ^ (s + 1))) * (2 ^ (2 ^ (s + 1))) ^ e := by
    have hpos : 0 < (2 ^ (2 ^ (s + 1))) ^ e := Nat.pow_pos (Nat.pow_pos (by decide))
    calc A * (ℓ + 1) ^ e
        ≤ A * (2 ^ (2 ^ (s + 1))) ^ e :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left hlt_pow e)
      _ < (2 ^ (2 ^ (s + 1))) * (2 ^ (2 ^ (s + 1))) ^ e := Nat.mul_lt_mul_of_pos_right hA_le hpos
  have hexp : (2 ^ (2 ^ (s + 1))) * (2 ^ (2 ^ (s + 1))) ^ e = 2 ^ ((e + 1) * 2 ^ (s + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hle_ℓ : (e + 1) * 2 ^ (s + 1) ≤ ℓ := by
    dsimp only [ℓ]
    exact Nat.mul_le_mul_left (e + 1) (Nat.pow_le_pow_right (by decide) (by omega))
  exact lt_of_lt_of_le (hexp ▸ hmain) (Nat.pow_le_pow_right (by decide) hle_ℓ)

/-- **Asymptotic Separation (`MAJ ∉ AC⁰[p]` for EVERY Prime `p`):**
For every prime `p` (including `p = 2`), every depth `h`, and every polynomial exponent `k`,
no family of depth-`≤ h`, size-`≤ (n + 2)^k` `AC⁰[p]` DAG circuits computes `MAJ_n` for all `n`. -/
theorem smol93_maj_not_in_poly_size_ac0p (p h k : Nat) [Fact p.Prime]
    (C : (n : Nat) → AC0pDagCircuit n p)
    (hdepth : ∀ n, (C n).depth ≤ h)
    (hsize : ∀ n, (C n).size ≤ (n + 2) ^ k) :
    ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = majBool n x := by
  intro hcomp
  let B := 4 * (3 * (p - 1) ^ h) ^ 2 + 2
  obtain ⟨ℓ, hℓ1, hbig⟩ := exists_pow_two_gt_poly (4 * B ^ k) (2 * h * k)
  let n := 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2
  have hn_cond : 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1 := by omega
  have hlb := smol93_prob_poly_to_ac0p_maj_circuit_lb hℓ1 hn_cond (C n) (hdepth n) (hsize n) (hcomp n)
  have h2le : 2 ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le ℓ
  have hn_le : n + 2 ≤ B * (ℓ + 1) ^ (2 * h) := by
    have h1 : 2 * (ℓ * (p - 1)) ^ h + 1 ≤ 3 * (p - 1) ^ h * (ℓ + 1) ^ h := by
      rw [mul_pow]
      have hℓpow : ℓ ^ h ≤ (ℓ + 1) ^ h := Nat.pow_le_pow_left (by omega) h
      have hmul : ℓ ^ h * (p - 1) ^ h ≤ (p - 1) ^ h * (ℓ + 1) ^ h := by
        rw [Nat.mul_comm ((p - 1) ^ h)]
        exact Nat.mul_le_mul_right _ hℓpow
      have hpos : 1 ≤ (p - 1) ^ h * (ℓ + 1) ^ h := by
        simpa using Nat.mul_le_mul
          (Nat.one_le_pow h (p - 1) (by have := (Fact.out : p.Prime).two_le; omega))
          (Nat.one_le_pow h (ℓ + 1) (by omega))
      nlinarith
    have hsq : (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 ≤
        (3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h) := by
      calc (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2
          ≤ (3 * (p - 1) ^ h * (ℓ + 1) ^ h) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (3 * (p - 1) ^ h) ^ 2 * ((ℓ + 1) ^ h) ^ 2 := by ring
        _ = (3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h) := by
            rw [← pow_mul, Nat.mul_comm h 2]
    have hpos2 : 1 ≤ (ℓ + 1) ^ (2 * h) := Nat.one_le_pow _ _ (by omega)
    calc n + 2 = 4 * (2 * (ℓ * (p - 1)) ^ h + 1) ^ 2 + 2 := rfl
      _ ≤ 4 * ((3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h)) + 2 * (ℓ + 1) ^ (2 * h) := by nlinarith
      _ = B * (ℓ + 1) ^ (2 * h) := by dsimp [B]; ring
  have h4S : 4 * (n + 2) ^ k ≤ 4 * B ^ k * (ℓ + 1) ^ (2 * h * k) := by
    calc 4 * (n + 2) ^ k ≤ 4 * (B * (ℓ + 1) ^ (2 * h)) ^ k :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn_le k)
      _ = 4 * (B ^ k * ((ℓ + 1) ^ (2 * h)) ^ k) := by rw [mul_pow]
      _ = 4 * B ^ k * (ℓ + 1) ^ (2 * h * k) := by rw [← pow_mul]; ring
  omega

/-- **Asymptotic Separation (`MOD_q ∉ AC⁰[p]` for Distinct Primes `p ≠ q`):**
For distinct primes `p ≠ q`, depth `h`, and exponent `k`, no family of depth-`≤ h`,
size-`≤ (n + 2)^k` `AC⁰[p]` DAG circuits computes `MOD_q` for all `n`. -/
theorem smol93_modQ_not_in_poly_size_ac0p (p q h k : Nat) [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q)
    (C : (n : Nat) → AC0pDagCircuit n p)
    (hdepth : ∀ n, (C n).depth ≤ h)
    (hsize : ∀ n, (C n).size ≤ (n + 2) ^ k) :
    ¬ ∀ (n : Nat) (x : Cube n), (C n).eval x = modQBool q n x := by
  intro hcomp
  let B := 4 * (3 * (p - 1) ^ h) ^ 2 + q + 2
  obtain ⟨ℓ, hℓ1, hbig⟩ := exists_pow_two_gt_poly (4 * 2 ^ (q - 2) * B ^ k) (2 * h * k)
  let n := 4 * ((ℓ * (p - 1)) ^ h + 2) ^ 2 + (q - 2)
  have hnq : q - 2 ≤ n := by omega
  have hn_cond : 4 * ((ℓ * (p - 1)) ^ h + 2) ^ 2 ≤ n - (q - 2) + 1 := by omega
  have hlb := smol93_prob_poly_to_ac0p_modq_circuit_lb hq hne hnq hℓ1 hn_cond
    (C n) (hdepth n) (hsize n) (hcomp n)
  have h2le : 2 ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le ℓ
  have hn_le : n + 2 ≤ B * (ℓ + 1) ^ (2 * h) := by
    have h1 : (ℓ * (p - 1)) ^ h + 2 ≤ 3 * (p - 1) ^ h * (ℓ + 1) ^ h := by
      rw [mul_pow]
      have hℓpow : ℓ ^ h ≤ (ℓ + 1) ^ h := Nat.pow_le_pow_left (by omega) h
      have hmul : ℓ ^ h * (p - 1) ^ h ≤ (p - 1) ^ h * (ℓ + 1) ^ h := by
        rw [Nat.mul_comm ((p - 1) ^ h)]
        exact Nat.mul_le_mul_right _ hℓpow
      have hpos : 1 ≤ (p - 1) ^ h * (ℓ + 1) ^ h := by
        simpa using Nat.mul_le_mul
          (Nat.one_le_pow h (p - 1) (by have := (Fact.out : p.Prime).two_le; omega))
          (Nat.one_le_pow h (ℓ + 1) (by omega))
      nlinarith
    have hsq : ((ℓ * (p - 1)) ^ h + 2) ^ 2 ≤
        (3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h) := by
      calc ((ℓ * (p - 1)) ^ h + 2) ^ 2
          ≤ (3 * (p - 1) ^ h * (ℓ + 1) ^ h) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (3 * (p - 1) ^ h) ^ 2 * ((ℓ + 1) ^ h) ^ 2 := by ring
        _ = (3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h) := by
            rw [← pow_mul, Nat.mul_comm h 2]
    have hpos2 : 1 ≤ (ℓ + 1) ^ (2 * h) := Nat.one_le_pow _ _ (by omega)
    have hq2 : 2 ≤ q := hq.two_le
    have hqle : q - 2 + 2 ≤ (q + 2) * (ℓ + 1) ^ (2 * h) := by
      rw [Nat.sub_add_cancel hq2]
      nlinarith
    calc n + 2 = 4 * ((ℓ * (p - 1)) ^ h + 2) ^ 2 + (q - 2 + 2) := by dsimp [n]; omega
      _ ≤ 4 * ((3 * (p - 1) ^ h) ^ 2 * (ℓ + 1) ^ (2 * h)) + (q + 2) * (ℓ + 1) ^ (2 * h) :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hsq) hqle
      _ = B * (ℓ + 1) ^ (2 * h) := by dsimp [B]; ring
  have h4S : 4 * 2 ^ (q - 2) * (n + 2) ^ k ≤ 4 * 2 ^ (q - 2) * B ^ k * (ℓ + 1) ^ (2 * h * k) := by
    calc 4 * 2 ^ (q - 2) * (n + 2) ^ k
        ≤ 4 * 2 ^ (q - 2) * (B * (ℓ + 1) ^ (2 * h)) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le k)
      _ = 4 * 2 ^ (q - 2) * (B ^ k * ((ℓ + 1) ^ (2 * h)) ^ k) := by rw [mul_pow]
      _ = 4 * 2 ^ (q - 2) * B ^ k * (ℓ + 1) ^ (2 * h * k) := by rw [← pow_mul]; ring
  omega

/-! ## Section 4: Sharpness & Characteristic-Contrast Witnesses -/

/-- Exact 3-coordinate expansion of `hammingWeight` on `Cube 3`. -/
theorem hammingWeight_cube3 (x : Cube 3) :
    hammingWeight x = (if x 0 = true then 1 else 0) +
      (if x 1 = true then 1 else 0) + (if x 2 = true then 1 else 0) := by
  dsimp only [hammingWeight]
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- Explicit degree-`2` polynomial `x_0 x_1 + x_1 x_2 + x_0 x_2` computing `MAJ_3` over `𝔽_2`. -/
def maj3PolyF2 : FuncSpace (ZMod 2) 3 :=
  monomialFun (ZMod 2) ({0, 1} : Finset (Fin 3)) +
  monomialFun (ZMod 2) ({1, 2} : Finset (Fin 3)) +
  monomialFun (ZMod 2) ({0, 2} : Finset (Fin 3))

/-- **Sharpness Witness (`MAJ_3` in `𝔽_2` has Exact Degree `2 = ⌈3/2⌉`):**
`maj3PolyF2 ∈ PolyLe (ZMod 2) 3 2` computes `MAJ_3` exactly on `{0, 1}^3`, matching Smolensky's
`⌈n/2⌉` lower bound with zero gap, while no polynomial in `PolyLe (ZMod 2) 3 1` does. -/
theorem smol93_maj3_exact_deg2_over_f2 :
    maj3PolyF2 ∈ PolyLe (ZMod 2) 3 2 ∧
    (∀ x : Cube 3, maj3PolyF2 x = majFun (ZMod 2) 3 x) ∧
    (¬ ∃ P ∈ PolyLe (ZMod 2) 3 1, ∀ x : Cube 3, P x = majFun (ZMod 2) 3 x) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact monomialFun_mem_polyLe (ZMod 2) (by decide)
    · exact monomialFun_mem_polyLe (ZMod 2) (by decide)
    · exact monomialFun_mem_polyLe (ZMod 2) (by decide)
  · intro x
    change monomialFun (ZMod 2) {0, 1} x + monomialFun (ZMod 2) {1, 2} x +
      monomialFun (ZMod 2) {0, 2} x = boolToField (ZMod 2) (majBool 3 x)
    have hm01 : monomialFun (ZMod 2) ({0, 1} : Finset (Fin 3)) x =
        boolToField (ZMod 2) (x 0) * boolToField (ZMod 2) (x 1) := by
      dsimp only [monomialFun]; rw [Finset.prod_pair (by decide)]
    have hm12 : monomialFun (ZMod 2) ({1, 2} : Finset (Fin 3)) x =
        boolToField (ZMod 2) (x 1) * boolToField (ZMod 2) (x 2) := by
      dsimp only [monomialFun]; rw [Finset.prod_pair (by decide)]
    have hm02 : monomialFun (ZMod 2) ({0, 2} : Finset (Fin 3)) x =
        boolToField (ZMod 2) (x 0) * boolToField (ZMod 2) (x 2) := by
      dsimp only [monomialFun]; rw [Finset.prod_pair (by decide)]
    rw [hm01, hm12, hm02, majBool, hammingWeight_cube3]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  · rintro ⟨P, hP, hexact⟩
    have hdeg := smol93_maj_exact_degree_lb (ZMod 2) P hP hexact
    omega

/-- Explicit degree-`3` polynomial `x_0 x_1 + x_1 x_2 + x_0 x_2 - 2 x_0 x_1 x_2` computing
`MAJ_3` over `ℚ`. -/
def maj3PolyRat : FuncSpace ℚ 3 :=
  monomialFun ℚ ({0, 1} : Finset (Fin 3)) +
  monomialFun ℚ ({1, 2} : Finset (Fin 3)) +
  monomialFun ℚ ({0, 2} : Finset (Fin 3)) -
  (2 : ℚ) • monomialFun ℚ ({0, 1, 2} : Finset (Fin 3))

/-- Pointwise evaluation identity: `maj3PolyRat` computes `MAJ_3` exactly over `ℚ`. -/
theorem maj3PolyRat_eq_majFun (x : Cube 3) :
    maj3PolyRat x = majFun ℚ 3 x := by
  change monomialFun ℚ {0, 1} x + monomialFun ℚ {1, 2} x + monomialFun ℚ {0, 2} x -
    2 * monomialFun ℚ {0, 1, 2} x = boolToField ℚ (majBool 3 x)
  have hm01 : monomialFun ℚ ({0, 1} : Finset (Fin 3)) x =
      boolToField ℚ (x 0) * boolToField ℚ (x 1) := by
    dsimp only [monomialFun]; rw [Finset.prod_pair (by decide)]
  have hm12 : monomialFun ℚ ({1, 2} : Finset (Fin 3)) x =
      boolToField ℚ (x 1) * boolToField ℚ (x 2) := by
    dsimp only [monomialFun]; rw [Finset.prod_pair (by decide)]
  have hm02 : monomialFun ℚ ({0, 2} : Finset (Fin 3)) x =
      boolToField ℚ (x 0) * boolToField ℚ (x 2) := by
    dsimp only [monomialFun]; rw [Finset.prod_pair (by decide)]
  have hm012 : monomialFun ℚ ({0, 1, 2} : Finset (Fin 3)) x =
      boolToField ℚ (x 0) * (boolToField ℚ (x 1) * boolToField ℚ (x 2)) := by
    dsimp only [monomialFun]
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  rw [hm01, hm12, hm02, hm012, majBool, hammingWeight_cube3]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- **Characteristic-`0` Contrast (`MAJ_3` in `ℚ` Requires Exact Degree `3`, vs. `2` in `𝔽_2`):**
`maj3PolyRat ∈ PolyLe ℚ 3 3` computes `MAJ_3` exactly over `ℚ`, and NO polynomial in
`PolyLe ℚ 3 2` computes `MAJ_3` over `ℚ`. -/
theorem smol93_maj3_exact_deg3_over_rat :
    maj3PolyRat ∈ PolyLe ℚ 3 3 ∧
    (∀ x : Cube 3, maj3PolyRat x = majFun ℚ 3 x) ∧
    (¬ ∃ P ∈ PolyLe ℚ 3 2, ∀ x : Cube 3, P x = majFun ℚ 3 x) := by
  refine ⟨?_, maj3PolyRat_eq_majFun, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      (Submodule.smul_mem _ (2 : ℚ) ?_)
    · exact monomialFun_mem_polyLe ℚ (by decide)
    · exact monomialFun_mem_polyLe ℚ (by decide)
    · exact monomialFun_mem_polyLe ℚ (by decide)
    · exact monomialFun_mem_polyLe ℚ (by decide)
  · rintro ⟨P, hP, hexact⟩
    rcases (mem_polyLe_iff_exists_coeffs ℚ P).mp hP with ⟨c, hc_out, hP_eq⟩
    have hdiff : (∑ T : Finset (Fin 3), c T • monomialFun ℚ T) = maj3PolyRat := by
      funext x
      rw [← hP_eq, hexact x, maj3PolyRat_eq_majFun x]
    let d : Finset (Fin 3) → ℚ := fun T =>
      if T = {0, 1} then 1
      else if T = {1, 2} then 1
      else if T = {0, 2} then 1
      else if T = {0, 1, 2} then -2
      else 0
    have hmaj_sum : maj3PolyRat = ∑ T : Finset (Fin 3), d T • monomialFun ℚ T := by
      have hall : (Finset.univ : Finset (Finset (Fin 3))) =
          {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} := by decide
      funext x
      rw [Finset.sum_apply, hall]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hd0 : d ∅ = 0 := by decide
      have hd1 : d {0} = 0 := by decide
      have hd2 : d {1} = 0 := by decide
      have hd3 : d {2} = 0 := by decide
      have hd01 : d {0, 1} = 1 := by decide
      have hd12 : d {1, 2} = 1 := by decide
      have hd02 : d {0, 2} = 1 := by decide
      have hd012 : d {0, 1, 2} = -2 := by decide
      rw [hd0, hd1, hd2, hd3, hd01, hd12, hd02, hd012]
      change monomialFun ℚ {0, 1} x + monomialFun ℚ {1, 2} x + monomialFun ℚ {0, 2} x -
        2 * monomialFun ℚ {0, 1, 2} x = _
      ring
    have hzero : ∑ T : Finset (Fin 3), (c T - d T) • monomialFun ℚ T = 0 := by
      calc ∑ T : Finset (Fin 3), (c T - d T) • monomialFun ℚ T
          = (∑ T : Finset (Fin 3), c T • monomialFun ℚ T) -
            (∑ T : Finset (Fin 3), d T • monomialFun ℚ T) := by
              simp [sub_smul, Finset.sum_sub_distrib]
        _ = maj3PolyRat - maj3PolyRat := by rw [hdiff, ← hmaj_sum]
        _ = 0 := sub_self _
    have hli := (Fintype.linearIndependent_iff.mp (monomialFun_linearIndependent ℚ 3))
      (fun T => c T - d T) hzero ({0, 1, 2} : Finset (Fin 3))
    have hc3 : c ({0, 1, 2} : Finset (Fin 3)) = 0 := hc_out {0, 1, 2} (by decide)
    have hd3 : d ({0, 1, 2} : Finset (Fin 3)) = -2 := by decide
    rw [hc3, hd3] at hli
    norm_num at hli

/-- Linear polynomial `∑_i x_i` computing `PARITY_n` over `𝔽_2` in degree `1`. -/
def parityPolyF2 (n : Nat) : FuncSpace (ZMod 2) n :=
  ∑ i : Fin n, (fun x : Cube n => boolToField (ZMod 2) (x i))

/-- **Characteristic-`2` Collapse Contrast (`PARITY_n` in `𝔽_2` vs. Char `≠ 2`):**
1. Over `ZMod 2`, `parityPolyF2 n ∈ PolyLe (ZMod 2) n 1` computes `PARITY_n` **exactly** in
   degree `1`.
2. Over EVERY field `F` with `(2 : F) ≠ 0` (such as `ZMod 3` or `ℚ`), exact representation of
   `PARITY_n` requires degree `n`, and any degree-`d` polynomial has error at least
   `2^n - binomSum n ((n + d) / 2)`. -/
theorem smol93_parity_deg1_collapse_over_f2 (n : Nat) :
    (parityPolyF2 n ∈ PolyLe (ZMod 2) n 1 ∧
      ∀ x : Cube n, parityPolyF2 n x = parityFun (ZMod 2) n x) ∧
    (∀ (F : Type*) [Field F], (2 : F) ≠ 0 → ∀ {d : Nat} (P : FuncSpace F n),
      P ∈ PolyLe F n d →
      (∀ (S : Finset (Cube n)), (∀ x ∈ S, P x = parityFun F n x) →
        2 ^ n - binomSum n ((n + d) / 2) ≤ Sᶜ.card) ∧
      ((∀ x : Cube n, P x = parityFun F n x) → n ≤ d)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => coord_mem_polyLe (ZMod 2) i
  · intro x
    dsimp only [parityPolyF2, parityFun, parityBool]
    rw [Finset.sum_apply]
    have hsum : (∑ i : Fin n, boolToField (ZMod 2) (x i)) = (hammingWeight x : ZMod 2) := by
      dsimp only [hammingWeight]
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases x i <;> simp
    rw [hsum]
    have hmod : (hammingWeight x : ZMod 2) = ((hammingWeight x % 2 : Nat) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod (hammingWeight x) 2]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one (hammingWeight x) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  · intro F _ hchar2 d P hP
    exact ⟨fun S hS => (smol93_parity_approx_lb F hchar2 P hP S hS).2,
           fun hex => smol93_parity_exact_degree_lb F hchar2 P hP hex⟩

end PNP.Smol93AC0pLinearAlgebraLBTheorem
