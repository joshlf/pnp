/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BRSRationalPTFAndMajPPTheorem
import PNP.BKZTodaCollapseBoundedArith
import PNP.Depth3ThresholdCircuitCore
import PNP.ThresholdGateRestrictionCore

/-!
# Atlas: `PP` Is Closed under Intersection (Beigel–Reingold–Spielman 1995)

This capstone collects the formalization of R. Beigel, N. Reingold, D. Spielman, *PP is closed
under intersection*, J. Comput. System Sci. 50(2):191–202, 1995, doi:10.1006/jcss.1995.1017
(preliminary version STOC 1991, pp. 1–9), and connects it to three published modules.

## Pillars

1. **Newman's rational approximation of `sign`** (`PNP.BRSNewmanRationalSignCore`):
   `newman_ratio`, `brs_err_bound`, `brs_sign_rational_exists` (integer polynomials of degree
   `O(log M · log N)` with error `1 / N` on `{±1, …, ±M}`), and the sign combiner
   `brsH_sign`.
2. **Polynomial versus rational degree** (same module):
   `rational_vs_polynomial_sign_separation`: a polynomial needs degree `2m - 1` for error
   below `1 / (2 (m - 1))` on `{±1, …, ±(2m - 1)}`, while the BRS quotient reaches error
   `1 / (2m)` with degree `O(log² m)`.
3. **`PP` closure** (`PNP.BRSPPIntersectionClosureCore`): gap tables closed under sums,
   products and polynomial evaluation; `pp_threshold`, `pp_inter`, `pp_union`, `pp_compl`,
   `pp_and_k`, `pp_or_k`, `pp_maj_k`, `pp_boolean_combination`, and the strict-majority form.
4. **Threshold functions and adaptivity** (`PNP.BRSRationalPTFAndMajPPTheorem`):
   `ptf_threshold_compose`, `rat_threshold_compose`, `and_of_ors_not_ltf`,
   `and_two_ltf_isPTF`, `pp_query_tree`, `brsBits_maj_le`.

## Bridges to published modules

* `PNP.ThresholdGateRestrictionCore`: the `AND` of two arbitrary-weight threshold gates
  (`Gate.fire`) on any source valuation is the sign of one BRS integer
  (`gate_and_sign`).
* `PNP.Depth3ThresholdCircuitCore`: the `AND` of two depth-3 `THR ∘ SYM ∘ AND` circuits is the
  sign of one BRS integer in their top linear forms, with the scale `d` read off from the
  published `topWeight` (`depth3_and_sign`).
* `PNP.BKZTodaCollapseBoundedArith`: Toda's modulus-amplifying polynomials act on gap tables
  through `polyEvalG`, so the counting class of this development carries Toda's
  amplification (`toda_gap_amplification`); this is the step that connects `PP`-style gap
  functions to the `PH ⊆ P^{PP}` landscape.

## Scope

* The `PP` model attaches finite witness tables to inputs; witness-set sizes are tracked
  exactly, verifier running time is not modeled. Every construction is an explicit
  combinator of the given tables.
* Truth-table closure is formalized for a fixed number `k` of queries; its bit bound is
  exponential in `k`, hence polynomial for `k = O(log n)`. Closure under all polynomial-time
  truth-table reductions (Fortnow–Reingold) is not formalized. Non-adaptive majority over `m`
  queries has bits `O(m² b²)`.
* Adaptive query trees of depth `D` are handled with bits polynomial in `2^D`; whether
  `P^{PP} = PP`, and whether `PP = PSPACE`, remain open and are not addressed.
* Newman's constants are explicit: degree `d · t` with `2^d > M` and `3^t > 2N + 1`.

All results use only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace PNP.PPClosureBeigelReingoldSpielmanAtlas

open Finset PNP.BRSNewmanRationalSignCore PNP.BRSPPIntersectionClosureCore
  PNP.BRSRationalPTFAndMajPPTheorem

/-! ## Section 1: The Two-Threshold Sign Lemma -/

/-- **`AND` of two integer thresholds as one sign.** If `|2 (s j - θ j) + 1| < 2^d` for both
`j`, then the BRS integer on the odd values `2 (s j - θ j) + 1` is positive exactly when
`θ₀ ≤ s₀` and `θ₁ ≤ s₁`, and it is never zero. -/
theorem and_two_thresholds_sign (d : ℕ) (s θ : Fin 2 → ℤ)
    (hd : ∀ j, |2 * (s j - θ j) + 1| < 2 ^ d) :
    (0 < brsH 2 d (fun _ => 1) 1 (fun j => 2 * (s j - θ j) + 1) ↔ θ 0 ≤ s 0 ∧ θ 1 ≤ s 1) ∧
      brsH 2 d (fun _ => 1) 1 (fun j => 2 * (s j - θ j) + 1) ≠ 0 := by
  obtain ⟨hiff, hne⟩ := brsH_and_two d (fun j => 2 * (s j - θ j) + 1) (fun j => by omega) hd
  refine ⟨hiff.trans ?_, hne⟩
  constructor
  · rintro ⟨h0, h1⟩; constructor <;> omega
  · rintro ⟨h0, h1⟩; constructor <;> omega

/-! ## Section 2: Bridge to Arbitrary-Weight Threshold Gates -/

open PNP.ThresholdGateRestrictionCore in
/-- **Bridge to `PNP.ThresholdGateRestrictionCore`.** For two threshold gates `g₀, g₁` and any
source valuation `v`, let `y j = 2 (wsum v (g j).wires - (g j).thr) + 1`. If `|y j| < 2^d`, then
the BRS integer on `y` is positive exactly when both gates fire. -/
theorem gate_and_sign {n : ℕ} (g : Fin 2 → Gate n) (v : Src n → Bool) (d : ℕ)
    (hd : ∀ j, |2 * (wsum v (g j).wires - (g j).thr) + 1| < 2 ^ d) :
    0 < brsH 2 d (fun _ => 1) 1 (fun j => 2 * (wsum v (g j).wires - (g j).thr) + 1) ↔
      (g 0).fire v = true ∧ (g 1).fire v = true := by
  rw [(and_two_thresholds_sign d (fun j => wsum v (g j).wires) (fun j => (g j).thr) hd).1]
  simp [Gate.fire]

/-! ## Section 3: Bridge to Depth-3 Threshold Circuits -/

open PNP.Depth3ThresholdCircuitCore in
/-- The odd top value `2 (linForm - θ) + 1` of a depth-3 circuit is bounded by the published
`topWeight`. -/
theorem depth3_odd_le_topWeight {V : Type} (C : Depth3Circuit V) (a : V → Bool) :
    |2 * (C.linForm a - C.θ) + 1| ≤ C.topWeight := by
  have hlin : |C.linForm a| ≤ ∑ j, |C.wt j| := by
    unfold Depth3Circuit.linForm
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have : |boolInt ((C.mid j).eval a)| ≤ 1 := by
      unfold boolInt; split_ifs <;> simp
    have h0 := abs_nonneg (C.wt j)
    nlinarith
  unfold Depth3Circuit.topWeight
  push_cast
  calc |2 * (C.linForm a - C.θ) + 1| = |2 * C.linForm a + (1 - 2 * C.θ)| := by ring_nf
    _ ≤ |2 * C.linForm a| + |1 - 2 * C.θ| := abs_add_le _ _
    _ ≤ 2 * ∑ j, |C.wt j| + |1 - 2 * C.θ| := by
        rw [abs_mul]; norm_num; linarith

open PNP.Depth3ThresholdCircuitCore in
/-- **Bridge to `PNP.Depth3ThresholdCircuitCore`.** For two depth-3 `THR ∘ SYM ∘ AND`
circuits `C₀, C₁` on a common assignment `a`, with `d = log₂ W + 1` for any `W` bounding both
published `topWeight`s, the BRS integer on the odd top values is positive exactly when both
circuits accept. -/
theorem depth3_and_sign {V : Type} (C : Fin 2 → Depth3Circuit V) (a : V → Bool) (W : ℕ)
    (hW : ∀ j, (C j).topWeight ≤ W) :
    0 < brsH 2 (Nat.log 2 W + 1) (fun _ => 1) 1
        (fun j => 2 * ((C j).linForm a - (C j).θ) + 1) ↔
      (C 0).eval a = true ∧ (C 1).eval a = true := by
  have hWd : W < 2 ^ (Nat.log 2 W + 1) := Nat.lt_pow_succ_log_self (by norm_num) W
  have hd : ∀ j, |2 * ((C j).linForm a - (C j).θ) + 1| < 2 ^ (Nat.log 2 W + 1) := by
    intro j
    have h1 := depth3_odd_le_topWeight (C j) a
    have h2 : ((C j).topWeight : ℤ) ≤ W := by exact_mod_cast hW j
    have h3 : (W : ℤ) < 2 ^ (Nat.log 2 W + 1) := by exact_mod_cast hWd
    linarith
  rw [(and_two_thresholds_sign _ (fun j => (C j).linForm a) (fun j => (C j).θ) hd).1]
  simp [Depth3Circuit.eval]

/-! ## Section 4: Bridge to Toda's Amplification Polynomials -/

open PNP.BKZTodaCollapseBoundedArith in
/-- **Bridge to `PNP.BKZTodaCollapseBoundedArith`.** Applying Toda's `k`-fold
modulus-amplifying polynomial to a gap table yields a gap table whose gap is
`todaPoly k (gap G)`. If `m ∣ gap G` then `m^(2^k)` divides the new gap, and if
`m ∣ gap G - 1` then `m^(2^k)` divides the new gap minus one. With coefficients bounded by
`2^ω` the new table uses at most `ω + 3^k (b + 1) + 1 + (3^k + 1)` bits. -/
theorem toda_gap_amplification (k : ℕ) (G : GapTable) {b ω : ℕ} (hG : G.BitsLE b)
    (hc : ∀ i, |(todaPoly k).coeff i| ≤ 2 ^ ω) (m : ℤ) :
    (GapTable.polyEvalG (todaPoly k) G).gap = (todaPoly k).eval G.gap ∧
      (m ∣ G.gap → m ^ (2 ^ k) ∣ (GapTable.polyEvalG (todaPoly k) G).gap) ∧
      (m ∣ G.gap - 1 → m ^ (2 ^ k) ∣ (GapTable.polyEvalG (todaPoly k) G).gap - 1) ∧
      (GapTable.polyEvalG (todaPoly k) G).BitsLE (ω + 3 ^ k * (b + 1) + 1 + (3 ^ k + 1)) := by
  rw [GapTable.gap_polyEvalG]
  refine ⟨rfl, fun h => todaPoly_eval_dvd_zero m _ h k, fun h => todaPoly_eval_dvd_one m _ h k,
    ?_⟩
  have hdeg := todaPoly_natDegree_le k
  refine (GapTable.bits_polyEvalG (todaPoly k) hG hc).mono ?_
  have : (todaPoly k).natDegree * (b + 1) ≤ 3 ^ k * (b + 1) := Nat.mul_le_mul hdeg le_rfl
  omega

/-! ## Section 5: The Atlas -/

/-- The bundled statement of the formalized Beigel–Reingold–Spielman results. -/
structure BRSAtlas : Prop where
  -- Newman's ratio bound on `[1, 2^d)`.
  newman : ∀ (t d : ℕ) (x : ℝ), 1 ≤ x → x < 2 ^ d →
    3 ^ t * |newmanP t d (-x)| ≤ newmanP t d x
  -- Integer polynomials approximating `sign` on `{±1, …, ±M}` within `1 / N`.
  rational_sign : ∀ M N : ℕ, 1 ≤ N → ∃ P Q : Polynomial ℤ,
    P.natDegree ≤ (Nat.log 2 M + 1) * (Nat.log 3 (2 * N + 1) + 1) ∧
    Q.natDegree ≤ (Nat.log 2 M + 1) * (Nat.log 3 (2 * N + 1) + 1) ∧
    (∀ y : ℤ, P.eval (-y) = -P.eval y ∧ Q.eval (-y) = Q.eval y) ∧
    ∀ y : ℤ, y ≠ 0 → |y| ≤ M →
      0 < Q.eval y ∧ |((P.eval y : ℤ) : ℝ) / ((Q.eval y : ℤ) : ℝ) - (Int.sign y : ℝ)| ≤ 1 / N
  -- Polynomials need linear degree for error below `1 / (2 (m - 1))`.
  poly_lower : ∀ m : ℕ, 2 ≤ m → ∀ (P : Polynomial ℝ) (ε : ℝ), 2 * ((m : ℝ) - 1) * ε < 1 →
    (∀ x : ℤ, x ≠ 0 → |x| ≤ 2 * m - 1 → |P.eval (x : ℝ) - (Int.sign x : ℝ)| ≤ ε) →
      2 * m - 1 ≤ P.natDegree
  -- `PP` is closed under intersection.
  inter : ∀ (α : Type) (L₁ L₂ : α → Prop) (b : α → ℕ), PPWith L₁ b → PPWith L₂ b →
    PPWith (fun x => L₁ x ∧ L₂ x) fun x => GapTable.brsBits 2 2 (b x + 2) 0 (b x + 2)
  -- `PP` is closed under union.
  union : ∀ (α : Type) (L₁ L₂ : α → Prop) (b : α → ℕ), PPWith L₁ b → PPWith L₂ b →
    PPWith (fun x => L₁ x ∨ L₂ x) fun x => GapTable.brsBits 2 2 (b x + 2) 0 (b x + 2)
  -- `PP` is closed under complement.
  compl : ∀ (α : Type) (L : α → Prop) (b : α → ℕ), PPWith L b →
    PPWith (fun x => ¬ L x) fun x => b x + 2
  -- `PP` is closed under `k`-fold intersection.
  and_k : ∀ (α : Type) (k : ℕ) (L : Fin k → α → Prop) (b : α → ℕ), (∀ i, PPWith (L i) b) →
    PPWith (fun x => ∀ i, L i x) fun x => andBits k (b x)
  -- `PP` is closed under majority.
  maj_k : ∀ (α : Type) (k : ℕ) (L : Fin k → α → Prop) (b : α → ℕ), (∀ i, PPWith (L i) b) →
    PPWith (fun x => (k : ℤ) < 2 * numTrue fun i => L i x) fun x => andBits k (b x)
  -- Majority over `m` queries keeps the bit bound polynomial.
  maj_poly : ∀ m b : ℕ, andBits m b ≤ 4 * (m + 1) ^ 2 * (b + 3) ^ 2
  -- Adaptive query trees over `PP` stay in `PP`.
  tree : ∀ (α Q : Type) (L : Q → α → Prop) (b : α → ℕ), (∀ q, PPWith (L q) b) →
    ∀ T : QTree Q, PPWith
      (fun x => T.eval (fun q => @decide (L q x) (Classical.propDecidable _)) = true)
      fun x => andBits (2 ^ T.depth) (andBits T.depth (b x + 2))
  -- Linear threshold functions are not closed under `AND`.
  ltf_not_and : ∀ (a : Fin 4 → ℤ) (c : ℤ),
    ¬ ∀ x : Fin 4 → Bool, (andOfOrs x = true ↔ c ≤ ∑ i, a i * cube x i)

/-- The `k`-fold bounds of `pp_and_k` and `pp_maj_k` agree with `andBits`. -/
theorem andBits_eq (k b : ℕ) : GapTable.brsBits k (tOf k) (b + 2) k (b + 2) = andBits k b := rfl

/-- **The Beigel–Reingold–Spielman atlas holds.** -/
theorem brs_atlas : BRSAtlas where
  newman := newman_ratio
  rational_sign := brs_sign_rational_exists
  poly_lower := fun m hm P ε hε h => poly_sign_approx_degree_ge m hm P ε hε h
  inter := fun _ _ _ _ h₁ h₂ => pp_inter h₁ h₂
  union := fun _ _ _ _ h₁ h₂ => pp_union h₁ h₂
  compl := fun _ _ _ h => pp_compl h
  and_k := fun _ k L b hL => by
    have := pp_and_k L b hL
    simpa [Fintype.card_fin, andBits_eq] using this
  maj_k := fun _ k L b hL => by
    have := pp_maj_k L b hL
    simpa [Fintype.card_fin, andBits_eq] using this
  maj_poly := brsBits_maj_le
  tree := fun _ _ L b hL T => pp_query_tree L b hL T
  ltf_not_and := and_of_ors_not_ltf

end PNP.PPClosureBeigelReingoldSpielmanAtlas
