/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS15ProbPolyLowErrorCore

/-!
# OS '15 Crown Jewel `Lemma 3.6`: Disjoint-OR `MOD_q` Exponential Lower Bound & Circuit Combinators

This module formalizes `Lemma 3.6` (both the exact `γ = 0` bound and the average-case `γ > 0`
bound) and the zero-depth-overhead `AC⁰[p]` circuit remapping, gate-padding, and flat polarity
conjunction combinators underpinning `Proposition 3.5` of Igor Carboni Oliveira and Rahul
Santhanam, *Majority is Incompressible by `AC⁰[p]` Circuits*, *30th Conference on Computational
Complexity (CCC 2015)*, LIPIcs Vol. 33, pp. 124–157
(`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*,
`https://eccc.weizmann.ac.il/report/2014/173/`):

1. **Crown Jewel `Lemma 3.6` — Disjoint-OR `AC⁰_d[p]` `MOD_q` Exponential Leap (`Section 1`):**
   - Defines `PairwiseDisjointCircuits` and `disjointOrEval`, and proves a sharp negative control
     (`non_disjoint_fp_sum_wraparound_negctrl`) showing that summing `p` non-disjoint constant-`1`
     circuits over `ZMod p` wraps around to `0 ≠ 1`.
   - Proves `disjoint_or_fp_sum_approx`: for any pairwise-disjoint family `C₁, ..., C_T` of
     `AC⁰_d[p](s)` circuits, the `𝔽_p`-sum `Q = ∑_i Q_i` preserves degree `D` with zero degree
     increase while achieving uniform error at most `T * δ`.
   - Proves `os15_lemma_3_6_exact` (`γ = 0`, dyadic completing-the-square `ε = 1 / 2^m`, yielding
     `n / (log n)^(2d + c) ≤ log₂ T`) and `os15_lemma_3_6_avg_case` (yielding
     `√n / (log n)^(d + c) ≤ log₂ T` under `γ ≤ 1 / (16 * 2^(q - 2))`, with dedicated corollaries
     for `q ∈ {2, 3}` at `γ ≤ 1 / (20 * q)` and arbitrary distinct primes `p ≠ q` at
     `γ ≤ 1 / (100 * 2^(q - 2))`).
2. **Zero-Depth-Overhead `AC⁰[p]` Circuit Remapping, Gate Padding, & Flat Polarity Conjunction
   (`Section 2`):**
   - Proves `remapCircuitInputs` and `remapCircuitInputs_spec`: rewires `M` input
     coordinates to `< N` or Boolean constants via `2 * M` depth-`0` literal/constant buffer gates
     (`u ↦ ⟨N + M + u.val, _⟩`), preserving `.modP` fan-in cardinalities injectively with zero
     depth overhead (`depth = C.depth`).
   - Proves `padCircuitGates` and `andAllCircuits` (`1 ≤ G`): combines `K` subcircuits
     with arbitrary target polarities `pol : Fin K → Bool` into a single `AC0pDagCircuit` of size
     `K * (G + 1) + 1` and depth `≤ d + 1`.

## References

- Igor Carboni Oliveira and Rahul Santhanam (2015), *Majority is Incompressible by `AC⁰[p]`
  Circuits*, *CCC 2015*, LIPIcs Vol. 33, pp. 124–157
  (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*).
- Alexander A. Razborov (1987), *Lower bounds on the size of bounded depth circuits over a
  complete basis with logical addition*, *Mathematical Notes*, 41(4), 333–338.
- Roman Smolensky (1987), *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*, *STOC 1987*, pp. 77–82 (`https://doi.org/10.1145/28395.28404`).
-/

set_option autoImplicit false

namespace PNP.OS15DisjointORModQLowerBoundCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.RS17ProbPolyFormulaCore
open PNP.OS15ProbPolyLowErrorCore

/-! ## Section 1: Elementary Polylog Dominance & Crown Jewel `Lemma 3.6` (Disjoint-OR `MOD_q` LB) -/

/-- Elementary polylogarithmic dominance lemma: for every exponent `E ≥ 1` and every `n ≥ 1`,
`(log n)^(2E) ≤ (4E)^(2E) * √n`, proved purely from `x ≤ exp(x)` raised to power `4E`. -/
theorem polylog_sq_le_const_mul_sqrt (E : Nat) (hE : 1 ≤ E) {n : Nat} (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ (2 * E) ≤ ((4 * E : ℝ) ^ (2 * E)) * Real.sqrt (n : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have h4E_pos : (0 : ℝ) < (4 * E : ℝ) := by positivity
  let x : ℝ := Real.log (n : ℝ) / (4 * E : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg hlog_nn h4E_pos.le
  have hx_exp : x ≤ Real.exp x := by have h := Real.add_one_le_exp x; linarith
  have hpow4 : x ^ (4 * E) ≤ (n : ℝ) := by
    have hp := pow_le_pow_left₀ hx_nn hx_exp (4 * E)
    have hrew : (Real.exp x) ^ (4 * E) = (n : ℝ) := by
      rw [← Real.exp_nat_mul]
      have harg : ((4 * E : Nat) : ℝ) * x = Real.log (n : ℝ) := by
        dsimp only [x]; push_cast; field_simp [ne_of_gt h4E_pos]
      rw [harg, Real.exp_log (by positivity)]
    rwa [hrew] at hp
  have hsq : (x ^ (2 * E)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← pow_mul, show 2 * E * 2 = 4 * E by omega]
    exact hpow4
  have hx2E : x ^ (2 * E) ≤ Real.sqrt (n : ℝ) := le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hdiv : (Real.log (n : ℝ)) ^ (2 * E) / ((4 * E : ℝ) ^ (2 * E)) ≤ Real.sqrt (n : ℝ) := by
    simpa only [x, div_pow] using hx2E
  have hm := (div_le_iff₀ (pow_pos h4E_pos (2 * E))).mp hdiv
  linarith

/-- For every `E : Nat`, `L_min : ℝ`, and `A : ℝ` with `0 < A`, there exists `N₀ : Nat` such that
for all `n ≥ N₀`, `2 ≤ log n`, `L_min ≤ log n`, and `A * (log n)^E ≤ √n`. -/
theorem exists_nat_threshold_polylog_le_sqrt (E : Nat) (L_min : ℝ) {A : ℝ} (hA : 0 < A) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      2 ≤ Real.log (n : ℝ) ∧ L_min ≤ Real.log (n : ℝ) ∧
      A * (Real.log (n : ℝ)) ^ E ≤ Real.sqrt (n : ℝ) := by
  let E' : Nat := max E 1
  have hE' : 1 ≤ E' := le_max_right E 1
  let B : ℝ := max (max 2 L_min) (A * ((4 * E' : ℝ) ^ (2 * E')))
  let N₀ : Nat := Nat.ceil (Real.exp B) + 1
  refine ⟨N₀, fun n hn => ?_⟩
  have hexp_le : Real.exp B ≤ (n : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [N₀] at h2; push_cast at h2; linarith
  have hlog_ge_B : B ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp B]; exact Real.log_le_log (Real.exp_pos B) hexp_le
  have hlog_max : max 2 L_min ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_ge_B
  have hlog_ge2 : 2 ≤ Real.log (n : ℝ) := (le_max_left 2 L_min).trans hlog_max
  have hlog_Lmin : L_min ≤ Real.log (n : ℝ) := (le_max_right 2 L_min).trans hlog_max
  have hdom := polylog_sq_le_const_mul_sqrt E' hE' (n := n) (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hpow_E : (Real.log (n : ℝ)) ^ E ≤ (Real.log (n : ℝ)) ^ E' :=
    pow_le_pow_right₀ hlog_ge1 (le_max_left E 1)
  have hAB : A * ((4 * E' : ℝ) ^ (2 * E')) ≤ (Real.log (n : ℝ)) ^ E' :=
    (le_max_right _ _).trans (hlog_ge_B.trans
      ((pow_one (Real.log (n : ℝ))).symm.le.trans (pow_le_pow_right₀ hlog_ge1 hE')))
  have h4E_pos : (0 : ℝ) < (4 * E' : ℝ) ^ (2 * E') := by positivity
  have hstep : A * (Real.log (n : ℝ)) ^ E' * ((4 * E' : ℝ) ^ (2 * E')) ≤
      Real.sqrt (n : ℝ) * ((4 * E' : ℝ) ^ (2 * E')) := by
    calc A * (Real.log (n : ℝ)) ^ E' * ((4 * E' : ℝ) ^ (2 * E'))
        = (A * ((4 * E' : ℝ) ^ (2 * E'))) * (Real.log (n : ℝ)) ^ E' := by ring
      _ ≤ (Real.log (n : ℝ)) ^ E' * (Real.log (n : ℝ)) ^ E' :=
          mul_le_mul_of_nonneg_right hAB (by positivity)
      _ = (Real.log (n : ℝ)) ^ (2 * E') := by rw [← pow_add, two_mul]
      _ ≤ ((4 * E' : ℝ) ^ (2 * E')) * Real.sqrt (n : ℝ) := hdom
      _ = Real.sqrt (n : ℝ) * ((4 * E' : ℝ) ^ (2 * E')) := mul_comm _ _
  exact ⟨hlog_ge2, hlog_Lmin,
    (mul_le_mul_of_nonneg_left hpow_E hA.le).trans (le_of_mul_le_mul_right hstep h4E_pos)⟩

/-- Semantic pairwise disjointness of a finite family of `AC⁰[p]` circuits: at most one circuit in
the family evaluates to `true` on any input `x ∈ {0, 1}^n`. -/
def PairwiseDisjointCircuits {n p T : Nat} (C : Fin T → AC0pDagCircuit n p) : Prop :=
  ∀ i j : Fin T, i ≠ j → ∀ x : Cube n, ¬ ((C i).eval x = true ∧ (C j).eval x = true)

/-- Boolean disjunction `⋁_{i < T} C_i(x)` of a finite family of `AC⁰[p]` circuits. -/
def disjointOrEval {n p T : Nat} (C : Fin T → AC0pDagCircuit n p) (x : Cube n) : Bool :=
  decide (∃ i : Fin T, (C i).eval x = true)

/-- **Negative Control (`non_disjoint_fp_sum_wraparound_negctrl`):**
Without `PairwiseDisjointCircuits`, summing the exact `𝔽_p` indicator polynomials of `p` identical
constant-`true` circuits wraps around modulo `p` to `0 ≠ 1`, refuting degree-preserving `𝔽_p`-sum
representation of non-disjoint disjunctions. -/
theorem non_disjoint_fp_sum_wraparound_negctrl (p n : Nat) [Fact p.Prime] :
    let C : Fin p → AC0pDagCircuit n p := fun _ =>
      { numGates := 1, gates := fun _ => .const true, output := ⟨n, by omega⟩ }
    (∀ x : Cube n, disjointOrEval C x = true) ∧
    ¬ PairwiseDisjointCircuits C ∧
    (∀ x : Cube n, (∑ i : Fin p, boolToField (ZMod p) ((C i).eval x)) = 0 ∧
      (∑ i : Fin p, boolToField (ZMod p) ((C i).eval x)) ≠
        boolToField (ZMod p) (disjointOrEval C x)) := by
  intro C
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hev : ∀ (i : Fin p) (x : Cube n), (C i).eval x = true := by
    intro i x; unfold AC0pDagCircuit.eval AC0pDagCircuit.evalWire; simp [C]
  have hor : ∀ x : Cube n, disjointOrEval C x = true := fun x =>
    decide_eq_true ⟨⟨0, by omega⟩, hev ⟨0, by omega⟩ x⟩
  refine ⟨hor, ?_, fun x => ?_⟩
  · intro hdisj
    let i₀ : Fin p := ⟨0, by omega⟩
    let i₁ : Fin p := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₀, i₁] at this
    exact hdisj i₀ i₁ hne (fun _ => false) ⟨hev i₀ _, hev i₁ _⟩
  · have hsum0 : (∑ i : Fin p, boolToField (ZMod p) ((C i).eval x)) = 0 := by
      simp [hev, boolToField_true]
    refine ⟨hsum0, ?_⟩
    rw [hsum0, hor x, boolToField_true]; exact zero_ne_one

/-- **Core Disjoint-OR `𝔽_p`-Sum Degree-Preservation Lemma (`disjoint_or_fp_sum_approx`):**
If `C₁, ..., C_T` are pairwise disjoint `AC⁰_d[p](s)` circuits (`d ≥ 1`, `s ≥ 2`) whose union
disagrees with `f : Cube n → Bool` on at most `γ * 2^n` inputs, then for every `0 < δ ≤ 1 / 2`
there exists `Q ∈ PolyLe (ZMod p) n D` of degree
`D = os15Alpha p * (os15Alpha p * Nat.clog 2 s)^(d - 1) * Nat.clog 2 (Nat.ceil (1 / δ))`
disagreeing with `f` on at most `(γ + T * δ) * 2^n` inputs. -/
theorem disjoint_or_fp_sum_approx {n p T d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s)
    (C : Fin T → AC0pDagCircuit n p)
    (hdisj : PairwiseDisjointCircuits C)
    (hdepth : ∀ i : Fin T, (C i).depth ≤ d)
    (hsize : ∀ i : Fin T, (C i).size ≤ s)
    (f : Cube n → Bool) {γ : ℝ}
    (hγ : ((Finset.univ.filter (fun x : Cube n => disjointOrEval C x ≠ f x)).card : ℝ) ≤
      γ * (2 : ℝ) ^ n)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let D := os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d - 1) *
      Nat.clog 2 (Nat.ceil (1 / δ))
    ∃ Q ∈ PolyLe (ZMod p) n D,
      ((errSet Q (fun x => boolToField (ZMod p) (f x))).card : ℝ) ≤
        (γ + (T : ℝ) * (δ : ℝ)) * (2 : ℝ) ^ n := by
  classical
  intro D
  choose Qi hQi_mem hQi_err using fun i : Fin T =>
    os15_prop_3_4_uniform_approx hd hs (C i) (hdepth i) (hsize i) hδ0 hδ1
  let Q : FuncSpace (ZMod p) n := ∑ i : Fin T, Qi i
  refine ⟨Q, Submodule.sum_mem _ fun i _ => hQi_mem i, ?_⟩
  let BadOr : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => disjointOrEval C x ≠ f x)
  let BadPoly : Finset (Cube n) := Finset.univ.biUnion
    (fun i : Fin T => errSet (Qi i) (fun y => boolToField (ZMod p) ((C i).eval y)))
  have hpoint : ∀ x : Cube n, x ∉ BadPoly →
      Q x = boolToField (ZMod p) (disjointOrEval C x) := by
    intro x hx
    have hgood : ∀ i : Fin T, Qi i x = boolToField (ZMod p) ((C i).eval x) := by
      intro i; by_contra hbad; apply hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hbad⟩⟩
    dsimp only [Q]; rw [Finset.sum_apply]
    unfold disjointOrEval
    by_cases hex_i : ∃ i : Fin T, (C i).eval x = true
    · rcases hex_i with ⟨i₀, hi₀⟩
      rw [decide_eq_true (⟨i₀, hi₀⟩ : ∃ i : Fin T, (C i).eval x = true), boolToField_true,
        Finset.sum_eq_single i₀]
      · rw [hgood i₀, hi₀, boolToField_true]
      · intro j _ hji
        have hjf : (C j).eval x = false :=
          Bool.eq_false_iff.mpr fun hjt => hdisj i₀ j hji.symm x ⟨hi₀, hjt⟩
        rw [hgood j, hjf, boolToField_false]
      · intro hni; exact absurd (Finset.mem_univ i₀) hni
    · rw [decide_eq_false hex_i, boolToField_false]
      apply Finset.sum_eq_zero; intro i _
      rw [hgood i, Bool.eq_false_iff.mpr (fun hit => hex_i ⟨i, hit⟩), boolToField_false]
  have hsub : errSet Q (fun x => boolToField (ZMod p) (f x)) ⊆ BadOr ∪ BadPoly := by
    intro x hx
    simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hxp : x ∈ BadPoly
    · exact Finset.mem_union.mpr (Or.inr hxp)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, fun heq => hx (by rw [hpoint x hxp, heq])⟩))
  have hBadPoly_le : (BadPoly.card : ℝ) ≤ (T : ℝ) * ((δ : ℝ) * (2 : ℝ) ^ n) := by
    have h1 : (BadPoly.card : ℝ) ≤
        ∑ i : Fin T, ((errSet (Qi i) (fun y => boolToField (ZMod p) ((C i).eval y))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_sum fun i _ => hQi_err i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hunion_r : ((errSet Q (fun x => boolToField (ZMod p) (f x))).card : ℝ) ≤
      (BadOr.card : ℝ) + (BadPoly.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le BadOr BadPoly)
  linarith

/-- Explicit universal exponent offset `os15Lemma36Const = 7` for `Lemma 3.6` (independent of
primes `p, q`, depth `d`, and polynomial size degree `k`). -/
def os15Lemma36Const : Nat := 7

private theorem clog_le_four_mul_real_log {n k : Nat} (hk : 1 ≤ k) (hn : 16 ≤ n) :
    (Nat.clog 2 (max (n ^ k) 2) : ℝ) ≤ (4 * (k : ℝ)) * Real.log (n : ℝ) := by
  have hnk_ge2 : 2 ≤ n ^ k :=
    (show 2 ≤ 16 by decide).trans (hn.trans ((pow_one n).symm.le.trans
      (Nat.pow_le_pow_right (by omega) hk)))
  rw [max_eq_left hnk_ge2]
  let L := Nat.log 2 n
  have hL4 : 4 ≤ L := by
    have := Nat.log_mono_right (b := 2) hn
    have h16 : Nat.log 2 16 = 4 := by decide
    omega
  have hn_lt : n ≤ 2 ^ (L + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hnk_le : n ^ k ≤ 2 ^ (k * (L + 1)) := by
    calc n ^ k ≤ (2 ^ (L + 1)) ^ k := Nat.pow_le_pow_left hn_lt k
      _ = 2 ^ (k * (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hclog_le : Nat.clog 2 (n ^ k) ≤ 2 * k * L := by
    calc Nat.clog 2 (n ^ k) ≤ k * (L + 1) :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hnk_le
      _ ≤ k * (2 * L) := Nat.mul_le_mul_left k (by omega)
      _ = 2 * k * L := by ring
  have h2L_le_n : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hL_le_2log : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hlog := Real.log_le_log (by positivity) h2L_le_n
    rw [Real.log_pow] at hlog
    nlinarith [real_log_two_ge_half, Nat.cast_nonneg (α := ℝ) L]
  have hcast : (Nat.clog 2 (n ^ k) : ℝ) ≤ (2 * (k : ℝ)) * (L : ℝ) := by
    have : (Nat.clog 2 (n ^ k) : ℝ) ≤ ((2 * k * L : Nat) : ℝ) := by exact_mod_cast hclog_le
    simpa [Nat.cast_mul] using this
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem degree_factor_mn_bounds {p n d k : Nat} [Fact p.Prime]
    (hk : 1 ≤ k) (hn : 16 ≤ n) (hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ))
    (hB_log : (os15Alpha p : ℝ) * ((os15Alpha p : ℝ) * (4 * (k : ℝ))) ^ (max d 1 - 1) ≤
      Real.log (n : ℝ)) :
    let Mn := os15Alpha p * (os15Alpha p * Nat.clog 2 (max (n ^ k) 2)) ^ (max d 1 - 1)
    1 ≤ Mn ∧ (Mn : ℝ) ≤ (Real.log (n : ℝ)) ^ (d + 1) := by
  intro Mn
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hα1 : 1 ≤ os15Alpha p := by
    dsimp only [os15Alpha]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hc1 : 1 ≤ Nat.clog 2 (max (n ^ k) 2) := by
    by_contra h0
    have hcz : Nat.clog 2 (max (n ^ k) 2) = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (max (n ^ k) 2)
    rw [hcz, pow_zero] at hp
    have : 2 ≤ max (n ^ k) 2 := le_max_right _ _
    omega
  refine ⟨Nat.mul_pos hα1 (Nat.pow_pos (Nat.mul_pos hα1 hc1)), ?_⟩
  have hclog := clog_le_four_mul_real_log hk hn
  have hα_nn : (0 : ℝ) ≤ (os15Alpha p : ℝ) := Nat.cast_nonneg _
  have hpow : ((os15Alpha p : ℝ) * (Nat.clog 2 (max (n ^ k) 2) : ℝ)) ^ (max d 1 - 1) ≤
      ((os15Alpha p : ℝ) * (4 * (k : ℝ))) ^ (max d 1 - 1) *
        (Real.log (n : ℝ)) ^ (max d 1 - 1) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc (os15Alpha p : ℝ) * (Nat.clog 2 (max (n ^ k) 2) : ℝ)
        ≤ (os15Alpha p : ℝ) * ((4 * (k : ℝ)) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hclog hα_nn
      _ = ((os15Alpha p : ℝ) * (4 * (k : ℝ))) * Real.log (n : ℝ) := by ring
  have h1 : (Mn : ℝ) ≤ ((os15Alpha p : ℝ) *
      ((os15Alpha p : ℝ) * (4 * (k : ℝ))) ^ (max d 1 - 1)) *
      (Real.log (n : ℝ)) ^ (max d 1 - 1) := by
    dsimp only [Mn]; push_cast
    calc (os15Alpha p : ℝ) *
          ((os15Alpha p : ℝ) * (Nat.clog 2 (max (n ^ k) 2) : ℝ)) ^ (max d 1 - 1)
        ≤ (os15Alpha p : ℝ) *
            (((os15Alpha p : ℝ) * (4 * (k : ℝ))) ^ (max d 1 - 1) *
              (Real.log (n : ℝ)) ^ (max d 1 - 1)) :=
          mul_le_mul_of_nonneg_left hpow hα_nn
      _ = _ := by ring
  calc (Mn : ℝ)
      ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ d :=
        h1.trans (mul_le_mul hB_log (pow_le_pow_right₀ hlog1 (by omega))
          (by positivity) (by positivity))
    _ = (Real.log (n : ℝ)) ^ (d + 1) := by rw [pow_succ']

private theorem clog_le_two_mul_log_div_log2 {T : Nat} (hT : 2 ≤ Nat.clog 2 T) :
    (Nat.clog 2 T : ℝ) ≤ 2 * (Real.log (T : ℝ) / Real.log 2) := by
  let c := Nat.clog 2 T
  have hpow_lt : 2 ^ (c - 1) < T := by
    by_contra hge; push Not at hge
    have hc_le : c ≤ c - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
    omega
  have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (c - 1) ≤ (T : ℝ) by
    exact_mod_cast (le_of_lt hpow_lt))
  rw [Real.log_pow] at hlog
  have hln2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) real_log_two_ge_half
  have hdiv : ((c - 1 : Nat) : ℝ) ≤ Real.log (T : ℝ) / Real.log 2 :=
    (le_div_iff₀ hln2_pos).mpr (by linarith)
  rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one] at hdiv
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hT
  linarith

private theorem clog_mul_pow_two_le (T m : Nat) :
    Nat.clog 2 (T * 2 ^ m) ≤ Nat.clog 2 T + m :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (by rw [pow_add]; exact Nat.mul_le_mul_right (2 ^ m) (Nat.le_pow_clog (by decide) T))

/-- **Crown Jewel `Lemma 3.6(ii)` — Exact Disjoint-OR `AC⁰_d[p]` `MOD_q` Exponential Lower Bound:**
For any distinct primes `p ≠ q`, any depth `d : Nat`, and any polynomial size exponent `k ≥ 1`,
for all `n ≥ N₀`, every pairwise-disjoint family `C : Fin T → AC0pDagCircuit n p` of depth `≤ d`
and size `≤ n^k` whose disjunction computes `MOD_q^n` (`modQZeroBool q n`) exactly satisfies
`1 ≤ T` and `n / (log n)^(2d + os15Lemma36Const) ≤ log₂ T`. -/
theorem os15_lemma_3_6_exact {p q : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q)
    (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ {T : Nat} (C : Fin T → AC0pDagCircuit n p),
      PairwiseDisjointCircuits C →
      (∀ i : Fin T, (C i).depth ≤ d) →
      (∀ i : Fin T, (C i).size ≤ n ^ k) →
      (∀ x : Cube n, disjointOrEval C x = modQZeroBool q n x) →
      1 ≤ T ∧
      (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) ≤
        Real.log (T : ℝ) / Real.log 2 := by
  let d' : Nat := max d 1
  have hd' : 1 ≤ d' := le_max_right d 1
  have hq2 : 2 ≤ q := hq.two_le
  let B_const : ℝ := (os15Alpha p : ℝ) * ((os15Alpha p : ℝ) * (4 * (k : ℝ))) ^ (d' - 1)
  let L_min : ℝ := max B_const (65536 * (q : ℝ) ^ 2)
  let A_big : ℝ := ((q : ℝ) + 12) * 16384 * (q : ℝ) ^ 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_threshold_polylog_le_sqrt (2 * d + os15Lemma36Const)
    L_min (show 0 < A_big by positivity)
  refine ⟨max N₁ (2 * q + 64), fun n hn T C hdisj hdepth hsize hexact => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_q : 2 * q + 64 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hlog2, hLmin, hdom_sqrt⟩ := hN₁ n hn1
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (by positivity)
  have hdom_n : A_big * (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) ≤ (n : ℝ) :=
    hdom_sqrt.trans hsqrt_le_n
  have hT_pos : 1 ≤ T := by
    by_contra hT0
    have hTz : T = 0 := by omega
    subst hTz
    have hEq := hexact (fun _ => false)
    simp [disjointOrEval, modQZeroBool, hammingWeight] at hEq
  refine ⟨hT_pos, ?_⟩
  let s : Nat := max (n ^ k) 2
  let Mn : Nat := os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d' - 1)
  obtain ⟨hMn_pos, hMn_le_log⟩ := degree_factor_mn_bounds (p := p) (d := d) hk
    (show 16 ≤ n by omega) hlog1 ((le_max_left _ _).trans hLmin)
  let denom : ℝ := 16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2
  have hdenom_pos : 0 < denom := by
    have : (1 : ℝ) ≤ (Mn : ℝ) := by exact_mod_cast hMn_pos
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    positivity
  let x_arg : ℝ := (n : ℝ) / denom
  let m : Nat := Nat.floor x_arg
  have hMn2 : (Mn : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ (2 * d + 2) := by
    calc (Mn : ℝ) ^ 2 ≤ ((Real.log (n : ℝ)) ^ (d + 1)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg Mn) hMn_le_log 2
      _ = (Real.log (n : ℝ)) ^ (2 * d + 2) := by
          rw [← pow_mul, show (d + 1) * 2 = 2 * d + 2 by omega]
  have hx_ge : (q : ℝ) + 12 ≤ x_arg := by
    rw [le_div_iff₀ hdenom_pos]
    have hpow_le : (Real.log (n : ℝ)) ^ (2 * d + 2) ≤
        (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) :=
      pow_le_pow_right₀ hlog1 (by dsimp only [os15Lemma36Const]; omega)
    calc ((q : ℝ) + 12) * denom
        = A_big * (Mn : ℝ) ^ 2 := by dsimp only [denom, A_big]; ring
      _ ≤ A_big * (Real.log (n : ℝ)) ^ (2 * d + 2) :=
          mul_le_mul_of_nonneg_left hMn2 (by positivity)
      _ ≤ A_big * (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (n : ℝ) := hdom_n
  have hm_ge_q10 : q + 10 ≤ m := by
    have hfl : (q + 12 : Nat) ≤ m := Nat.le_floor (by push_cast; exact hx_ge)
    omega
  have hm_le_n : m ≤ n := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg n) (by
    have h1 : 1 ≤ 16384 * q ^ 2 * Mn ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.pow_pos hMn_pos)
    dsimp only [denom]; exact_mod_cast h1))
  let δ : ℚ := 1 / ((T : ℚ) * (2 : ℚ) ^ m)
  have hδ0 : 0 < δ := by
    have : (1 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT_pos
    positivity
  have hδ1 : δ ≤ 1 / 2 := by
    dsimp only [δ]; apply one_div_le_one_div_of_le (by norm_num)
    have hT1 : (1 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT_pos
    have hm1 : (2 : ℚ) ≤ (2 : ℚ) ^ m :=
      (pow_one (2 : ℚ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith
  have hγ0 : ((Finset.univ.filter (fun x : Cube n =>
      disjointOrEval C x ≠ modQZeroBool q n x)).card : ℝ) ≤ 0 * (2 : ℝ) ^ n := by
    have hemp : Finset.univ.filter (fun x : Cube n =>
        disjointOrEval C x ≠ modQZeroBool q n x) = ∅ := by ext x; simp [hexact x]
    simp [hemp]
  obtain ⟨Q, hQ_mem, hQ_err⟩ := disjoint_or_fp_sum_approx hd' (le_max_right _ _) C hdisj
    (fun i => (hdepth i).trans (le_max_left d 1))
    (fun i => (hsize i).trans (le_max_left _ 2))
    (modQZeroBool q n) hγ0 hδ0 hδ1
  have hceil_eq : Nat.ceil (1 / δ) = T * 2 ^ m := by
    have hinv : (1 : ℚ) / δ = ((T * 2 ^ m : Nat) : ℚ) := by
      dsimp only [δ]; push_cast; field_simp
    rw [hinv, Nat.ceil_natCast]
  rw [hceil_eq] at hQ_mem
  have hQ_mem' : Q ∈ PolyLe (ZMod p) n (Mn * (Nat.clog 2 T + m)) :=
    polyLe_mono (ZMod p) (Nat.mul_le_mul_left Mn (clog_mul_pow_two_le T m)) hQ_mem
  let ε : ℝ := 1 / (2 : ℝ) ^ m
  have herr_ε : ((errSet Q (modQZeroFun (ZMod p) q n)).card : ℝ) ≤ ε * (2 : ℝ) ^ n := by
    have hTδ : (0 : ℝ) + (T : ℝ) * (δ : ℝ) = ε := by
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [δ, ε]; push_cast; field_simp [hT_ne]; ring
    change ((errSet Q (fun x => boolToField (ZMod p) (modQZeroBool q n x))).card : ℝ) ≤ _
    rw [← hTδ]; exact hQ_err
  have hε_lo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm_le_n)
  have hε_hi : ε ≤ 1 / (8 * (2 : ℝ) ^ (q - 2)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h8 : (8 : ℝ) * (2 : ℝ) ^ (q - 2) = (2 : ℝ) ^ (q + 1) := by
      rw [show q + 1 = 3 + (q - 2) by omega, pow_add]; norm_num
    rw [h8]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdeg_lb := os15_prop_3_3_modQZero_low_error_deg_lb hq hne hn_q hε_lo hε_hi Q hQ_mem' herr_ε
  have hlog_eps : (m : ℝ) / 2 ≤ Real.log (1 / ε) := by
    have hinv : 1 / ε = (2 : ℝ) ^ m := by dsimp only [ε]; field_simp
    rw [hinv, Real.log_pow]
    nlinarith [real_log_two_ge_half, Nat.cast_nonneg (α := ℝ) m]
  have hsqrt_lb : ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2)) ≤
      (Mn : ℝ) * (Nat.clog 2 T : ℝ) + (Mn : ℝ) * (m : ℝ) := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_eps (Nat.cast_nonneg n))
    calc ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2))
        ≤ ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((Mn * (Nat.clog 2 T + m) : Nat) : ℝ) := hdeg_lb
      _ = (Mn : ℝ) * (Nat.clog 2 T : ℝ) + (Mn : ℝ) * (m : ℝ) := by push_cast; ring
  have hm_le_x : (m : ℝ) ≤ x_arg := Nat.floor_le (by positivity)
  have hsub_term : (Mn : ℝ) * (m : ℝ) ≤
      ((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2)) := by
    have hsq : ((Mn : ℝ) * (m : ℝ)) ^ 2 ≤
        (((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2))) ^ 2 := by
      have hrhs : (((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2))) ^ 2 =
          ((n : ℝ) * (m : ℝ)) / (2048 * (q : ℝ) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
      rw [hrhs]
      have hm_mul : (m : ℝ) * denom ≤ (n : ℝ) := (le_div_iff₀ hdenom_pos).mp hm_le_x
      have h1 : ((Mn : ℝ) * (m : ℝ)) ^ 2 * (16384 * (q : ℝ) ^ 2) ≤ (n : ℝ) * (m : ℝ) := by
        calc ((Mn : ℝ) * (m : ℝ)) ^ 2 * (16384 * (q : ℝ) ^ 2)
            = (m : ℝ) * ((m : ℝ) * denom) := by dsimp only [denom]; ring
          _ ≤ (m : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hm_mul (Nat.cast_nonneg m)
          _ = (n : ℝ) * (m : ℝ) := mul_comm _ _
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hclog_step : ((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2)) ≤
      (Mn : ℝ) * (Nat.clog 2 T : ℝ) := by
    have h2x : ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2)) =
        2 * (((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt ((n : ℝ) * ((m : ℝ) / 2))) := by ring
    linarith
  have hx_half_le_m : x_arg / 2 ≤ (m : ℝ) := by
    have hlt1 : x_arg - 1 < (m : ℝ) := Nat.sub_one_lt_floor x_arg
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hclog_lb : (n : ℝ) / (8192 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2) ≤ (Nat.clog 2 T : ℝ) := by
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hMn_ge1 : (1 : ℝ) ≤ (Mn : ℝ) := by exact_mod_cast hMn_pos
    have hsqrt_x : (n : ℝ) / (256 * (q : ℝ) * (Mn : ℝ)) ≤
        Real.sqrt ((n : ℝ) * ((m : ℝ) / 2)) := by
      have h1 : (n : ℝ) * (x_arg / 4) ≤ (n : ℝ) * ((m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
      have hsq_eq : ((n : ℝ) / (256 * (q : ℝ) * (Mn : ℝ))) ^ 2 = (n : ℝ) * (x_arg / 4) := by
        dsimp only [x_arg, denom]
        field_simp [show (q : ℝ) ≠ 0 by linarith, show (Mn : ℝ) ≠ 0 by linarith]; ring
      rw [← hsq_eq] at h1
      exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt h1)
    have h2 : (n : ℝ) / (8192 * (q : ℝ) ^ 2 * (Mn : ℝ)) ≤ (Mn : ℝ) * (Nat.clog 2 T : ℝ) := by
      have hlhs : ((1 : ℝ) / (32 * (q : ℝ))) * ((n : ℝ) / (256 * (q : ℝ) * (Mn : ℝ))) =
          (n : ℝ) / (8192 * (q : ℝ) ^ 2 * (Mn : ℝ)) := by ring
      rw [← hlhs]
      exact (mul_le_mul_of_nonneg_left hsqrt_x (by positivity)).trans hclog_step
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (show (0 : ℝ) < 8192 * (q : ℝ) ^ 2 * (Mn : ℝ) by positivity)).mp h2
    linarith
  have hclog_ge2 : 2 ≤ Nat.clog 2 T := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) / (8192 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2) := by
      have : ((q : ℝ) + 12) ≤ (n : ℝ) / (16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2) := hx_ge
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hden2 : (n : ℝ) / (8192 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2) =
          2 * ((n : ℝ) / (16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2)) := by ring
      linarith
    exact_mod_cast h1.trans hclog_lb
  have h2_logT := clog_le_two_mul_log_div_log2 hclog_ge2
  have hden_le_pow : 16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) := by
    have hq_log : 65536 * (q : ℝ) ^ 2 ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hLmin
    calc 16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2
        ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (2 * d + 2) :=
          mul_le_mul (by linarith [sq_nonneg (q : ℝ)]) hMn2 (by positivity) (by positivity)
      _ = (Real.log (n : ℝ)) ^ (2 * d + 3) := by rw [← pow_succ']
      _ ≤ (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) :=
          pow_le_pow_right₀ hlog1 (by dsimp only [os15Lemma36Const]; omega)
  have hfinal2 : 2 * ((n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const)) ≤
      (Nat.clog 2 T : ℝ) := by
    have h1 : (n : ℝ) / (Real.log (n : ℝ)) ^ (2 * d + os15Lemma36Const) ≤
        (n : ℝ) / (16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have : (1 : ℝ) ≤ (Mn : ℝ) := by exact_mod_cast hMn_pos
        positivity) hden_le_pow
    have h2 : 2 * ((n : ℝ) / (16384 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2)) =
        (n : ℝ) / (8192 * (q : ℝ) ^ 2 * (Mn : ℝ) ^ 2) := by ring
    linarith
  linarith

/-- **Crown Jewel `Lemma 3.6(i)` — Average-Case Disjoint-OR `AC⁰_d[p]` `MOD_q` Lower Bound:**
For any distinct primes `p ≠ q`, any depth `d : Nat`, and any polynomial size exponent `k ≥ 1`,
for all `n ≥ N₀`, every pairwise-disjoint family `C : Fin T → AC0pDagCircuit n p` of depth `≤ d`
and size `≤ n^k` whose disjunction approximates `MOD_q^n` (`modQZeroBool q n`) within uniform error
`γ ≤ 1 / (16 * 2^(q - 2))` satisfies `1 ≤ T` and
`√n / (log n)^(d + os15Lemma36Const) ≤ log₂ T`. -/
theorem os15_lemma_3_6_avg_case {p q : Nat} [Fact p.Prime] (hq : q.Prime) (hne : p ≠ q)
    (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ {T : Nat} (C : Fin T → AC0pDagCircuit n p) {γ : ℝ},
      PairwiseDisjointCircuits C →
      (∀ i : Fin T, (C i).depth ≤ d) →
      (∀ i : Fin T, (C i).size ≤ n ^ k) →
      γ ≤ 1 / (16 * (2 : ℝ) ^ (q - 2)) →
      ((Finset.univ.filter (fun x : Cube n =>
        disjointOrEval C x ≠ modQZeroBool q n x)).card : ℝ) ≤ γ * (2 : ℝ) ^ n →
      1 ≤ T ∧
      Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) ≤
        Real.log (T : ℝ) / Real.log 2 := by
  let d' : Nat := max d 1
  have hd' : 1 ≤ d' := le_max_right d 1
  have hq2 : 2 ≤ q := hq.two_le
  let B_const : ℝ := (os15Alpha p : ℝ) * ((os15Alpha p : ℝ) * (4 * (k : ℝ))) ^ (d' - 1)
  let L_min : ℝ := max B_const (128 * (q : ℝ))
  let A_big : ℝ := max (32 * (q : ℝ) * ((q : ℝ) + 4)) (128 * (q : ℝ))
  obtain ⟨N₁, hN₁⟩ := exists_nat_threshold_polylog_le_sqrt (d + os15Lemma36Const)
    L_min (show 0 < A_big by positivity)
  refine ⟨max N₁ (2 * q + 64), fun n hn T C γ hdisj hdepth hsize hγ_hi hγ_err => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_q : 2 * q + 64 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hlog2, hLmin, hdom_sqrt⟩ := hN₁ n hn1
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  let ε_tot : ℝ := 1 / (8 * (2 : ℝ) ^ (q - 2))
  have hlo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε_tot := by
    apply one_div_le_one_div_of_le (by positivity)
    have h8 : (8 : ℝ) * (2 : ℝ) ^ (q - 2) = (2 : ℝ) ^ (q + 1) := by
      rw [show q + 1 = 3 + (q - 2) by omega, pow_add]; norm_num
    rw [h8]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (1 / ε_tot) := by
    have h1 : (4 : ℝ) ≤ 1 / ε_tot := by
      dsimp only [ε_tot]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num)
      field_simp; linarith
    have h2 := Real.log_le_log (by norm_num) h1
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h2
    push_cast at h2; linarith [real_log_two_ge_half]
  have hT_pos : 1 ≤ T := by
    by_contra hT0
    have hTz : T = 0 := by omega
    subst hTz
    have herr0 : ((errSet (0 : FuncSpace (ZMod p) n) (modQZeroFun (ZMod p) q n)).card : ℝ) ≤
        ε_tot * (2 : ℝ) ^ n := by
      have heq : errSet (0 : FuncSpace (ZMod p) n) (modQZeroFun (ZMod p) q n) =
          Finset.univ.filter (fun x : Cube n => disjointOrEval C x ≠ modQZeroBool q n x) := by
        ext x
        have hd0 : disjointOrEval C x = false := by simp [disjointOrEval]
        unfold errSet modQZeroFun
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd0, Pi.zero_apply]
        cases modQZeroBool q n x <;> simp
      rw [heq]
      have hγ_le8 : γ ≤ ε_tot := hγ_hi.trans (one_div_le_one_div_of_le (by positivity) (by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
        linarith))
      exact hγ_err.trans (mul_le_mul_of_nonneg_right hγ_le8 (by positivity))
    have hlb0 := os15_prop_3_3_modQZero_low_error_deg_lb hq hne hn_q hlo (le_refl _)
      (0 : FuncSpace (ZMod p) n) (Submodule.zero_mem (PolyLe (ZMod p) n 0)) herr0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (1 / ε_tot)) :=
      Real.sqrt_pos.mpr (mul_pos hn_pos (lt_of_lt_of_le (by norm_num) hlog_ge1))
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hpos_lhs : 0 < ((1 : ℝ) / (16 * (q : ℝ))) *
        Real.sqrt ((n : ℝ) * Real.log (1 / ε_tot)) := by positivity
    simp only [Nat.cast_zero] at hlb0
    linarith
  refine ⟨hT_pos, ?_⟩
  let s : Nat := max (n ^ k) 2
  let Mn : Nat := os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d' - 1)
  obtain ⟨hMn_pos, hMn_le_log⟩ := degree_factor_mn_bounds (p := p) (d := d) hk
    (show 16 ≤ n by omega) hlog1 ((le_max_left _ _).trans hLmin)
  let δ : ℚ := 1 / ((T : ℚ) * (2 : ℚ) ^ (q + 2))
  have hδ0 : 0 < δ := by
    have : (1 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT_pos
    positivity
  have hδ1 : δ ≤ 1 / 2 := by
    dsimp only [δ]; apply one_div_le_one_div_of_le (by norm_num)
    have hT1 : (1 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT_pos
    have h2pow : (2 : ℚ) ≤ (2 : ℚ) ^ (q + 2) :=
      (pow_one (2 : ℚ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith
  obtain ⟨Q, hQ_mem, hQ_err⟩ := disjoint_or_fp_sum_approx hd' (le_max_right _ _) C hdisj
    (fun i => (hdepth i).trans (le_max_left d 1))
    (fun i => (hsize i).trans (le_max_left _ 2))
    (modQZeroBool q n) hγ_err hδ0 hδ1
  have hceil_eq : Nat.ceil (1 / δ) = T * 2 ^ (q + 2) := by
    have hinv : (1 : ℚ) / δ = ((T * 2 ^ (q + 2) : Nat) : ℚ) := by
      dsimp only [δ]; push_cast; field_simp
    rw [hinv, Nat.ceil_natCast]
  rw [hceil_eq] at hQ_mem
  have hQ_mem' : Q ∈ PolyLe (ZMod p) n (Mn * (Nat.clog 2 T + (q + 2))) :=
    polyLe_mono (ZMod p) (Nat.mul_le_mul_left Mn (clog_mul_pow_two_le T (q + 2))) hQ_mem
  have herr_tot : ((errSet Q (modQZeroFun (ZMod p) q n)).card : ℝ) ≤ ε_tot * (2 : ℝ) ^ n := by
    have hTδ : (T : ℝ) * (δ : ℝ) = 1 / (16 * (2 : ℝ) ^ (q - 2)) := by
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h16 : (2 : ℝ) ^ (q + 2) = 16 * (2 : ℝ) ^ (q - 2) := by
        rw [show q + 2 = 4 + (q - 2) by omega, pow_add]; norm_num
      dsimp only [δ]; push_cast; rw [h16]; field_simp [hT_ne]
    have hsum_le : γ + (T : ℝ) * (δ : ℝ) ≤ ε_tot := by
      rw [hTδ]; dsimp only [ε_tot]
      have : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
      have h1 : 1 / (16 * (2 : ℝ) ^ (q - 2)) + 1 / (16 * (2 : ℝ) ^ (q - 2)) =
          1 / (8 * (2 : ℝ) ^ (q - 2)) := by field_simp; ring
      linarith
    exact (show ((errSet Q (modQZeroFun (ZMod p) q n)).card : ℝ) ≤ _ from hQ_err).trans
      (mul_le_mul_of_nonneg_right hsum_le (by positivity))
  have hdeg_lb := os15_prop_3_3_modQZero_low_error_deg_lb hq hne hn_q hlo (le_refl _)
    Q hQ_mem' herr_tot
  have hsqrt_step : ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt (n : ℝ) ≤
      (Mn : ℝ) * (Nat.clog 2 T : ℝ) + (Mn : ℝ) * ((q : ℝ) + 2) := by
    have h1 := Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg n) hlog_ge1)
    calc ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt (n : ℝ)
        ≤ ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε_tot)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((Mn * (Nat.clog 2 T + (q + 2)) : Nat) : ℝ) := hdeg_lb
      _ = (Mn : ℝ) * (Nat.clog 2 T : ℝ) + (Mn : ℝ) * ((q : ℝ) + 2) := by push_cast; ring
  have hpow_le : (Real.log (n : ℝ)) ^ (d + 1) ≤ (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) :=
    pow_le_pow_right₀ hlog1 (by dsimp only [os15Lemma36Const]; omega)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hrem_le : (Mn : ℝ) * ((q : ℝ) + 2) ≤ ((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt (n : ℝ) := by
    have hm : (32 * (q : ℝ)) * ((Mn : ℝ) * ((q : ℝ) + 2)) ≤ Real.sqrt (n : ℝ) := by
      calc (32 * (q : ℝ)) * ((Mn : ℝ) * ((q : ℝ) + 2))
          ≤ (32 * (q : ℝ) * ((q : ℝ) + 4)) * (Real.log (n : ℝ)) ^ (d + 1) := by
            have hsub : (Mn : ℝ) * ((q : ℝ) + 2) ≤
                ((q : ℝ) + 4) * (Real.log (n : ℝ)) ^ (d + 1) := by
              have : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ (d + 1) := by positivity
              nlinarith
            calc (32 * (q : ℝ)) * ((Mn : ℝ) * ((q : ℝ) + 2))
                ≤ (32 * (q : ℝ)) * (((q : ℝ) + 4) * (Real.log (n : ℝ)) ^ (d + 1)) :=
                  mul_le_mul_of_nonneg_left hsub (by positivity)
              _ = _ := by ring
        _ ≤ A_big * (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) :=
            mul_le_mul (le_max_left _ _) hpow_le (by positivity) (by positivity)
        _ ≤ Real.sqrt (n : ℝ) := hdom_sqrt
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hclog_step : ((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt (n : ℝ) ≤
      (Mn : ℝ) * (Nat.clog 2 T : ℝ) := by
    have h2x : ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt (n : ℝ) =
        2 * (((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt (n : ℝ)) := by ring
    linarith
  have hclog_ge2 : 2 ≤ Nat.clog 2 T := by
    have h1 : (Mn : ℝ) * 2 ≤ ((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt (n : ℝ) := by
      have hm : (64 * (q : ℝ)) * (Mn : ℝ) ≤ Real.sqrt (n : ℝ) := by
        calc (64 * (q : ℝ)) * (Mn : ℝ)
            ≤ (128 * (q : ℝ)) * (Real.log (n : ℝ)) ^ (d + 1) := by
              have : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ (d + 1) := by positivity
              nlinarith
          _ ≤ A_big * (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) :=
              mul_le_mul (le_max_right _ _) hpow_le (by positivity) (by positivity)
          _ ≤ Real.sqrt (n : ℝ) := hdom_sqrt
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    have hMn_pos_r : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn_pos
    exact_mod_cast le_of_mul_le_mul_left (h1.trans hclog_step) hMn_pos_r
  have h2_logT := clog_le_two_mul_log_div_log2 hclog_ge2
  have hden_le : 64 * (q : ℝ) * (Mn : ℝ) ≤ (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) := by
    have hq_log : 128 * (q : ℝ) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hLmin
    calc 64 * (q : ℝ) * (Mn : ℝ)
        ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (d + 1) :=
          mul_le_mul (by linarith) hMn_le_log (by positivity) (by positivity)
      _ = (Real.log (n : ℝ)) ^ (d + 2) := by rw [← pow_succ']
      _ ≤ (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) :=
          pow_le_pow_right₀ hlog1 (by dsimp only [os15Lemma36Const]; omega)
  have hMn_pos_r : (0 : ℝ) < (Mn : ℝ) := by exact_mod_cast hMn_pos
  have h1 : Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) ≤
      Real.sqrt (n : ℝ) / (64 * (q : ℝ) * (Mn : ℝ)) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_le
  have h2 : 2 * (Real.sqrt (n : ℝ) / (64 * (q : ℝ) * (Mn : ℝ))) ≤ (Nat.clog 2 T : ℝ) := by
    rw [show 2 * (Real.sqrt (n : ℝ) / (64 * (q : ℝ) * (Mn : ℝ))) =
        (((1 : ℝ) / (32 * (q : ℝ))) * Real.sqrt (n : ℝ)) / (Mn : ℝ) by ring]
    exact (div_le_iff₀ hMn_pos_r).mpr (by linarith)
  linarith

/-- Verbatim `Lemma 3.6(i)` for `q ∈ {2, 3}` (`p ≠ q`) under `γ ≤ 1 / (20 * q)`. -/
theorem os15_lemma_3_6_avg_case_q_two_or_three {p q : Nat} [Fact p.Prime]
    (hq : q = 2 ∨ q = 3) (hne : p ≠ q) (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ {T : Nat} (C : Fin T → AC0pDagCircuit n p) {γ : ℝ},
      PairwiseDisjointCircuits C →
      (∀ i : Fin T, (C i).depth ≤ d) →
      (∀ i : Fin T, (C i).size ≤ n ^ k) →
      γ ≤ 1 / (20 * (q : ℝ)) →
      ((Finset.univ.filter (fun x : Cube n =>
        disjointOrEval C x ≠ modQZeroBool q n x)).card : ℝ) ≤ γ * (2 : ℝ) ^ n →
      1 ≤ T ∧
      Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) ≤
        Real.log (T : ℝ) / Real.log 2 := by
  rcases hq with rfl | rfl
  · obtain ⟨N₀, hN₀⟩ := os15_lemma_3_6_avg_case (p := p) Nat.prime_two hne d k hk
    exact ⟨N₀, fun n hn T C γ hd hdep hsz hγ herr =>
      hN₀ n hn C hd hdep hsz (hγ.trans (by norm_num)) herr⟩
  · obtain ⟨N₀, hN₀⟩ := os15_lemma_3_6_avg_case (p := p) Nat.prime_three hne d k hk
    exact ⟨N₀, fun n hn T C γ hd hdep hsz hγ herr =>
      hN₀ n hn C hd hdep hsz (hγ.trans (by norm_num)) herr⟩

/-- General-prime `Lemma 3.6(i)` for arbitrary distinct primes `p ≠ q` under
`γ ≤ 1 / (100 * 2^(q - 2))`. -/
theorem os15_lemma_3_6_avg_case_arbitrary_prime {p q : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (d k : Nat) (hk : 1 ≤ k) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ {T : Nat} (C : Fin T → AC0pDagCircuit n p) {γ : ℝ},
      PairwiseDisjointCircuits C →
      (∀ i : Fin T, (C i).depth ≤ d) →
      (∀ i : Fin T, (C i).size ≤ n ^ k) →
      γ ≤ 1 / (100 * (2 : ℝ) ^ (q - 2)) →
      ((Finset.univ.filter (fun x : Cube n =>
        disjointOrEval C x ≠ modQZeroBool q n x)).card : ℝ) ≤ γ * (2 : ℝ) ^ n →
      1 ≤ T ∧
      Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (d + os15Lemma36Const) ≤
        Real.log (T : ℝ) / Real.log 2 := by
  obtain ⟨N₀, hN₀⟩ := os15_lemma_3_6_avg_case (p := p) hq hne d k hk
  refine ⟨N₀, fun n hn T C γ hd hdep hsz hγ herr =>
    hN₀ n hn C hd hdep hsz (hγ.trans ?_) herr⟩
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
  linarith

/-! ## Section 2: Zero-Depth-Overhead Circuit Remapping, Gate Padding, & Polarity Conjunction -/

/-- Unfolds `C.evalWire x w` at a primary input wire `w` (`w.val < n`). -/
theorem evalWire_input {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) (hw : w.val < n) :
    C.evalWire x w = x ⟨w.val, hw⟩ := by
  unfold AC0pDagCircuit.evalWire; simp [hw]

/-- Unfolds `C.wireDepth w` at a primary input wire `w` (`w.val < n`). -/
theorem wireDepth_input {n p : Nat} (C : AC0pDagCircuit n p)
    (w : Fin (n + C.numGates)) (hw : w.val < n) :
    C.wireDepth w = 0 := by
  unfold AC0pDagCircuit.wireDepth; simp [hw]

/-- Unfolds `C.evalWire x w` at an internal gate wire `w` (`¬ w.val < n`) with gate index
`i = ⟨w.val - n, _⟩`. -/
theorem evalWire_gate {n p : Nat} (C : AC0pDagCircuit n p) (x : Cube n)
    (w : Fin (n + C.numGates)) (hnw : ¬ w.val < n) (i : Fin C.numGates)
    (hi : i = ⟨w.val - n, by omega⟩) :
    C.evalWire x w =
      match C.gates i with
      | .const b => b
      | .not u => !(C.evalWire x ⟨u.val, by omega⟩)
      | .bigOr ws => decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
      | .bigAnd ws => decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
      | .modP ws =>
          decide ((ws.filter (fun u => C.evalWire x ⟨u.val, by omega⟩ = true)).card % p ≠ 0) := by
  subst hi
  conv_lhs => unfold AC0pDagCircuit.evalWire
  simp only [hnw, ↓reduceDIte]
  cases C.gates ⟨w.val - n, by omega⟩ <;> rfl

/-- Unfolds `C.wireDepth w` at an internal gate wire `w` (`¬ w.val < n`) with gate index
`i = ⟨w.val - n, _⟩`. -/
theorem wireDepth_gate {n p : Nat} (C : AC0pDagCircuit n p)
    (w : Fin (n + C.numGates)) (hnw : ¬ w.val < n) (i : Fin C.numGates)
    (hi : i = ⟨w.val - n, by omega⟩) :
    C.wireDepth w =
      match C.gates i with
      | .const _ => 0
      | .not u => C.wireDepth ⟨u.val, by omega⟩
      | .bigOr ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
      | .bigAnd ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
      | .modP ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩) := by
  subst hi
  conv_lhs => unfold AC0pDagCircuit.wireDepth
  simp only [hnw, ↓reduceDIte]
  cases C.gates ⟨w.val - n, by omega⟩ <;> rfl

/-- Evaluates an input-source wiring `src : Fin M → Fin N ⊕ Bool` on `x : Cube N`. -/
def evalInputSrc {M N : Nat} (src : Fin M → Fin N ⊕ Bool) (x : Cube N) : Cube M :=
  fun j => match src j with
    | .inl idx => x idx
    | .inr b => b

/-- **Zero-Depth-Overhead Input & Constant Remapping (`remapCircuitInputs`):**
Rewires the `M` input coordinates of `C : AC0pDagCircuit M p` to inputs `< N` or Boolean constants
via `2 * M` depth-`0` literal/constant buffer gates (`u ↦ ⟨N + M + u.val, _⟩`), preserving `.modP`
fan-in cardinalities injectively and keeping `depth = C.depth` with zero depth increase. -/
def remapCircuitInputs {M N p : Nat} (C : AC0pDagCircuit M p)
    (src : Fin M → Fin N ⊕ Bool) : AC0pDagCircuit N p where
  numGates := 2 * M + C.numGates
  gates := fun idx =>
    if h1 : idx.val < M then
      match src ⟨idx.val, h1⟩ with
      | .inl j => .not ⟨j.val, by omega⟩
      | .inr _ => .const false
    else if h2 : idx.val < 2 * M then
      match src ⟨idx.val - M, by omega⟩ with
      | .inl _ => .not ⟨N + (idx.val - M), by omega⟩
      | .inr b => .const b
    else
      let k : Fin C.numGates := ⟨idx.val - 2 * M, by omega⟩
      have hk_bound : ∀ u : Fin (M + k.val), N + M + u.val < N + idx.val := by
        intro u; have hu := u.isLt; dsimp only [k] at hu; omega
      match C.gates k with
      | .const b => .const b
      | .not u => .not ⟨N + M + u.val, hk_bound u⟩
      | .bigOr ws => .bigOr (ws.image (fun u => ⟨N + M + u.val, hk_bound u⟩))
      | .bigAnd ws => .bigAnd (ws.image (fun u => ⟨N + M + u.val, hk_bound u⟩))
      | .modP ws => .modP (ws.image (fun u => ⟨N + M + u.val, hk_bound u⟩))
  output := ⟨N + M + C.output.val, by omega⟩

/-- Gate size of `remapCircuitInputs C src` is `2 * M + C.size`. -/
theorem remapCircuitInputs_size {M N p : Nat} (C : AC0pDagCircuit M p)
    (src : Fin M → Fin N ⊕ Bool) :
    (remapCircuitInputs C src).size = 2 * M + C.size := rfl

private theorem remapInputs_wire_spec {M N p : Nat} (C : AC0pDagCircuit M p)
    (src : Fin M → Fin N ⊕ Bool) (x : Cube N) (w : Fin (M + C.numGates)) :
    (remapCircuitInputs C src).evalWire x
        ⟨N + M + w.val, by dsimp [remapCircuitInputs]; omega⟩ =
      C.evalWire (evalInputSrc src x) w ∧
    (remapCircuitInputs C src).wireDepth
        ⟨N + M + w.val, by dsimp [remapCircuitInputs]; omega⟩ =
      C.wireDepth w := by
  let Cr := remapCircuitInputs C src
  suffices ∀ (m : Nat) (w : Fin (M + C.numGates)), w.val = m →
      Cr.evalWire x ⟨N + M + w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩ =
        C.evalWire (evalInputSrc src x) w ∧
      Cr.wireDepth ⟨N + M + w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩ =
        C.wireDepth w from
    this w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm
    by_cases hlt : w.val < M
    · have hc_ev : C.evalWire (evalInputSrc src x) w = evalInputSrc src x ⟨w.val, hlt⟩ := by
        unfold AC0pDagCircuit.evalWire; simp [hlt]
      have hc_dep : C.wireDepth w = 0 := by unfold AC0pDagCircuit.wireDepth; simp [hlt]
      let w' : Fin (N + Cr.numGates) :=
        ⟨N + M + w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩
      have hw'_val : w'.val = N + M + w.val := rfl
      have hnw' : ¬ w'.val < N := by omega
      let i₁ : Fin Cr.numGates :=
        ⟨M + w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩
      have hi₁_val : i₁.val = M + w.val := rfl
      have hi₁ : i₁ = ⟨w'.val - N, by omega⟩ := Fin.ext (by dsimp only [i₁, w']; omega)
      have hev1 := evalWire_gate Cr x w' hnw' i₁ hi₁
      have hdep1 := wireDepth_gate Cr w' hnw' i₁ hi₁
      have hgate1 : Cr.gates i₁ =
          match src ⟨w.val, hlt⟩ with
          | .inl _ => .not ⟨N + w.val, by omega⟩
          | .inr b => .const b := by
        dsimp only [Cr, remapCircuitInputs, i₁]
        have hn1 : ¬ (M + w.val < M) := by omega
        have hy2 : M + w.val < 2 * M := by omega
        simp only [hn1, ↓reduceDIte, hy2, Nat.add_sub_cancel_left]
      cases hsrc : src ⟨w.val, hlt⟩ with
      | inr b =>
        rw [hsrc] at hgate1
        refine ⟨by rw [hev1, hgate1, hc_ev]; simp [evalInputSrc, hsrc], ?_⟩
        rw [hdep1, hgate1, hc_dep]
      | inl idx =>
        rw [hsrc] at hgate1
        let w₀ : Fin (N + Cr.numGates) :=
          ⟨N + w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩
        have hw₀_val : w₀.val = N + w.val := rfl
        have hnw₀ : ¬ w₀.val < N := by omega
        let i₀ : Fin Cr.numGates :=
          ⟨w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩
        have hi₀ : i₀ = ⟨w₀.val - N, by omega⟩ := Fin.ext (by dsimp only [i₀, w₀]; omega)
        have hgate0 : Cr.gates i₀ = .not ⟨idx.val, by have := idx.isLt; dsimp only [i₀]; omega⟩ := by
          dsimp only [Cr, remapCircuitInputs, i₀]; simp only [hlt, ↓reduceDIte, hsrc]
        have hev0 : Cr.evalWire x w₀ = !(x idx) := by
          rw [evalWire_gate Cr x w₀ hnw₀ i₀ hi₀, hgate0]
          dsimp only; unfold AC0pDagCircuit.evalWire; simp [idx.isLt]
        have hdep0 : Cr.wireDepth w₀ = 0 := by
          rw [wireDepth_gate Cr w₀ hnw₀ i₀ hi₀, hgate0]
          dsimp only; unfold AC0pDagCircuit.wireDepth; simp [idx.isLt]
        refine ⟨?_, ?_⟩
        · rw [hev1, hgate1, hc_ev]
          dsimp only
          rw [hev0, Bool.not_not]; simp [evalInputSrc, hsrc]
        · rw [hdep1, hgate1, hc_dep]; exact hdep0
    · let k : Fin C.numGates := ⟨w.val - M, by omega⟩
      have hk_val : k.val = w.val - M := rfl
      let w' : Fin (N + Cr.numGates) :=
        ⟨N + M + w.val, by dsimp [Cr, remapCircuitInputs]; omega⟩
      have hw'_val : w'.val = N + M + w.val := rfl
      have hnw' : ¬ w'.val < N := by omega
      let i₂ : Fin Cr.numGates :=
        ⟨2 * M + k.val, by dsimp [Cr, remapCircuitInputs]; omega⟩
      have hi₂_val : i₂.val = 2 * M + k.val := rfl
      have hi₂ : i₂ = ⟨w'.val - N, by omega⟩ := Fin.ext (by dsimp only [i₂, w', k]; omega)
      have hev_lhs := evalWire_gate Cr x w' hnw' i₂ hi₂
      have hev_rhs := evalWire_gate C (evalInputSrc src x) w hlt k rfl
      have hub2 : ∀ u : Fin (M + k.val), N + M + u.val < N + i₂.val := by
        intro u; have := u.isLt; omega
      have hgate2 : Cr.gates i₂ =
          match C.gates k with
          | .const b => .const b
          | .not u => .not ⟨N + M + u.val, hub2 u⟩
          | .bigOr ws => .bigOr (ws.image (fun u => ⟨N + M + u.val, hub2 u⟩))
          | .bigAnd ws => .bigAnd (ws.image (fun u => ⟨N + M + u.val, hub2 u⟩))
          | .modP ws => .modP (ws.image (fun u => ⟨N + M + u.val, hub2 u⟩)) := by
        dsimp only [Cr, remapCircuitInputs, i₂]
        have hn1 : ¬ (2 * M + k.val < M) := by omega
        have hn2 : ¬ (2 * M + k.val < 2 * M) := by omega
        have hk_eq : (⟨2 * M + k.val - 2 * M, by omega⟩ : Fin C.numGates) = k :=
          Fin.ext (Nat.add_sub_cancel_left (2 * M) k.val)
        simp only [hn1, ↓reduceDIte, hn2]
        have hcongr : ∀ (k₁ : Fin C.numGates)
            (hub₁ : ∀ u : Fin (M + k₁.val), N + M + u.val < N + (2 * M + k.val)),
            k₁ = k →
            (match C.gates k₁ with
             | .const b => (AC0pGateOp.const b : AC0pGateOp (N + (2 * M + k.val)))
             | .not u => .not ⟨N + M + u.val, hub₁ u⟩
             | .bigOr ws =>
                 .bigOr (ws.image (fun u : Fin (M + k₁.val) => ⟨N + M + u.val, hub₁ u⟩))
             | .bigAnd ws =>
                 .bigAnd (ws.image (fun u : Fin (M + k₁.val) => ⟨N + M + u.val, hub₁ u⟩))
             | .modP ws =>
                 .modP (ws.image (fun u : Fin (M + k₁.val) => ⟨N + M + u.val, hub₁ u⟩))) =
            (match C.gates k with
             | .const b => (AC0pGateOp.const b : AC0pGateOp (N + (2 * M + k.val)))
             | .not u => .not ⟨N + M + u.val, hub2 u⟩
             | .bigOr ws =>
                 .bigOr (ws.image (fun u : Fin (M + k.val) => ⟨N + M + u.val, hub2 u⟩))
             | .bigAnd ws =>
                 .bigAnd (ws.image (fun u : Fin (M + k.val) => ⟨N + M + u.val, hub2 u⟩))
             | .modP ws =>
                 .modP (ws.image (fun u : Fin (M + k.val) => ⟨N + M + u.val, hub2 u⟩))) := by
          rintro _ _ rfl; rfl
        exact hcongr _ _ hk_eq
      have hdep_lhs := wireDepth_gate Cr w' hnw' i₂ hi₂
      have hdep_rhs := wireDepth_gate C w hlt k rfl
      have hCr_gates : Cr.numGates = 2 * M + C.numGates := rfl
      have hk_lt_C : k.val < C.numGates := k.isLt
      rw [hev_lhs, hev_rhs, hdep_lhs, hdep_rhs, hgate2]
      cases hg : C.gates k with
      | const b => simp
      | not u =>
        have hu_isLt := u.isLt
        have hu_lt : u.val < m := by omega
        obtain ⟨ih_e, ih_d⟩ := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
        exact ⟨congrArg Bool.not ih_e, ih_d⟩
      | bigOr ws =>
        dsimp only; refine ⟨decide_eq_decide.mpr ?_, ?_⟩
        · simp only [Finset.mem_image]; constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, ht⟩
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            rw [(ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1] at ht; exact ⟨u, hu, ht⟩
          · rintro ⟨u, hu, ht⟩
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            refine ⟨⟨N + M + u.val, hub2 u⟩, ⟨u, hu, rfl⟩, ?_⟩
            rwa [(ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1]
        · rw [Finset.sup_image]; congr 1; apply Finset.sup_congr rfl; intro u _
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
      | bigAnd ws =>
        dsimp only; refine ⟨decide_eq_decide.mpr ?_, ?_⟩
        · simp only [Finset.mem_image]; constructor
          · intro hall u hu
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            rw [← (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1]
            exact hall ⟨N + M + u.val, hub2 u⟩ ⟨u, hu, rfl⟩
          · rintro hall _ ⟨u, hu, rfl⟩
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            rw [(ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1]; exact hall u hu
        · rw [Finset.sup_image]; congr 1; apply Finset.sup_congr rfl; intro u _
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
      | modP ws =>
        dsimp only; refine ⟨?_, ?_⟩
        · let f : Fin (M + k.val) → Fin (N + i₂.val) := fun u => ⟨N + M + u.val, hub2 u⟩
          have hf_inj : Function.Injective f := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
          have hfilt : (ws.image f).filter
              (fun v => Cr.evalWire x ⟨v.val, by have := v.isLt; omega⟩ = true) =
              (ws.filter (fun u =>
                C.evalWire (evalInputSrc src x) ⟨u.val, by have := u.isLt; omega⟩ = true)).image f := by
            ext v; simp only [Finset.mem_filter, Finset.mem_image]; constructor
            · rintro ⟨⟨u, hu, rfl⟩, ht⟩
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              dsimp only [f] at ht
              rw [(ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1] at ht; exact ⟨u, ⟨hu, ht⟩, rfl⟩
            · rintro ⟨u, ⟨hu, ht⟩, rfl⟩
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              refine ⟨⟨u, hu, rfl⟩, ?_⟩; dsimp only [f]
              rwa [(ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1]
          change decide (((ws.image f).filter _).card % p ≠ 0) = _
          rw [hfilt, Finset.card_image_of_injective _ hf_inj]
        · rw [Finset.sup_image]; congr 1; apply Finset.sup_congr rfl; intro u _
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2

/-- Semantic evaluation of `remapCircuitInputs C src` equals `C.eval (evalInputSrc src x)`, and
depth is preserved identically (`(remapCircuitInputs C src).depth = C.depth`). -/
theorem remapCircuitInputs_spec {M N p : Nat} (C : AC0pDagCircuit M p)
    (src : Fin M → Fin N ⊕ Bool) :
    (∀ x : Cube N, (remapCircuitInputs C src).eval x = C.eval (evalInputSrc src x)) ∧
    (remapCircuitInputs C src).depth = C.depth :=
  ⟨fun x => (remapInputs_wire_spec C src x C.output).1,
   (remapInputs_wire_spec C src (fun _ => false) C.output).2⟩

/-- Pads `C : AC0pDagCircuit N p` (`C.numGates ≤ G`) with dummy `.const false` gates to exact gate
count `G`, preserving `eval` and `depth`. -/
def padCircuitGates {N p : Nat} (C : AC0pDagCircuit N p) (G : Nat)
    (hG : C.numGates ≤ G) : AC0pDagCircuit N p where
  numGates := G
  gates := fun idx =>
    if h : idx.val < C.numGates then
      let i : Fin C.numGates := ⟨idx.val, h⟩
      match C.gates i with
      | .const b => .const b
      | .not u => .not ⟨u.val, by have hu := u.isLt; dsimp only [i] at hu; omega⟩
      | .bigOr ws => .bigOr ws
      | .bigAnd ws => .bigAnd ws
      | .modP ws => .modP ws
    else
      .const false
  output := ⟨C.output.val, by omega⟩

private theorem padGates_wire_spec {N p G : Nat} (C : AC0pDagCircuit N p)
    (hG : C.numGates ≤ G) (x : Cube N) (w : Fin (N + C.numGates)) :
    (padCircuitGates C G hG).evalWire x ⟨w.val, by dsimp [padCircuitGates]; omega⟩ =
      C.evalWire x w ∧
    (padCircuitGates C G hG).wireDepth ⟨w.val, by dsimp [padCircuitGates]; omega⟩ =
      C.wireDepth w := by
  let Cp := padCircuitGates C G hG
  have hCp_gates : Cp.numGates = G := rfl
  suffices ∀ (m : Nat) (w : Fin (N + C.numGates)), w.val = m →
      Cp.evalWire x ⟨w.val, by omega⟩ = C.evalWire x w ∧
      Cp.wireDepth ⟨w.val, by omega⟩ = C.wireDepth w from
    this w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm
    by_cases hlt : w.val < N
    · refine ⟨by unfold AC0pDagCircuit.evalWire; simp [hlt],
              by unfold AC0pDagCircuit.wireDepth; simp [hlt]⟩
    · have hi : w.val - N < C.numGates := by omega
      let i : Fin C.numGates := ⟨w.val - N, hi⟩
      have hi_val : i.val = w.val - N := rfl
      let i' : Fin Cp.numGates := ⟨w.val - N, by omega⟩
      have hev1 := evalWire_gate Cp x ⟨w.val, by omega⟩ hlt i' rfl
      have hev2 := evalWire_gate C x w hlt i rfl
      have hdep1 := wireDepth_gate Cp ⟨w.val, by omega⟩ hlt i' rfl
      have hdep2 := wireDepth_gate C w hlt i rfl
      have hgate_p : Cp.gates i' =
          match C.gates i with
          | .const b => .const b
          | .not u => .not ⟨u.val, by have := u.isLt; omega⟩
          | .bigOr ws => .bigOr ws
          | .bigAnd ws => .bigAnd ws
          | .modP ws => .modP ws := by
        dsimp only [Cp, padCircuitGates, i']
        simp only [hi, ↓reduceDIte]
        cases C.gates i <;> rfl
      rw [hev1, hev2, hdep1, hdep2, hgate_p]
      cases hg : C.gates i with
      | const b => simp
      | not u =>
        have hu_isLt := u.isLt
        have hu_lt : u.val < m := by omega
        obtain ⟨ihe, ihd⟩ := ih u.val hu_lt ⟨u.val, by omega⟩ rfl
        exact ⟨congrArg Bool.not ihe, ihd⟩
      | bigOr ws =>
        dsimp only
        refine ⟨decide_eq_decide.mpr ⟨fun ⟨u, hu, ht⟩ => ?_, fun ⟨u, hu, ht⟩ => ?_⟩, ?_⟩
        · have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact ⟨u, hu, (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1 ▸ ht⟩
        · have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact ⟨u, hu, (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1.symm ▸ ht⟩
        · congr 1; apply Finset.sup_congr rfl; intro u _
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
      | bigAnd ws =>
        dsimp only
        refine ⟨decide_eq_decide.mpr ⟨fun h u hu => ?_, fun h u hu => ?_⟩, ?_⟩
        · have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1 ▸ h u hu
        · have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1.symm ▸ h u hu
        · congr 1; apply Finset.sup_congr rfl; intro u _
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2
      | modP ws =>
        dsimp only; refine ⟨?_, ?_⟩
        · have hfilt :
              ws.filter (fun u => Cp.evalWire x ⟨u.val, by have := u.isLt; omega⟩ = true) =
              ws.filter (fun u => C.evalWire x ⟨u.val, by have := u.isLt; omega⟩ = true) :=
            Finset.filter_congr fun u _ => by
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              rw [(ih u.val hu_lt ⟨u.val, by omega⟩ rfl).1]
          rw [hfilt]
        · congr 1; apply Finset.sup_congr rfl; intro u _
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          exact (ih u.val hu_lt ⟨u.val, by omega⟩ rfl).2

/-- `padCircuitGates C G hG` has exact size `G`, identical `eval`, and identical `depth`. -/
theorem padCircuitGates_spec {N p G : Nat} (C : AC0pDagCircuit N p)
    (hG : C.numGates ≤ G) :
    (padCircuitGates C G hG).size = G ∧
    (∀ x : Cube N, (padCircuitGates C G hG).eval x = C.eval x) ∧
    (padCircuitGates C G hG).depth = C.depth :=
  ⟨rfl,
   fun x => (padGates_wire_spec C hG x C.output).1,
   (padGates_wire_spec C hG (fun _ => false) C.output).2⟩

private def shiftBlockIdx (N off u : Nat) : Nat :=
  if u < N then u else N + off + (u - N)

private theorem shiftBlockIdx_lt {N off m u : Nat} (hu : u < N + m) :
    shiftBlockIdx N off u < N + (off + m) := by
  dsimp only [shiftBlockIdx]; split_ifs <;> omega

private def shiftGateOp {N off m outM : Nat} (h : off + m ≤ outM)
    (g : AC0pGateOp (N + m)) : AC0pGateOp (N + outM) :=
  have hub : ∀ u : Fin (N + m), shiftBlockIdx N off u.val < N + outM := fun u => by
    have := shiftBlockIdx_lt (off := off) u.isLt; omega
  match g with
  | .const b => .const b
  | .not u => .not ⟨shiftBlockIdx N off u.val, hub u⟩
  | .bigOr ws => .bigOr (ws.image (fun u => ⟨shiftBlockIdx N off u.val, hub u⟩))
  | .bigAnd ws => .bigAnd (ws.image (fun u => ⟨shiftBlockIdx N off u.val, hub u⟩))
  | .modP ws => .modP (ws.image (fun u => ⟨shiftBlockIdx N off u.val, hub u⟩))

/-- **Flat Polarity Conjunction (`andAllCircuits`, `1 ≤ G`):**
Combines `K` circuits `F : Fin K → AC0pDagCircuit N p` (each of gate count `≤ G` and depth `≤ d`,
with `1 ≤ G`) and target polarities `pol : Fin K → Bool` via a single top `.bigAnd` gate, producing
an `AC0pDagCircuit N p` of size `K * (G + 1) + 1` and depth `≤ d + 1`. -/
def andAllCircuits {N p K G : Nat} (hG_pos : 1 ≤ G) (F : Fin K → AC0pDagCircuit N p)
    (hG : ∀ t : Fin K, (F t).numGates ≤ G) (pol : Fin K → Bool) : AC0pDagCircuit N p :=
  let Fp : Fin K → AC0pDagCircuit N p := fun t => padCircuitGates (F t) G (hG t)
  { numGates := K * G + K + 1
    gates := fun idx =>
      if h1 : idx.val < K * G then
        let t : Fin K := ⟨idx.val / G, (Nat.div_lt_iff_lt_mul hG_pos).mpr h1⟩
        let r : Fin G := ⟨idx.val % G, Nat.mod_lt idx.val hG_pos⟩
        shiftGateOp (off := t.val * G)
          (by have := Nat.div_add_mod idx.val G; dsimp only [t, r]; linarith)
          ((Fp t).gates r)
      else if h2 : idx.val < K * G + K then
        let t : Fin K := ⟨idx.val - K * G, by omega⟩
        .not ⟨shiftBlockIdx N (t.val * G) (Fp t).output.val, by
          have h1 : (Fp t).output.val < N + G := (Fp t).output.isLt
          have h2 := shiftBlockIdx_lt (off := t.val * G) h1
          have ht : t.val * G + G ≤ K * G := by
            calc t.val * G + G = (t.val + 1) * G := by ring
              _ ≤ K * G := Nat.mul_le_mul_right G t.isLt
          dsimp only [t] at h2 ht ⊢; omega⟩
      else
        .bigAnd ((Finset.univ : Finset (Fin K)).image (fun t =>
          if pol t then
            ⟨shiftBlockIdx N (t.val * G) (Fp t).output.val, by
              have h1 : (Fp t).output.val < N + G := (Fp t).output.isLt
              have h2 := shiftBlockIdx_lt (off := t.val * G) h1
              have ht : t.val * G + G ≤ K * G := by
                calc t.val * G + G = (t.val + 1) * G := by ring
                  _ ≤ K * G := Nat.mul_le_mul_right G t.isLt
              omega⟩
          else
            ⟨N + K * G + t.val, by omega⟩))
    output := ⟨N + K * G + K, by omega⟩ }

/-- Specification of `andAllCircuits`: size `K * (G + 1) + 1`, depth `≤ d + 1`, and exact
conjunction evaluation `decide (∀ t : Fin K, (F t).eval x = pol t)`. -/
theorem andAllCircuits_spec {N p K G d : Nat} (hG_pos : 1 ≤ G)
    (F : Fin K → AC0pDagCircuit N p)
    (hG : ∀ t : Fin K, (F t).numGates ≤ G)
    (hd : ∀ t : Fin K, (F t).depth ≤ d)
    (pol : Fin K → Bool) :
    let C := andAllCircuits hG_pos F hG pol
    C.size = K * (G + 1) + 1 ∧
    C.depth ≤ d + 1 ∧
    (∀ x : Cube N, C.eval x = decide (∀ t : Fin K, (F t).eval x = pol t)) := by
  intro C₁
  let Fp : Fin K → AC0pDagCircuit N p := fun t => padCircuitGates (F t) G (hG t)
  have hC₁_gates : C₁.numGates = K * G + K + 1 := rfl
  have hFp_gates : ∀ t : Fin K, (Fp t).numGates = G := fun _ => rfl
  have hblock_bound : ∀ (t : Fin K) (u : Nat), u < N + G →
      shiftBlockIdx N (t.val * G) u < N + K * G := by
    intro t u hu
    have h1 := shiftBlockIdx_lt (off := t.val * G) hu
    have ht : t.val * G + G ≤ K * G := by
      calc t.val * G + G = (t.val + 1) * G := by ring
        _ ≤ K * G := Nat.mul_le_mul_right G t.isLt
    omega
  have hblock_wire : ∀ (t : Fin K) (x : Cube N) (w : Fin (N + G)),
      C₁.evalWire x ⟨shiftBlockIdx N (t.val * G) w.val, by
        have := hblock_bound t w.val w.isLt; omega⟩ = (Fp t).evalWire x w ∧
      C₁.wireDepth ⟨shiftBlockIdx N (t.val * G) w.val, by
        have := hblock_bound t w.val w.isLt; omega⟩ = (Fp t).wireDepth w := by
    intro t x w₀
    suffices ∀ (m : Nat) (w : Fin (N + G)), w.val = m →
        C₁.evalWire x ⟨shiftBlockIdx N (t.val * G) w.val, by
          have := hblock_bound t w.val w.isLt; omega⟩ = (Fp t).evalWire x w ∧
        C₁.wireDepth ⟨shiftBlockIdx N (t.val * G) w.val, by
          have := hblock_bound t w.val w.isLt; omega⟩ = (Fp t).wireDepth w from
      this w₀.val w₀ rfl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hm
      by_cases hlt : w.val < N
      · dsimp only [shiftBlockIdx]; simp only [hlt, ↓reduceIte]
        exact ⟨(evalWire_input C₁ x _ hlt).trans (evalWire_input (Fp t) x w hlt).symm,
               (wireDepth_input C₁ _ hlt).trans (wireDepth_input (Fp t) w hlt).symm⟩
      · let r : Fin G := ⟨w.val - N, by omega⟩
        have hr_val : r.val = w.val - N := rfl
        let idx_val : Nat := t.val * G + r.val
        have hidx_lt : idx_val < K * G := by
          have ht : t.val * G + G ≤ K * G := by
            calc t.val * G + G = (t.val + 1) * G := by ring
              _ ≤ K * G := Nat.mul_le_mul_right G t.isLt
          have hr_lt : r.val < G := r.isLt
          dsimp only [idx_val]; omega
        let idx : Fin C₁.numGates := ⟨idx_val, by omega⟩
        have hidx_val : idx.val = idx_val := rfl
        let sw : Fin (N + C₁.numGates) :=
          ⟨shiftBlockIdx N (t.val * G) w.val, by
            have := hblock_bound t w.val w.isLt; omega⟩
        have hsw_val : sw.val = N + idx_val := by
          dsimp only [sw, shiftBlockIdx, idx_val, r]; simp only [hlt, ↓reduceIte]; omega
        have hnsw : ¬ sw.val < N := by omega
        have hidx_eq : idx = ⟨sw.val - N, by omega⟩ := Fin.ext (by dsimp only [idx]; omega)
        have hev1 := evalWire_gate C₁ x sw hnsw idx hidx_eq
        have hev2 := evalWire_gate (Fp t) x w hlt r rfl
        have hdep1 := wireDepth_gate C₁ sw hnsw idx hidx_eq
        have hdep2 := wireDepth_gate (Fp t) w hlt r rfl
        have hdiv : idx_val / G = t.val := by
          dsimp only [idx_val]
          rw [Nat.mul_comm t.val G, Nat.mul_add_div hG_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hmod : idx_val % G = r.val := by
          dsimp only [idx_val]; rw [Nat.mul_comm t.val G, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        have ht_eq : (⟨idx_val / G, (Nat.div_lt_iff_lt_mul hG_pos).mpr hidx_lt⟩ : Fin K) = t :=
          Fin.ext hdiv
        have hr_eq : (⟨idx_val % G, Nat.mod_lt idx_val hG_pos⟩ : Fin G) = r := Fin.ext hmod
        have hsh_le : t.val * G + r.val ≤ idx.val := le_refl _
        have hgate : C₁.gates idx = shiftGateOp hsh_le ((Fp t).gates r) := by
          dsimp only [C₁, andAllCircuits, idx, Fp]
          simp only [hidx_lt, ↓reduceDIte]
          have hcongr : ∀ (t₁ : Fin K) (r₁ : Fin G) (h₁ : t₁.val * G + r₁.val ≤ idx_val),
              t₁ = t → r₁ = r →
              shiftGateOp h₁ ((padCircuitGates (F t₁) G (hG t₁)).gates r₁) =
                shiftGateOp hsh_le ((padCircuitGates (F t) G (hG t)).gates r) := by
            rintro _ _ h₁ rfl rfl; rfl
          exact hcongr _ _ _ ht_eq hr_eq
        rw [hev1, hev2, hdep1, hdep2, hgate]
        have hr_lt_G : r.val < G := r.isLt
        dsimp only [shiftGateOp]
        cases hg : (Fp t).gates r with
        | const b => simp
        | not u =>
          have hu_isLt := u.isLt
          have hu_lt : u.val < m := by omega
          have hu_G : u.val < N + G := by omega
          obtain ⟨ihe, ihd⟩ := ih u.val hu_lt ⟨u.val, hu_G⟩ rfl
          exact ⟨congrArg Bool.not ihe, ihd⟩
        | bigOr ws =>
          dsimp only; refine ⟨decide_eq_decide.mpr ?_, ?_⟩
          · simp only [Finset.mem_image]; constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, ht_ev⟩
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              have hu_G : u.val < N + G := by omega
              rw [(ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).1] at ht_ev
              exact ⟨u, hu, ht_ev⟩
            · rintro ⟨u, hu, ht_ev⟩
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              have hu_G : u.val < N + G := by omega
              refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
              rwa [(ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).1]
          · rw [Finset.sup_image]; congr 1; apply Finset.sup_congr rfl; intro u _
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            have hu_G : u.val < N + G := by omega
            exact (ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).2
        | bigAnd ws =>
          dsimp only; refine ⟨decide_eq_decide.mpr ?_, ?_⟩
          · simp only [Finset.mem_image]; constructor
            · intro hall u hu
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              have hu_G : u.val < N + G := by omega
              have h1 := hall _ ⟨u, hu, rfl⟩
              rwa [(ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).1] at h1
            · rintro hall _ ⟨u, hu, rfl⟩
              have hu_isLt := u.isLt
              have hu_lt : u.val < m := by omega
              have hu_G : u.val < N + G := by omega
              rw [(ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).1]; exact hall u hu
          · rw [Finset.sup_image]; congr 1; apply Finset.sup_congr rfl; intro u _
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            have hu_G : u.val < N + G := by omega
            exact (ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).2
        | modP ws =>
          dsimp only; refine ⟨?_, ?_⟩
          · have hub_r : ∀ u : Fin (N + r.val),
                shiftBlockIdx N (t.val * G) u.val < N + idx.val := fun u => by
              have := shiftBlockIdx_lt (off := t.val * G) u.isLt; omega
            let f : Fin (N + r.val) → Fin (N + idx.val) :=
              fun u => ⟨shiftBlockIdx N (t.val * G) u.val, hub_r u⟩
            have hf_inj : Function.Injective f := by
              intro a b h
              have hv := congrArg Fin.val h
              dsimp only [f, shiftBlockIdx] at hv
              by_cases ha : a.val < N <;> by_cases hb : b.val < N <;> simp [ha, hb] at hv
              · exact Fin.ext hv
              · omega
              · omega
              · exact Fin.ext (by omega)
            have hfilt : (ws.image f).filter
                (fun v => C₁.evalWire x ⟨v.val, by have := v.isLt; omega⟩ = true) =
                (ws.filter
                  (fun u => (Fp t).evalWire x
                    ⟨u.val, by have := u.isLt; have := hFp_gates t; omega⟩ = true)).image f := by
              ext v; simp only [Finset.mem_filter, Finset.mem_image]; constructor
              · rintro ⟨⟨u, hu, rfl⟩, ht_ev⟩
                have hu_isLt := u.isLt
                have hu_lt : u.val < m := by omega
                have hu_G : u.val < N + G := by omega
                dsimp only [f] at ht_ev
                rw [(ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).1] at ht_ev
                exact ⟨u, ⟨hu, ht_ev⟩, rfl⟩
              · rintro ⟨u, ⟨hu, ht_ev⟩, rfl⟩
                have hu_isLt := u.isLt
                have hu_lt : u.val < m := by omega
                have hu_G : u.val < N + G := by omega
                refine ⟨⟨u, hu, rfl⟩, ?_⟩
                dsimp only [f]
                rwa [(ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).1]
            change decide (((ws.image f).filter _).card % p ≠ 0) = _
            rw [hfilt, Finset.card_image_of_injective _ hf_inj]
          · rw [Finset.sup_image]; congr 1; apply Finset.sup_congr rfl; intro u _
            have hu_isLt := u.isLt
            have hu_lt : u.val < m := by omega
            have hu_G : u.val < N + G := by omega
            exact (ih u.val hu_lt ⟨u.val, hu_G⟩ rfl).2
  let outFpOf : (t : Fin K) → Fin (N + G) := fun t => ⟨(Fp t).output.val, (Fp t).output.isLt⟩
  have hnot_layer : ∀ (t : Fin K) (x : Cube N),
      C₁.evalWire x ⟨N + K * G + t.val, by omega⟩ = !((F t).eval x) ∧
      C₁.wireDepth ⟨N + K * G + t.val, by omega⟩ = (F t).depth := by
    intro t x
    let w_neg : Fin (N + C₁.numGates) := ⟨N + K * G + t.val, by omega⟩
    have hnw : ¬ w_neg.val < N := by dsimp only [w_neg]; omega
    let i_neg : Fin C₁.numGates := ⟨K * G + t.val, by omega⟩
    have hi_eq : i_neg = ⟨w_neg.val - N, by omega⟩ := Fin.ext (by dsimp only [i_neg, w_neg]; omega)
    have hn1 : ¬ (K * G + t.val < K * G) := by omega
    have hy2 : K * G + t.val < K * G + K := by omega
    have ht_sub : (⟨K * G + t.val - K * G, by omega⟩ : Fin K) = t :=
      Fin.ext (Nat.add_sub_cancel_left (K * G) t.val)
    have hgate_neg : C₁.gates i_neg =
        .not ⟨shiftBlockIdx N (t.val * G) (outFpOf t).val, by
          have := hblock_bound t (outFpOf t).val (outFpOf t).isLt
          have : i_neg.val = K * G + t.val := rfl
          omega⟩ := by
      dsimp only [C₁, andAllCircuits, i_neg, outFpOf]
      simp only [hn1, ↓reduceDIte, hy2]
      congr 1; apply Fin.ext; dsimp only
      rw [ht_sub, Nat.add_sub_cancel_left]
    obtain ⟨hbe, hbd⟩ := hblock_wire t x (outFpOf t)
    obtain ⟨_, hp_ev, hp_dep⟩ := padCircuitGates_spec (F t) (hG t)
    refine ⟨?_, ?_⟩
    · rw [evalWire_gate C₁ x w_neg hnw i_neg hi_eq, hgate_neg]
      dsimp only
      rw [hbe]; exact congrArg Bool.not (hp_ev x)
    · rw [wireDepth_gate C₁ w_neg hnw i_neg hi_eq, hgate_neg]
      dsimp only; rw [hbd]; exact hp_dep
  let i_top : Fin C₁.numGates := ⟨K * G + K, by omega⟩
  have hi_top : i_top = ⟨C₁.output.val - N, by dsimp only [C₁, andAllCircuits]; omega⟩ :=
    Fin.ext (by dsimp only [C₁, andAllCircuits, i_top]; omega)
  have hitop_val : i_top.val = K * G + K := rfl
  have hgate_top : C₁.gates i_top =
      .bigAnd ((Finset.univ : Finset (Fin K)).image (fun t =>
        if pol t then
          ⟨shiftBlockIdx N (t.val * G) (outFpOf t).val, by
            have := hblock_bound t (outFpOf t).val (outFpOf t).isLt; omega⟩
        else
          ⟨N + K * G + t.val, by omega⟩)) := by
    dsimp only [C₁, andAllCircuits, i_top, outFpOf, Fp]
    have hn1 : ¬ (K * G + K < K * G) := by omega
    have hn2 : ¬ (K * G + K < K * G + K) := lt_irrefl _
    simp only [hn1, ↓reduceDIte, hn2]
  refine ⟨by dsimp [C₁, andAllCircuits, AC0pDagCircuit.size]; ring, ?_, fun x => ?_⟩
  · have hnw : ¬ (C₁.output.val < N) := by dsimp [C₁, andAllCircuits]; omega
    have htop_dep := wireDepth_gate C₁ C₁.output hnw i_top hi_top
    change C₁.depth = _ at htop_dep
    rw [htop_dep, hgate_top]
    dsimp only; rw [Finset.sup_image, Nat.add_comm 1 _, Nat.add_le_add_iff_right]
    apply Finset.sup_le; intro t _; dsimp only [Function.comp_apply]; split_ifs
    · rw [(hblock_wire t (fun _ => false) (outFpOf t)).2]
      exact (padCircuitGates_spec (F t) (hG t)).2.2.trans_le (hd t)
    · rw [(hnot_layer t (fun _ => false)).2]; exact hd t
  · have htop_ev := evalWire_gate C₁ x C₁.output (by dsimp [C₁, andAllCircuits]; omega) i_top hi_top
    change C₁.eval x = _ at htop_ev
    rw [htop_ev, hgate_top]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    apply decide_eq_decide.mpr; constructor
    · intro hall t
      by_cases hp : pol t = true
      · let w_pos : Fin (N + i_top.val) :=
          ⟨shiftBlockIdx N (t.val * G) (outFpOf t).val, by
            have := hblock_bound t (outFpOf t).val (outFpOf t).isLt; omega⟩
        have ht := hall w_pos ⟨t, by simp [hp, w_pos]⟩
        dsimp only [w_pos] at ht
        rw [(hblock_wire t x (outFpOf t)).1] at ht
        have heq := (padCircuitGates_spec (F t) (hG t)).2.1 x
        change (Fp t).evalWire x (outFpOf t) = (F t).eval x at heq
        rw [← heq, hp]; exact ht
      · have hpf : pol t = false := Bool.eq_false_iff.mpr hp
        let w_neg : Fin (N + i_top.val) := ⟨N + K * G + t.val, by omega⟩
        have ht := hall w_neg ⟨t, by simp [hpf, w_neg]⟩
        dsimp only [w_neg] at ht
        rw [(hnot_layer t x).1] at ht; rw [hpf]; simpa using ht
    · rintro hall _ ⟨t, rfl⟩
      by_cases hp : pol t = true
      · simp only [hp, ↓reduceIte]; rw [(hblock_wire t x (outFpOf t)).1]
        have heq := (padCircuitGates_spec (F t) (hG t)).2.1 x
        change (Fp t).evalWire x (outFpOf t) = (F t).eval x at heq
        rw [heq, hall t, hp]
      · have hpf : pol t = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [(hnot_layer t x).1, hall t, hpf]; rfl

end PNP.OS15DisjointORModQLowerBoundCore
