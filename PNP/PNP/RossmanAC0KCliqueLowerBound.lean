/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.RossmanAC0GraphPatternCore
import PNP.RossmanBoundedDepthSensitivityCore

/-!
# Rossman's `AC⁰` Lower Bound for `k`-Clique: Reduction, Unconditional Bounds, and Hierarchy

This module derives `k`-clique circuit lower bounds from planting sensitivity, following the
final step of Benjamin Rossman, *"On the Constant-Depth Complexity of `k`-Clique"*, STOC 2008,
pp. 721–730, `doi:10.1145/1374376.1374480`.

Rossman's paper has two layers. The deep layer is an **invisibility theorem**: if `f_n` is
computed by constant-depth circuits of size `O(n^t)` and the edge probability is
`p = n^{-α}` with `α` small enough in terms of `t`, then `f_n(X) = f_n(X ∪ K_A)` asymptotically
almost surely. The shallow layer turns invisibility into a `k`-clique lower bound: at the
threshold `p = Θ(n^{-2/(k-1)})`, the random graph `X` usually has no `k`-clique while
`X ∪ K_A` always has one, so any circuit that is right on both distributions has large
planting sensitivity. Applied with `t = k / 4` this gives Rossman's `ω(n^{k/4})` size bound
for constant-depth circuits, with an exponent that does not depend on the depth.

## What This Module Proves

1. **Threshold first moment (`erProb_hasKClique_le`, `threshold_clique_moment`).**
   `Pr[X has a k-clique] ≤ C(n, k) p^{C(k,2)} ≤ c^{C(k,2)} / k!` at `p = c n^{-2/(k-1)}`.
2. **Average-case solvers have large advantage (`SolvesKCliqueOnAverage.advantage_ge`).**
   Error at most `δ` on both `G(n, p)` and the planted distribution forces
   `Pr[f(X ∪ K_A)] - Pr[f(X)] ≥ 1 - 2δ - C(n, k) p^{C(k,2)}`.
3. **Unconditional non-monotone lower bound for every depth (`kclique_wire_lower_bound`,
   `kclique_wire_lower_bound_threshold`).** Every circuit of any depth that solves `k`-clique on
   average at the threshold has at least `(1 - 2δ - c^{C(k,2)} / k!) C(n, 2) / C(k, 2)` wires.
   This is a genuine `Ω(n²)` bound with no depth restriction; it exceeds `n^{k/4}` exactly when
   `k < 8`.
4. **Rossman's main theorem, relative to invisibility (`rossman_lower_bound_of_invisible`,
   `rossman_kclique_size_lower_bound`, `rossman_kclique_omega_nk4`).** If every depth-`d`
   circuit with at most `c₁ n^{k/4}` gates has planting sensitivity at most `η`, then every
   depth-`d` average-case `k`-clique solver with `η + 2δ + c^{C(k,2)} / k! < 1` has more than
   `c₁ n^{k/4}` gates. The asymptotic form takes Rossman's invisibility theorem as the named
   hypothesis `RossmanInvisibility k d c c₁`.
5. **Sanity and tightness (`bruteForce_solves`, `not_plantingInvisible_of_large`).** The
   invisibility hypothesis must fail at size `C(n, k) + 1` and depth `2`, because the
   brute-force circuit solves `k`-clique exactly.
6. **Conditional `AC⁰` clique hierarchy (`conditional_clique_hierarchy`).** `k₁`-clique has
   depth-2 circuits with `n^{k₁} + 1` gates, while under invisibility for `k₂` at size
   `≥ n^{k₁} + 1` no depth-`d` circuit of that size solves `k₂`-clique on average.

## Scope

The invisibility theorem itself (Rossman's Theorem 1.3 and its proof by gate-by-gate pattern
approximation) is **not** proved in this development. It enters only as the explicit
hypotheses `PlantingInvisible` and `RossmanInvisibility`, and every theorem that uses it says so
in its statement. `PNP.RossmanBoundedDepthSensitivityCore` proves the parts of that argument
that do not depend on the gate-by-gate construction: locality, approximation accounting with
two-sided errors, and the bounded-pattern discrimination barrier.
-/

namespace PNP.RossmanAC0

open Finset

/-! ## Section 1: The Threshold First Moment -/

/-- Union bound over clique locations: `Pr[X has a k-clique] ≤ C(n, k) p^{C(k,2)}`. -/
theorem erProb_hasKClique_le {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erProb p (fun G : Graph n => HasKClique k G) ≤ (n.choose k : ℝ) * p ^ k.choose 2 := by
  have hev : ∀ G : Graph n, HasKClique k G ↔
      ∃ S ∈ kSets n k, ∀ e ∈ cliqueEdges S, G e = true := by
    intro G
    constructor
    · rintro ⟨S, hS, h⟩; exact ⟨S, mem_kSets.mpr hS, h⟩
    · rintro ⟨S, hS, h⟩; exact ⟨S, mem_kSets.mp hS, h⟩
  rw [erProb_congr p hev]
  refine (erProb_exists_le hp0 hp1 _ _).trans ?_
  have hterm : ∀ S ∈ kSets n k,
      erProb p (fun G : Graph n => ∀ e ∈ cliqueEdges S, G e = true) = p ^ k.choose 2 := by
    intro S hS
    rw [erProb_contains, card_cliqueEdges, mem_kSets.mp hS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_kSets, nsmul_eq_mul]

/-- **Threshold first moment.** At `p = c n^{-2/(k-1)}` the expected number of `k`-cliques
is at most `c^{C(k,2)} / k!`, because `n^k · n^{-2 C(k,2) / (k-1)} = 1`. -/
theorem threshold_clique_moment {n k : ℕ} (hk2 : 2 ≤ k) (hn : 1 ≤ n) {c p : ℝ} (hc : 0 ≤ c)
    (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) :
    (n.choose k : ℝ) * p ^ k.choose 2 ≤ c ^ k.choose 2 / k.factorial := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hpow : ((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) ^ k.choose 2 = ((n : ℝ) ^ k)⁻¹ := by
    rw [← Real.rpow_mul_natCast hnpos.le, Nat.cast_choose_two]
    have hexp : -(2 : ℝ) / ((k : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1) / 2) = -(k : ℝ) := by
      field_simp
    rw [hexp, Real.rpow_neg hnpos.le, Real.rpow_natCast]
  rw [hp, mul_pow, hpow]
  have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc (n.choose k : ℝ) * (c ^ k.choose 2 * ((n : ℝ) ^ k)⁻¹)
      ≤ (n : ℝ) ^ k / k.factorial * (c ^ k.choose 2 * ((n : ℝ) ^ k)⁻¹) := by gcongr
    _ = c ^ k.choose 2 / k.factorial := by field_simp

/-! ## Section 2: Average-Case Solvers and Their Distinguishing Advantage -/

/-- Planted probability is monotone under pointwise implication. -/
theorem plantedProb_mono {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Graph n → Prop} (himp : ∀ G, E₁ G → E₂ G) :
    plantedProb k p E₁ ≤ plantedProb k p E₂ :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => erProb_mono hp0 hp1 fun _ => himp _) (Nat.cast_nonneg _)

/-- Complement rule for the planted distribution. -/
theorem plantedProb_not {n k : ℕ} (hkn : k ≤ n) (p : ℝ) (E : Graph n → Prop) :
    plantedProb k p (fun G => ¬ E G) = 1 - plantedProb k p E := by
  unfold plantedProb
  simp_rw [erProb_not]
  rw [Finset.sum_sub_distrib, sub_div, avg_const hkn]

/-- `f` solves `k`-clique on average with error at most `δ` on **both** distributions: on
`X ~ G(n, p)` and on the planted graph `X ∪ K_A`. -/
structure SolvesKCliqueOnAverage {n : ℕ} (k : ℕ) (p δ : ℝ) (f : Graph n → Bool) : Prop where
  -- Error on the plain random graph.
  random_err : erProb p (fun G => ¬ (f G = true ↔ HasKClique k G)) ≤ δ
  -- Error on the planted graph.
  planted_err : plantedProb k p (fun G => ¬ (f G = true ↔ HasKClique k G)) ≤ δ

/-- **Advantage of an average-case solver.** A `δ`-error solver accepts planted graphs with
probability at least `1 - δ` and plain graphs with probability at most
`δ + C(n, k) p^{C(k,2)}`, so its advantage is at least `1 - 2δ - C(n, k) p^{C(k,2)}`. -/
theorem SolvesKCliqueOnAverage.advantage_ge {n k : ℕ} (hkn : k ≤ n) {p δ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {f : Graph n → Bool} (h : SolvesKCliqueOnAverage k p δ f) :
    1 - 2 * δ - (n.choose k : ℝ) * p ^ k.choose 2 ≤
      plantedProb k p (fun G => f G = true) - erProb p (fun G => f G = true) := by
  have hpl : plantedProb k p (fun G => ¬ f G = true) ≤ δ := by
    refine le_trans ?_ h.planted_err
    unfold plantedProb
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun S hS => erProb_mono hp0 hp1
      fun X hX hiff => hX (hiff.mpr (plant_hasKClique X (mem_kSets.mp hS))))
      (Nat.cast_nonneg _)
  have hcompl := plantedProb_not hkn p (fun G : Graph n => f G = true)
  have hplain : erProb p (fun G => f G = true) ≤ δ + (n.choose k : ℝ) * p ^ k.choose 2 := by
    calc erProb p (fun G => f G = true)
        ≤ erProb p (fun G => ¬ (f G = true ↔ HasKClique k G) ∨ HasKClique k G) := by
          refine erProb_mono hp0 hp1 fun G hG => ?_
          by_cases hK : HasKClique k G
          · exact Or.inr hK
          · exact Or.inl fun hiff => hK (hiff.mp hG)
      _ ≤ erProb p (fun G => ¬ (f G = true ↔ HasKClique k G)) +
            erProb p (fun G => HasKClique k G) := erProb_or_le hp0 hp1 _ _
      _ ≤ δ + (n.choose k : ℝ) * p ^ k.choose 2 :=
          add_le_add h.random_err (erProb_hasKClique_le hp0 hp1)
  linarith

/-! ## Section 3: Unconditional Non-Monotone Lower Bounds for Every Depth -/

/-- **Unconditional wire lower bound.** Every non-monotone circuit, of any depth, that solves
`k`-clique on average with error `δ` satisfies
`(1 - 2δ - C(n, k) p^{C(k,2)}) · C(n, 2) ≤ wires · C(k, 2)`. -/
theorem kclique_wire_lower_bound {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : Circuit n) (h : SolvesKCliqueOnAverage k p δ C.eval) :
    (1 - 2 * δ - (n.choose k : ℝ) * p ^ k.choose 2) * (n.choose 2 : ℝ) ≤
      (C.wires : ℝ) * (k.choose 2 : ℝ) := by
  have hadv := h.advantage_ge hkn hp0 hp1
  have habs := advantage_le_disagreeProb hkn hp0 hp1 C.eval
  have hloc := C.disagreeProb_le_wires hk2 hkn hp0 hp1
  have hn2 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (hk2.trans hkn)
  have hchain : 1 - 2 * δ - (n.choose k : ℝ) * p ^ k.choose 2 ≤
      (C.wires : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ) :=
    hadv.trans ((le_abs_self _).trans (habs.trans hloc))
  rwa [le_div_iff₀ hn2] at hchain

/-- **Unconditional wire lower bound at the threshold.** At `p = c n^{-2/(k-1)}` (with
`p ≤ 1`), every circuit of any depth solving `k`-clique on average with error `δ` has
`(1 - 2δ - c^{C(k,2)} / k!) · C(n, 2) ≤ wires · C(k, 2)`, an `Ω(n²)` bound whenever
`2δ + c^{C(k,2)} / k! < 1`. -/
theorem kclique_wire_lower_bound_threshold {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {c p δ : ℝ}
    (hc : 0 ≤ c) (hp1 : p ≤ 1) (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (C : Circuit n) (h : SolvesKCliqueOnAverage k p δ C.eval) :
    (1 - 2 * δ - c ^ k.choose 2 / k.factorial) * (n.choose 2 : ℝ) ≤
      (C.wires : ℝ) * (k.choose 2 : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hmom := threshold_clique_moment hk2 (by omega) hc hp
  have hmain := kclique_wire_lower_bound hk2 hkn hp0 hp1 C h
  have hn2 : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  nlinarith

/-! ## Section 4: Rossman's Main Theorem Relative to Invisibility -/

/-- **Planting invisibility at a fixed `n`.** Every circuit of depth at most `d` with at most
`s` gates has planting sensitivity at most `η`. Rossman's Theorem 1.3 asserts this with
`η → 0` for `s = O(n^t)` in the regime where `t` is small relative to the edge-probability
exponent; this development does not prove it. -/
def PlantingInvisible (n k d : ℕ) (p s η : ℝ) : Prop :=
  ∀ C : Circuit n, C.depth ≤ d → (C.size : ℝ) ≤ s → disagreeProb k p C.eval ≤ η

/-- **Lower bound from invisibility.** If depth-`d` circuits with at most `s` gates have
planting sensitivity at most `η`, then every depth-`d` average-case solver whose advantage
bound exceeds `η` has more than `s` gates. -/
theorem rossman_lower_bound_of_invisible {n k d : ℕ} (hkn : k ≤ n) {p s η δ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hinv : PlantingInvisible n k d p s η) (C : Circuit n) (hdepth : C.depth ≤ d)
    (h : SolvesKCliqueOnAverage k p δ C.eval)
    (hgap : η < 1 - 2 * δ - (n.choose k : ℝ) * p ^ k.choose 2) : s < C.size := by
  by_contra hle
  push Not at hle
  have hη := hinv C hdepth hle
  have hadv := h.advantage_ge hkn hp0 hp1
  have habs := advantage_le_disagreeProb hkn hp0 hp1 C.eval
  have := (le_abs_self (plantedProb k p (fun G => C.eval G = true) -
    erProb p (fun G => C.eval G = true))).trans habs
  linarith

/-- **Rossman's size bound at a fixed `n`, relative to invisibility at size `c₁ n^{k/4}`.**
At `p = c n^{-2/(k-1)}`, if depth-`d` circuits with at most `c₁ n^{k/4}` gates have planting
sensitivity at most `η`, and `η + 2δ + c^{C(k,2)} / k! < 1`, then every depth-`d` circuit
solving `k`-clique on average with error `δ` has more than `c₁ n^{k/4}` gates. -/
theorem rossman_kclique_size_lower_bound {n k d : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {c c₁ p η δ : ℝ} (hc : 0 ≤ c) (hp1 : p ≤ 1)
    (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (hinv : PlantingInvisible n k d p (c₁ * (n : ℝ) ^ ((k : ℝ) / 4)) η)
    (hgap : η + 2 * δ + c ^ k.choose 2 / k.factorial < 1)
    (C : Circuit n) (hdepth : C.depth ≤ d) (h : SolvesKCliqueOnAverage k p δ C.eval) :
    c₁ * (n : ℝ) ^ ((k : ℝ) / 4) < C.size := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hmom := threshold_clique_moment hk2 (by omega) hc hp
  exact rossman_lower_bound_of_invisible hkn hp0 hp1 hinv C hdepth h (by linarith)

/-- **Rossman's invisibility theorem, as a named hypothesis.** For depth `d` and constants
`c, c₁`: for every `η > 0` and all sufficiently large `n`, every depth-`d` circuit with at most
`c₁ n^{k/4}` gates changes its output on `X ∪ K_A` versus `X` with probability at most `η`,
where `X ~ G(n, c n^{-2/(k-1)})`. Rossman (STOC 2008) proves the qualitative statement
`f_n(X) = f_n(X ∪ K_A)` a.a.s. for constant-depth circuits of size `O(n^t)` in a regime that
includes `t = k / 4` at this threshold; it is assumed, not proved, here. -/
def RossmanInvisibility (k d : ℕ) (c c₁ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N,
    PlantingInvisible n k d (c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
      (c₁ * (n : ℝ) ^ ((k : ℝ) / 4)) η

/-- **Rossman's main theorem (STOC 2008), relative to `RossmanInvisibility`.** Fix `k ≥ 2`, a
depth `d`, `0 ≤ c ≤ 1`, and an error `δ` with `2δ + c^{C(k,2)} / k! < 1`. Under the invisibility
hypothesis at size `c₁ n^{k/4}`, there is `N` such that for all `n ≥ N`, every depth-`d`
non-monotone circuit that solves `k`-clique on average on `G(n, c n^{-2/(k-1)})` with error `δ`
has more than `c₁ n^{k/4}` gates. Since `c₁` is arbitrary, this is the `ω(n^{k/4})` bound. -/
theorem rossman_kclique_omega_nk4 {k d : ℕ} (hk2 : 2 ≤ k) {c c₁ δ : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hδ : 2 * δ + c ^ k.choose 2 / k.factorial < 1)
    (hinv : RossmanInvisibility k d c c₁) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : Circuit n, C.depth ≤ d →
      SolvesKCliqueOnAverage k (c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) δ C.eval →
        c₁ * (n : ℝ) ^ ((k : ℝ) / 4) < C.size := by
  obtain ⟨N, hN⟩ := hinv ((1 - (2 * δ + c ^ k.choose 2 / k.factorial)) / 2) (by linarith)
  refine ⟨max N k, fun n hn C hdepth h => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hkn : k ≤ n := le_of_max_le_right hn
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) ≤ 1 := by
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hexp : -(2 : ℝ) / ((k : ℝ) - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hk1.le
    have hle : (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnpos hexp
    have hnn : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) := by positivity
    nlinarith
  exact rossman_kclique_size_lower_bound hk2 hkn hc0 hp1 rfl (hN n hnN) (by linarith) C hdepth h

/-! ## Section 5: Sanity Check and the Conditional `AC⁰` Clique Hierarchy -/

/-- The brute-force depth-2 circuit solves `k`-clique with zero error on both distributions. -/
theorem bruteForce_solves {n k : ℕ} (p : ℝ) :
    SolvesKCliqueOnAverage k p 0 (bruteForceCircuit n k).eval := by
  have hfalse : ∀ G : Graph n,
      ¬ ((bruteForceCircuit n k).eval G = true ↔ HasKClique k G) ↔ False :=
    fun G => iff_false_intro (not_not.mpr (bruteForceCircuit_eval G))
  refine ⟨?_, ?_⟩
  · rw [erProb_congr p hfalse, erProb_false]
  · unfold plantedProb
    have hterm : ∀ S ∈ kSets n k, erProb p (fun X =>
        ¬ ((bruteForceCircuit n k).eval (plant X S) = true ↔ HasKClique k (plant X S))) = 0 :=
      fun S _ => by rw [erProb_congr p (fun X => hfalse (plant X S)), erProb_false]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, zero_div]

/-- **The invisibility hypothesis is not vacuous.** It must fail once the size budget reaches
`C(n, k) + 1` at depth `2`, whenever `η < 1 - C(n, k) p^{C(k,2)}`: the brute-force circuit
detects the planted clique. -/
theorem not_plantingInvisible_of_large {n k d : ℕ} (hkn : k ≤ n) (hd : 2 ≤ d) {p s η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : ((n.choose k + 1 : ℕ) : ℝ) ≤ s)
    (hη : η < 1 - (n.choose k : ℝ) * p ^ k.choose 2) : ¬ PlantingInvisible n k d p s η := by
  intro hinv
  have hlt := rossman_lower_bound_of_invisible hkn hp0 hp1 hinv (bruteForceCircuit n k)
    ((bruteForceCircuit_depth_le n k).trans hd) (bruteForce_solves p) (by linarith)
  rw [bruteForceCircuit_size] at hlt
  linarith

/-- **Conditional `AC⁰` `k`-clique hierarchy.** For any `k₁`, `k₁`-clique has an exact depth-2
circuit with at most `n^{k₁} + 1` gates. If, in addition, depth-`d` circuits with at most `s`
gates are invisible for `k₂`-cliques with `s ≥ n^{k₁} + 1` and the advantage gap holds, then no
depth-`d` circuit with at most `n^{k₁} + 1` gates solves `k₂`-clique on average with error `δ`.
Under `RossmanInvisibility` with `s = c₁ n^{k₂/4}`, the size condition holds for all large `n`
whenever `k₂ > 4 k₁`. -/
theorem conditional_clique_hierarchy {n k₁ k₂ d : ℕ} (hk₂n : k₂ ≤ n) {p s η δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hinv : PlantingInvisible n k₂ d p s η)
    (hs : ((n ^ k₁ + 1 : ℕ) : ℝ) ≤ s)
    (hgap : η < 1 - 2 * δ - (n.choose k₂ : ℝ) * p ^ k₂.choose 2) :
    (∃ C : Circuit n, C.depth ≤ 2 ∧ C.size ≤ n ^ k₁ + 1 ∧
        ∀ G, C.eval G = true ↔ HasKClique k₁ G) ∧
      ∀ C : Circuit n, C.depth ≤ d → C.size ≤ n ^ k₁ + 1 →
        ¬ SolvesKCliqueOnAverage k₂ p δ C.eval := by
  refine ⟨⟨bruteForceCircuit n k₁, bruteForceCircuit_depth_le n k₁,
    bruteForceCircuit_size_le n k₁, fun G => bruteForceCircuit_eval G⟩, ?_⟩
  intro C hdepth hsize h
  have hlt := rossman_lower_bound_of_invisible hk₂n hp0 hp1 hinv C hdepth h hgap
  have hsz : (C.size : ℝ) ≤ ((n ^ k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hsize
  linarith

end PNP.RossmanAC0
