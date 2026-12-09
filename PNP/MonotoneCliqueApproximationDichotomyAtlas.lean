/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM25ProperLiftingComparisonCore
import PNP.BM25RobustCliqueSunflowerApproximationCore
import PNP.BM25MonotoneCliqueGapUpperBoundCore
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.CKRRobustSunflowerMonotoneLB
import PNP.RossmanAverageCaseKCliqueMonotoneLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Monotone Circuit Complexity of Approximating Clique — Unified Dichotomy & Barrier Atlas

This capstone Atlas module synthesizes the complete Lean 4 mechanization of Jarosław Błasiok and
Linus Meierhöfer (*CCC 2025*, LIPIcs Vol. 339, Art. 4, pp. 4:1–4:20,
https://doi.org/10.4230/LIPIcs.CCC.2025.4) and bridges it directly to the repository's live
monotone Clique lower-bound progression and complexity-barrier modules with **zero** direct
`Mathlib` imports:

1. **BM '25 Approximation Dichotomy, `G_{n, 1/2}` Phase Transition, & Constructive Witnesses
   (`Section 1`):**
   - Combines proper-lifting comparison (`RCB(ℓ, p, ε) ≤ RB(ℓ, p^ℓ, ε / ℓ²)`), the
     `n^{Ω(δ² α)}` monotone lower bound (`bm25_thm3_dist_clique_lb` / `bm25_thm3_gap_clique_lb`),
     the repaired matching deterministic monotone upper bound (`bm25_thm4_repaired_upper_bound`)
     built from a padded descending Batcher bitonic sorting network (`paddedThresholdStage_spec`),
     and the sharp `G_{n, 1/2}` phase transition at `β = n / 2^{Θ(√(log n))}`
     (`bm25_g_n_half_superpoly_lb` vs. `bm25_g_n_half_poly_ub`).
   - Collects all formalized counterexample refutations and mathematical repairs (Claim 29
     all-nonempty strict witness, Lemma 22 printed binomial-formula refutation, `α = 2` sharpness
     witness, Lemma 30 equality and inverted-threshold refutations, the printed `O(n^{δ² α / 2})`
     half-exponent refutation, and exact non-power-of-2 Batcher threshold padding witnesses).

2. **Historical Monotone Clique Lower-Bound Progression (`Section 2`):**
   - Unifies four decades of monotone Clique lower bounds in a single theorem
     (`monotone_clique_four_decade_progression`):
     (a) Razborov (1985) and Alon–Boppana (1987) (`k ≤ n^{1/4}`, `2^{Ω(√k)}` via Erdős–Rado
         sunflowers, `alon_boppana_clique_monotone_lb`),
     (b) Rossman (2014) (`> n^{k/4}` for constant `k ≥ 4` on threshold Erdős–Rényi random graphs,
         `rossman_monotone_kclique_size_lb`),
     (c) Cavalar–Kumar–Rossman (2022) (`k ≤ n^{1/3 - o(1)}`, `n^{Ω(√k)}` via ALWZ robust
         sunflowers, `ckr_alwz_clique_one_third_lb`), and
     (d) Błasiok–Meierhöfer (2025) (`k = Θ(√n / √(log n))`, breaking the 38-year
         `2^{Ω̃(n^{1/3})}` monotone barrier with `2^{Ω(√n / (log n)^{3/2})}`,
         `bm25_cor5_clique_exp_sqrt_lb` and `bm25_cor5_clique_exp_sqrt_asymptotic`).

3. **Three Peano-Free Complexity-Barrier Bridges & Honest Open Frontiers (`Section 3`):**
   - Pairs the unconditional BM '25 monotone Clique dichotomy cleanly (with zero `Peano`
     consistency assumptions) with:
     (a) `AlgebrizationBarrier` (`monotone_clique_and_algebrization_bridge`),
     (b) `NaturalProofsBarrier` (`monotone_clique_and_natural_proofs_bridge`), and
     (c) `PichVTC0AndVNC1Unprovability` (`monotone_clique_and_pich_bounded_arith_bridge`).
   - Records the genuinely open complexity frontiers (`CliqueNonMonotoneSuperPolyConjecture` and
     `SuperExpSqrtCliqueMonotoneConjecture`) explicitly as classical dichotomies.

4. **Single Isolated Peano Capstone (`Section 4`):**
   - `monotone_clique_approximation_dichotomy_grand_atlas [Entailment.Consistent Peano]` unites
     every pillar of the BM '25 mechanization and the four-decade monotone Clique progression with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- Jarosław Błasiok and Linus Meierhöfer (2025), *"Hardness of Clique Approximation for Monotone
  Circuits"*, *CCC 2025*, LIPIcs Vol. 339, Art. 4, pp. 4:1–4:20,
  https://doi.org/10.4230/LIPIcs.CCC.2025.4.
- Alexander A. Razborov (1985), *"Lower bounds on the monotone complexity of some Boolean
  functions"*, *Dokl. Akad. Nauk SSSR* 281(4):798–801.
- Noga Alon and Ravi B. Boppana (1987), *"The monotone circuit complexity of Boolean functions"*,
  *Combinatorica* 7(1):1–22, https://doi.org/10.1007/BF02579196.
- Benjamin Rossman (2014), *"The Monotone Complexity of `k`-Clique on Random Graphs"*,
  *SIAM J. Comput.* 43(1):256–279, https://doi.org/10.1137/110839059.
- Bruno Pasqualotto Cavalar, Mrinal Kumar, and Benjamin Rossman (2022), *"Monotone Circuit Lower
  Bounds from Robust Sunflowers"*, *Algorithmica* 84(12):3674–3705,
  https://doi.org/10.1007/s00453-022-01000-3.
- Ken E. Batcher (1968), *"Sorting networks and their applications"*, *AFIPS SJCC 1968*,
  pp. 307–314, https://doi.org/10.1145/1468075.1468121.
- Andrew C.-C. Yao (1977), *"Probabilistic computations: Toward a unified measure of complexity"*,
  *FOCS 1977*, pp. 222–227, https://doi.org/10.1109/SFCS.1977.24.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneCliqueApproximationDichotomyAtlas

open PNP.BoundedDepthFregeAndInterpolation
open PNP.RossmanThresholdGraphPatternCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.CKRRobustSunflowerMonotoneLB
open PNP.RossmanAverageCaseKCliqueMonotoneLB
open PNP.BM25ProperLiftingComparisonCore
open PNP.BM25RobustCliqueSunflowerApproximationCore
open PNP.BM25MonotoneCliqueGapUpperBoundCore
open PNP.OracleComplexityClasses
open PNP.SelfReduciblePSPACE
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Unified BM '25 Dichotomy, `G_{n, 1/2}` Phase Transition, & Refutation Ledger -/

/-- **BM '25 Core Approximation Dichotomy & `G_{n, 1/2}` Phase Transition:**
Bundles the four main theorems of the Błasiok–Meierhöfer (2025) mechanization:
1. **Proper-lifting clique sunflower bound (`Thm 12` & `Cor 13`):**
   `RCB(ℓ, p, ε) ≤ RB(ℓ, p^ℓ, ε / ℓ²) ≤ (1048576 * (log((ℓ + 1) / ε) + 1) / p^ℓ)^ℓ`.
2. **Matching monotone lower bound (`Thm 3`):**
   Every well-formed monotone circuit solving `D(T_α^-, T_β^+)` (or `GAP_{α, β}(n)`) for
   `6291456 α β log n ≤ n^{1 - δ}` has size at least `(1 / 12) * n^{δ² α / 64}`.
3. **Repaired deterministic monotone upper bound (`Thm 4`):**
   Whenever `β ≥ n^{1 - δ}` and `2 * ℓ ≤ β`, a deterministic well-formed monotone circuit (built
   from clique indicators and a padded descending Batcher bitonic sorting network) solves
   `D(T_α^-, T_β^+)` in size `O(n^{δ² α} · poly(α, log n))`.
4. **Tight `G_{n, 1/2}` polynomial/superpolynomial threshold at `β = n / 2^{Θ(√(log n))}`:**
   Superpolynomial (`> n^d` for every degree `d`) below `n / 2^{8(d + 2) √(log₂ n)} / poly(log n)`,
   versus polynomial (`≤ n^D` with `D = (c + 1)(2c + 6) + 3`) above `n / 2^{c √(log₂ n)}`. -/
theorem bm25_monotone_clique_approximation_dichotomy :
    -- (1) Proper-lifting `RCB ≤ RB` & explicit ALWZ `RCB` upper bound:
    (∀ {ℓ : Nat}, 1 ≤ ℓ → ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
      RCB ℓ p ε ≤ RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2) ∧
      (RCB ℓ p ε : ℝ) ≤ (1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ) ^ ℓ) ∧
    -- (2) Theorem 3 monotone circuit lower bound (`D(T_α^-, T_β^+)` & `GAP_{α,β}(n)`):
    (∀ {n α β : Nat}, 3 ≤ n → 4 ≤ α → 1 ≤ β → β ≤ n →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → 16 ≤ δ * ((α : ℝ) - 1) →
        (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2) →
        6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ) →
        ∀ C : MonotoneCircuit (n * n), C.WellFormed →
          (SolvesDistClique n α β C →
            (1 : ℝ) / 12 * (n : ℝ) ^ (δ ^ 2 * (α : ℝ) / 64) ≤ (C.size : ℝ)) ∧
          (SolvesGapClique n α β C →
            (1 : ℝ) / 12 * (n : ℝ) ^ (δ ^ 2 * (α : ℝ) / 64) ≤ (C.size : ℝ))) ∧
    -- (3) Repaired Theorem 4 deterministic monotone circuit upper bound (`O(n^{δ² α} · poly)`):
    (∀ {n α β : Nat}, 2 ≤ n → 4 ≤ α → β ≤ n →
      ∀ {δ : ℝ}, 0 < δ → (n : ℝ) ^ (1 - δ) ≤ (β : ℝ) →
        2 * Nat.ceil ((δ + Real.log 2 / Real.log (n : ℝ)) * ((α : ℝ) - 1) +
          2 * Real.sqrt ((α : ℝ) - 1) + 2) ≤ β →
        let δ' : ℝ := δ + Real.log 2 / Real.log (n : ℝ)
        let ℓ : Nat := Nat.ceil (δ' * ((α : ℝ) - 1) + 2 * Real.sqrt ((α : ℝ) - 1) + 2)
        let m : Nat := Nat.ceil (294 * (n : ℝ) ^ (δ' * (ℓ : ℝ)))
        let r : Nat := Nat.clog 2 m
        ∃ C : MonotoneCircuit (n * n), C.WellFormed ∧
          C.size ≤ m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2 ∧
          SolvesDistClique n α β C) ∧
    -- (4) Tight `G_{n, 1/2}` threshold at `β = n / 2^{Θ(√(log n))}` (superpoly LB vs. poly UB):
    ((∀ (d m β : Nat), 4 ≤ m → (8 * (d + 2)) ^ 2 ≤ m → 1 ≤ β → β ≤ 2 ^ m →
        6291456 * ((2 * m + 1 : Nat) : ℝ) * (β : ℝ) * ((m : ℝ) * Real.log 2) ≤
          ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((8 * (d + 2) : ℝ) * Real.sqrt (m : ℝ)) →
        ∀ C : MonotoneCircuit (2 ^ m * 2 ^ m), C.WellFormed →
          SolvesDistCliqueAt (2 ^ m) (1 / 2) β C →
          ((2 ^ m : Nat) : ℝ) ^ d < (C.size : ℝ)) ∧
      (∀ (c m β : Nat), 1 ≤ c → 16 ≤ m → (4 * c + 16) ^ 2 ≤ m → β ≤ 2 ^ m →
        ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (m : ℝ)) ≤ (β : ℝ) →
        ∃ C : MonotoneCircuit (2 ^ m * 2 ^ m), C.WellFormed ∧
          (C.size : ℝ) ≤ ((2 ^ m : Nat) : ℝ) ^ ((c + 1) * (2 * c + 6) + 3) ∧
          SolvesDistCliqueAt (2 ^ m) (1 / 2) β C)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ p ε hp0 hp1 hε0 hε1
    exact ⟨(bm25_thm12_rcb_le_rb hℓ hp0 hp1 hε0 hε1).2.2,
      bm25_cor13_rcb_upper_bound hℓ hp0 hp1 hε0 hε1⟩
  · intro n α β hn hα hβ1 hβn δ hδ0 hδ1 hδα hnδ hcond C hWF
    exact ⟨bm25_thm3_dist_clique_lb hn (by omega) hβ1 hβn hδ0 hδ1 hδα hnδ hcond C hWF,
      bm25_thm3_gap_clique_lb hn hα hβ1 hβn hδ0 hδ1 hδα hnδ hcond C hWF⟩
  · intro n α β hn hα hβn δ hδ0 hβ_lb h2ℓ
    exact bm25_thm4_repaired_upper_bound hn hα hβn hδ0 hβ_lb h2ℓ
  · intro d m β hm4 hmd hβ1 hβn hβ_ub C hWF hsol
    exact bm25_g_n_half_superpoly_lb d m β hm4 hmd hβ1 hβn hβ_ub C hWF hsol
  · intro c m β hc hm16 hmc hβn hβ_lb
    exact bm25_g_n_half_poly_ub c m β hc hm16 hmc hβn hβ_lb

/-- **BM '25 Constructive Counterexample & Proof-Repair Verification Ledger:**
Certifies all six concrete counterexample witnesses and non-power-of-2 Batcher padding checks
established across Modules 1–3:
1. Claim 29 all-nonempty strict separation witness (`5/2 < 11/4`).
2. Lemma 22 printed binomial-typo refutation (`1/15 ≠ 2/5` at `n = 6, β = 4, ℓ = 2`).
3. `α = 2` sharpness witness for the `GAP_{α, β} → D(T_α^-, T_β^+)` union bound (`1/3 < 45/100`).
4. Lemma 30 equality refutation (`2/5 < 4/9`) and inverted threshold `τ = 9 m (β/n)^ℓ` refutation
   (rejection rate `≥ 8/9` on `T_β^+`).
5. Section 4 printed `O(n^{δ² α / 2})` half-exponent refutation at `n = 2^16, α = 33, δ = 1/4,
   β = 2^12` (`1000 * q < p_neg` at `ℓ = 4`; `q < p_neg` for all `ℓ ∈ [1, 8]`; `1/q > n^{δ² α/2}`
   for all `ℓ ∈ [9, 4096]`).
6. Concrete padded Batcher threshold gate counts (`48` monotone gates for `m = 5, 6, 8`). -/
theorem bm25_errata_refutation_and_padding_ledger :
    -- (1) Claim 29 all-nonempty strict witness (`5/2` vs `11/4`):
    (let val : Bool → ℝ := fun b => if b then 1 else 0
     let I : Finset (Fin 2) := Finset.univ
     let hI : I.Nonempty := ⟨0, Finset.mem_univ _⟩
     let S : Fin 2 → Finset (Fin 2) := fun i => {i}
     let a : Fin 2 → ℝ := fun _ => (2 : ℝ)
     prodExpect (bernLaw (1 / 2 : ℝ)) (fun A : Fin 2 → Bool =>
       finSup I hI a + ∑ j ∈ stdCols 2 1, val (A j)) = 5 / 2 ∧
     prodExpect (bernLaw (1 / 2 : ℝ)) (fun A : Fin 2 → Bool =>
       finSup I hI (fun i => a i + ∑ j ∈ S i, val (A j))) = 11 / 4) ∧
    -- (2) Lemma 22 printed binomial-typo refutation (`1/15 ≠ 2/5`):
    ((((6 - 4).choose (4 - 2) : ℝ) / ((6).choose 4 : ℝ)) = 1 / 15 ∧
      (((4).choose 2 : ℝ) / ((6).choose 2 : ℝ)) = 2 / 5 ∧
      (((6 - 4).choose (4 - 2) : ℝ) / ((6).choose 4 : ℝ)) ≠
        (((4).choose 2 : ℝ) / ((6).choose 2 : ℝ))) ∧
    -- (3) `α = 2` sharpness witness (`1/3 < 45/100`):
    ((1 : ℝ) / 3 < ((Nat.choose 10 2 : Nat) : ℝ) * ((1 : ℝ) / 100)) ∧
    -- (4) Lemma 30 equality refutation & inverted threshold `τ ≥ 9 m (β/n)^ℓ` refutation:
    ((let A : Finset (Fin 6) := {0, 1}
      randomCliqueProb 6 4 (fun G => cliqueIndicator A G = true) = 2 / 5 ∧
      randomCliqueProb 6 4 (fun G => cliqueIndicator A G = true) < ((4 : ℝ) / 6) ^ 2) ∧
     (∀ {n β ℓ m : Nat}, 1 ≤ n → 1 ≤ β → β ≤ n → 2 ≤ ℓ → 1 ≤ m →
       ∀ (A : Fin m → { S : Finset (Fin n) // S.card = ℓ }) {τ : ℝ},
         9 * (m : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ ≤ τ →
         randomCliqueProb n β (fun G => τ ≤ (tupleHitCount A G : ℝ)) ≤ 1 / 9)) ∧
    -- (5) Printed `O(n^{δ² α / 2})` half-exponent refutation at `n = 2^16, α = 33, β = 2^12`:
    (erNegParam 65536 33 = 1 / 2 ∧
      (65536 : ℝ) ^ (1 - (1 / 4 : ℝ)) = 4096 ∧
      1000 * (((4096).choose 4 : ℝ) / ((65536).choose 4 : ℝ)) < (1 / 2 : ℝ) ^ ((4).choose 2) ∧
      (∀ ℓ ∈ Finset.Icc 1 8,
        ((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ) < (1 / 2 : ℝ) ^ (ℓ.choose 2)) ∧
      (∀ ℓ ∈ Finset.Icc 9 4096,
        (65536 : ℝ) ^ (((1 / 4 : ℝ) ^ 2 * 33) / 2) <
          1 / (((4096).choose ℓ : ℝ) / ((65536).choose ℓ : ℝ)))) ∧
    -- (6) Padded descending Batcher threshold gate counts (`m = 5, 6, 8` -> `48` gates):
    ((paddedThresholdCircuit 8 4 (by omega) (by omega)).size = 48 ∧
      (paddedThresholdCircuit 5 3 (by omega) (by omega)).size = 48 ∧
      (paddedThresholdCircuit 6 3 (by omega) (by omega)).size = 48) :=
  ⟨bm25_claim29_all_nonempty_strict_witness,
    bm25_lemma22_printed_typo_refutation,
    alpha_two_union_bound_exceeds_one_third,
    ⟨bm25_lemma30_equality_refutation,
      fun {_ _ _ _} hn hβ1 hβn hℓ hm A {_} hτ =>
        bm25_lemma30_inverted_threshold_refutation hn hβ1 hβn hℓ hm A hτ⟩,
    bm25_thm4_printed_half_exponent_refutation,
    paddedThresholdCircuit_concrete_witnesses⟩

/-! ## Section 2: Four-Decade Monotone Clique Lower-Bound Progression -/

/-- **Four-Decade Monotone Clique Lower-Bound Progression (1985–2025):**
Unifies all four historical milestones for monotone circuits computing or approximating `Clique`:
1. **Razborov (1985) & Alon–Boppana (1987):** `2^t` monotone circuit lower bound for
   `CLIQUE(n, t² + 1)` up to `k ≤ n^{1/4}` (`2^{Ω(n^{1/8})}` / `2^{Ω((n / log n)^{1/3})}` via
   classical Erdős–Rado sunflowers).
2. **Rossman (2014):** unconditional `> n^{k/4}` monotone circuit lower bound for constant `k ≥ 4`
   on threshold Erdős–Rényi random graphs `G(n, c₀ n^{-2/(k-1)})`.
3. **Cavalar–Kumar–Rossman (2022):** `n^{t / 3}` monotone circuit lower bound up to
   `k ≤ n^{1/3 - o(1)}` via ALWZ robust sunflowers.
4. **Błasiok–Meierhöfer (2025):** breaks the 38-year `2^{Ω̃(n^{1/3})}` monotone barrier for
   `Clique`, achieving `2^{Ω(√n / (log n)^{3/2})}` unconditionally for all `n ≥ 10^{30}`
   (and for every `n` above the closed-form threshold in `bm25_cor5_clique_exp_sqrt_lb`). -/
theorem monotone_clique_four_decade_progression :
    -- (1) Razborov (1985) & Alon–Boppana (1987):
    ((∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MonotoneCircuit (n * n),
        SeparatesCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
      (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n → ∀ C : MonotoneCircuit (n * n),
        ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size)) ∧
    -- (2) Rossman (2014) constant-`k` random-graph monotone lower bound (`> n^{k/4}`):
    (∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ C : MonotoneCircuit (n * n), C.WellFormed →
          ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false) →
          (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ)) ∧
    -- (3) Cavalar–Kumar–Rossman (2022) `n^{1/3}` regime via ALWZ robust sunflowers:
    (∀ {t n : Nat}, 2 ≤ t → 4 ≤ n →
      (2097152 * 4 * (t ^ 2 + 1) * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 3 ≤ n →
      ∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n (t ^ 2 + 1) C →
        n ^ (t / 3) ≤ C.size) ∧
    -- (4) Błasiok–Meierhöfer (2025) breaking the `2^{Ω̃(n^{1/3})}` barrier (`2^{Ω(√n/(log n)^{3/2})}`):
    ((∀ {n : Nat}, 3 ≤ n →
        6291456 * Real.exp 4 * (32 * Real.log (n : ℝ) + 16) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) →
        ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
          ∀ C : MonotoneCircuit (n * n), C.WellFormed →
            (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
            (2 : ℝ) ^ (Real.sqrt (n : ℝ) /
              (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) ≤ (C.size : ℝ)) ∧
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
          ∀ C : MonotoneCircuit (n * n), C.WellFormed →
            (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
            (2 : ℝ) ^ (Real.sqrt (n : ℝ) /
              (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) ≤ (C.size : ℝ))) := by
  have hckr := ckr_alwz_clique_one_third_comparison
  refine ⟨⟨hckr.1, fun ht hn C hC => alon_boppana_clique_monotone_lb ht hn hC⟩,
    hckr.2.2, hckr.2.1,
    ⟨fun hn hth => bm25_cor5_clique_exp_sqrt_lb hn hth,
      bm25_cor5_clique_exp_sqrt_asymptotic⟩⟩

/-! ## Section 3: Three Peano-Free Complexity-Barrier Bridges & Honest Open Frontiers -/

/-- **Open Frontier 1 (`SuperExpSqrtCliqueMonotoneConjecture`):**
Whether the monotone circuit complexity of `CLIQUE(n, k)` exceeds `2^{Ω(√n / (log n)^{3/2})}` —
for instance achieving `2^{Ω(n^{1/2 + ε})}` for some `ε > 0` — remains open; BM '25 reaches the
natural barrier of `O(√n)`-sized planted cliques in the current sunflower-approximation framework. -/
def SuperExpSqrtCliqueMonotoneConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
    ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (n * n), C.WellFormed →
        (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 / 2 : ℝ) + ε)) ≤ (C.size : ℝ)

/-- **Open Frontier 2 (`CliqueNonMonotoneSuperPolyConjecture`):**
Whether `k`-Clique admits superpolynomial **non-monotone** Boolean circuit lower bounds
(`NP ⊈ P/poly`) remains the central open problem of circuit complexity; monotone lower bounds
(even `2^{Ω(√n / (log n)^{3/2})}`) do not by themselves defeat negation gates. -/
def CliqueNonMonotoneSuperPolyConjecture : Prop :=
  ∀ d : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
    ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
      ∀ C : InterpCircuit (n * n), C.WellFormed →
        (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
        n ^ d < C.size

/-- **Peano-Free Barrier Bridge 1 — Algebrization (`AlgebrizationBarrier`):**
Pairs the unconditional BM '25 `2^{Ω(√n / (log n)^{3/2})}` monotone Clique lower bound and
`G_{n, 1/2}` threshold dichotomy with the Aaronson–Wigderson algebrization barrier
(`algebrization_prevents_p_eq_np_and_p_neq_np`), highlighting why lifting monotone circuit bounds
to non-monotone `P ≠ NP` must transcend algebrizing techniques. -/
theorem monotone_clique_and_algebrization_bridge :
    ((∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
          ∀ C : MonotoneCircuit (n * n), C.WellFormed →
            (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
            (2 : ℝ) ^ (Real.sqrt (n : ℝ) /
              (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) ≤ (C.size : ℝ)) ∧
      (∀ {ℓ : Nat}, 1 ≤ ℓ → ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
        RCB ℓ p ε ≤ RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2))) ∧
    (((∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
      ((InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (InNPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle))))) := by
  have halg := algebrization_prevents_p_eq_np_and_p_neq_np
  exact ⟨⟨bm25_cor5_clique_exp_sqrt_asymptotic,
      fun {_} hℓ {_ _} hp0 hp1 hε0 hε1 => (bm25_thm12_rcb_le_rb hℓ hp0 hp1 hε0 hε1).2.2⟩,
    ⟨halg.1, halg.2.1⟩⟩

/-- **Peano-Free Barrier Bridge 2 — Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
Pairs the unconditional BM '25 monotone approximation dichotomy (`bm25_thm3_dist_clique_lb` and
`bm25_thm4_repaired_upper_bound`) with the Razborov–Rudich natural proofs barrier
(`razborov_rudich_natural_proofs_barrier`), noting that monotone circuit lower bounds evade
largeness because almost all Boolean functions are non-monotone. -/
theorem monotone_clique_and_natural_proofs_bridge :
    ((∀ {n α β : Nat}, 3 ≤ n → 2 ≤ α → 1 ≤ β → β ≤ n →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → 16 ≤ δ * ((α : ℝ) - 1) →
          (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2) →
          6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ) →
          ∀ C : MonotoneCircuit (n * n), C.WellFormed → SolvesDistClique n α β C →
            (1 : ℝ) / 12 * (n : ℝ) ^ (δ ^ 2 * (α : ℝ) / 64) ≤ (C.size : ℝ)) ∧
      (∀ (c m β : Nat), 1 ≤ c → 16 ≤ m → (4 * c + 16) ^ 2 ≤ m → β ≤ 2 ^ m →
        ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (m : ℝ)) ≤ (β : ℝ) →
        ∃ C : MonotoneCircuit (2 ^ m * 2 ^ m), C.WellFormed ∧
          (C.size : ℝ) ≤ ((2 ^ m : Nat) : ℝ) ^ ((c + 1) * (2 * c + 6) + 3) ∧
          SolvesDistCliqueAt (2 ^ m) (1 / 2) β C)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨⟨fun {_ _ _} hn hα hβ1 hβn {_} hδ0 hδ1 hδα hnδ hcond C hWF hsol =>
      bm25_thm3_dist_clique_lb hn hα hβ1 hβn hδ0 hδ1 hδα hnδ hcond C hWF hsol,
    fun c m β hc hm16 hmc hβn hβ_lb =>
      bm25_g_n_half_poly_ub c m β hc hm16 hmc hβn hβ_lb⟩,
    fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **Peano-Free Barrier Bridge 3 — Pich Bounded-Arithmetic Unprovability & Open Frontiers
(`PichVTC0AndVNC1Unprovability`):**
Pairs the constructive BM '25 Batcher threshold-network upper bound and errata refutations with
the `V⁰ / VTC⁰ / VNC¹` bounded-arithmetic witnessing contrast and explicit classical dichotomies
for the two open Clique frontiers. -/
theorem monotone_clique_and_pich_bounded_arith_bridge :
    ((∀ {n β ℓ m : Nat} {p : ℝ}, 0 ≤ p → p ≤ 1 → 2 ≤ ℓ → ℓ ≤ β → β ≤ n →
        7 * p ^ (ℓ.choose 2) ≤ (β.choose ℓ : ℝ) / (n.choose ℓ : ℝ) →
        294 ≤ (m : ℝ) * ((β.choose ℓ : ℝ) / (n.choose ℓ : ℝ)) →
        let r := Nat.clog 2 m
        ∃ C : MonotoneCircuit (n * n), C.WellFormed ∧
          C.size ≤ m * ℓ.choose 2 + 2 ^ r * r * (r + 1) / 2 ∧
          SolvesDistCliqueAt n p β C) ∧
      (erNegParam 65536 33 = 1 / 2 ∧
        1000 * (((4096).choose 4 : ℝ) / ((65536).choose 4 : ℝ)) < (1 / 2 : ℝ) ^ ((4).choose 2))) ∧
    (((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) ∧
    ((SuperExpSqrtCliqueMonotoneConjecture ∨ ¬ SuperExpSqrtCliqueMonotoneConjecture) ∧
      (CliqueNonMonotoneSuperPolyConjecture ∨ ¬ CliqueNonMonotoneSuperPolyConjecture)) := by
  have hpich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  have href := bm25_thm4_printed_half_exponent_refutation
  exact ⟨⟨fun {_ _ _ _ _} hp0 hp1 hℓ2 hℓβ hβn hsep hm_ge =>
        bm25_yao_exists_monotone_circuit hp0 hp1 hℓ2 hℓβ hβn hsep hm_ge,
      ⟨href.1, href.2.2.1⟩⟩,
    ⟨hpich.1, hpich.2.1⟩,
    ⟨Classical.em _, Classical.em _⟩⟩

/-! ## Section 4: Single Isolated Peano Capstone -/

/-- **Grand Atlas Capstone — BM '25 Monotone Clique Approximation Dichotomy & Four-Barrier
Synthesis:**
Single isolated `[Entailment.Consistent Peano]` capstone uniting all three pillars of this
development:
- **Pillar I:** BM '25 proper-lifting comparison (`RCB ≤ RB`), `n^{Ω(δ² α)}` monotone lower bound,
  repaired `O(n^{δ² α} · poly(α, log n))` padded-Batcher upper bound, and tight `G_{n, 1/2}`
  threshold at `β = n / 2^{Θ(√(log n))}`.
- **Pillar II:** Four-decade monotone Clique lower-bound progression (`Alon–Boppana '87`,
  `Rossman '14`, `CKR '22`, and `BM '25` `2^{Ω(√n / (log n)^{3/2})}`) plus the six constructive
  errata-refutation & padding witnesses.
- **Pillar III:** Live four-barrier and escape-route synthesis (`GrandBarrierSynthesis`). -/
theorem monotone_clique_approximation_dichotomy_grand_atlas [Entailment.Consistent Peano] :
    -- Pillar I: BM '25 proper-lifting `RCB`, `Thm 3` LB, repaired `Thm 4` UB, `G_{n, 1/2}` dichotomy:
    ((∀ {ℓ : Nat}, 1 ≤ ℓ → ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → 0 < ε → ε ≤ 1 →
        RCB ℓ p ε ≤ RB ℓ (p ^ ℓ) (ε / (ℓ : ℝ) ^ 2)) ∧
      (∀ (d m β : Nat), 4 ≤ m → (8 * (d + 2)) ^ 2 ≤ m → 1 ≤ β → β ≤ 2 ^ m →
        6291456 * ((2 * m + 1 : Nat) : ℝ) * (β : ℝ) * ((m : ℝ) * Real.log 2) ≤
          ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((8 * (d + 2) : ℝ) * Real.sqrt (m : ℝ)) →
        ∀ C : MonotoneCircuit (2 ^ m * 2 ^ m), C.WellFormed →
          SolvesDistCliqueAt (2 ^ m) (1 / 2) β C →
          ((2 ^ m : Nat) : ℝ) ^ d < (C.size : ℝ)) ∧
      (∀ (c m β : Nat), 1 ≤ c → 16 ≤ m → (4 * c + 16) ^ 2 ≤ m → β ≤ 2 ^ m →
        ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((c : ℝ) * Real.sqrt (m : ℝ)) ≤ (β : ℝ) →
        ∃ C : MonotoneCircuit (2 ^ m * 2 ^ m), C.WellFormed ∧
          (C.size : ℝ) ≤ ((2 ^ m : Nat) : ℝ) ^ ((c + 1) * (2 * c + 6) + 3) ∧
          SolvesDistCliqueAt (2 ^ m) (1 / 2) β C)) ∧
    -- Pillar II: `2^{Ω(√n / (log n)^{3/2})}` barrier break + `CKR '22` `n^{1/3}` + `Thm 4` refutation:
    ((∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
          ∀ C : MonotoneCircuit (n * n), C.WellFormed →
            (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
            (2 : ℝ) ^ (Real.sqrt (n : ℝ) /
              (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) ≤ (C.size : ℝ)) ∧
      (∀ {t n : Nat}, 2 ≤ t → 4 ≤ n →
        (2097152 * 4 * (t ^ 2 + 1) * (Nat.log 2 n + 2) * (Nat.log 2 (t + 1) + 2)) ^ 3 ≤ n →
        ∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n (t ^ 2 + 1) C →
          n ^ (t / 3) ≤ C.size) ∧
      (1000 * (((4096).choose 4 : ℝ) / ((65536).choose 4 : ℝ)) < (1 / 2 : ℝ) ^ ((4).choose 2) ∧
        (paddedThresholdCircuit 5 3 (by omega) (by omega)).size = 48)) ∧
    -- Pillar III: Live Four-Barrier & Escape-Route Synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hdich := bm25_monotone_clique_approximation_dichotomy
  have hprog := monotone_clique_four_decade_progression
  have href := bm25_errata_refutation_and_padding_ledger
  have hgrand := four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun {_} hℓ {_ _} hp0 hp1 hε0 hε1 => (hdich.1 hℓ hp0 hp1 hε0 hε1).1,
      hdich.2.2.2.1, hdich.2.2.2.2⟩,
    ⟨hprog.2.2.2.2, hprog.2.2.1, href.2.2.2.2.1.2.2.1, href.2.2.2.2.2.2.1⟩,
    ⟨⟨hgrand.1.1.1, hgrand.1.1.2.1, hgrand.1.1.2.2.1, hgrand.1.1.2.2.2.1,
        hgrand.1.1.2.2.2.2.1, hgrand.1.1.2.2.2.2.2.2⟩,
      hgrand.2.1.1, hgrand.2.2.2.1⟩⟩

end PNP.MonotoneCliqueApproximationDichotomyAtlas
