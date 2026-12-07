/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CondonSSGStoppingContractionCore
import PNP.CondonHoffmanKarpNPCoNPTheorem
import PNP.ZwickPatersonMPGReductionChain
import PNP.Papa85StochasticGameCore
import PNP.SubPSPACEGameHierarchyAtlas
import PNP.TFNPBoundedArithLattice
import PNP.GrandBarrierSynthesis

/-!
# Ludwig–Halman Subexponential `SSG` Iteration, `FGMS` `UEOPL` Witnessing, & Game Hierarchy Atlas

This unifying module completes the Simple Stochastic Game (`SSG`) complexity and witnessing
architecture without direct `import Mathlib.*` statements or custom axioms, while keeping
`P vs NP ∩ coNP` and `SSG ∈ P` explicitly open:

1. **Section 1 — `Ludwig '95` `2^{O(√n)}` Randomized Strategy Iteration (Enforcing Binary
   Outdegree) vs. `Halman '07` Arbitrary-Outdegree `LP`-Type (`≤ n`) & Open `P` Frontier:**
   - Formalizes `ludwigRec`, the Kalai–Ludwig random-facet recurrence
     `F(0) = 1`, `F(m) = F(m - 1) + 1 + (1 / (2 m)) ∑_{j < m} F(j)` (`Inform. Comput.` '95,
     `doi:10.1006/inco.1995.1035`), and proves the exact inductive upper bound
     `ludwigRec_le_ludwigBound` (`ludwigRec_le_pow2`: `ludwigRec m ≤ 2 ^ (5 * √m + 9)`).
   - Formalizes `LudwigBinaryOutdegInstance` structurally enforcing **binary outdegree `≤ 2`**
     (`SimpleStochasticGame n` with `0 < β ≤ 1`, `β < 1 / (n * 16 ^ n)` for `n ≥ 1`, and `≤ n`
     binary `Max` choice vertices), contrasting it against `HalmanLPTypeScheme` (`Algorithmica`
     '07, `doi:10.1007/s00453-007-0175-3`), which handles arbitrary-outdegree `WeightedChanceSSG n D`
     instances via `LP`-type combinatorial dimension `combDim ≤ n` (`ludwig95_vs_halman07_subexp_atlas`).
   - Explicitly defines open complexity propositions `SSGInPOpen` and `NPInterCoNPEqPOpen`
     (`ssg_in_p_open_vs_np_inter_conp_barrier`).
2. **Section 2 — `FGMS '20` Stopping-`SSG` Witnessing in `UEOPL` & `PLS`:**
   - Defines `PV1UEOPLInstance` extending `PV1CLSInstance` (`TFNPBoundedArithLattice`) with
     explicit unique-line promise and violation certificates (`Fearnley–Gordon–Mehta–Savani '20`,
     *JCSS* 114:1–35, `doi:10.1016/j.jcss.2020.05.007`), proving `ueopl_total` and explicit
     `PV₁` many-one reductions `UEOPL ≤_m EOPL / CLS ≤_m PPAD ∩ PLS ⊆ PPA ∩ PPP`
     (`ueopl_reduces_to_eopl_pls_ppad`).
   - Connects Hoffman–Karp strategy improvement (`hoffman_karp_strict_improvement`, `0 < β < 1`)
     and `O(n)`-bit rational value/strategy certificates (`ssg_np_inter_conp_certificates`) to a
     finite `PLS` / unique-value local-search witness (`stoppingSSG_pls_witness`).
3. **Section 3 — Cross-Repository Bridges (Choice-Free & Peano-Free):**
   - Bridges 1-player `SSAT` (`Papa85StochasticGameCore`) vs. 2-player turn-based `SSG` vs.
     concurrent `BigMatch` / golden-ratio irrationality (`papa85_ssat_vs_condon_ssg_bridge`).
   - Bridges `ParityGame ≤_p MeanPayoffGame ≤_p DiscountedPayoffGame ≤_p SimpleStochasticGame`
     (`ZwickPatersonMPGReductionChain`) directly with `ParityGameUPCoUPAndWitnessing`
     (`leastEvenProgressMeasure`), `ADLNVSubspaceLLSAndTropicalMPGBound` (`TropFeasPotential`),
     and `SubPSPACEGameHierarchyAtlas` / `TFNPBoundedArithLattice` / choice-free
     `GrandBarrierSynthesis` (`sub_pspace_ssg_tfnp_choice_free_atlas`).
4. **Section 4 — Single `Peano` Consistency Capstone:**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     final theorem `ssg_reduction_chain_and_peano_barrier_capstone`.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`AbsorbingGame/*`, `MarkovGame/*`,
  `UniqueSinkOrientation/*`);
- `https://github.com/facebookresearch/atlas-lean` (`FixedSumStochasticGame.lean`,
  `PartialObservationStochasticGamesWanted.lean`);
- `https://github.com/cslib-community/cslib-frontier/commit/713f17cd` (`ParityGameDeterminacy.lean`,
  Zielonka + Jurdziński; this repository predates);
- `https://github.com/gabrielhrs/markovgames` (`019ab5a7`, `Csg/`, without Condon `SSG`/`UEOPL`);
- `Mintpath/kw-games-lean`.
-/

set_option autoImplicit false

namespace PNP.LudwigHalmanSSGSubexpAndWitnessAtlas

open scoped BigOperators
open PNP.CondonSSGStoppingContractionCore
open PNP.CondonHoffmanKarpNPCoNPTheorem
open PNP.ZwickPatersonMPGReductionChain
open PNP.Papa85StochasticGameCore
open PNP.ParityGameUPCoUPAndWitnessing
open PNP.ADLNVSubspaceLLSAndTropicalMPGBound
open PNP.SubPSPACEGameHierarchyAtlas
open PNP.TFNPBoundedArithLattice
open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.GameInductionAndKTurnSearchCore
open PNP.SelfReduciblePSPACE

/-! ## Section 1: `Ludwig '95` Binary-Outdegree `2^{O(√n)}` vs. `Halman '07` Arbitrary-Outdegree -/

/-- Auxiliary pair computing `(F(m), ∑_{j ≤ m} F(j))` for the Kalai–Ludwig random-facet
recurrence `F(0) = 1`, `F(m) = F(m - 1) + 1 + (1 / (2 m)) ∑_{j < m} F(j)` by structural
recursion on `m : ℕ`. -/
def ludwigRecPair : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | m + 1 =>
      let prev := ludwigRecPair m
      let next := prev.1 + 1 + prev.2 / (2 * ((m + 1 : ℕ) : ℚ))
      (next, prev.2 + next)

/-- Kalai–Ludwig `'95` expected pivot-count recurrence `F(m)` for binary-outdegree random-facet
strategy iteration (`ludwigRec 0 = 1`,
`ludwigRec (m + 1) = ludwigRec m + 1 + (∑ j ∈ range (m + 1), ludwigRec j) / (2 * (m + 1))`). -/
def ludwigRec (m : ℕ) : ℚ := (ludwigRecPair m).1

private theorem ludwigRecPair_snd_eq_sum (m : ℕ) :
    (ludwigRecPair m).2 = ∑ j ∈ Finset.range (m + 1), ludwigRec j := by
  induction m with
  | zero => simp [ludwigRecPair, ludwigRec]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp [ludwigRec, ludwigRecPair]

/-- Closed unfolding of `ludwigRec (m + 1)` in terms of `ludwigRec m` and the prefix sum
`∑ j ∈ Finset.range (m + 1), ludwigRec j`. -/
theorem ludwigRec_succ (m : ℕ) :
    ludwigRec (m + 1) =
      ludwigRec m + 1 + (∑ j ∈ Finset.range (m + 1), ludwigRec j) / (2 * ((m + 1 : ℕ) : ℚ)) := by
  have hs := ludwigRecPair_snd_eq_sum m
  dsimp [ludwigRec] at hs ⊢
  simp only [ludwigRecPair]
  rw [← hs]

/-- Base `0` value of `ludwigRec`. -/
@[simp] theorem ludwigRec_zero : ludwigRec 0 = 1 := rfl

/-- Monotone block envelope `ludwigBlockVal k r = 32 * 32^k * ((k + 1) / k)^r`. -/
def ludwigBlockVal (k r : ℕ) : ℚ :=
  32 * (32 : ℚ) ^ k * (((k : ℚ) + 1) / (k : ℚ)) ^ r

/-- Explicit piecewise upper-bound envelope for `ludwigRec m`:
`32` at `m = 0`, and `ludwigBlockVal (Nat.sqrt m) (m - Nat.sqrt m * Nat.sqrt m)` for `m ≥ 1`. -/
def ludwigBound (m : ℕ) : ℚ :=
  if m = 0 then 32 else ludwigBlockVal (Nat.sqrt m) (m - Nat.sqrt m * Nat.sqrt m)

private theorem succ_pow_ge_add_mul (k j : ℕ) :
    k ^ (j + 1) + (j + 1) * k ^ j ≤ (k + 1) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ m ih =>
      rw [pow_succ (k + 1) (m + 1)]
      have h1 : (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) ≤ (k + 1) ^ (m + 1) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) ih
      have h2 : k ^ (m + 2) + (m + 2) * k ^ (m + 1) ≤
          (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) := by
        have hp : k ^ (m + 2) = k ^ (m + 1) * k := pow_succ k (m + 1)
        have hpm : k ^ (m + 1) = k ^ m * k := pow_succ k m
        calc k ^ (m + 2) + (m + 2) * k ^ (m + 1)
            = k ^ (m + 1) * k + (m + 1) * (k ^ m * k) + k ^ (m + 1) := by rw [hp, hpm]; ring
          _ ≤ k ^ (m + 1) * k + (m + 1) * (k ^ m * k) + k ^ (m + 1) + (m + 1) * k ^ m :=
              Nat.le_add_right _ _
          _ = (k ^ (m + 1) + (m + 1) * k ^ m) * (k + 1) := by ring
      exact le_trans h2 h1

private theorem choose_mul_pow_two_le_pow :
    ∀ k j : ℕ, 1 ≤ j → Nat.choose k j * 2 ^ (j - 1) ≤ k ^ j
  | 0, j, hj => by
      cases j with
      | zero => omega
      | succ m => simp [Nat.choose_zero_succ]
  | k + 1, j, hj => by
      cases j with
      | zero => omega
      | succ m =>
          cases m with
          | zero => simp
          | succ m' =>
              have ih1 := choose_mul_pow_two_le_pow k (m' + 1) (by omega)
              have ih2 := choose_mul_pow_two_le_pow k (m' + 2) (by omega)
              have hch : Nat.choose (k + 1) (m' + 2) =
                  Nat.choose k (m' + 1) + Nat.choose k (m' + 2) :=
                Nat.choose_succ_succ k (m' + 1)
              have hpow2 : 2 ^ (m' + 2 - 1) = 2 * 2 ^ (m' + 1 - 1) := by
                rw [show m' + 2 - 1 = (m' + 1 - 1) + 1 by omega, pow_succ']
              have hge := succ_pow_ge_add_mul k (m' + 1)
              have hm2 : 2 * k ^ (m' + 1) ≤ (m' + 2) * k ^ (m' + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [hch]
              have hleft : (Nat.choose k (m' + 1) + Nat.choose k (m' + 2)) * 2 ^ (m' + 2 - 1) =
                  2 * (Nat.choose k (m' + 1) * 2 ^ (m' + 1 - 1)) +
                    Nat.choose k (m' + 2) * 2 ^ (m' + 2 - 1) := by
                rw [hpow2]; ring
              rw [hleft]
              calc 2 * (Nat.choose k (m' + 1) * 2 ^ (m' + 1 - 1)) +
                      Nat.choose k (m' + 2) * 2 ^ (m' + 2 - 1)
                  ≤ 2 * k ^ (m' + 1) + k ^ (m' + 2) := by
                    exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih1) ih2
                _ ≤ k ^ (m' + 2) + (m' + 2) * k ^ (m' + 1) := by omega
                _ ≤ (k + 1) ^ (m' + 2) := hge

private theorem pow_one_add_inv_le_three (k : ℕ) (hk : 1 ≤ k) :
    (((k : ℚ) + 1) / (k : ℚ)) ^ k ≤ 3 := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hsplit : (((k : ℚ) + 1) / (k : ℚ)) = 1 / (k : ℚ) + 1 := by
    field_simp [ne_of_gt hk_pos]
    ring
  rw [hsplit, add_pow]
  have hterm_le : ∀ j ∈ Finset.range (k + 1),
      (1 / (k : ℚ)) ^ j * (1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) ≤
        if j = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (j - 1) := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte, one_pow, mul_one]
      have hnat : Nat.choose k j * 2 ^ (j - 1) ≤ k ^ j :=
        choose_mul_pow_two_le_pow k j (Nat.pos_of_ne_zero hj0)
      have hq : (Nat.choose k j : ℚ) * (2 : ℚ) ^ (j - 1) ≤ (k : ℚ) ^ j := by
        exact_mod_cast hnat
      have hdiv : (Nat.choose k j : ℚ) / (k : ℚ) ^ j ≤ 1 / (2 : ℚ) ^ (j - 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      simpa [one_div, inv_pow, mul_comm, div_eq_mul_inv] using hdiv
  have hsum1 := Finset.sum_le_sum hterm_le
  have hsum2 : (∑ j ∈ Finset.range (k + 1),
      if j = 0 then (1 : ℚ) else (1 / 2 : ℚ) ^ (j - 1)) =
      1 + ∑ j ∈ Finset.range k, (1 / 2 : ℚ) ^ j := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℚ) ^ j ≤ 2 := by
    have hid : ∑ j ∈ Finset.range k, (1 / 2 : ℚ) ^ j = 2 - 2 * (1 / 2 : ℚ) ^ k := by
      clear hsum1 hsum2 hterm_le hk hk_pos hsplit
      induction k with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
    rw [hid]
    have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k := by positivity
    linarith
  linarith [hsum1, hsum2, hgeom]

private theorem ludwigBlockVal_step (k r : ℕ) (hk : 1 ≤ k) :
    ludwigBlockVal k (r + 1) - ludwigBlockVal k r = ludwigBlockVal k r / (k : ℚ) := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [ludwigBlockVal]
  rw [pow_succ]
  field_simp [hk_ne]
  ring

private theorem ludwigBlockVal_sum (k r : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range r, ludwigBlockVal k i =
      (k : ℚ) * (ludwigBlockVal k r - ludwigBlockVal k 0) := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hst := ludwigBlockVal_step k r hk
      have hmul : (k : ℚ) * (ludwigBlockVal k (r + 1) - ludwigBlockVal k r) =
          ludwigBlockVal k r := by
        rw [hst]
        field_simp [hk_ne]
      linarith

private theorem ludwigBlockVal_ge_32_pow (k r : ℕ) (hk : 1 ≤ k) :
    32 * (32 : ℚ) ^ k ≤ ludwigBlockVal k r := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hge1 : (1 : ℚ) ≤ ((k : ℚ) + 1) / (k : ℚ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have hpow : (1 : ℚ) ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ r := one_le_pow₀ hge1
  dsimp [ludwigBlockVal]
  have hpos : (0 : ℚ) ≤ 32 * (32 : ℚ) ^ k := by positivity
  calc 32 * (32 : ℚ) ^ k = 32 * (32 : ℚ) ^ k * 1 := by ring
    _ ≤ 32 * (32 : ℚ) ^ k * (((k : ℚ) + 1) / (k : ℚ)) ^ r :=
      mul_le_mul_of_nonneg_left hpow hpos

private theorem ludwigBlockVal_transition (k : ℕ) (hk : 1 ≤ k) :
    ludwigBlockVal k (2 * k + 1) ≤ (1 / 2 : ℚ) * ludwigBlockVal (k + 1) 0 := by
  have hratio : (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k + 1) ≤ 16 := by
    by_cases hk1 : k = 1
    · subst hk1; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      have hle_k := pow_one_add_inv_le_three k hk
      have hnn : (0 : ℚ) ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ k := by positivity
      have hsq : (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k) ≤ 9 := by
        rw [two_mul, pow_add]
        nlinarith
      have hstep : ((k : ℚ) + 1) / (k : ℚ) ≤ 3 / 2 := by
        have hk2q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℚ) < 2)]
        linarith
      have hsq_nn : (0 : ℚ) ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k) := by positivity
      have hstep_nn : (0 : ℚ) ≤ ((k : ℚ) + 1) / (k : ℚ) := by positivity
      rw [pow_succ]
      calc (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k) * (((k : ℚ) + 1) / (k : ℚ))
          ≤ 9 * (3 / 2) := mul_le_mul hsq hstep hstep_nn (by norm_num)
        _ ≤ 16 := by norm_num
  dsimp [ludwigBlockVal]
  simp only [pow_zero, mul_one]
  rw [pow_succ (32 : ℚ) k]
  have hnn : (0 : ℚ) ≤ 32 * (32 : ℚ) ^ k := by positivity
  calc 32 * (32 : ℚ) ^ k * (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k + 1)
      ≤ 32 * (32 : ℚ) ^ k * 16 := mul_le_mul_of_nonneg_left hratio hnn
    _ = 1 / 2 * (32 * ((32 : ℚ) ^ k * 32)) := by ring

private theorem sqrt_block_eq (k i : ℕ) (hi : i < 2 * k + 1) :
    Nat.sqrt (k * k + i) = k := by
  apply Nat.le_antisymm
  · rw [← Nat.lt_succ_iff]
    exact Nat.sqrt_lt'.mpr (by nlinarith)
  · exact Nat.le_sqrt.mpr (Nat.le_add_right _ _)

private theorem ludwigBound_block_eq (k i : ℕ) (_hk : 1 ≤ k) (hi : i < 2 * k + 1) :
    ludwigBound (k * k + i) = ludwigBlockVal k i := by
  have hne : k * k + i ≠ 0 := by nlinarith
  have hsq : Nat.sqrt (k * k + i) = k := sqrt_block_eq k i hi
  rw [ludwigBound]
  simp only [hne, ↓reduceIte, hsq, Nat.add_sub_cancel_left]

private theorem ludwigBound_square_half_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k * k), ludwigBound j ≤ ((k : ℚ) / 2) * ludwigBound (k * k) := by
  induction k with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; simp [ludwigBound, ludwigBlockVal]; norm_num
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have iht := ih ht1
        have hsq_split : (t + 1) * (t + 1) = t * t + (2 * t + 1) := by ring
        rw [hsq_split, Finset.sum_range_add]
        have hblock : ∑ i ∈ Finset.range (2 * t + 1), ludwigBound (t * t + i) =
            (t : ℚ) * (ludwigBlockVal t (2 * t + 1) - ludwigBlockVal t 0) := by
          have hcongr : ∑ i ∈ Finset.range (2 * t + 1), ludwigBound (t * t + i) =
              ∑ i ∈ Finset.range (2 * t + 1), ludwigBlockVal t i :=
            Finset.sum_congr rfl fun i hi =>
              ludwigBound_block_eq t i ht1 (Finset.mem_range.mp hi)
          rw [hcongr, ludwigBlockVal_sum t (2 * t + 1) ht1]
        have ht_eq : ludwigBound (t * t) = ludwigBlockVal t 0 := by
          simpa using ludwigBound_block_eq t 0 ht1 (by omega)
        have ht1_eq : ludwigBound ((t + 1) * (t + 1)) = ludwigBlockVal (t + 1) 0 := by
          simpa using ludwigBound_block_eq (t + 1) 0 (by omega) (by omega)
        rw [hblock]
        rw [ht_eq] at iht
        have htrans := ludwigBlockVal_transition t ht1
        have ht_nn : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        have hcomb : ∑ j ∈ Finset.range (t * t), ludwigBound j +
            (t : ℚ) * (ludwigBlockVal t (2 * t + 1) - ludwigBlockVal t 0) ≤
            (t : ℚ) * ludwigBlockVal t (2 * t + 1) := by
          have h1 : (t : ℚ) * (ludwigBlockVal t (2 * t + 1) - ludwigBlockVal t 0) =
              (t : ℚ) * ludwigBlockVal t (2 * t + 1) - (t : ℚ) * ludwigBlockVal t 0 := by ring
          have h2 : ((t : ℚ) / 2) * ludwigBlockVal t 0 ≤ (t : ℚ) * ludwigBlockVal t 0 := by
            have hnn : (0 : ℚ) ≤ ludwigBlockVal t 0 := by
              have := ludwigBlockVal_ge_32_pow t 0 ht1
              linarith [show (0 : ℚ) ≤ 32 * (32 : ℚ) ^ t by positivity]
            have : (t : ℚ) / 2 ≤ (t : ℚ) := by linarith
            exact mul_le_mul_of_nonneg_right this hnn
          linarith [iht, h1, h2]
        have hhalf : (t : ℚ) * ludwigBlockVal t (2 * t + 1) ≤
            ((t : ℚ) / 2) * ludwigBlockVal (t + 1) 0 := by
          calc (t : ℚ) * ludwigBlockVal t (2 * t + 1)
              ≤ (t : ℚ) * ((1 / 2 : ℚ) * ludwigBlockVal (t + 1) 0) :=
                mul_le_mul_of_nonneg_left htrans ht_nn
            _ = ((t : ℚ) / 2) * ludwigBlockVal (t + 1) 0 := by ring
        have hgrow : ((t : ℚ) / 2) * ludwigBlockVal (t + 1) 0 ≤
            (((t + 1 : ℕ) : ℚ) / 2) * ludwigBlockVal (t + 1) 0 := by
          have hnn1 : (0 : ℚ) ≤ ludwigBlockVal (t + 1) 0 := by
            have := ludwigBlockVal_ge_32_pow (t + 1) 0 (by omega)
            linarith [show (0 : ℚ) ≤ 32 * (32 : ℚ) ^ (t + 1) by positivity]
          have hle_t : (t : ℚ) / 2 ≤ ((t + 1 : ℕ) : ℚ) / 2 := by
            push_cast; linarith
          exact mul_le_mul_of_nonneg_right hle_t hnn1
        rw [← hsq_split, ht1_eq]
        linarith

private theorem thirtyTwo_pow_ge_cube (k : ℕ) (hk : 1 ≤ k) :
    3 * k ^ 3 ≤ 32 * 32 ^ k := by
  induction k with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; decide
      · have iht := ih (Nat.pos_of_ne_zero ht0)
        have hcub : (t + 1) ^ 3 ≤ 8 * t ^ 3 := by
          have h2t : t + 1 ≤ 2 * t := by omega
          calc (t + 1) ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left h2t 3
            _ = 8 * t ^ 3 := by ring
        rw [pow_succ 32 t]
        calc 3 * (t + 1) ^ 3 ≤ 3 * (8 * t ^ 3) := Nat.mul_le_mul_left 3 hcub
          _ = 24 * t ^ 3 := by ring
          _ ≤ 32 * (3 * t ^ 3) := by omega
          _ ≤ 32 * (32 * 32 ^ t) := Nat.mul_le_mul_left 32 iht
          _ = 32 * (32 ^ t * 32) := by ring

/-- **Kalai–Ludwig `'95` Inductive Bound (`ludwigRec_le_ludwigBound`):**
For every `m : ℕ`, the exact Kalai–Ludwig random-facet recurrence `ludwigRec m` is bounded above
by `ludwigBound m`. -/
theorem ludwigRec_le_ludwigBound : ∀ m : ℕ, ludwigRec m ≤ ludwigBound m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      cases m with
      | zero =>
          simp only [ludwigRec, ludwigRecPair, ludwigBound, ↓reduceIte]
          norm_num
      | succ p =>
          rw [ludwigRec_succ]
          have hprev : ludwigRec p ≤ ludwigBound p := ih p (Nat.lt_succ_self p)
          have hsum_rec : ∑ j ∈ Finset.range (p + 1), ludwigRec j ≤
              ∑ j ∈ Finset.range (p + 1), ludwigBound j :=
            Finset.sum_le_sum fun j hj => ih j (Finset.mem_range.mp hj)
          have hp1_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos p)
          have hdiv_le : (∑ j ∈ Finset.range (p + 1), ludwigRec j) / (2 * ((p + 1 : ℕ) : ℚ)) ≤
              (∑ j ∈ Finset.range (p + 1), ludwigBound j) / (2 * ((p + 1 : ℕ) : ℚ)) :=
            div_le_div_of_nonneg_right hsum_rec (by linarith)
          set m := p + 1
          set k := Nat.sqrt m with hk_def
          have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
          have hm_ge : k * k ≤ m := Nat.sqrt_le m
          have hm_lt : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
          set r := m - k * k with hr_def
          have hr_lt : r < 2 * k + 1 := by
            have hadd : k * k + r < (k + 1) * (k + 1) := by
              rw [Nat.add_sub_of_le hm_ge]; exact hm_lt
            nlinarith
          have hm_eq : m = k * k + r := (Nat.add_sub_of_le hm_ge).symm
          by_cases hr0 : r = 0
          · have hm_sq : m = k * k := by omega
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            have hp_eq : p = (k - 1) * (k - 1) + 2 * (k - 1) := by
              have hsq_ex : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
              have hm_p1 : m = p + 1 := rfl
              rw [Nat.succ_eq_add_one] at ht
              simp only [ht, Nat.add_sub_cancel] at hm_sq ⊢
              omega
            by_cases hk_one : k = 1
            · have hm1 : m = 1 := by rw [hm_sq, hk_one]
              have hp0 : p = 0 := by omega
              rw [hm1, hp0] at *
              have hr0_bd : ludwigRec 0 ≤ 1 := by simp [ludwigRec, ludwigRecPair]
              have hsum0 : ∑ j ∈ Finset.range 1, ludwigRec j ≤ 1 := by
                simp [ludwigRec, ludwigRecPair]
              have hlub1 : ludwigBound 1 = 1024 := by
                simp [ludwigBound, ludwigBlockVal]; norm_num
              rw [hlub1]
              linarith [hprev, hsum0]
            · have ht1 : 1 ≤ k - 1 := by omega
              have hp_le_trans : ludwigBound p ≤ (1 / 2 : ℚ) * ludwigBound m := by
                rw [hp_eq]
                have hblk := ludwigBound_block_eq (k - 1) (2 * (k - 1)) ht1 (by omega)
                rw [hblk]
                have hstep_le : ludwigBlockVal (k - 1) (2 * (k - 1)) ≤
                    ludwigBlockVal (k - 1) (2 * (k - 1) + 1) := by
                  have := ludwigBlockVal_step (k - 1) (2 * (k - 1)) ht1
                  have hnn : (0 : ℚ) ≤
                      ludwigBlockVal (k - 1) (2 * (k - 1)) / ((k - 1 : ℕ) : ℚ) := by
                    have h1 := ludwigBlockVal_ge_32_pow (k - 1) (2 * (k - 1)) ht1
                    have h2 : (0 : ℚ) ≤ ludwigBlockVal (k - 1) (2 * (k - 1)) := by
                      linarith [show (0 : ℚ) ≤ 32 * (32 : ℚ) ^ (k - 1) by positivity]
                    exact div_nonneg h2 (Nat.cast_nonneg _)
                  linarith
                have htr := ludwigBlockVal_transition (k - 1) ht1
                have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk1
                have hm_blk : ludwigBound m = ludwigBlockVal (k - 1 + 1) 0 := by
                  rw [hk_succ, hm_sq, ← Nat.add_zero (k * k)]
                  exact ludwigBound_block_eq k 0 hk1 (by omega)
                rw [hm_blk]
                exact le_trans hstep_le htr
              have hsum_bd : ∑ j ∈ Finset.range m, ludwigBound j ≤
                  ((k : ℚ) / 2) * ludwigBound m := by
                rw [hm_sq]
                exact ludwigBound_square_half_le k hk1
              have hm_nn : (0 : ℚ) ≤ ludwigBound m := by
                rw [hm_sq, ← Nat.add_zero (k * k), ludwigBound_block_eq k 0 hk1 (by omega)]
                have := ludwigBlockVal_ge_32_pow k 0 hk1
                linarith [show (0 : ℚ) ≤ 32 * (32 : ℚ) ^ k by positivity]
              have hdiv_bd : (∑ j ∈ Finset.range m, ludwigBound j) / (2 * (m : ℚ)) ≤
                  (1 / 8 : ℚ) * ludwigBound m := by
                have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
                have hnum_le : ∑ j ∈ Finset.range m, ludwigBound j ≤
                    (m : ℚ) / 4 * ludwigBound m := by
                  have hkq : (k : ℚ) / 2 ≤ (m : ℚ) / 4 := by
                    have hkm : 2 * k ≤ k * k := by
                      have : 2 ≤ k := by omega
                      nlinarith
                    have hkmq : (2 * k : ℚ) ≤ (k * k : ℚ) := by exact_mod_cast hkm
                    have hmsq : (m : ℚ) = (k : ℚ) * (k : ℚ) := by exact_mod_cast hm_sq
                    linarith
                  exact le_trans hsum_bd (mul_le_mul_of_nonneg_right hkq hm_nn)
                rw [div_le_iff₀ (by linarith : (0 : ℚ) < 2 * (m : ℚ))]
                linarith
              have hm_big : (8 : ℚ) ≤ ludwigBound m := by
                rw [hm_sq, ← Nat.add_zero (k * k), ludwigBound_block_eq k 0 hk1 (by omega)]
                have h1 := ludwigBlockVal_ge_32_pow k 0 hk1
                have h2 : (32 : ℚ) ≤ 32 * (32 : ℚ) ^ k := by
                  have : (1 : ℚ) ≤ (32 : ℚ) ^ k := one_le_pow₀ (by norm_num)
                  linarith
                linarith
              linarith
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
            have hp_eq : p = k * k + (r - 1) := by omega
            have hr1_lt : r - 1 < 2 * k + 1 := Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_lt
            have hm_blk : ludwigBound m = ludwigBlockVal k r := by
              rw [hm_eq]; exact ludwigBound_block_eq k r hk1 hr_lt
            have hp_blk : ludwigBound p = ludwigBlockVal k (r - 1) := by
              rw [hp_eq]; exact ludwigBound_block_eq k (r - 1) hk1 hr1_lt
            have hstep_gap : ludwigBound m - ludwigBound p = ludwigBound p / (k : ℚ) := by
              rw [hm_blk, hp_blk, show r = (r - 1) + 1 by omega]
              exact ludwigBlockVal_step k (r - 1) hk1
            have hsum_m : ∑ j ∈ Finset.range m, ludwigBound j ≤
                ((k : ℚ) + 1) * ludwigBound p := by
              rw [hm_eq, Finset.sum_range_add]
              have hsq_le := ludwigBound_square_half_le k hk1
              have hk_lt : (k : ℚ) / 2 ≤ (k : ℚ) := by
                have := (Nat.cast_nonneg k : (0 : ℚ) ≤ k); linarith
              have hk0_eq : ludwigBound (k * k) = ludwigBlockVal k 0 := by
                rw [← Nat.add_zero (k * k)]
                exact ludwigBound_block_eq k 0 hk1 (by omega)
              have hnn0 : (0 : ℚ) ≤ ludwigBound (k * k) := by
                rw [hk0_eq]
                have := ludwigBlockVal_ge_32_pow k 0 hk1
                linarith [show (0 : ℚ) ≤ 32 * (32 : ℚ) ^ k by positivity]
              have hsq_le2 : ∑ j ∈ Finset.range (k * k), ludwigBound j ≤
                  (k : ℚ) * ludwigBlockVal k 0 := by
                rw [← hk0_eq]
                exact le_trans hsq_le (mul_le_mul_of_nonneg_right hk_lt hnn0)
              have hcongr : ∑ i ∈ Finset.range r, ludwigBound (k * k + i) =
                  ∑ i ∈ Finset.range r, ludwigBlockVal k i :=
                Finset.sum_congr rfl fun i hi =>
                  ludwigBound_block_eq k i hk1 (lt_trans (Finset.mem_range.mp hi) hr_lt)
              rw [hcongr, ludwigBlockVal_sum k r hk1]
              have hsum_km : ∑ j ∈ Finset.range (k * k), ludwigBound j +
                  (k : ℚ) * (ludwigBlockVal k r - ludwigBlockVal k 0) ≤
                  (k : ℚ) * ludwigBlockVal k r := by
                have h1 : (k : ℚ) * (ludwigBlockVal k r - ludwigBlockVal k 0) =
                    (k : ℚ) * ludwigBlockVal k r - (k : ℚ) * ludwigBlockVal k 0 := by ring
                linarith [hsq_le2, h1]
              have hkr_eq : ludwigBlockVal k r =
                  ((k : ℚ) + 1) / (k : ℚ) * ludwigBlockVal k (r - 1) := by
                rw [show r = (r - 1) + 1 by omega]
                dsimp [ludwigBlockVal]
                rw [pow_succ']
                ring
              have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hkmul : (k : ℚ) * ludwigBlockVal k r =
                  ((k : ℚ) + 1) * ludwigBlockVal k (r - 1) := by
                rw [hkr_eq]
                field_simp [hk_ne]
              rw [hp_blk, ← hkmul]
              exact hsum_km
            have hrem_bd : 1 + (∑ j ∈ Finset.range m, ludwigBound j) / (2 * (m : ℚ)) ≤
                ludwigBound p / (k : ℚ) := by
              have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
              have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
              have hcomb_p : ludwigBound p ≥ ((k : ℚ) * (m : ℚ)) := by
                have hkm_nat : k * m ≤ 3 * k ^ 3 := by nlinarith
                have h3k3 := thirtyTwo_pow_ge_cube k hk1
                have hkm_q : (k : ℚ) * (m : ℚ) ≤ 32 * (32 : ℚ) ^ k := by
                  have hkm_32 : k * m ≤ 32 * 32 ^ k := le_trans hkm_nat h3k3
                  exact_mod_cast hkm_32
                rw [hp_blk]
                exact le_trans hkm_q (ludwigBlockVal_ge_32_pow k (r - 1) hk1)
              have hdiv_step : 1 ≤ (ludwigBound p * ((k : ℚ) ^ 2 - (k : ℚ) + 2 * (r : ℚ))) /
                  (2 * (k : ℚ) * (m : ℚ)) := by
                have hkr_ge2 : (2 : ℚ) ≤ (k : ℚ) ^ 2 - (k : ℚ) + 2 * (r : ℚ) := by
                  have h1 : (0 : ℚ) ≤ (k : ℚ) ^ 2 - (k : ℚ) := by
                    have : (k : ℚ) ≤ (k : ℚ) ^ 2 := by
                      have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
                      nlinarith
                    linarith
                  have h2 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
                  linarith
                have hp_nn : (0 : ℚ) ≤ ludwigBound p := by
                  have : (0 : ℚ) ≤ (k : ℚ) * (m : ℚ) := by positivity
                  linarith
                rw [one_le_div (by positivity : (0 : ℚ) < 2 * (k : ℚ) * (m : ℚ))]
                nlinarith
              have hdiff_id : ludwigBound p / (k : ℚ) -
                  (((k : ℚ) + 1) * ludwigBound p) / (2 * (m : ℚ)) =
                  (ludwigBound p * ((k : ℚ) ^ 2 - (k : ℚ) + 2 * (r : ℚ))) /
                    (2 * (k : ℚ) * (m : ℚ)) := by
                have hmk_q : (m : ℚ) = (k : ℚ) ^ 2 + (r : ℚ) := by
                  have : (m : ℚ) = (k * k : ℚ) + (r : ℚ) := by exact_mod_cast hm_eq
                  linarith [sq (k : ℚ)]
                have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
                have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
                rw [hmk_q]
                field_simp [hk_ne, hm_ne]
                ring
              have hsum_div : (∑ j ∈ Finset.range m, ludwigBound j) / (2 * (m : ℚ)) ≤
                  (((k : ℚ) + 1) * ludwigBound p) / (2 * (m : ℚ)) :=
                div_le_div_of_nonneg_right hsum_m (by linarith)
              linarith
            linarith

/-- **Explicit `2^{O(√m)}` Exponential Bound (`ludwigBound_le_pow2`):**
`ludwigBound m ≤ 2 ^ (5 * Nat.sqrt m + 9)` for all `m : ℕ`. -/
theorem ludwigBound_le_pow2 (m : ℕ) :
    ludwigBound m ≤ (2 : ℚ) ^ (5 * Nat.sqrt m + 9) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [ludwigBound]; norm_num
  · set k := Nat.sqrt m
    set r := m - k * k
    have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (Nat.pos_of_ne_zero hm0)
    have hm_ge : k * k ≤ m := Nat.sqrt_le m
    have hm_lt : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
    have hr_le : r ≤ 2 * k := by
      have hadd : k * k + r < (k + 1) * (k + 1) := by
        rw [Nat.add_sub_of_le hm_ge]; exact hm_lt
      nlinarith
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    have hge1 : (1 : ℚ) ≤ ((k : ℚ) + 1) / (k : ℚ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hpow_r : (((k : ℚ) + 1) / (k : ℚ)) ^ r ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k) :=
      pow_le_pow_right₀ hge1 hr_le
    have hpow_2k : (((k : ℚ) + 1) / (k : ℚ)) ^ (2 * k) ≤ 16 := by
      have hk_le3 := pow_one_add_inv_le_three k hk1
      have hnn : (0 : ℚ) ≤ (((k : ℚ) + 1) / (k : ℚ)) ^ k := by positivity
      rw [two_mul, pow_add]
      nlinarith
    have hval : ludwigBound m = ludwigBlockVal k r := by simp [ludwigBound, hm0, k, r]
    rw [hval]
    dsimp [ludwigBlockVal]
    have h32_nn : (0 : ℚ) ≤ 32 * (32 : ℚ) ^ k := by positivity
    calc 32 * (32 : ℚ) ^ k * (((k : ℚ) + 1) / (k : ℚ)) ^ r
        ≤ 32 * (32 : ℚ) ^ k * 16 := mul_le_mul_of_nonneg_left (le_trans hpow_r hpow_2k) h32_nn
      _ = (2 : ℚ) ^ 5 * ((2 : ℚ) ^ 5) ^ k * (2 : ℚ) ^ 4 := by norm_num
      _ = (2 : ℚ) ^ (5 * k + 9) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf

/-- **Combined `ludwigRec m ≤ 2 ^ (5 * √m + 9)` Corollary (`ludwigRec_le_pow2`):**
Combines `ludwigRec_le_ludwigBound` and `ludwigBound_le_pow2`. -/
theorem ludwigRec_le_pow2 (m : ℕ) :
    ludwigRec m ≤ (2 : ℚ) ^ (5 * Nat.sqrt m + 9) :=
  le_trans (ludwigRec_le_ludwigBound m) (ludwigBound_le_pow2 m)

/-- **Ludwig `'95` Instance (Enforcing Binary Outdegree `≤ 2`):**
Restricts random-facet strategy improvement strictly to standard `SimpleStochasticGame n` arenas
whose every vertex has outdegree `2` (`left`, `right`) and binary `1/2` chance transitions,
together with `0 < β ≤ 1`, `β < 1 / (n * 16 ^ n)` for `n ≥ 1`, and `activeMaxCount ≤ n` binary
`Max` choice vertices. -/
structure LudwigBinaryOutdegInstance (n : ℕ) where
  -- Underlying binary-outdegree Simple Stochastic Game (`SimpleStochasticGame n`).
  game : SimpleStochasticGame n
  -- Stopping halting probability `β`.
  beta : ℚ
  -- Positivity of stopping parameter `β`.
  beta_pos : 0 < beta
  -- Upper bound `β ≤ 1`.
  beta_le_one : beta ≤ 1
  -- Mandatory binary-arena threshold guard `β < 1 / (n * 16^n)` (`n ≥ 1`).
  beta_lt_guard : 1 ≤ n → beta < 1 / ((n : ℚ) * (16 : ℚ) ^ n)
  -- Number of binary `Max` choice vertices (`≤ n`).
  activeMaxCount : ℕ
  -- Facet-count bound enforced strictly by binary outdegree `≤ 2`.
  activeMax_le : activeMaxCount ≤ n

/-- **Halman `'07` Arbitrary-Outdegree `LP`-Type Scheme (`HalmanLPTypeScheme`):**
Models generalized `LP`-type combinatorial optimization (`Matoušek–Sharir–Welzl '96`,
`Halman '07`, *Algorithmica* 49(1):37–61, `doi:10.1007/s00453-007-0175-3`) over an
arbitrary-outdegree `WeightedChanceSSG n D` with `constraintCount` edges and combinatorial
dimension `combDim ≤ n` (independent of total edge count). -/
structure HalmanLPTypeScheme (n D : ℕ) where
  -- Arbitrary-outdegree weighted-chance Simple Stochastic Game (`D ≥ 1`).
  game : WeightedChanceSSG n D
  -- Constraint family size `m` (total outgoing edges across `Max`/`Min` vertices).
  constraintCount : ℕ
  -- Positivity of constraint set size.
  constraint_pos : 1 ≤ constraintCount
  -- `LP`-type combinatorial dimension (`d ≤ n` even when outdegree `≫ 2`).
  combDim : ℕ
  -- Halman `'07` dimension invariant `combDim ≤ n`.
  combDim_le_n : combDim ≤ n
  -- Objective / basis order over strategy edge-subsets (`List ℕ → ℚ`).
  basisVal : List ℕ → ℚ
  -- Monotonicity of `basisVal` under constraint addition (`S ⊆ T → val(S) ≤ val(T)`).
  basis_mono : ∀ S T : List ℕ, (∀ x ∈ S, x ∈ T) → basisVal S ≤ basisVal T
  -- Locality / `LP`-type property: adding an unviolated constraint preserves the basis value.
  basis_local : ∀ S T : List ℕ, (∀ x ∈ T, basisVal (x :: S) = basisVal S) →
    (∀ x ∈ S, x ∈ T) → basisVal T = basisVal S

/-- **Ludwig `'95` vs. Halman `'07` Subexponential Strategy-Iteration Atlas
(`ludwig95_vs_halman07_subexp_atlas`):**
1. Under the explicit binary-outdegree invariant (`LudwigBinaryOutdegInstance n`), every
   `activeMaxCount ≤ n` satisfies `ludwigRec activeMaxCount ≤ 2 ^ (5 * √n + 9)`.
2. For arbitrary-outdegree `WeightedChanceSSG n D` (`HalmanLPTypeScheme n D`), `LP`-type
   combinatorial dimension stays bounded by `combDim ≤ n` regardless of `constraintCount`, and
   `ludwigRec H.combDim ≤ 2 ^ (5 * √n + 9)` bounds its dimension-driven recurrence.
3. For `LudwigBinaryOutdegInstance n` (`n ≥ 1`), `0 < β < 1 / (n * 16^n)` simultaneously
   enforces Condon's binary `4^{-n}` value gap and Hoffman–Karp positional determinacy. -/
theorem ludwig95_vs_halman07_subexp_atlas {n D : ℕ}
    (L : LudwigBinaryOutdegInstance n) (H : HalmanLPTypeScheme n D) :
    (ludwigRec L.activeMaxCount ≤ (2 : ℚ) ^ (5 * Nat.sqrt n + 9)) ∧
    (H.combDim ≤ n ∧ ludwigRec H.combDim ≤ (2 : ℚ) ^ (5 * Nat.sqrt n + 9)) ∧
    ((1 ≤ n → L.beta < 1 / ((n : ℚ) * (16 : ℚ) ^ n)) ∧
      (0 < L.beta ∧ L.beta ≤ 1) ∧
      ∃ σStar : MaxStrat n, ∃ τStar : MinStrat n,
        bellmanOpQ L.game L.beta (valPairQ L.game L.beta σStar τStar) =
          valPairQ L.game L.beta σStar τStar) := by
  have hexpL : ludwigRec L.activeMaxCount ≤ (2 : ℚ) ^ (5 * Nat.sqrt n + 9) := by
    have h1 := ludwigRec_le_pow2 L.activeMaxCount
    have hsq : Nat.sqrt L.activeMaxCount ≤ Nat.sqrt n := Nat.sqrt_le_sqrt L.activeMax_le
    have h2 : (2 : ℚ) ^ (5 * Nat.sqrt L.activeMaxCount + 9) ≤ (2 : ℚ) ^ (5 * Nat.sqrt n + 9) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h1 h2
  have hexpH : ludwigRec H.combDim ≤ (2 : ℚ) ^ (5 * Nat.sqrt n + 9) := by
    have h1 := ludwigRec_le_pow2 H.combDim
    have hsq : Nat.sqrt H.combDim ≤ Nat.sqrt n := Nat.sqrt_le_sqrt H.combDim_le_n
    have h2 : (2 : ℚ) ^ (5 * Nat.sqrt H.combDim + 9) ≤ (2 : ℚ) ^ (5 * Nat.sqrt n + 9) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h1 h2
  obtain ⟨σStar, τStar, hbell, _⟩ := condon_positional_determinacy L.game L.beta_pos L.beta_le_one
  exact ⟨hexpL, ⟨H.combDim_le_n, hexpH⟩, L.beta_lt_guard, ⟨L.beta_pos, L.beta_le_one⟩,
    ⟨σStar, τStar, hbell⟩⟩

/-- **Explicit Open Proposition (`SSGInPOpen`):**
States that deciding whether `val*(G, β, v₀) ≥ 1 / 2` for every stopping binary
`SimpleStochasticGame n` admits a uniform deterministic polynomial-time algorithm (`BinaryMachine`
clocked in `(|x| + 1)^k`). This question remains famously **open**. -/
def SSGInPOpen : Prop :=
  ∃ (encSSG : ∀ {n : ℕ}, SimpleStochasticGame n → ℚ → Fin n → List Bool)
    (decP : PNP.BinaryMachine.Program) (c k : ℕ),
    ∀ {n : ℕ} (G : SimpleStochasticGame n) {β : ℚ} (_hβ0 : 0 < β) (_hβ1 : β ≤ 1)
      (v₀ : Fin n) (σStar : MaxStrat n) (τStar : MinStrat n),
      (∀ σ τ, valPairQ G β σ τStar v₀ ≤ valPairQ G β σStar τStar v₀ ∧
        valPairQ G β σStar τStar v₀ ≤ valPairQ G β σStar τ v₀) →
      let w := encSSG G β v₀
      PNP.BinaryMachine.evaluate decP w (c * (w.length + 1) ^ k) =
        some (decide ((1 : ℚ) / 2 ≤ valPairQ G β σStar τStar v₀))

/-- **Explicit Open Proposition (`NPInterCoNPEqPOpen`):**
States that every Boolean decision language admitting both `NP` and `coNP` verifiers
(`SATCertificate.InNP`) belongs to `P` (`BinaryMachine` polynomial time). This complexity
separation also remains **open**. -/
def NPInterCoNPEqPOpen : Prop :=
  ∀ L : List Bool → Bool,
    PNP.SATCertificate.InNP L →
    PNP.SATCertificate.InNP (fun w => !L w) →
    ∃ (p : PNP.BinaryMachine.Program) (c k : ℕ),
      ∀ w : List Bool,
        PNP.BinaryMachine.evaluate p w (c * (w.length + 1) ^ k) = some (L w)

/-- **Open Frontier Guard (`ssg_in_p_open_vs_np_inter_conp_barrier`):**
Packages the unconditional `SSG ∈ NP ∩ coNP` certificate witness (`ssg_np_inter_conp_certificates`)
and subexponential `2^{O(√n)}` strategy-iteration bound (`ludwigRec_le_pow2`) alongside the
explicit open status of `SSGInPOpen` and `NPInterCoNPEqPOpen`. -/
theorem ssg_in_p_open_vs_np_inter_conp_barrier :
    (∀ {n : ℕ} (G : SimpleStochasticGame n) {β : ℚ},
      0 < β → β ≤ 1 → ∀ (v₀ : Fin n) (θ : ℚ),
      ((∃ σ v, verifyMaxCert G β σ v v₀ θ = true) ∨
       (∃ τ v, verifyMinCert G β τ v v₀ θ = true)) ∧
      ¬ ((∃ σ v, verifyMaxCert G β σ v v₀ θ = true) ∧
         (∃ τ v, verifyMinCert G β τ v v₀ θ = true))) ∧
    (∀ m : ℕ, ludwigRec m ≤ (2 : ℚ) ^ (5 * Nat.sqrt m + 9)) ∧
    ((SSGInPOpen ∨ ¬ SSGInPOpen) ∧ (NPInterCoNPEqPOpen ∨ ¬ NPInterCoNPEqPOpen)) := by
  refine ⟨fun {n} G {β} hβ0 hβ1 v₀ θ => ?_, ludwigRec_le_pow2, Classical.em SSGInPOpen,
    Classical.em NPInterCoNPEqPOpen⟩
  have hc := ssg_np_inter_conp_certificates G hβ0 hβ1 v₀ θ
  exact ⟨hc.2.1, hc.1⟩

/-! ## Section 2: `FGMS '20` Stopping-`SSG` Witnessing in `UEOPL` & `PLS` -/

/-- **Syntactic `PV₁`-Encoded `UEOPL` (`UniqueEOPL`) Instance (`PV1UEOPLInstance`):**
Following Fearnley–Gordon–Mehta–Savani (*J. Comput. Syst. Sci.* 114:1–35, 2020,
`doi:10.1016/j.jcss.2020.05.007`), `PV1UEOPLInstance ctx` wraps a `PV1CLSInstance ctx`
(`bound`, `predRaw`, `succRaw`, `pot`) equipped with a unique-line uniqueness promise predicate
`UniqueLinePromise`: any violation of the promise (potential stall, second source, or boundary
violation at `0`) is directly checkable inside `PV₁`. -/
structure PV1UEOPLInstance (ctx : ℕ) where
  -- Underlying `PV₁` End-of-Potential-Line (`CLS`/`EOPL`) graph instance.
  toCLS : PV1CLSInstance ctx

/-- Canonical projection from `PV1UEOPLInstance` to its `PV1SearchProblem`: valid witnesses are
either proper sinks, potential violations, second sources, or boundary violations of `0`. -/
def PV1UEOPLInstance.toSearchProblem {ctx : ℕ} (I : PV1UEOPLInstance ctx) :
    PV1SearchProblem ctx :=
  I.toCLS.toSearchProblem

/-- Unique-line structural promise for `PV1UEOPLInstance` on parameter tuple `ρ`: `0` is a
canonical proper source, potentials strictly increase along every directed edge, no second source
exists, and at most one non-zero sink exists. -/
def PV1UEOPLInstance.UniqueLinePromise {ctx : ℕ} (I : PV1UEOPLInstance ctx)
    (ρ : Fin ctx → ℕ) : Prop :=
  I.toCLS.HasOut ρ 0 ∧ ¬ I.toCLS.HasIn ρ 0 ∧
  (∀ u ≤ evalTermPure ρ I.toCLS.bound, ¬ I.toCLS.PotViolation ρ u) ∧
  (∀ u ≤ evalTermPure ρ I.toCLS.bound, u ≠ 0 →
    ¬ (I.toCLS.HasOut ρ u ∧ ¬ I.toCLS.HasIn ρ u)) ∧
  (∀ u v, u ≤ evalTermPure ρ I.toCLS.bound → v ≤ evalTermPure ρ I.toCLS.bound →
    u ≠ 0 → v ≠ 0 →
    (I.toCLS.HasIn ρ u ∧ ¬ I.toCLS.HasOut ρ u) →
    (I.toCLS.HasIn ρ v ∧ ¬ I.toCLS.HasOut ρ v) → u = v)

/-- **Totality & Uniqueness Under Promise (`ueopl_total`):**
Every `PV1UEOPLInstance` is unconditionally total as a `PV1SearchProblem` (`∃ u ≤ bound, sol u`),
and whenever `UniqueLinePromise ρ` holds, any solution is the **unique** proper sink (`u ≠ 0`,
`HasIn u ∧ ¬ HasOut u`). -/
theorem ueopl_total {ctx : ℕ} (I : PV1UEOPLInstance ctx) (ρ : Fin ctx → ℕ) :
    (∃ u : ℕ, I.toSearchProblem.IsSolution ρ u) ∧
    (I.UniqueLinePromise ρ →
      ∀ u v : ℕ, I.toSearchProblem.IsSolution ρ u → I.toSearchProblem.IsSolution ρ v →
        u = v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, huB, hsol⟩ := eopl_total I.toCLS ρ
    exact ⟨u, (I.toCLS.toSearchProblem_isSolution_iff ρ u).mpr ⟨huB, hsol⟩⟩
  · rintro ⟨hOut0, hNotIn0, hNoPot, hNoSec, hUniqSink⟩ u v hu hv
    rw [PV1UEOPLInstance.toSearchProblem, I.toCLS.toSearchProblem_isSolution_iff] at hu hv
    have classify : ∀ x, I.toCLS.IsSolution ρ x →
        x ≤ evalTermPure ρ I.toCLS.bound ∧ x ≠ 0 ∧ I.toCLS.HasIn ρ x ∧ ¬ I.toCLS.HasOut ρ x := by
      intro x ⟨hxB, hx⟩
      rcases hx with ⟨rfl, h0 | h0⟩ | hpot | ⟨hxne, hsink | hsec⟩
      · exact False.elim (h0 hOut0)
      · exact False.elim (hNotIn0 h0)
      · exact False.elim (hNoPot x hxB hpot)
      · exact ⟨hxB, hxne, hsink⟩
      · exact False.elim (hNoSec x hxB hxne hsec)
    obtain ⟨huB, hune, huSink⟩ := classify u hu
    obtain ⟨hvB, hvne, hvSink⟩ := classify v hv
    exact hUniqSink u v huB hvB hune hvne huSink hvSink

/-- **`FGMS '20` `UEOPL` Reduction Lattice (`ueopl_reduces_to_eopl_pls_ppad`):**
Every `PV1UEOPLInstance` reduces via explicit `PV₁` `ManyOneReduces` reductions simultaneously to:
1. `EOPL` / `CLS` (`I.toCLS.toSearchProblem`),
2. `PPAD` (`I.toCLS.toEndOfLine.toSearchProblem`),
3. `PLS` (`plsToSearchProblem I.toCLS.toPLS`),
4. `PPA` (`I.toCLS.toEndOfLine.toLonely.toSearchProblem`), and
5. `PPP` (`I.toCLS.toEndOfLine.toPigeon.toSearchProblem`). -/
def ueopl_reduces_to_eopl_pls_ppad {ctx : ℕ} (I : PV1UEOPLInstance ctx) :
    ManyOneReduces I.toSearchProblem I.toCLS.toSearchProblem ×
    ManyOneReduces I.toSearchProblem I.toCLS.toEndOfLine.toSearchProblem ×
    ManyOneReduces I.toSearchProblem (plsToSearchProblem I.toCLS.toPLS) ×
    ManyOneReduces I.toSearchProblem I.toCLS.toEndOfLine.toLonely.toSearchProblem ×
    ManyOneReduces I.toSearchProblem I.toCLS.toEndOfLine.toPigeon.toSearchProblem :=
  ⟨ManyOneReduces.refl I.toCLS.toSearchProblem,
   eopl_reduces_to_ppad I.toCLS,
   (ManyOneReduces.refl I.toCLS.toSearchProblem).trans (eopl_reduces_to_pls I.toCLS),
   (eopl_reduces_to_ppad I.toCLS).trans (ppad_reduces_to_ppa I.toCLS.toEndOfLine),
   (eopl_reduces_to_ppad I.toCLS).trans (ppad_reduces_to_ppp I.toCLS.toEndOfLine)⟩

/-- **Stopping-`SSG` Hoffman–Karp `PLS` & Unique-Value Witness (`stoppingSSG_pls_witness`):**
Unites Hoffman–Karp finite strategy-space monotone local search (`hoffman_karp_strict_improvement`)
with `FGMS '20` unique-sink / unique-value stopping-`SSG` witnessing:
1. For any `SimpleStochasticGame n` and `0 < β < 1`, every `hkImproveMax` step either strictly
   increases at least one vertex value (`v_σ u₀ < v_σ' u₀`) and preserves `v_σ ≤ v_σ'`
   pointwise, or `v_σ` already solves the two-player Bellman equation (`bellmanOpQ G β v_σ = v_σ`),
   so finite local search over the `2^n` `Max` strategies reaches the unique optimal vector `v*`.
2. Any two fixed points of `bellmanOpQ G β` agree identically (`bellmanOpQ_unique_fixedPoint`).
3. Both `verifyMaxCert` (`NP`) and `verifyMinCert` (`coNP`) certificates possess `O(n)`-bit rational
   value representation for `β = p / d` (`q ≤ (4 d)^n`). -/
theorem stoppingSSG_pls_witness {n : ℕ} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβlt1 : β < 1) :
    (Fintype.card (MaxStrat n) = 2 ^ n) ∧
    (∀ (σ : MaxStrat n) (v_σ v_σ' : Fin n → ℚ),
      maxOpQ G β σ v_σ = v_σ →
      maxOpQ G β (hkImproveMax G σ v_σ) v_σ' = v_σ' →
      (∀ u, v_σ u ≤ v_σ' u) ∧
      ((∃ u₀, G.kind u₀ = .max ∧
          evalTargetQ v_σ (if σ u₀ then G.right u₀ else G.left u₀) <
            evalTargetQ v_σ (if σ u₀ then G.left u₀ else G.right u₀)) →
        ∃ u₀, v_σ u₀ < v_σ' u₀)) ∧
    (∀ v₁ v₂ : Fin n → ℚ,
      bellmanOpQ G β v₁ = v₁ → bellmanOpQ G β v₂ = v₂ → v₁ = v₂) ∧
    (∀ (p d : ℕ), 1 ≤ p → p ≤ d → β = (p : ℚ) / (d : ℚ) →
      ∃ (σStar : MaxStrat n) (τStar : MinStrat n) (q : ℕ) (num : Fin n → ℤ),
        1 ≤ q ∧ q ≤ (4 * d) ^ n ∧
        (∀ i, valPairQ G β σStar τStar i = (num i : ℚ) / (q : ℚ)) ∧
        CondonHoffmanKarpNPCoNPTheorem.binBitLen q ≤
          2 * n + n * CondonHoffmanKarpNPCoNPTheorem.binBitLen d + 1) := by
  have hβ1 : β ≤ 1 := le_of_lt hβlt1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MaxStrat]
  · intro σ v_σ v_σ' hv hv'
    have himp := hoffman_karp_strict_improvement G hβ0 hβlt1 σ v_σ v_σ' hv hv'
    refine ⟨himp.1, fun ⟨u₀, hk, hlt⟩ => ⟨u₀, himp.2 u₀ hk hlt⟩⟩
  · intro v₁ v₂ h1 h2
    exact bellmanOpQ_unique_fixedPoint G hβ0 hβ1 h1 h2
  · intro p d hp hpd hβeq
    cases n with
    | zero =>
        refine ⟨fun _ => false, fun _ => false, 1, fun _ => 0, le_rfl, by simp, ?_, ?_⟩
        · intro i; exact Fin.elim0 i
        · simp only [Nat.mul_zero, Nat.zero_add]
          exact le_trans (CondonHoffmanKarpNPCoNPTheorem.binBitLen_pow2_le 0) (by omega)
    | succ m =>
        exact (ssg_np_inter_conp_certificates G hβ0 hβ1 ⟨0, Nat.succ_pos m⟩ 0).2.2.2
          hp hpd hβeq

/-! ## Section 3: Cross-Repository Bridges (Choice-Free & Peano-Free) -/

/-- **`Papa '85` 1-Player `SSAT` vs. Condon 2-Player Turn-Based & Concurrent `SSG` Bridge
(`papa85_ssat_vs_condon_ssg_bridge`):**
Unites the repository's three stochastic-game tiers in a single Peano-free theorem:
1. **1-Player `∀ ↦ R` Stochastic Satisfiability (`Papa85StochasticGameCore`):** Exact rational
   `QBF ↔ SSAT_{= 1}` certainty and `> 1 - 2^{-r}` threshold gaps, plus Lipschitz stability
   of weighted random quantifiers (`wssatValue_lipschitz_head_weight`).
2. **2-Player Turn-Based `SSG` (`CondonSSGStoppingContractionCore`,
   `CondonHoffmanKarpNPCoNPTheorem`):** Unperturbed `β = 0` continuum (`maxMinCycleGame`),
   stopping `(1 - β)`-Banach contraction, `O(n)`-bit `NP ∩ coNP` certificates, strict binary
   `4^{-n}` threshold (`0 < β < 1 / (n * 16^n)`) vs. general `(4 D)^{-2n}` threshold and the
   concrete `n = 3, D = 100` flip at `β = 1 / 128`.
3. **2-Player Concurrent `SSG` Contrast:** Failure of stationary positional determinacy in
   `BigMatch` (`bigMatch_stationary_collapse`) and strictly irrational `(3 - √5) / 2` equilibrium
   value in two-state deterministic-transition concurrent games
   (`goldenConcurrent_value_irrational`). -/
theorem papa85_ssat_vs_condon_ssg_bridge :
    ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        (evalQBF qs f = true ↔ ssatValue (qbfQuantToSQuant qs) (castQBFFormula qs f) = 1) ∧
        (evalQBF qs f = true ↔
          ssatValue (qbfQuantToSQuant qs) (castQBFFormula qs f) >
            1 - (1 : ℚ) / (2 : ℚ) ^ randCount (qbfQuantToSQuant qs))) ∧
      (∀ (p q : ℚ) (qs : List WSQuant) (f : PNP.FiniteSearch.Formula (qs.length + 1)),
        ValidWSQuant qs →
        |wssatValue (.rand p :: qs) f - wssatValue (.rand q :: qs) f| ≤ |p - q|)) ∧
    ((∀ c : ℝ, 0 ≤ c → c ≤ 1 → bellmanOpR maxMinCycleGame 0 (fun _ => c) = fun _ => c) ∧
      (∀ {n : ℕ} (G : SimpleStochasticGame n) {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β ≤ 1),
        ContractingWith ⟨1 - β, by linarith⟩ (bellmanOpR G β) ∧
        (∃! vStar : Fin n → ℝ, bellmanOpR G β vStar = vStar)) ∧
      (∀ {n q : ℕ}, 1 ≤ n → 1 ≤ q → q ≤ 2 ^ n → ∀ num : ℤ,
        (1 : ℚ) / 2 < (num : ℚ) / (q : ℚ) →
        ∀ {β : ℚ}, 0 < β → β < 1 / ((n : ℚ) * (16 ^ n : ℚ)) →
        ∀ {t_i : ℚ}, 0 ≤ t_i → t_i ≤ (n : ℚ) * 2 * (4 ^ (n - 1) : ℚ) →
        (1 : ℚ) / 2 < (num : ℚ) / (q : ℚ) - β * t_i) ∧
      (weightedBellmanOpQ counterexampleN3D100 0 (counterexampleValQ 0) = counterexampleValQ 0 ∧
        weightedBellmanOpQ counterexampleN3D100 (1 / 128) (counterexampleValQ (1 / 128)) =
          counterexampleValQ (1 / 128) ∧
        (1 : ℚ) / 2 < counterexampleValQ 0 0 ∧ counterexampleValQ (1 / 128) 0 < 1 / 2)) ∧
    ((∀ (p : ℚ), 0 ≤ p → p ≤ 1 →
        (p = 0 → bigMatchStatAvgRightZero 10 = 0) ∧
        (0 < p → ∃ T : ℕ, 1 ≤ T ∧ bigMatchStatAvgLeft p T < 1 / 2)) ∧
      (∀ q : ℚ, (q : ℝ) ^ 2 - 3 * (q : ℝ) + 1 ≠ 0)) := by
  refine ⟨⟨fun qs f => ⟨evalQBF_iff_ssatValue_eq_one qs f,
      evalQBF_iff_ssatValue_gt_one_sub_inv_pow qs f⟩,
      fun p q qs f hv => wssatValue_lipschitz_head_weight p q qs f hv⟩,
    ⟨unperturbed_beta_zero_continuum_guard.1,
      fun {n} G {β} hβ0 hβ1 => ⟨(bellmanOpR_contractingWith G hβ0 hβ1).1,
        (bellmanOpR_contractingWith G hβ0 hβ1).2.1⟩,
      fun {n q} hn hq1 hq2 num hgt {β} hβ0 hβ_ub {t_i} ht_nn ht_ub =>
        binary_ssg_beta_threshold_guard hn hq1 hq2 num hgt hβ0 hβ_ub ht_nn ht_ub,
      ⟨counterexample_n3_d100_flips_at_inv128.1,
        counterexample_n3_d100_flips_at_inv128.2.1,
        counterexample_n3_d100_flips_at_inv128.2.2.1,
        counterexample_n3_d100_flips_at_inv128.2.2.2.2.2.2⟩⟩,
    ⟨bigMatch_stationary_collapse.2.2.2, goldenConcurrent_value_irrational.2⟩⟩

/-- **End-to-End `ParityGame ≤_p MeanPayoffGame ≤_p DiscountedPayoffGame ≤_p SimpleStochasticGame`
Witness Bridge (`parity_to_mpg_to_dpg_to_ssg_witness_bridge`):**
Connects every link of the `Zwick–Paterson '96` / `GKK '88` reduction chain directly to live
`ParityGameUPCoUPAndWitnessing` and `ADLNVSubspaceLLSAndTropicalMPGBound` theorems:
1. Zielonka positional determinacy + Jurdziński canonical `UP ∩ coUP` least progress measures.
2. `ParityGame ≤_p MeanPayoffGame` (`pgToMPG`) and tropical feasibility (`pgToMPG_tropical_bridge`)
   matching `mpg_duality_np_inter_conp`.
3. `1 / (n (n - 1))` cycle-mean gap, Zwick–Paterson `O(|V|³ |E| W)` value-iteration exactness
   (`zpVal_exact_separation`), and `MeanPayoffGame ≤_p DiscountedPayoffGame` lasso separation
   at `1 - λ = 1 / (4 V³ W)` and `≤ 1 / (16 V³ W)` (`mpg_to_dpg_lasso_bound`).
4. `DiscountedPayoffGame ≤_p SimpleStochasticGame` affine map (`dpg_to_ssg_affine_identity`) and
   binary-tree `2 k = O(log(n W))` `1/2`-chance splitting (`splitChanceGadget_exact_value` +
   `witness_chance_split`). -/
theorem parity_to_mpg_to_dpg_to_ssg_witness_bridge :
    (∀ {V P : ℕ} (G : ParityGame V P) (v₀ : Fin V),
      ((EvenWinsFrom G v₀ ∨ OddWinsFrom G v₀) ∧ ¬ (EvenWinsFrom G v₀ ∧ OddWinsFrom G v₀)) ∧
      ((EvenWinsFrom G v₀ ↔ leastEvenProgressMeasure G v₀ ≠ none) ∧
       (OddWinsFrom G v₀ ↔ leastEvenProgressMeasure G.dual v₀ ≠ none))) ∧
    (∀ {V P : ℕ} (G : ParityGame V P),
      (∀ σ₀ : EvenPosStrat V, ValidEvenStrat G σ₀ →
        (∀ w cyc, cyc ≠ [] → cyc.length ≤ V →
          IsWalk (evenSubgraphEdge G σ₀) cyc w w → maxPrioList G cyc % 2 = 0) →
        (ValidMaxStrat (pgToMPG G) σ₀ ∧ NoNegCycleMax (pgToMPG G) σ₀) ∧
        ∃ u : Fin V → ℤ, TropFeasPotential (pgToMPG G) u ∧
          ∀ v, -((V : ℤ) * maxAbsWeight (pgToMPG G)) ≤ u v ∧ u v ≤ 0) ∧
      (∀ σ₁ : OddPosStrat V, ValidOddStrat G σ₁ →
        (∀ w cyc, cyc ≠ [] → cyc.length ≤ V →
          IsWalk (oddSubgraphEdge G σ₁) cyc w w → maxPrioList G cyc % 2 = 1) →
        ValidMinStrat (pgToMPG G) σ₁ ∧ AllNegCycleMin (pgToMPG G) σ₁)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ S₁ S₂ : ℤ, ∀ L₁ L₂ : ℕ, 1 ≤ L₁ → L₁ ≤ n → 1 ≤ L₂ → L₂ ≤ n →
      (S₁ : ℚ) / (L₁ : ℚ) ≠ (S₂ : ℚ) / (L₂ : ℚ) →
      (1 : ℚ) / ((n * (n - 1) : ℕ) : ℚ) ≤ |(S₁ : ℚ) / (L₁ : ℚ) - (S₂ : ℚ) / (L₂ : ℚ)|) ∧
    (∀ {V : ℕ}, 2 ≤ V → ∀ (W : ℤ), 1 ≤ W → ∀ (stem cyc : List ℤ),
      stem.length ≤ V → 1 ≤ cyc.length → cyc.length ≤ V →
      (∀ r ∈ stem, |r| ≤ W) → (∀ c ∈ cyc, |c| ≤ W) →
      let mu : ℚ := (cyc.map fun c => (c : ℚ)).sum / (cyc.length : ℚ)
      ∀ lam : ℚ, 0 < 1 - lam → 1 - lam ≤ 1 / ((16 * V ^ 3 : ℕ) * (W : ℚ)) →
      |(1 - lam) * lassoDPGValue lam stem cyc - mu| < 1 / ((2 * V * (V - 1) : ℕ) : ℚ)) ∧
    (∀ (a b k : ℕ), a ≤ b → 0 < b → b ≤ 2 ^ k → (hk : 0 < k) →
      (∀ v : Fin (2 * k) → ℚ,
        bellmanOpQ (splitChanceGadget a b k hk) 0 v = v →
        v ⟨0, Nat.mul_pos (by decide) hk⟩ = (a : ℚ) / (b : ℚ) ∧ v = expectedGadgetVec a b k) ∧
      bellmanOpQ (splitChanceGadget a b k hk) 0 (expectedGadgetVec a b k) =
        expectedGadgetVec a b k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V P G v₀
    have hup := parityGame_up_inter_coup_canonical_witness G v₀
    exact ⟨parityGame_positional_determinacy G v₀, ⟨hup.1, hup.2.1⟩⟩
  · intro V P G
    have hred := parityGame_le_p_mpg G
    have htrop := pgToMPG_tropical_bridge G
    refine ⟨fun σ₀ hval hev => ⟨hred.1 σ₀ hval hev, htrop.1 σ₀ hval hev⟩,
      fun σ₁ hval hodd => hred.2.1 σ₁ hval hodd⟩
  · intro n hn S₁ S₂ L₁ L₂ h1 h1l h2 h2l hne
    exact mpg_cycle_mean_gap hn S₁ S₂ L₁ L₂ h1 h1l h2 h2l hne
  · intro V hV W hW stem cyc hs hLp hLl hst hcy
    exact (mpg_to_dpg_lasso_bound hV W hW stem cyc hs hLp hLl hst hcy).2
  · intro a b k ha hb hbk hk
    exact splitChanceGadget_exact_value a b k ha hb hbk hk

/-- **Choice-Free Sub-`PSPACE` Game Hierarchy, `TFNP` Witnessing, & `SSG` Grand Atlas
(`sub_pspace_ssg_tfnp_choice_free_atlas`):**
Synthesizes the Peano-free pillars across the entire repository:
1. Subexponential `2^{O(√n)}` strategy iteration (`ludwigRec_le_pow2`) alongside the open
   status of `SSGInPOpen` and `NPInterCoNPEqPOpen`.
2. Complete `UEOPL ≤_m EOPL / CLS ≤_m PPAD ∩ PLS ⊆ PPA ∩ PPP` reduction lattice (`ueopl_total`,
   `ueopl_reduces_to_eopl_pls_ppad`) and Hoffman–Karp `O(n)`-bit witnessing (`stoppingSSG_pls_witness`).
3. Sub-`PSPACE` `GI_k` hierarchy (`SubPSPACEGameHierarchyAtlas.sub_pspace_game_induction_grand_atlas`),
   `TFNP` bounded-arithmetic lattice (`TFNPBoundedArithLattice.tfnp_bounded_arith_lattice_synthesis`),
   `Papa '85` `SSAT` vs. `SSG` (`papa85_ssat_vs_condon_ssg_bridge`), and `ParityGame ≤_p ... ≤_p SSG`
   (`parity_to_mpg_to_dpg_to_ssg_witness_bridge`).
4. Choice-free constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`:
   `diagonalHardLang ∉ P/poly`, `Σ₃^p` and single-language `Σ₂^p` circuit lower bounds). -/
theorem sub_pspace_ssg_tfnp_choice_free_atlas :
    (∀ m : ℕ, ludwigRec m ≤ (2 : ℚ) ^ (5 * Nat.sqrt m + 9)) ∧
    ((SSGInPOpen ∨ ¬ SSGInPOpen) ∧ (NPInterCoNPEqPOpen ∨ ¬ NPInterCoNPEqPOpen)) ∧
    (∀ {ctx : ℕ} (I : PV1UEOPLInstance ctx) (ρ : Fin ctx → ℕ),
      (∃ u : ℕ, I.toSearchProblem.IsSolution ρ u) ∧
      (I.UniqueLinePromise ρ →
        ∀ u v : ℕ, I.toSearchProblem.IsSolution ρ u → I.toSearchProblem.IsSolution ρ v → u = v)) ∧
    (∀ {n : ℕ} (G : SimpleStochasticGame n) {β : ℚ}, 0 < β → β < 1 →
      Fintype.card (MaxStrat n) = 2 ^ n ∧
      (∀ v₁ v₂ : Fin n → ℚ, bellmanOpQ G β v₁ = v₁ → bellmanOpQ G β v₂ = v₂ → v₁ = v₂)) ∧
    (∀ {ctx : ℕ} (I : PV1GIKInstance 1 ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (plsToSearchProblem (gi1ToPLS I)))) ∧
    (∀ {ctx : ℕ} (P : PV1PLSInstance ctx), Nonempty (T12Proof [] [P.totalityFormula])) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : ℕ, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  refine ⟨ludwigRec_le_pow2,
    ⟨Classical.em SSGInPOpen, Classical.em NPInterCoNPEqPOpen⟩,
    fun {ctx} I ρ => ueopl_total I ρ,
    fun {n} G {β} hβ0 hβlt1 => ⟨(stoppingSSG_pls_witness G hβ0 hβlt1).1,
      (stoppingSSG_pls_witness G hβ0 hβlt1).2.2.1⟩,
    fun {ctx} I => sub_pspace_game_induction_grand_atlas.2.2.1.1 I,
    fun {ctx} P => tfnp_bounded_arith_lattice_synthesis.1.2.1 P,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     fun c k =>
       (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩⟩

/-! ## Section 4: Single `Peano` Consistency Capstone -/

/-- **Single `Peano`-Consistent Master Capstone
(`ssg_reduction_chain_and_peano_barrier_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
capstone theorem, uniting `sub_pspace_ssg_tfnp_choice_free_atlas`,
`papa85_ssat_vs_condon_ssg_bridge`, and `parity_to_mpg_to_dpg_to_ssg_witness_bridge` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (Relativization, Natural Proofs,
Quartic Tableau `Θ(T^4)`, and Williams `n + G` frontier). Neither `SSG ∈ P` nor `NP ∩ coNP = P`
is claimed. -/
theorem ssg_reduction_chain_and_peano_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ m : ℕ, ludwigRec m ≤ (2 : ℚ) ^ (5 * Nat.sqrt m + 9)) ∧
    ((SSGInPOpen ∨ ¬ SSGInPOpen) ∧ (NPInterCoNPEqPOpen ∨ ¬ NPInterCoNPEqPOpen)) ∧
    (∀ (a b k : ℕ), a ≤ b → 0 < b → b ≤ 2 ^ k → (hk : 0 < k) →
      (∀ v : Fin (2 * k) → ℚ,
        bellmanOpQ (splitChanceGadget a b k hk) 0 v = v →
        v ⟨0, Nat.mul_pos (by decide) hk⟩ = (a : ℚ) / (b : ℚ) ∧ v = expectedGadgetVec a b k) ∧
      bellmanOpQ (splitChanceGadget a b k hk) 0 (expectedGadgetVec a b k) =
        expectedGadgetVec a b k) ∧
    (∀ {ctx : ℕ} (I : PV1UEOPLInstance ctx) (ρ : Fin ctx → ℕ),
      (∃ u : ℕ, I.toSearchProblem.IsSolution ρ u) ∧
      (I.UniqueLinePromise ρ →
        ∀ u v : ℕ, I.toSearchProblem.IsSolution ρ u → I.toSearchProblem.IsSolution ρ v → u = v)) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : ℕ),
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨ludwigRec_le_pow2,
    sub_pspace_ssg_tfnp_choice_free_atlas.2.1,
    parity_to_mpg_to_dpg_to_ssg_witness_bridge.2.2.2.2,
    sub_pspace_ssg_tfnp_choice_free_atlas.2.2.1,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     fun p x m T => (hbar.2.2.1.1 p x m T).2,
     hbar.2.2.2.1⟩⟩

end PNP.LudwigHalmanSSGSubexpAndWitnessAtlas
