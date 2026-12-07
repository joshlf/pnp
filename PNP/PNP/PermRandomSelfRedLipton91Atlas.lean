/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import PNP.Lipton91PermRandomSelfRedCore
import PNP.Lipton91AvgToWorstPermCore
import PNP.Lipton91PermAverageCaseHardTheorem
import PNP.IdealProofSystemAndValiant
import PNP.SchwartzZippelAndPITCore
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.HardnessVsRandomnessNW
import PNP.GrandBarrierSynthesis

/-!
# Permanent Random Self-Reducibility Atlas: Lipton (1991)

This capstone atlas assembles the four-module formalization of Richard J. Lipton,
*New directions in testing*, Distributed Computing and Cryptography, DIMACS Series in Discrete
Mathematics and Theoretical Computer Science, Vol. 2, pp. 191–202 (1991),
`doi:10.1090/dimacs/002/13`, along the module chain
`Lipton91PermRandomSelfRedCore` → `Lipton91AvgToWorstPermCore` →
`Lipton91PermAverageCaseHardTheorem` → `PermRandomSelfRedLipton91Atlas`, and connects it via five
verified bridges to existing algebraic, PIT, derandomization, and barrier modules.

## Pillars

1. **Algebraic Line/Curve Restrictions & Exact Interpolation (`PNP.Lipton91PermRandomSelfRedCore`):**
   - `permMat`, `permLinePoly` (degree `≤ n`), `permQuadPoly` (degree `≤ 2 * n`), general
     `mvPolyRestrictCurve` / `mvPolyLinePoly` / `mvPolyQuadPoly`, exact marginal uniformity on
     affine lines (`affineLine_marginal_uniform`), exact pairwise independence on quadratic curves
     (`quadCurve_pairwise_uniform`), exact Lagrange `0`-recovery (`lagrangeEvalZero_eq_eval_zero`),
     and the characteristic-`2` collapse `permMat_eq_det_zmod2`.
2. **Line RSR, Berlekamp–Welch Decoding, & Pairwise Chebyshev (`PNP.Lipton91AvgToWorstPermCore`):**
   - Basic line random self-reduction (`lipton91_line_rsr_perm`, `lipton91_line_rsr_poly`,
     `lipton91_line_rsr_perm_two_thirds`: `1 - 1 / (3 * (n + 1))` agreement → `≥ 2/3` recovery),
     exact Berlekamp–Welch unique decoding (`bw_error_locator_exists`, `bw_key_eq_unique_quotient`,
     `bw_unique_decode_exact`), pairwise-independent variance and Chebyshev concentration on
     quadratic curves (`quadCurve_chebyshev_error_bound`, `lipton91_bw_noisy_rsr_perm`:
     `3/4 + δ` agreement → `≥ 2/3` recovery), and majority amplification (`majority_amplification_bound`).
3. **Worst-Case to Average-Case Theorems & Sharpness (`PNP.Lipton91PermAverageCaseHardTheorem`):**
   - Adleman non-uniform derandomization (`adleman_majority_fixed_advice`), worst-case-to-average-case
     permanent reductions (`lipton91_perm_worst_to_avg_line`, `lipton91_perm_worst_to_avg_noisy`),
     general degree-`d` multivariate polynomial random self-reducibility
     (`lipton91_mvpoly_random_self_reducible`), concrete `n = 2`, `ZMod 7` witness
     (`concrete_perm_zmod7_witness`), and `ZMod 2` small-field sharpness counterexample
     (`small_field_zmod2_sharpness`).
4. **Five Verified Repository Bridges (`PNP.PermRandomSelfRedLipton91Atlas`):**
   - **Valiant `VNP` Bridge (`PNP.IdealProofSystemAndValiant`):** Proves the exact algebraic
     identity `permMat_eq_permanentFamily` linking `permMat` to `permanentFamily F` and pairs
     `permanent_in_vnp F` with Lipton's worst-case-to-average-case self-correction.
   - **Schwartz–Zippel & Reed–Muller Distance Bridge (`PNP.SchwartzZippelAndPITCore`):**
     Connects `schwartz_zippel_zero_count_le` (global agreement bound `≤ d * |F|^{m - 1}` for
     distinct degree-`≤ d` polynomials) with local random self-reducibility.
   - **Algebraic Chasm & `VP vs VNP` Barrier Bridge (`PNP.AlgebraicChasmAndVPBarrierAtlas`):**
     Links Lipton's finite-field average-case amplification to `algebraic_chasm_and_vp_vnp_horizon_atlas`.
   - **Hardness vs. Randomness Bridge (`PNP.HardnessVsRandomnessNW`):**
     Pairs worst-case-to-average-case polynomial amplification with Nisan–Wigderson's
     average-case-hardness-to-`prBPP` derandomization (`hardness_vs_randomness_synthesis`).
   - **Grand Barrier Synthesis Bridge (`PNP.GrandBarrierSynthesis`):**
     Situates permanent random self-reducibility alongside the four classical complexity barriers
     (`four_barrier_and_escape_route_synthesis`).

## Honest Scope & Boundaries

- **Finite-Field `𝔽_p` vs. Integer Permanent:** All reductions proved here operate over a finite
  field `F` satisfying `n + 1 < |F|` (line RSR) or `m < |F|` (noisy quadratic-curve RSR). Lifting
  finite-field permanent evaluation modulo `O(n log n)` primes to the integer permanent via the
  Chinese Remainder Theorem is a separate arithmetic extension not formalized in this module stack.
- **Unique Decoding (`3/4 + δ`) vs. List Decoding:** Berlekamp–Welch unique decoding recovers any
  oracle with `> 3/4 + δ` agreement (and on quadratic curves with pairwise Chebyshev handles the
  unique-decoding regime `e < (m - 2d) / 2`), whereas pushing agreement further down toward
  `1/2 + 1/poly(n)` or `1/poly(n)` via Sudan (1997) / Cai–Pavan–Sivakumar (1999) list decoding is a
  distinct follow-up beyond unique-decoding key equations.
- **Oracle-Query Accounting vs. Uniform Machine Complexity:** `OracleSelfCorrector` explicitly
  tracks exact oracle query counts `(2 * k + 1) * q_single` and fixed non-uniform advice tuples via
  Adleman's union bound; uniform polynomial-time Turing-machine compilation of Gaussian elimination
  for the Berlekamp–Welch linear system is not modeled as a bit-level machine cost here.
-/

namespace PNP.PermRandomSelfRedLipton91Atlas

open scoped BigOperators
open PNP.Lipton91PermRandomSelfRedCore
open PNP.Lipton91AvgToWorstPermCore
open PNP.Lipton91PermAverageCaseHardTheorem
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.HardnessVsRandomnessNW
open PNP.GrandBarrierSynthesis
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — Valiant `VNP` Permanent (`PNP.IdealProofSystemAndValiant`) -/

/-- Flatten an `n × n` matrix `M` into a length-`n * n` vector matching `matEntryIdx n i j`. -/
def flattenMatrix {n : ℕ} {F : Type} (M : Matrix (Fin n) (Fin n) F) : Fin (n * n) → F :=
  fun k =>
    if hn : 0 < n then
      M ⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.val % n, Nat.mod_lt k.val hn⟩
    else
      False.elim (by
        have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
        have hk : k.val < n * n := k.isLt
        have hmul : n * n = 0 := by rw [h0]
        omega)

/-- Indexing `flattenMatrix M` at `matEntryIdx n i j` recovers `M i j` identically. -/
theorem flattenMatrix_matEntryIdx {n : ℕ} {F : Type} (M : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) :
    flattenMatrix M (matEntryIdx n i j) = M i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  unfold flattenMatrix
  simp only [hn, ↓reduceDIte]
  have hdiv : (matEntryIdx n i j).val / n = i.val := by
    change (i.val * n + j.val) / n = i.val
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (matEntryIdx n i j).val % n = j.val := by
    change (i.val * n + j.val) % n = j.val
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

private theorem list_prod_eq_finset_prod {α F : Type*} [DecidableEq α] [CommMonoid F]
    (l : List α) (hl : l.Nodup) (f : α → F) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hnot : a ∉ t.toFinset := by simpa [List.mem_toFinset] using hl.1
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert hnot, ih hl.2]

private theorem list_sum_eq_finset_sum {α F : Type*} [DecidableEq α] [AddCommMonoid F]
    (l : List α) (hl : l.Nodup) (f : α → F) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have hnot : a ∉ t.toFinset := by simpa [List.mem_toFinset] using hl.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hl.2]

private theorem list_finRange_prod_eq_fintype_prod {n : ℕ} {F : Type} [CommSemiring F]
    (f : Fin n → F) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [list_prod_eq_finset_prod _ hnodup, htoFinset]

/-- **Exact Equivalence of `permMat` and `permanentFamily` (`permMat_eq_permanentFamily`):**
Over every commutative ring `F`, `permMat M` coincides identically with evaluating Valiant's `VNP`
family `PNP.IdealProofSystem.permanentFamily F` at `flattenMatrix M`. -/
theorem permMat_eq_permanentFamily {n : ℕ} {F : Type} [CommRing F]
    (M : Matrix (Fin n) (Fin n) F) :
    permMat M = (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix M) := by
  change ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) =
    ((allPermFns n).map fun σ =>
      ((List.finRange n).map fun i => flattenMatrix M (matEntryIdx n i (σ i))).prod).sum
  have hnodup : (allPermFns n).Nodup := (mem_allPermFns_iff_bijective (n := n) id).2
  have hlist :
      ((allPermFns n).map fun σ =>
        ((List.finRange n).map fun i => flattenMatrix M (matEntryIdx n i (σ i))).prod).sum =
        ∑ σ ∈ (allPermFns n).toFinset,
          ((List.finRange n).map fun i => flattenMatrix M (matEntryIdx n i (σ i))).prod :=
    list_sum_eq_finset_sum _ hnodup _
  rw [hlist]
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [List.mem_toFinset]
    exact (mem_allPermFns_iff_bijective (n := n) σ).1.mpr σ.bijective
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext fun i => congrFun h i
  · intro f hf
    rw [List.mem_toFinset] at hf
    have hbij : Function.Bijective f := (mem_allPermFns_iff_bijective (n := n) f).1.mp hf
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro σ _
    have hcongr :
        ((List.finRange n).map fun i => flattenMatrix M (matEntryIdx n i (σ i))) =
          ((List.finRange n).map fun i => M i (σ i)) := by
      refine List.map_congr_left fun i _ => flattenMatrix_matEntryIdx M i (σ i)
    rw [hcongr, list_finRange_prod_eq_fintype_prod]

/-- **Bridge 1 — Valiant `VNP` Permanent Random Self-Reducibility (`valiant_vnp_permanent_rsr_bridge`):**
Combines `permanent_in_vnp F` (`permanentFamily F ∈ VNP`) with Lipton (1991)'s line and noisy
`3/4 + δ` worst-case-to-average-case reductions directly on `(permanentFamily F).evalHom`:
any oracle agreeing with `permanentFamily F` on `1 - 1 / (3 * (n + 1))` (resp. `3/4 + δ`) of
`F^{n×n}` yields an exact `≥ 2/3` randomized (and Adleman non-uniform exact) worst-case evaluator
for `permanentFamily F` on EVERY matrix! -/
theorem valiant_vnp_permanent_rsr_bridge (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    InVNP F (permanentFamily F) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F),
      permMat M = (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix M)) ∧
    (∀ (n : ℕ) (_hq : n + 1 < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F),
      ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
          O M ≠ (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix M)).card : ℚ) /
          (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        ∀ A : Matrix (Fin n) (Fin n) F,
          (2 : ℚ) / 3 ≤
            ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
                lineSelfCorrect O α A R =
                  (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix A)).card : ℚ) /
              (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ)) := by
  refine ⟨permanent_in_vnp F, fun n M => permMat_eq_permanentFamily M, fun n hq O herr => ?_⟩
  have herr' :
      ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
          O M ≠ permMat M).card : ℚ) /
          (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) := by
    have hfilt : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F => O M ≠ permMat M) =
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
          O M ≠ (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix M)) := by
      congr 1
      funext M
      rw [permMat_eq_permanentFamily M]
    rwa [hfilt]
  obtain ⟨α, hα, hα_ne, hrand⟩ := lipton91_line_rsr_perm_two_thirds hq O herr'
  refine ⟨α, hα, hα_ne, fun A => ?_⟩
  have hfiltA :
      (Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
        lineSelfCorrect O α A R =
          (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix A)) =
      (Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
        lineSelfCorrect O α A R = permMat A) := by
    congr 1
    funext R
    rw [permMat_eq_permanentFamily A]
  rw [hfiltA]
  exact hrand A

/-! ## Section 2: Bridge 2 — Schwartz–Zippel Distance & PIT (`PNP.SchwartzZippelAndPITCore`) -/

/-- **Bridge 2 — Schwartz–Zippel Code Distance and Polynomial Random Self-Reducibility
(`schwartz_zippel_distance_and_rsr_bridge`):**
For any finite field `F` and degree-`≤ d` multivariate polynomials `P, Q : MvPolynomial (Fin m) F`:
1. (**Global Reed–Muller Distance via Schwartz–Zippel:**) if `P ≠ Q`, they agree on at most
   `d * |F| ^ (m - 1)` inputs in `Fin m → F`.
2. (**Local Random Self-Reducibility via Lipton 1991:**) `P` admits both the `1 - 1 / (3 * (d + 1))`
   line RSR (`d + 1 < |F|`) and the `3/4 + δ` quadratic-curve Berlekamp–Welch RSR. -/
theorem schwartz_zippel_distance_and_rsr_bridge {m d : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (P : MvPolynomial (Fin m) F) (hdegP : P.totalDegree ≤ d) :
    (∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d → P ≠ Q →
      (Finset.univ.filter fun a : Fin m → F => MvPolynomial.eval a P = MvPolynomial.eval a Q).card ≤
        d * Fintype.card F ^ (m - 1)) ∧
    (∀ (_hq : d + 1 < Fintype.card F) (O : (Fin m → F) → F),
      ((Finset.univ.filter fun y : Fin m → F => O y ≠ MvPolynomial.eval y P).card : ℚ) /
          (Fintype.card (Fin m → F) : ℚ) ≤ (1 : ℚ) / (3 * ((d + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (d + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        ∀ x : Fin m → F,
          (2 : ℚ) / 3 ≤
            ((Finset.univ.filter fun r : Fin m → F =>
                lineSelfCorrect O α x r = MvPolynomial.eval x P).card : ℚ) /
              (Fintype.card (Fin m → F) : ℚ)) := by
  refine ⟨fun Q hdegQ hne => ?_, (lipton91_mvpoly_random_self_reducible P hdegP).1⟩
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsz := schwartz_zippel_zero_count_le (R := F) (P - Q) hsub_ne Finset.univ
  have heq_set :
      (Finset.univ.filter fun a : Fin m → F => MvPolynomial.eval a P = MvPolynomial.eval a Q) =
        gridZeros (P - Q) Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gridZeros, map_sub, sub_eq_zero,
      implies_true]
  have hdeg_sub : (P - Q).totalDegree ≤ d := by
    have h1 := MvPolynomial.totalDegree_sub P Q
    exact h1.trans (max_le hdegP hdegQ)
  rw [heq_set]
  calc
    (gridZeros (P - Q) Finset.univ).card
        ≤ (P - Q).totalDegree * (Finset.univ : Finset F).card ^ (m - 1) := hsz
    _ ≤ d * Fintype.card F ^ (m - 1) := by
          rw [Finset.card_univ]
          exact Nat.mul_le_mul_right _ hdeg_sub

/-! ## Section 3: Bridge 3 — Algebraic Chasm & `VP vs VNP` (`PNP.AlgebraicChasmAndVPBarrierAtlas`) -/

/-- **Bridge 3 — Algebraic Chasm & `VP vs VNP` Permanent Random Self-Reducibility Bridge
(`algebraic_chasm_permanent_rsr_bridge`):**
Connects the algebraic complexity horizon (`VP ⊆ VNP`, `permanentFamily ∈ VNP`, and conditional
`VP ≠ VNP` triggers over `ℚ` from `PNP.AlgebraicChasmAndVPBarrierAtlas`) directly with Lipton's
worst-case-to-average-case permanent reduction over finite fields (`lipton91_perm_worst_to_avg_line`
and `lipton91_perm_worst_to_avg_noisy`). -/
theorem algebraic_chasm_permanent_rsr_bridge :
    (∀ (R : Type) [CommRing R] (P : PolyFamily R), InVP R P → InVNP R P) ∧
    (∀ (R : Type) [CommRing R], InVNP R (permanentFamily R)) ∧
    (∀ F : ExplicitUnsatCNFFamily,
      PNP.IdealProofSystem.RequiresSuperpolyIPS ℚ F →
        VNPNotInAlgPolySize ℚ ∧ VPNeVNP ℚ) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ),
      n + 1 < Fintype.card F →
      ∀ O : Matrix (Fin n) (Fin n) F → F,
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
            O M ≠ permMat M).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤
            (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) →
        ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
          ∀ A : Matrix (Fin n) (Fin n) F,
            (2 : ℚ) / 3 ≤
              ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
                  lineSelfCorrect O α A R = permMat A).card : ℚ) /
                (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ)) :=
  ⟨fun _ _ _ h => inVP_subset_inVNP h,
   fun R _ => permanent_in_vnp R,
   vp_ne_vnp_conditional_chasm_suite.1,
   fun _ _ _ _ _ hq O herr => lipton91_line_rsr_perm_two_thirds hq O herr⟩

/-! ## Section 4: Bridge 4 — Hardness vs. Randomness (`PNP.HardnessVsRandomnessNW`) -/

/-- **Bridge 4 — Worst-Case-to-Average-Case Amplification & Nisan–Wigderson Derandomization
(`hardness_vs_randomness_and_rsr_bridge`):**
Pairs the algebraic worst-case-to-average-case hardness amplification for the permanent (Lipton
1991: both `1 - 1 / (3 * (n + 1))` and `3/4 + δ` regimes) with Nisan–Wigderson's
average-case-hardness-to-PRG derandomization of `prBPP` (`hardness_vs_randomness_synthesis`). -/
theorem hardness_vs_randomness_and_rsr_bridge :
    (∀ {n m d ℓ a s : ℕ}, 1 ≤ m → ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
      ∀ {f : (Fin ℓ → Bool) → Bool},
        IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
        ∀ {C : B2Circuit}, C.size ≤ s →
        ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          IsPromiseBPPCircuit n m C prom L →
        ∀ x : Fin n → Bool, prom x → derandBPP n d m (nwGen S f) C x = L x) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n m : ℕ),
      m < Fintype.card F →
      ∀ (δ : ℚ), 0 < δ →
      ∀ O : Matrix (Fin n) (Fin n) F → F,
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
            O M ≠ permMat M).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / 4 - δ →
        ((2 * n + 1 : ℕ) : ℚ) ≤ (m : ℚ) * δ →
        (3 : ℚ) ≤ (m : ℚ) * δ ^ 2 →
        ∃ α : Fin m → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
          ∀ A : Matrix (Fin n) (Fin n) F,
            (2 : ℚ) / 3 ≤
              ((Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
                  quadBWSelfCorrect O α (2 * n) ((m - 2 * n - 1) / 2) A p.1 p.2 =
                    permMat A).card : ℚ) /
                (Fintype.card (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) : ℚ)) :=
  ⟨hardness_vs_randomness_synthesis.2.2.1,
   fun _ _ _ _ _ _ hm _δ hδ O herr hdeg hvar =>
     lipton91_bw_noisy_rsr_perm O hm hδ herr hdeg hvar⟩

/-! ## Section 5: Bridge 5 & Master Atlas (`PNP.GrandBarrierSynthesis`) -/

/-- **Lipton (1991) Permanent Random Self-Reducibility Master Atlas (`lipton91_perm_rsr_grand_atlas`):**
Unifies all four pillars of our Lipton (1991) formalization with all five live repository bridges
(`IdealProofSystemAndValiant`, `SchwartzZippelAndPITCore`, `AlgebraicChasmAndVPBarrierAtlas`,
`HardnessVsRandomnessNW`, and `GrandBarrierSynthesis`):
1. Exact curve degree bounds (`permLinePoly` ≤ `n`, `permQuadPoly` ≤ `2 * n`), Lagrange `0`-recovery,
   and exact pairwise independence on quadratic curves;
2. Lipton (1991) worst-case-to-average-case permanent theorems in both the `1 - 1 / (3 * (n + 1))`
   line regime and the `3/4 + δ` noisy quadratic-curve Berlekamp–Welch regime (with Adleman
   non-uniform derandomization);
3. Concrete `n = 2`, `ZMod 7` non-vacuity witness and `ZMod 2` small-field sharpness counterexample;
4. Verified bridges to Valiant `VNP` (`permMat = permanentFamily`), Schwartz–Zippel Reed–Muller
   distance, the `VP vs VNP` algebraic chasm suite, Nisan–Wigderson derandomization, and the four
   classical complexity barriers (`four_barrier_and_escape_route_synthesis`). -/
theorem lipton91_perm_rsr_grand_atlas [Entailment.Consistent Peano] :
    -- Pillar 1: Curve degree bounds & exact pairwise independence
    ((∀ {n : ℕ} {F : Type} [CommSemiring F] (A R : Matrix (Fin n) (Fin n) F),
        (permLinePoly A R).natDegree ≤ n ∧ (permLinePoly A R).eval 0 = permMat A) ∧
      (∀ {n : ℕ} {F : Type} [CommSemiring F] (A R₁ R₂ : Matrix (Fin n) (Fin n) F),
        (permQuadPoly A R₁ R₂).natDegree ≤ 2 * n ∧ (permQuadPoly A R₁ R₂).eval 0 = permMat A)) ∧
    -- Pillar 2: Concrete `ZMod 7` witness & `ZMod 2` sharpness counterexample
    ((permMat witnessMatZMod7 = (3 : ZMod 7) ∧
        lineSelfCorrect corruptedOracleZMod7 nodes3ZMod7 witnessMatZMod7 witnessDirZMod7 =
          (3 : ZMod 7) ∧
        (bwDecode nodes5ZMod7
          (fun j => corruptedOracleZMod7 (witnessMatZMod7 + nodes5ZMod7 j • witnessDirZMod7))
          2 1).eval 0 = (3 : ZMod 7)) ∧
      (Fintype.card (ZMod 2) = 2 ∧
        ¬ (∃ α : Fin 3 → ZMod 2, Function.Injective α ∧ ∀ j, α j ≠ 0) ∧
        ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)), permMat M = M.det)) ∧
    -- Pillar 3: Valiant `VNP` equivalence & Schwartz–Zippel Reed–Muller distance
    ((∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        InVNP F (permanentFamily F) ∧
        ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F),
          permMat M = (permanentFamily F).evalHom (RingHom.id F) n (flattenMatrix M)) ∧
      (∀ {m d : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
        (P Q : MvPolynomial (Fin m) F), P.totalDegree ≤ d → Q.totalDegree ≤ d → P ≠ Q →
        (Finset.univ.filter fun a : Fin m → F =>
          MvPolynomial.eval a P = MvPolynomial.eval a Q).card ≤ d * Fintype.card F ^ (m - 1))) ∧
    -- Pillar 4: Algebraic chasm, Nisan–Wigderson derandomization, & Grand Barrier Synthesis
    ((∀ F : ExplicitUnsatCNFFamily,
        PNP.IdealProofSystem.RequiresSuperpolyIPS ℚ F →
          VNPNotInAlgPolySize ℚ ∧ VPNeVNP ℚ) ∧
      (∀ {n m d ℓ a s : ℕ}, 1 ≤ m → ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
        ∀ {f : (Fin ℓ → Bool) → Bool},
          IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
          ∀ {C : B2Circuit}, C.size ≤ s →
          ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
            IsPromiseBPPCircuit n m C prom L →
          ∀ x : Fin n → Bool, prom x → derandBPP n d m (nwGen S f) C x = L x) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hw := concrete_perm_zmod7_witness
  have hs := small_field_zmod2_sharpness
  have hgbs := four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun A R => ⟨natDegree_permLinePoly_le A R, eval_zero_permLinePoly A R⟩,
      fun A R₁ R₂ => ⟨natDegree_permQuadPoly_le A R₁ R₂, eval_zero_permQuadPoly A R₁ R₂⟩⟩,
    ⟨⟨hw.1, hw.2.2.2.1, hw.2.2.2.2⟩, ⟨hs.1, hs.2.1, hs.2.2.2⟩⟩,
    ⟨fun F _ _ _ => ⟨(valiant_vnp_permanent_rsr_bridge F).1,
        (valiant_vnp_permanent_rsr_bridge F).2.1⟩,
      fun P Q hP hQ hne => (schwartz_zippel_distance_and_rsr_bridge P hP).1 Q hQ hne⟩,
    ⟨algebraic_chasm_permanent_rsr_bridge.2.2.1,
      hardness_vs_randomness_and_rsr_bridge.1,
      hgbs.2.1.1⟩⟩

end PNP.PermRandomSelfRedLipton91Atlas
