/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Kumar23ParityCorrelationAndTightnessTheorem
import PNP.Kumar23BlockParityTightnessCore
import PNP.Kumar23FourierSpectrumCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# `GC⁰(k)` Threshold-Interpolation Atlas: From `AC⁰` (`k = 1`) Through `GC⁰_d(k)` to `TC⁰`

This atlas assembles the formalization of Vinayak M. Kumar (*"Tight Correlation Bounds for Circuits
Between AC⁰ and TC⁰"*, CCC 2023, `https://doi.org/10.4230/LIPIcs.CCC.2023.18`), together with the
Gold-OA inlines of Xin Lyu (CCC 2022, `https://doi.org/10.4230/LIPIcs.CCC.2022.34`) and Avishay Tal
(CCC 2017, `https://doi.org/10.4230/LIPIcs.CCC.2017.15`), along the module chain
`Kumar23GC0AndLTFBalanceCore` → `Kumar23SingleSwitchingBase` →
`Kumar23MultiSwitchingAndDepthCollapseCore` → {`Kumar23ParityCorrelationAndTightnessTheorem`,
`Kumar23BlockParityTightnessCore`, `Kumar23FourierTailBase` → `Kumar23FourierSpectrumCore`}, and
connects it to the live threshold frontier and barrier modules of the repository.

## Pillars

1. **Interpolation spine (`Section 1`):** `AC⁰ = GC⁰(1)` embeds into every `GC⁰(k)` (`1 ≤ k`)
   preserving size and depth; `k`-balanced `TC⁰(k)` embeds into `GC⁰(k)` (repaired `Thm 51`,
   `[KUM23-E1]`); depth-`d` `GC⁰(k)` circuits have parity correlation
   `2^{-Ω(n/(k + log m)^{d-1}) + k}` (`Thm 33`) and need size `2^{Ω((n/k)^{1/(d-1)})}` to compute
   `PARITY_n` (`Cor 34`), while `PARITY_n` is in depth-2 `TC⁰`.
2. **Tightness (`Section 2`):** the explicit `G(k) ◦ AND_w` parity witness meets the switching
   lemma up to constants (`Thm 52`, repaired `[KUM23-E4]` with a concrete refutation of the printed
   bound) and gives the depth-2 case of `Thm 54`; `Kumar23BlockParityTightnessCore` supplies the
   depth-`d` `Thm 54` constructions with the `n`-input-wire floor (`[KUM23-E6]`) and the exact
   block-parity correlation of `Thm 55` (`[KUM23-E7]`, `M = k` branch).
3. **Fourier spectrum (`Section 3`):** `Kumar23FourierTailBase` and `Kumar23FourierSpectrumCore`
   supply Parseval, Tal's Fact 6/7/9 and Lemmas 10/11/13/28/29/32/34 with finite sums only, and
   the `GC⁰(k)` exponentially small Fourier tails (`Thm 46` via the LMN route with explicit
   constants), their `InfK`/`L₁`/degree-shrinkage consequences (`Thm 47(1–4)`), and the
   symmetric-function correlation bound (`Thm 50`) under the strengthened `[P2-KUM23-E9]`
   hypothesis.
4. **Frontier and barriers without consistency hypotheses (`Section 4`):** the strict separation
   `PARITY ∈ TC⁰ \ AC⁰[3]`, the exponential depth-2 `MAJ ∘ LTF` lower bound for `IP_2`, the depth-3
   `TC⁰` natural-proofs chokepoint, algebrization, the Razborov–Rudich barrier, and the
   `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing contrast.
5. **Grand capstone (`Section 5`):** the only declaration taking
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, which adds the four-barrier and
   escape-route synthesis of `GrandBarrierSynthesis`.

## Scope

The atlas only repackages kernel-checked results; it proves no new complexity separation, and
unrelativized `P` versus `NP` remains open. Long imported statements are quoted with `type_of%` so
that each conjunct is literally the type of the cited theorem.
-/

set_option autoImplicit false

namespace PNP.GC0ThresholdInterpolationAtlas

open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Kumar23GC0AndLTFBalanceCore
open PNP.Kumar23ParityCorrelationAndTightnessTheorem

/-! ## Section 1: Interpolation Spine `AC⁰ ⊆ GC⁰(k) ⊇ TC⁰(k)` and Parity Bounds -/

/-- **`AC⁰ = GC⁰(1) ⊆ GC⁰(k)`:** every well-formed `AC0Dag` compiles, for every `1 ≤ k`, into a
well-formed `GC0Dag n k` of identical depth, gate count, and Boolean function. -/
theorem ac0_embeds_in_gc0 {n k : Nat} (hk : 1 ≤ k) (C : AC0Dag n) (hwf : C.WellFormed) :
    (ac0DagToGC0Dag hk C).WellFormed ∧ (ac0DagToGC0Dag hk C).depth = C.depth ∧
    (ac0DagToGC0Dag hk C).gateCount = C.size ∧
    ∀ x, (ac0DagToGC0Dag hk C).eval x = C.eval x :=
  ⟨ac0DagToGC0Dag_wellFormed hk C hwf, ac0DagToGC0Dag_depth hk C, ac0DagToGC0Dag_gateCount hk C,
    fun x => ac0DagToGC0Dag_eval hk C x⟩

/-- **Repaired `Thm 51` (`TC⁰(k) ⊆ GC⁰(k)`, `[KUM23-E1]`):** every well-formed `k`-balanced
threshold DAG compiles into a well-formed `GC0Dag n k` of the same depth with twice as many gates
computing the same Boolean function. -/
theorem tc0_embeds_in_gc0 {n k : Nat} (C : TC0BoundedBalance n k) (hwf : C.WellFormed) :
    (tc0BoundedBalanceToGC0Dag C).WellFormed ∧
    (tc0BoundedBalanceToGC0Dag C).gateCount = 2 * C.gates.length ∧
    (tc0BoundedBalanceToGC0Dag C).depth = C.depth ∧
    ∀ x, (tc0BoundedBalanceToGC0Dag C).eval x = C.eval x :=
  tc0BoundedBalance_subseteq_gc0 C hwf

/-- **`Thm 33` + `Cor 34` spine:** every well-formed depth-`d` (`2 ≤ d`) `GC⁰(k)` circuit
(`1 ≤ k`) with at most `m ≥ 1` gates has parity correlation at most
`(4d + 2) · 2^k · 2^{-kumar23CorrExp n d k m}`, and if it computes `PARITY_n` exactly then
`n < 4 · kumar23Q k m d · (2^d - 1) · (k + d + 3)`. -/
theorem gc0_parity_correlation_and_size_spine {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (C : LayeredGC0 n k) (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) :
    |corr C.eval parityFn| ≤
        (4 * (C.depth : ℚ) + 2) * (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ kumar23CorrExp n C.depth k m ∧
      ((∀ x, C.eval x = parityFn x) →
        n < 4 * kumar23Q k m C.depth * (2 ^ C.depth - 1) * (k + C.depth + 3)) :=
  ⟨kumar23_thm33_parity_correlation hk hm C hwf hd hsz,
    fun hex => (kumar23_cor34_parity_size_lb hk hm C hwf hd hsz hex).2⟩

/-- **`AC⁰`–`GC⁰(k)`–`TC⁰` interpolation:** `PARITY` lies in depth-2 unit-weight `TC⁰` but not in
`AC⁰[3]`, while every depth-`d` `GC⁰(k)` circuit computing `PARITY_n` exactly obeys the `Cor 34`
size bound, and the `k = 1` (`AC⁰`) instance of `Thm 33` holds for every `AC0Dag`. -/
theorem ac0_gc0_tc0_parity_interpolation :
    PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
    ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord ∧
    (∀ {n k m : Nat}, 1 ≤ k → 1 ≤ m → ∀ C : LayeredGC0 n k, C.WellFormed → 2 ≤ C.depth →
      C.gateCount ≤ m → (∀ x, C.eval x = parityFn x) →
        n < 4 * kumar23Q k m C.depth * (2 ^ C.depth - 1) * (k + C.depth + 3)) ∧
    (∀ {n s d : Nat}, 1 ≤ s → 2 ≤ d → ∀ C : AC0Dag n, C.WellFormed → C.depth ≤ d →
      C.size ≤ s →
        |corr C.eval parityFn| ≤
          (4 * (d : ℚ) + 2) * 2 * (1 / 2 : ℚ) ^ kumar23CorrExp n d 1 (d * s)) :=
  ⟨PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.1,
    PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.2.1,
    fun hk hm C hwf hd hsz hex => (kumar23_cor34_parity_size_lb hk hm C hwf hd hsz hex).2,
    fun hs hd C hwf hdep hsz => kumar23_thm33_ac0_specialization hs hd C hwf hdep hsz⟩

/-! ## Section 2: Switching-Lemma Tightness and Depth-2 Parity Upper Bound -/

/-- **Tightness bundle (`Thm 52` repaired by `[KUM23-E4]`, `Thm 54` at depth 2):** the explicit
`G(k) ◦ AND_w` parity witness computes `PARITY_{kw}` with `≤ k · 2^w` bottom terms, survives
`R_p` with depth `≥ t` with probability `≥ (1/2)(kwp/t)^t`, and refutes Kumar's printed bound at
`k = 4, w = 2, p = 1/20, t = 8`. -/
theorem gc0_switching_tightness_bundle :
    (∀ k w : Nat, (parityBlockNode k w).HasWidth w ∧
      (∀ x, (parityBlockNode k w).eval x = parityFn x) ∧
      ∀ (p : ℚ) (t : Nat), 0 ≤ p → p ≤ 1 → 2 * ((k * w : Nat) : ℚ) * p ≤ 1 → 1 ≤ t →
        t ≤ k * w →
        (1 / 2 : ℚ) * (((k * w : Nat) : ℚ) * p / t) ^ t ≤
          @restrProb (k * w) p (fun ρ => ¬ HasDTDepth (parityBlockNode k w).eval ρ (t - 1))
            (fun _ => Classical.propDecidable _)) ∧
    (type_of% @kumar23_thm52_printed_bound_refuted) ∧
    (∀ k w : Nat, (parityBlockNode k w).bottoms.length ≤ k * 2 ^ w ∧
      ∀ x, (parityDepth2Circuit k w).eval x = parityFn x) :=
  ⟨kumar23_thm52_switching_tightness, kumar23_thm52_printed_bound_refuted,
    fun k w => ⟨parityBlockNode_bottoms_length k w, (kumar23_thm54_depth2_parity k w).2.2.2.2.2⟩⟩

/-- **Block-parity tightness bundle (`Thm 54` with `[KUM23-E6]`, `Thm 55` with `[KUM23-E7]`):**
`PARITY_n` has poly-size depth-`d` `GC⁰(k)` circuits for `n ≤ k^d` and `k · 2^{O(b)}`-size
depth-`d` circuits for `n ≤ k · b^{d-2}`; every circuit computing `PARITY_n` reads all `n`
variables; the chunked block-parity circuit has the exact positive correlation
`2^{1-r} · ∑_{j < k, (j + k) odd} C(r, j)` with `PARITY_n`; and `corr(OR_r, PARITY_r) = 2^{1-r}`. -/
theorem gc0_block_parity_tightness_bundle :
    (type_of% @PNP.Kumar23BlockParityTightnessCore.kumar23_thm54_small) ∧
    (type_of% @PNP.Kumar23BlockParityTightnessCore.kumar23_thm54_general) ∧
    (type_of% @PNP.Kumar23BlockParityTightnessCore.litWireCount_ge_of_computes_parity) ∧
    (type_of% @PNP.Kumar23BlockParityTightnessCore.kumar23_thm55_blockParity) ∧
    (type_of% @PNP.Kumar23BlockParityTightnessCore.corr_or_parity) :=
  ⟨@PNP.Kumar23BlockParityTightnessCore.kumar23_thm54_small,
    @PNP.Kumar23BlockParityTightnessCore.kumar23_thm54_general,
    @PNP.Kumar23BlockParityTightnessCore.litWireCount_ge_of_computes_parity,
    @PNP.Kumar23BlockParityTightnessCore.kumar23_thm55_blockParity,
    @PNP.Kumar23BlockParityTightnessCore.corr_or_parity⟩

/-! ## Section 3: `GC⁰(k)` Fourier Spectrum (`Thm 46`, `47(1–4)`, `50`) -/

/-- **Fourier-spectrum bundle:** Parseval, the exponentially small Fourier tail of depth-`d`
`GC⁰(k)` circuits (`Thm 46` / `Thm 47(1)`), bounded total degree-`ℓ` influence (`Thm 47(3)`),
bounded level-`ℓ` spectral norm (`Thm 47(4)`), degree shrinkage under random restrictions
(`Thm 47(2)`), the pure-`ℚ` `(3/4)ℓp` Chebyshev form of Tal's Lemma 10
(`[P2-KUM23-CHEBYSHEV-GAP]`), Tal's restriction-tree Lemma 13, and the symmetric-function
correlation bound (`Thm 50`, `[P2-KUM23-E9]`). -/
theorem gc0_fourier_spectrum_bundle :
    (type_of% @PNP.Kumar23FourierTailBase.parseval_bool) ∧
    (type_of% @PNP.Kumar23FourierTailBase.tal_lem13) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.tal_lem10_chebyshev_ceil) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.kumar23_gc0_esft) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_esft) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_infK) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_L1) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_sltp) ∧
    (type_of% @PNP.Kumar23FourierSpectrumCore.kumar23_thm50_gc0) :=
  ⟨@PNP.Kumar23FourierTailBase.parseval_bool, @PNP.Kumar23FourierTailBase.tal_lem13,
    @PNP.Kumar23FourierSpectrumCore.tal_lem10_chebyshev_ceil,
    @PNP.Kumar23FourierSpectrumCore.kumar23_gc0_esft,
    @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_esft,
    @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_infK,
    @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_L1,
    @PNP.Kumar23FourierSpectrumCore.kumar23_thm47_sltp,
    @PNP.Kumar23FourierSpectrumCore.kumar23_thm50_gc0⟩

/-! ## Section 4: Threshold Frontier and Barriers (No Consistency Hypotheses) -/
/-- **Threshold frontier and three consistency-free barriers:** `PARITY ∈ TC⁰ \ AC⁰[3]`, the
exponential depth-2 `MAJ ∘ LTF` lower bound for `IP_2`, the depth-3 `TC⁰` natural-proofs
chokepoint with its non-natural evasions, the Aaronson–Wigderson algebrization barrier, the
Razborov–Rudich natural-proofs barrier, and the `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing contrast. -/
theorem threshold_frontier_and_barriers :
    (type_of% @PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3) ∧
    (type_of% @PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound) ∧
    (type_of% @PNP.Depth3TC0AndPRFFrontier.g10_chokepoint2b_depth3_tc0_barrier_and_evasion) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) :=
  ⟨PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3,
    @PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound,
    PNP.Depth3TC0AndPRFFrontier.g10_chokepoint2b_depth3_tc0_barrier_and_evasion,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-! ## Section 5: Grand Capstone (Sole `Peano`-Consistency Hypothesis) -/

/-- **Grand capstone:** under `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` (used
by no other declaration in this atlas), the `GC⁰(k)` interpolation spine, the tightness bundle, the
threshold frontier with three barriers, and the four-barrier and escape-route synthesis of
`GrandBarrierSynthesis` hold simultaneously. -/
theorem gc0_threshold_interpolation_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @ac0_gc0_tc0_parity_interpolation) ∧
    (type_of% @gc0_switching_tightness_bundle) ∧
    (type_of% @gc0_block_parity_tightness_bundle) ∧
    (type_of% @gc0_fourier_spectrum_bundle) ∧
    (type_of% @threshold_frontier_and_barriers) ∧
    (type_of% (PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis)) :=
  ⟨ac0_gc0_tc0_parity_interpolation, gc0_switching_tightness_bundle,
    gc0_block_parity_tightness_bundle, gc0_fourier_spectrum_bundle, threshold_frontier_and_barriers,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GC0ThresholdInterpolationAtlas
