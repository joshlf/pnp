/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBCMWQuantumVsDetQueryTheorem
import PNP.CriticalBlockSensitivityCore
import PNP.GPWQueryToCommLiftingTheorem

/-!
# Atlas: Quantum Lower Bounds by Polynomials (Beals–Buhrman–Cleve–Mosca–de Wolf 2001)

This capstone module assembles the formalization of Robert Beals, Harry Buhrman, Richard Cleve,
Michele Mosca, and Ronald de Wolf, *Quantum Lower Bounds by Polynomials*, *J. ACM* 48(4):778–797
(2001), `doi:10.1145/502090.502097` (preliminary version *FOCS 1998*, pp. 352–361), and connects it
to the published critical-block-sensitivity and query-to-communication lifting modules.

## Pillars

1. **Polynomial method** (`PNP.BBCMWQuantumQueryPolyCore`): after `T` queries every amplitude has
   degree `≤ T` and every acceptance probability has degree `≤ 2T`; hence `deg(f) ≤ 2 Q_E(f)`,
   `deg_{1/3}(f) ≤ 2 Q_2(f)`, and one-sided/zero-error analogues.
2. **Block sensitivity versus degree** (`PNP.BBCMWBlockSensitivityDegreeCore`): `bs(f) ≤ deg(f)²` and
   `bs(f) ≤ 5 deg_{1/3}(f)² ≤ 6 deg_{1/3}(f)²`, via product-distribution symmetrization and
   Markov's inequality; Grover optimality `n ≤ 20 Q_2(OR_n)²`, `n ≤ 2 Q_E(OR_n)`, parity
   `n ≤ 2 Q_2(PARITY_n)`, threshold bounds, and `max(m, k) ≤ 20 Q_2(AND_m ∘ OR_k)²`.
3. **Main theorem** (`PNP.BBCMWQuantumVsDetQueryTheorem`): `C(f) ≤ s(f) bs(f)`,
   `D(f) ≤ C(f) bs(f) ≤ bs(f)³`, `D(f) ≤ bs(f) deg(f)² ≤ deg(f)⁴`, and therefore
   `D(f) ≤ 8000 Q_2(f)⁶` and `D(f) ≤ 16 Q_E(f)⁴` for every total `f`.
4. **Totality is necessary:** the Deutsch–Jozsa promise problem on `2m` bits is solved exactly with
   one quantum query but needs exactly `m + 1` deterministic queries.

## Bridges to published modules

* `PNP.CriticalBlockSensitivityCore`: for a total function `f`, the critical block sensitivity
  of its graph relation equals `bs(f)` (`cbs_graph_eq_bs`), so the published bound
  `cbs(R) ≤ D^{dt}(R)` yields `bs(f) ≤ D(f)` (`bs_le_of_hasDTDepth`).
* `PNP.DeterministicQueryLiftingCore` / `PNP.GPWQueryToCommLiftingTheorem`: composing the main
  theorem with the index-gadget simulation gives `D^{cc}(f ∘ Ind_m) ≤ 8000 Q_2(f)⁶ (log m + 2)`,
  and the GPW lifting theorem gives `bs(f) · log₂(M⁵) ≤ 12 · D^{cc}(f ∘ Ind_{M⁵})`.

## Scope and caveats

* The query model is the standard black-box model: arbitrary input-independent unitaries, and
  only oracle calls are counted (no gate or time complexity).
* Constants are explicit but not optimized (`5` in `bs ≤ 5 deg_{1/3}²`, `8000` in `D ≤ 8000 Q_2⁶`).
* `D(f) = O(Q_2(f)⁶)` is the BBCMW exponent; the later `D(f) = O(Q_2(f)⁴)` of Aaronson,
  Ben-David, Kothari, Rao, and Tal (2021) relies on Huang's sensitivity theorem and is not covered.
* The symmetric-function bounds `Q_2(Th^n_k) = Θ(√(k (n - k + 1)))` and `Q_2(MAJ_n) = Θ(n)` need
  Paturi's theorem; here only the block-sensitivity forms `max(k, n - k + 1) ≤ 20 Q_2(Th^n_k)²` are
  proved.
* The Deutsch–Jozsa separation is for a promise (partial) problem, encoded as a total search
  relation whose answers outside the promise are unconstrained.
-/

set_option linter.unusedSectionVars false

namespace PNP.QuantumPolyMethodBBCMW01Atlas

open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore
open PNP.BBCMWBlockSensitivityDegreeCore
open PNP.BBCMWQuantumVsDetQueryTheorem
open PNP.CriticalBlockSensitivityCore (CbsGe cbs cbs_spec cbs_le_n IsCritical Solves
  HasSensitiveBlocks cbs_le_of_hasRelDTDepth)
open PNP.DeterministicQueryLiftingCore (HasDTDepth HasRelDTDepth HasCCCost liftedFn
  gpw_trivial_cc_upper_bound_fn)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn)

/-! ## Section 1: Bridge to critical block sensitivity -/

section CBSBridge

variable {n : ℕ}

/-- The graph relation `x ↦ {f x}` of a total Boolean function. -/
def graphRel (f : Assignment n → Bool) : Assignment n → Bool → Prop := fun x o => f x = o

/-- The only solver of the graph relation is `f` itself. -/
theorem solves_graphRel_iff (f g : Assignment n → Bool) : Solves (graphRel f) g ↔ g = f := by
  constructor
  · intro h
    funext x
    exact (h x).symm
  · rintro rfl x
    rfl

/-- `cbs(graph f) ≥ k` exactly when `bs(f, x) ≥ k` at some input. -/
theorem cbsGe_graphRel_iff (f : Assignment n → Bool) (k : ℕ) :
    CbsGe (graphRel f) k ↔ ∃ x, HasSensitiveBlocks f x k := by
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := h f ((solves_graphRel_iff f f).mpr rfl)
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩ g hg
    have hgf := (solves_graphRel_iff f g).mp hg
    subst hgf
    exact ⟨x, ⟨g x, rfl, fun o ho => ho.symm⟩, hx⟩

/-- **Bridge:** the published critical block sensitivity of the graph relation equals the block
sensitivity `bs(f)` used by BBCMW. -/
theorem cbs_graph_eq_bs (f : Assignment n → Bool) : cbs (graphRel f) = bs f := by
  classical
  apply le_antisymm
  · rcases cbs_spec (graphRel f) with h0 | hc
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := (cbsGe_graphRel_iff f _).mp hc
      exact le_bs hx
  · obtain ⟨x, hx⟩ := hasSensitiveBlocks_bs f
    have hcbs : CbsGe (graphRel f) (bs f) := (cbsGe_graphRel_iff f _).mpr ⟨x, hx⟩
    unfold cbs
    exact Nat.le_findGreatest (bs_le_n f) hcbs

/-- A decision tree for `f` solves its graph relation. -/
theorem hasRelDTDepth_graphRel {f : Assignment n → Bool} {d : ℕ} (h : HasDTDepth f d) :
    HasRelDTDepth (graphRel f) d := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht, fun x => (hc x).symm⟩

/-- **`bs(f) ≤ D(f)`** obtained from the published bound `cbs(R) ≤ D^{dt}(R)`. -/
theorem bs_le_of_hasDTDepth {f : Assignment n → Bool} {d : ℕ} (h : HasDTDepth f d) : bs f ≤ d := by
  rw [← cbs_graph_eq_bs]
  exact cbs_le_of_hasRelDTDepth (hasRelDTDepth_graphRel h)

/-- `bs(f) ≤ D(f)` for the least decision-tree depth. -/
theorem bs_le_detDepth (f : Assignment n → Bool) : bs f ≤ detDepth f :=
  bs_le_of_hasDTDepth (hasDTDepth_detDepth f)

/-- The three classical measures are polynomially related: `bs(f) ≤ D(f) ≤ bs(f)³`. -/
theorem bs_le_detDepth_le_bs_cube (f : Assignment n → Bool) :
    bs f ≤ detDepth f ∧ detDepth f ≤ bs f ^ 3 :=
  ⟨bs_le_detDepth f, detDepth_le (hasDTDepth_bs_cube f)⟩

end CBSBridge

/-! ## Section 2: Bridge to query-to-communication lifting -/

section LiftingBridge

variable {n : ℕ}

/-- **Quantum queries bound lifted communication:** a `T`-query bounded-error quantum algorithm
for total `f` yields a deterministic protocol for `f ∘ Ind_m` of cost `8000 T⁶ (log₂ m + 2)`. -/
theorem lifted_cc_le_of_q2Le {f : Assignment n → Bool} {T m : ℕ} (hm : 0 < m) (h : Q2Le f T) :
    HasCCCost (liftedFn f m) (8000 * T ^ 6 * (Nat.log 2 m + 2)) :=
  gpw_trivial_cc_upper_bound_fn hm (hasDTDepth_of_q2Le h)

/-- The exact analogue: cost `16 T⁴ (log₂ m + 2)`. -/
theorem lifted_cc_le_of_qELe {f : Assignment n → Bool} {T m : ℕ} (hm : 0 < m) (h : QELe f T) :
    HasCCCost (liftedFn f m) (16 * T ^ 4 * (Nat.log 2 m + 2)) :=
  gpw_trivial_cc_upper_bound_fn hm (hasDTDepth_of_qELe h)

/-- **Block sensitivity lower-bounds lifted communication (via GPW lifting):** for
`256 n ≤ M`, every cost-`c` protocol for `f ∘ Ind_{M⁵}` satisfies `bs(f) · log₂(M⁵) ≤ 12 c`. -/
theorem bs_mul_log_le_lifted_cc {f : Assignment n → Bool} {M c : ℕ} (hn : 1 ≤ n)
    (hM : 256 * n ≤ M) (hcc : HasCCCost (liftedFn f (M ^ 5)) c) :
    bs f * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨d, hd, -, hmul⟩ := gpw_lifting_bool_fn hn hM hcc
  exact (Nat.mul_le_mul_right _ (bs_le_of_hasDTDepth hd)).trans hmul

/-- Lifted `OR_n` needs `n · log₂(M⁵) / 12` bits of deterministic communication. -/
theorem or_lifted_cc_lower_bound {M c : ℕ} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (hcc : HasCCCost (liftedFn (orFn n) (M ^ 5)) c) : n * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  have h := bs_mul_log_le_lifted_cc hn hM hcc
  rwa [bs_or] at h

end LiftingBridge

/-! ## Section 3: The grand atlas -/

/-- The bundled statement of the BBCMW (2001) atlas.  Every field is an unconditional theorem. -/
structure BBCMWQuantumPolyMethodAtlas : Prop where
  -- BBCMW Lemma 4.2: amplitudes after `t` queries have degree `≤ t` (state spaces in `Type`).
  amplitude_degree : type_of% @QueryAlgorithm.state_degLe.{0}
  -- Acceptance probabilities after `T` queries have degree `≤ 2T`.
  probability_degree : type_of% @QueryAlgorithm.prob_degLe.{0}
  -- States stay unit vectors, so probabilities lie in `[0, 1]`.
  state_unit : type_of% @QueryAlgorithm.state_norm.{0}
  -- The phase and bit-flip oracles are admissible (state spaces in `Type`).
  phase_oracle : type_of% @phaseOracle_unitary.{0}
  xor_oracle : type_of% @xorOracle_unitary.{0}
  -- `deg(f) ≤ 2 Q_E(f)` and `deg_{1/3}(f) ≤ 2 Q_2(f)`.
  exact_degree_lb : type_of% @exactDeg_le_two_mul_of_exact
  approx_degree_lb : type_of% @approxDeg_le_two_mul_of_boundedError
  -- One-sided and zero-error polynomial lower bounds.
  one_sided_lb : type_of% @oneSidedDeg_le_two_mul_of_oneSided
  zero_error_lb : type_of% @zeroError_degrees
  -- Markov's inequality at an endpoint of `[0, 1]`.
  markov : type_of% @markov_endpoint_zero
  -- The block Markov inequality.
  block_markov : type_of% @abs_sum_block_diff_le
  -- `bs(f) ≤ deg(f)²` and `bs(f) ≤ 6 deg_{1/3}(f)²`.
  bs_exact_degree : type_of% @bs_le_exactDeg_sq
  bs_approx_degree : type_of% @bs_le_six_approxDeg_sq
  -- `bs(f) ≤ 20 Q_2(f)²`.
  bs_quantum : type_of% @bs_le_twenty_mul_sq_of_q2Le
  -- Grover optimality and the exact `OR_n` bound.
  grover : type_of% @grover_lower_bound
  exact_or : type_of% @exact_or_lower_bound
  -- No quantum speedup for parity.
  parity : type_of% @parity_lower_bound
  -- Threshold and majority bounds (block-sensitivity form).
  threshold : type_of% @threshold_lower_bound
  -- `AND_m ∘ OR_k` bound (block-sensitivity form).
  and_or : type_of% @andOr_lower_bound
  -- `C(f) ≤ s(f) bs(f)`.
  cert_sens_bs : type_of% @cert_le_sens_mul_bs
  -- `D(f) ≤ C(f) bs(f)` and `D(f) ≤ bs(f)³`.
  det_cert_bs : type_of% @hasDTDepth_cert_mul_bs
  det_bs_cube : type_of% @hasDTDepth_bs_cube
  -- `D(f) ≤ bs(f) deg(f)²` and `D(f) ≤ deg(f)⁴`.
  det_bs_deg : type_of% @hasDTDepth_bs_mul_exactDeg_sq
  det_deg_four : type_of% @hasDTDepth_exactDeg_four
  -- BBCMW main theorem: `D(f) ≤ 8000 Q_2(f)⁶` and `D(f) ≤ 16 Q_E(f)⁴`.
  main_bounded_error : type_of% @hasDTDepth_of_q2Le
  main_exact : type_of% @hasDTDepth_of_qELe
  -- Deutsch–Jozsa: one exact quantum query versus `m + 1` deterministic queries.
  deutsch_jozsa : type_of% @dj_separation
  -- Bridge: `cbs(graph f) = bs(f)` and `bs(f) ≤ D(f)` from the published machinery.
  cbs_bridge : type_of% @cbs_graph_eq_bs
  bs_le_det : type_of% @bs_le_of_hasDTDepth
  -- Bridge: lifted communication upper and lower bounds.
  lifted_cc_upper : type_of% @lifted_cc_le_of_q2Le
  lifted_cc_lower : type_of% @bs_mul_log_le_lifted_cc

/-- **Grand atlas.** Every field of `BBCMWQuantumPolyMethodAtlas` holds. -/
theorem bbcmw_grand_atlas : BBCMWQuantumPolyMethodAtlas where
  amplitude_degree := @QueryAlgorithm.state_degLe.{0}
  probability_degree := @QueryAlgorithm.prob_degLe.{0}
  state_unit := @QueryAlgorithm.state_norm.{0}
  phase_oracle := @phaseOracle_unitary.{0}
  xor_oracle := @xorOracle_unitary.{0}
  exact_degree_lb := @exactDeg_le_two_mul_of_exact
  approx_degree_lb := @approxDeg_le_two_mul_of_boundedError
  one_sided_lb := @oneSidedDeg_le_two_mul_of_oneSided
  zero_error_lb := @zeroError_degrees
  markov := @markov_endpoint_zero
  block_markov := @abs_sum_block_diff_le
  bs_exact_degree := @bs_le_exactDeg_sq
  bs_approx_degree := @bs_le_six_approxDeg_sq
  bs_quantum := @bs_le_twenty_mul_sq_of_q2Le
  grover := @grover_lower_bound
  exact_or := @exact_or_lower_bound
  parity := @parity_lower_bound
  threshold := @threshold_lower_bound
  and_or := @andOr_lower_bound
  cert_sens_bs := @cert_le_sens_mul_bs
  det_cert_bs := @hasDTDepth_cert_mul_bs
  det_bs_cube := @hasDTDepth_bs_cube
  det_bs_deg := @hasDTDepth_bs_mul_exactDeg_sq
  det_deg_four := @hasDTDepth_exactDeg_four
  main_bounded_error := @hasDTDepth_of_q2Le
  main_exact := @hasDTDepth_of_qELe
  deutsch_jozsa := @dj_separation
  cbs_bridge := @cbs_graph_eq_bs
  bs_le_det := @bs_le_of_hasDTDepth
  lifted_cc_upper := @lifted_cc_le_of_q2Le
  lifted_cc_lower := @bs_mul_log_le_lifted_cc

/-- **Headline corollary (polynomial equivalence for total functions).**  For every total `f`,
`bs(f) ≤ D(f)`, `bs(f) ≤ 20 Q_2(f)²`, and `D(f) ≤ 8000 Q_2(f)⁶`; exactly, `D(f) ≤ 16 Q_E(f)⁴`. -/
theorem bbcmw_headline {n : ℕ} (f : Assignment n → Bool) :
    bs f ≤ detDepth f ∧ (∀ T, Q2Le f T → bs f ≤ 20 * T ^ 2 ∧ detDepth f ≤ 8000 * T ^ 6) ∧
      (∀ T, QELe f T → detDepth f ≤ 16 * T ^ 4) :=
  ⟨bs_le_detDepth f, fun _ h => ⟨bs_le_twenty_mul_sq_of_q2Le h, detDepth_le_of_q2Le h⟩,
    fun _ h => detDepth_le_of_qELe h⟩

end PNP.QuantumPolyMethodBBCMW01Atlas
