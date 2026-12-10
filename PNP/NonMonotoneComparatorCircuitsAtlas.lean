/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GR20ComparatorCircuitLowerBoundsCore
import PNP.GR20NechiporukLowerBoundsAndModelsCore
import PNP.BoundedArithmeticVCCAndOracleSepCore
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Non-Monotone Comparator Circuit Lower Bounds (`Gál–Robere '20`) Atlas

Capstone synthesis unifying the non-monotone comparator circuit lower bounds, verified errata
repairs, and model-separation theory of Anna Gál and Robert Robere, *Lower Bounds for
(Non-Monotone) Comparator Circuits* (*ITCS 2020*, LIPIcs Vol. 151, pp. 58:1–58:13,
`doi:10.4230/LIPIcs.ITCS.2020.58`), together with live bridges to:
- `PNP.ComparatorCircuitValueRobustnessCore` (`CompCircuit`, Hamming-weight conservation,
  no-cloning, universal comparator circuits, `AC⁰(CCV) = CC`, `L ⊆ NL ⊆ CC ⊆ P`, and explicit
  open frontier guards `OpenNL_eq_CC`, `OpenCC_subset_NC`, `OpenCC_eq_P`),
- `PNP.DeMorganGeneralizedKhrapchenkoCore` and `PNP.Hastad98FormulaShrinkCore` (`DMFormula`,
  Khrapchenko quadratic lower bound on `Parity_n`, and shrinkage exponent contrast),
- `PNP.BoundedArithmeticVCCAndOracleSepCore` (`VCC*` and `Cook–Filmus–Lê '14` relativized
  `CC`/`NC` oracle separations, `doi:10.1145/2635822`),
- `PNP.NaturalProofsBarrier`, `PNP.AlgebrizationBarrier`, `PNP.PichVTC0AndVNC1Unprovability`,
  and `PNP.GrandBarrierSynthesis`.

## Verified Errata Incorporated

1. **`[GR20-E1]` (Proposition 4, Case 2):** In the published proof of Proposition 4, Case 2
   eliminates a useless gate `g = (i, j)` that always swaps `(0, 1) ↦ (1, 0)` by deleting the next
   opposite-orientation gate `h = (j, i)` as redundant and omits output-wire redirection. That step
   corrupts `x₀ ∧ x₁` to `x₀`, and omitting output-wire redirection corrupts `x₀ ∧ x₁` to `false`
   (`gr20E1_naive_corrupts_witness`, `gr20E1_missing_outWire_witness`). Both defects are repaired
   by conjugating the entire suffix by `Equiv.swap i j` and redirecting `outWire ↦ Equiv.swap i j
   outWire` (`repairedCase2Elim_sound`, `proposition4_remove_useless_gates`).
2. **`[GR20-E2]` (Lemma 6 & Non-Constant Wire Retention):** Counting circuits with `≤ C(w, 2)`
   useful gates requires an explicit no-op padding slot (`PaddedGateSlot w := Option (DistinctPair
   w)`, cardinality `w * (w - 1) + 1`) rather than omitting short circuits, and per-block
   elimination must retain all non-constant wires mentioning block `S` (even unconnected ones) so
   every restricted circuit shares the fixed wire-labeling `I_S` (`lemma6_fixed_labeling_count`,
   `retain_nonconst_wires_projection`).

## Main Sections

1. **Bridge 1 — Structural Theory, Errata Repairs, & Gate Bounds (`gr20_structural_and_errata_bridge`):**
   Exact bidirectional `CompCircuit ↔ SeqCompCircuit` equivalence, backward dependency cone
   pruning, Repaired Proposition 4 (`[GR20-E1]`), constant-wire isolation, Theorem 2
   (`≤ w * (w - 1) / 2` useful gates) + Bubblesort sharpness, Repaired Lemma 6 (`[GR20-E2]`),
   Remark 7 + Shannon hard-function existence, and Remark 8 gate-overlap witness.
2. **Bridge 2 — Generalized Nechiporuk Method, `ED_n`, & `ISA_k` (`gr20_nechiporuk_ed_isa_lower_bounds_bridge`):**
   Per-block wire-elimination bound, general Nechiporuk pure-`ℕ` bounds on `SeqCompCircuit` and
   live `CompCircuit`, Theorem 1 (`Ω((n / log n)^{3/2})` wire and gate lower bounds for Element
   Distinctness on both `SeqCompCircuit` and live `CompCircuit`), and `ISA_k` `Ω((n / log n)^{3/2})`
   wire and gate lower bounds.
3. **Bridge 3 — Models, `Parity_n`, Monotone Impossibility, & `CC`/`VCC*`:**
   (`gr20_models_parity_monotone_and_cc_bridge`): `DMFormula` simulation, unconditional `O(n)` vs.
   `Ω(n²)` `Parity_n` comparator-vs-formula separation, `DetBP` linear-size simulation, monotone
   vs. non-monotone impossibility (`Parity_n`, `ED`), §5 restriction resistance, live `CC`
   robustness (`L ⊆ NL ⊆ CC ⊆ P`, `AC⁰(CCV) = CC`, no-cloning), and `VCC*` + `Cook–Filmus–Lê '14`
   relativized `CC`/`NC` oracle separations.
4. **Bridge 4 — Complexity & Proof-Theoretic Barriers (`gr20_barriers_bridge`):**
   Peano-free bridge to Razborov–Rudich natural proofs, Aaronson–Wigderson algebrization,
   `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`'s choice-free core.
5. **Kernel-Verified `decide` Witness Atlas (`gr20_decide_witness_atlas`):**
   Packages all six finite `decide` witnesses covering `[GR20-E1]` counterexamples & repair,
   Bubblesort sharpness, `Parity_3`, and `ED_{3, 2}`.
6. **Peano-Conditional Capstone (`grand_non_monotone_comparator_circuits_peano_synthesis`):**
   Strictly isolates `[FFL.Entailment.Consistent Peano]` to this final synthesis uniting Bridges
   1–4 and the witness atlas with `GrandBarrierSynthesis` and `NaturalProofsBarrier`.

## Scope & Modeling Notes

- Bridges 1–4 and `gr20_decide_witness_atlas` are completely `Peano`-free;
  `FFL.Entailment.Consistent Peano` appears strictly in
  `grand_non_monotone_comparator_circuits_peano_synthesis`.
- All open uniform complexity questions (`OpenNL_eq_CC`, `OpenCC_subset_NC`, `OpenCC_eq_P`)
  remain explicitly open and are never assumed or claimed resolved.
-/

set_option autoImplicit false

namespace PNP.NonMonotoneComparatorCircuitsAtlas

open PNP.OracleCircuit (Word)
open PNP.AKS83ComparatorAndHalverCore (CompNet)
open PNP.VLVNLSecondOrder (InL InNL InNC2)
open PNP.SecondOrderBoundedArith (InBM_P V0CalcProof VTC0Proof VNC1Proof V1Proof phpSigmaB0Form)
open PNP.ComparatorCircuitValueRobustnessCore (CompCircuit wireWeight hammingDist
  compNet_no_cloning ccvWord InCCCircuit InAC0CCV InCC
  OpenNL_eq_CC OpenCC_subset_NC OpenCC_eq_P
  cc_robustness_and_containment_synthesis)
open PNP.GR20ComparatorCircuitLowerBoundsCore (WireLabel CompGate SeqCompCircuit finToWord
  exists_connected_equiv_circuit compCircuitToSeq compCircuitToSeq_gateCount
  compCircuitToSeq_eval IsUsefulGateAt
  gr20E1Counterexample gr20E1NaiveBroken gr20E1OutWireCounterexample gr20E1OutWireNaiveBroken
  gr20E1RepairedOnce gr20E1RepairedFinal
  gr20E1_naive_corrupts_witness gr20E1_missing_outWire_witness gr20E1_repaired_sound_witness
  proposition4_remove_useless_gates allGatesUseful_no_const_wire
  theorem2_useful_gates_le_choose bubblesortGates bubblesortGates_length bubblesortCircuit
  bubblesortCircuit_allUseful bubblesortCircuit_sorts bubblesort_four_sharpness_witness
  computableWithLabeling computableWithGates lemma6_fixed_labeling_count
  retain_nonconst_wires_projection remark7_gate_count_bound
  exists_hard_function_comparator_gates remark8OverlapCircuit remark8_gate_overlap_witness)
open PNP.GR20NechiporukLowerBoundsAndModelsCore (subfunc subfuncCount blockWireCount
  nechiporuk_block_bound nechiporuk_comparator_lb_nat compCircuit_nechiporuk_lb_nat
  elemDistinct theorem1_elemDistinct_lb_nat theorem1_elemDistinct_real_lb
  theorem1_compCircuit_real_lb elemDistinct_small_witness
  isaLen isaFn isa_comparator_lb
  dmTotalLeaves dmFormulaToCompCircuit dmFormulaToCompCircuit_spec
  parityFn parityCompCircuit parity_three_witness parity_khrapchenko_lb
  parity_formula_vs_comparator_separation DetBP
  monotone_cannot_compute_parity monotone_cannot_compute_elemDistinct
  parity_restriction_wire_resistance)
open PNP.Hastad98FormulaShrinkCore (DMFormula minLeafSize)
open PNP.BoundedArithmeticVCCAndOracleSepCore (RelPtrCircuit relCompPointerEval pointerChase
  pointerChaseBit LinearCompOracleStep dualQueryOrParallelCircuit dualQueryOr
  evalLinearCompOracleNet oneHotVec VCCStarProof vcc_pich_vl_vnl_vnc2_positioning_synthesis)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open PNP.NaturalProofsBarrier (TruthTableProperty PRFEnsemble PRFSecure ConstructiveProperty
  LargeDensity UsefulAgainstBitSize isFirstHardProp uniformHits
  razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large
  pa_cannot_prove_no_contradiction_trigger)
open PNP.AlgebrizationBarrier (three_barriers_p_vs_np_synthesis)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  unconditional_proved_separations_and_conservativity_panorama)

/-! ## Bridge 1: Structural Comparator Circuit Theory, Errata Repairs, & Gate Bounds -/

/-- **Bridge 1 (`gr20_structural_and_errata_bridge`, Peano-free):**
Unites the exact bidirectional `CompCircuit ↔ SeqCompCircuit` equivalence, backward dependency
cone pruning, Repaired Proposition 4 (`[GR20-E1]`), constant-wire isolation, Theorem 2
(`≤ w * (w - 1) / 2` useful gates) + Bubblesort sharpness, Repaired Lemma 6 (`[GR20-E2]`) +
unconnected non-constant wire retention, Remark 7 + Shannon hard-function existence, and Remark 8
gate overlap. -/
theorem gr20_structural_and_errata_bridge :
    -- (1) Exact bidirectional `CompCircuit ↔ SeqCompCircuit` equivalence & cone pruning
    ((∀ (C : CompCircuit) (hW : C.WellFormed),
        (compCircuitToSeq C hW).gateCount = C.gateCount ∧
        ∀ x : Fin C.varCount → Bool, (compCircuitToSeq C hW).eval x = C.eval (finToWord x)) ∧
     (∀ {n w : Nat} (C : SeqCompCircuit n w),
        C.toCompCircuit.WellFormed ∧ C.toCompCircuit.varCount = n ∧ C.toCompCircuit.numWires = w ∧
        C.toCompCircuit.gateCount ≤ C.gateCount ∧
        ∀ x : Fin n → Bool, C.toCompCircuit.eval (finToWord x) = C.eval x) ∧
     (∀ {n w : Nat} (C : SeqCompCircuit n w),
        ∃ (w' : Nat) (C' : SeqCompCircuit n w'),
          w' ≤ C'.gateCount + 1 ∧ C'.gateCount ≤ C.gateCount ∧
          ∀ x : Fin n → Bool, C'.eval x = C.eval x)) ∧
    -- (2) `[GR20-E1]` Repaired Proposition 4 & constant-wire isolation
    ((∀ {n w : Nat} (C : SeqCompCircuit n w),
        ∃ C' : SeqCompCircuit n w,
          C'.inits = C.inits ∧ C'.gateCount ≤ C.gateCount ∧
          C'.AllGatesUseful ∧ ∀ x : Fin n → Bool, C'.eval x = C.eval x) ∧
     (∀ {n w : Nat} (C : SeqCompCircuit n w), C.AllGatesUseful →
        ∀ (t : Nat) (ht : t < C.gates.length),
          (C.inits (C.gates[t]'ht).andWire).isConst = false ∧
          (C.inits (C.gates[t]'ht).orWire).isConst = false)) ∧
    -- (3) Theorem 2 (`≤ C(w, 2)` useful gates) & Bubblesort sharpness
    ((∀ {n w : Nat} (C : SeqCompCircuit n w), C.AllGatesUseful →
        2 * C.gateCount ≤ w * (w - 1) ∧ C.gateCount ≤ w * (w - 1) / 2) ∧
     (∀ (w : Nat) (hw : 0 < w),
        (bubblesortGates w).length = w * (w - 1) / 2 ∧
        (bubblesortCircuit w hw).AllGatesUseful ∧
        ∀ x : Fin w → Bool, Monotone ((bubblesortCircuit w hw).evalVec x))) ∧
    -- (4) `[GR20-E2]` Repaired Lemma 6, Wire Retention, Remark 7, Shannon, & Remark 8 overlap
    ((∀ {n w : Nat}, 1 ≤ w → ∀ (I : Fin w → WireLabel n),
        (computableWithLabeling I).card ≤ w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2) ∧
        (computableWithLabeling I).card ≤ w ^ (w ^ 2)) ∧
     (∀ {n w : Nat} (C : SeqCompCircuit n w), C.AllGatesUseful →
        ∀ (S : Finset (Fin w)), (∀ k : Fin w, k ∉ S → (C.inits k).isConst = true) →
        C.outWire ∈ S →
        let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
        ∃ C' : SeqCompCircuit n S.card,
          C'.inits = (fun r => C.inits (e r).1) ∧ C'.gateCount ≤ C.gateCount ∧
          ∀ x : Fin n → Bool, C'.eval x = C.eval x) ∧
     (∀ (n s : Nat),
        (computableWithGates n s).card ≤ (2 * (n + 1)) ^ (s + 1) * (s + 1) ^ (2 * s) ∧
        (1 ≤ s → (computableWithGates n s).card ≤ (2 * (n + 1) * (s + 1)) ^ (2 * s))) ∧
     (∀ (n s : Nat), 1 ≤ s → (2 * (n + 1) * (s + 1)) ^ (2 * s) < 2 ^ (2 ^ n) →
        ∃ f : (Fin n → Bool) → Bool, ∀ (w : Nat) (C : SeqCompCircuit n w),
          (∀ x, C.eval x = f x) → s < C.gateCount) ∧
     (∀ (k : Nat) (hk : 2 ≤ k),
        let C := remark8OverlapCircuit k (by omega)
        let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter fun i => i.1 < k
        let S₁ : Finset (Fin (2 * k)) := Finset.univ.filter fun i => k ≤ i.1
        Disjoint S₀ S₁ ∧ C.gateCount = k + k * (k - 1) / 2 ∧
        ∀ (r : Nat) (_hr : r < k * (k - 1) / 2),
          let t := k + r
          have ht : t < C.gates.length := by
            have hgc := (remark8_gate_overlap_witness k hk).2.1
            dsimp only [C, SeqCompCircuit.gateCount] at hgc ⊢; omega
          IsUsefulGateAt (C.restrict S₀ (fun _ => false)) t ht ∧
          IsUsefulGateAt (C.restrict S₁ (fun _ => false)) t ht)) :=
  ⟨⟨fun C hW => ⟨compCircuitToSeq_gateCount C hW, compCircuitToSeq_eval C hW⟩,
    fun C => C.toCompCircuit_spec,
    fun C => exists_connected_equiv_circuit C⟩,
   ⟨fun C => proposition4_remove_useless_gates C,
    fun C hU => (allGatesUseful_no_const_wire C hU).1⟩,
   ⟨fun C hU => theorem2_useful_gates_le_choose C hU,
    fun w hw => ⟨bubblesortGates_length w, bubblesortCircuit_allUseful w hw,
      bubblesortCircuit_sorts w hw⟩⟩,
   ⟨fun hw I => ⟨(lemma6_fixed_labeling_count hw I).1, (lemma6_fixed_labeling_count hw I).2.2⟩,
    fun C hU S hS hout => retain_nonconst_wires_projection C hU S hS hout,
    remark7_gate_count_bound,
    exists_hard_function_comparator_gates,
    remark8_gate_overlap_witness⟩⟩

/-! ## Bridge 2: Generalized Nechiporuk Method, `ED_n` (Theorem 1), & `ISA_k` -/

/-- **Bridge 2 (`gr20_nechiporuk_ed_isa_lower_bounds_bridge`, Peano-free):**
Unites the per-block wire-elimination bound, the general pure-`ℕ` Nechiporuk method on both
`SeqCompCircuit` and live `CompCircuit`, **Theorem 1** (`Ω((n / log n)^{3/2})` wire and gate
lower bounds for Element Distinctness `ED_{2^r, 2r}` on both `SeqCompCircuit` and live
`CompCircuit`), and the matching `Ω((n / log n)^{3/2})` wire and gate lower bounds for `ISA_k`. -/
theorem gr20_nechiporuk_ed_isa_lower_bounds_bridge :
    -- (1) Per-block wire elimination & general Nechiporuk bounds (`SeqCompCircuit` & `CompCircuit`)
    ((∀ {n w : Nat} {f : (Fin n → Bool) → Bool} (C : SeqCompCircuit n w),
        (∀ x, C.eval x = f x) → ∀ (S : Finset (Fin n)),
        let wi := blockWireCount C S
        (wi = 0 → subfuncCount f S ≤ 2) ∧
        (1 ≤ wi →
          subfuncCount f S ≤ 2 + wi * (wi * (wi - 1) + 1) ^ (wi * (wi - 1) / 2) ∧
          subfuncCount f S ≤ 2 + wi ^ (wi ^ 2))) ∧
     (∀ {n w m E : Nat} {f : (Fin n → Bool) → Bool}
        (S : Fin m → Finset (Fin n)), (Pairwise fun i j => Disjoint (S i) (S j)) →
        2 ≤ E → E ≤ n → (∀ i : Fin m, 2 ^ (E + 1) ≤ subfuncCount f (S i)) →
        ∀ (C : SeqCompCircuit n w), (∀ x, C.eval x = f x) →
          m ^ 2 * E ≤ Nat.clog 2 n * w ^ 2 ∧
          m ^ 2 * E ≤ Nat.clog 2 n * (C.gateCount + 1) ^ 2) ∧
     (∀ {n m E : Nat} {f : (Fin n → Bool) → Bool}
        (S : Fin m → Finset (Fin n)), (Pairwise fun i j => Disjoint (S i) (S j)) →
        2 ≤ E → E ≤ n → (∀ i : Fin m, 2 ^ (E + 1) ≤ subfuncCount f (S i)) →
        ∀ (C : CompCircuit), C.WellFormed → C.varCount = n →
          (∀ x : Fin n → Bool, C.eval (finToWord x) = f x) →
          m ^ 2 * E ≤ Nat.clog 2 n * C.numWires ^ 2 ∧
          m ^ 2 * E ≤ Nat.clog 2 n * (C.gateCount + 1) ^ 2)) ∧
    -- (2) Theorem 1 (`ED_{2^r, 2r}`): `ℕ` bound, real `Ω((n / log n)^{3/2})`, & live `CompCircuit`
    ((∀ {r w : Nat}, 2 ≤ r → ∀ (C : SeqCompCircuit (2 ^ r * (2 * r)) w),
        (∀ x, C.eval x = elemDistinct (2 ^ r) (2 * r) x) →
        let n := 2 ^ r * (2 * r)
        n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * w ^ 2 ∧
        n ^ 3 ≤ 16 * (Nat.clog 2 n) ^ 3 * (C.gateCount + 1) ^ 2 ∧
        (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (w : ℝ) ∧
        (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ)) ∧
     (∀ {r : Nat}, 2 ≤ r → ∀ (C : CompCircuit), C.WellFormed → C.varCount = 2 ^ r * (2 * r) →
        (∀ x : Fin (2 ^ r * (2 * r)) → Bool,
          C.eval (finToWord x) = elemDistinct (2 ^ r) (2 * r) x) →
        let n := 2 ^ r * (2 * r)
        (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (C.numWires : ℝ) ∧
        (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ))) ∧
    -- (3) Indirect Storage Access `ISA_k` (`k ≥ 4`): `ℕ` & real `Ω((n / log n)^{3/2})` bounds
    (∀ {k w : Nat}, 4 ≤ k → ∀ (C : SeqCompCircuit (isaLen k) w),
        (∀ x, C.eval x = isaFn k x) →
        let n := isaLen k
        n ^ 3 ≤ 144 * (Nat.clog 2 n) ^ 3 * w ^ 2 ∧
        n ^ 3 ≤ 144 * (Nat.clog 2 n) ^ 3 * (C.gateCount + 1) ^ 2 ∧
        (1 / (63 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (w : ℝ) ∧
        (1 / (63 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ)) :=
  ⟨⟨fun C hCf S => nechiporuk_block_bound C hCf S,
    fun S hdisj hE2 hEn hsub C hCf => nechiporuk_comparator_lb_nat S hdisj hE2 hEn hsub C hCf,
    fun S hdisj hE2 hEn hsub C hW hvar hCf =>
      compCircuit_nechiporuk_lb_nat S hdisj hE2 hEn hsub C hW hvar hCf⟩,
   ⟨fun hr C hCf =>
      let hnat := theorem1_elemDistinct_lb_nat hr C hCf
      let hreal := theorem1_elemDistinct_real_lb hr C hCf
      ⟨hnat.1, hnat.2, hreal.1, hreal.2⟩,
    fun hr C hW hvar hCf => theorem1_compCircuit_real_lb hr C hW hvar hCf⟩,
   fun hk C hCf => isa_comparator_lb hk C hCf⟩

/-! ## Bridge 3: Models, `Parity_n` Separation, Monotone Impossibility, & `CC` / `VCC*` -/

/-- **Bridge 3 (`gr20_models_parity_monotone_and_cc_bridge`, Peano-free):**
Unites De Morgan formula simulation, the unconditional `O(n)` vs. `Ω(n²)` `Parity_n` separation
against `DeMorganGeneralizedKhrapchenkoCore`, acyclic `DetBP` linear-size simulation, monotone
impossibility (`Parity_n`, `ED`), §5 restriction resistance, live `ComparatorCircuitValueRobustnessCore`
(`L ⊆ NL ⊆ CC ⊆ P`, `AC⁰(CCV) = CC`, Hamming-weight conservation), and `BoundedArithmeticVCCAndOracleSepCore`
(`Cook–Filmus–Lê '14` relativized `CC`/`NC` oracle separations). -/
theorem gr20_models_parity_monotone_and_cc_bridge :
    -- (1) De Morgan formula & acyclic `DetBP` linear-size simulations
    ((∀ {n : Nat} (φ : DMFormula n),
        (dmFormulaToCompCircuit φ).gateCount = dmTotalLeaves φ - 1 ∧
        ∀ x : Fin n → Bool, (dmFormulaToCompCircuit φ).eval x = φ.eval x) ∧
     (∀ {n S : Nat} (B : DetBP n S),
        B.toCompCircuit.gateCount = 4 * (S - 2) ∧
        ∀ x : Fin n → Bool, B.toCompCircuit.eval x = B.eval x)) ∧
    -- (2) Unconditional `O(n)` vs. `Ω(n²)` `Parity_n` comparator-vs-formula separation
    (∀ {n : Nat}, 1 ≤ n →
      (∃ C : CompCircuit,
        C.WellFormed ∧ C.varCount = n ∧ C.numWires = 2 * n ∧ C.gateCount ≤ 4 * (n - 1) ∧
        ∀ x : Fin n → Bool, C.eval (finToWord x) = parityFn n x) ∧
      n ^ 2 ≤ minLeafSize (parityFn n)) ∧
    -- (3) Monotone vs. non-monotone impossibility & §5 restriction resistance
    ((∀ {n w : Nat}, 2 ≤ n → ∀ (C : SeqCompCircuit n w), C.IsMonotone →
        ¬ (∀ x : Fin n → Bool, C.eval x = parityFn n x)) ∧
     (∀ {m k w : Nat}, 2 ≤ m → 1 ≤ k → m ≤ 2 ^ k →
        ∀ (C : SeqCompCircuit (m * k) w), C.IsMonotone →
          ¬ (∀ x : Fin (m * k) → Bool, C.eval x = elemDistinct m k x)) ∧
     (∀ {n w : Nat} (S : Finset (Fin n)) (α : Fin n → Bool) (C : SeqCompCircuit n w),
        (∀ y : Fin n → Bool, C.eval y = subfunc (parityFn n) S α y) →
        S.card ≤ blockWireCount C S)) ∧
    -- (4) Live `ComparatorCircuitValueRobustnessCore` (`L ⊆ NL ⊆ CC ⊆ P`, `AC⁰(CCV) = CC`, no-cloning)
    ((∀ (n : Nat) (N : CompNet n) (v : Fin n → Bool),
        wireWeight (CompNet.eval N v) = wireWeight v) ∧
     (∀ {n : Nat} (N : CompNet n) (u v : Fin n → Bool),
        wireWeight u = wireWeight v → hammingDist u v ≤ 2 →
        ∀ a b : Fin n, a ≠ b →
          ¬ ((CompNet.eval N u a = false ∧ CompNet.eval N v a = true) ∧
             (CompNet.eval N u b = false ∧ CompNet.eval N v b = true))) ∧
     InCCCircuit ccvWord ∧
     (∀ L : Word → Bool, InAC0CCV L ↔ InCC L) ∧
     (∀ L : Word → Bool, InL L → InCC L) ∧
     (∀ L : Word → Bool, InNL L → InCC L) ∧
     (∀ L : Word → Bool, InCC L → InBM_P L)) ∧
    -- (5) Live `VCC*` soundness & `Cook–Filmus–Lê '14` relativized `CC`/`NC` oracle separations
    ((∀ {L Γ Δ}, VCCStarProof L Γ Δ →
        ∀ ρ σ, PNP.SecondOrderBoundedArith.satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ (M : Nat) (hM : 2 ≤ M) (steps d : Nat) (_hd : d < steps) (C : RelPtrCircuit M),
        C.DepthBounded d → C.gates.length < M →
        ∃ A : Nat → Fin M → Fin M,
          (∀ x : Fin M, relCompPointerEval (by omega) A steps x =
            decide (x = pointerChase (by omega) A steps)) ∧
          C.eval (by omega) A ≠ pointerChaseBit (by omega) A steps) ∧
     (∀ (W : Nat) (net : List (LinearCompOracleStep W)) (x out : Fin W),
        ((dualQueryOrParallelCircuit W).depth = 2 ∧
         ∀ B : Bool × Fin W → Bool, (dualQueryOrParallelCircuit W).eval B x = dualQueryOr B x) ∧
        ∃ B : Bool × Fin W → Bool,
          evalLinearCompOracleNet B net (oneHotVec x) out ≠ dualQueryOr B x)) :=
  ⟨⟨dmFormulaToCompCircuit_spec,
    fun B => ⟨B.toCompCircuit_gateCount, B.toCompCircuit_eval⟩⟩,
   parity_formula_vs_comparator_separation,
   ⟨monotone_cannot_compute_parity, monotone_cannot_compute_elemDistinct,
    parity_restriction_wire_resistance⟩,
   ⟨cc_robustness_and_containment_synthesis.1,
    compNet_no_cloning,
    cc_robustness_and_containment_synthesis.2.1,
    cc_robustness_and_containment_synthesis.2.2.2.1,
    cc_robustness_and_containment_synthesis.2.2.2.2.1,
    cc_robustness_and_containment_synthesis.2.2.2.2.2.1,
    cc_robustness_and_containment_synthesis.2.2.2.2.2.2⟩,
   ⟨vcc_pich_vl_vnl_vnc2_positioning_synthesis.1.2.2.1,
    vcc_pich_vl_vnl_vnc2_positioning_synthesis.2.1⟩⟩

/-! ## Bridge 4: Complexity & Proof-Theoretic Barriers (Peano-Free) -/

/-- **Bridge 4 (`gr20_barriers_bridge`, Peano-free):**
Positions Gál–Robere's unconditional `Ω((n / log n)^{3/2})` non-monotone comparator lower bounds
against the repository's live barrier infrastructure: Razborov–Rudich natural proofs & anti-large
evasion, Aaronson–Wigderson algebrization (`three_barriers_p_vs_np_synthesis`), `Pich '15`
bounded-arithmetic witnessing contrast (`vcc_pich_vl_vnl_vnc2_positioning_synthesis.2.2.2`), and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem gr20_barriers_bridge :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ LargeDensity (isFirstHardProp S) invDenom)) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
     Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (OpenNL_eq_CC = (∀ L : Word → Bool, InCC L → InNL L) ∧
     OpenCC_subset_NC = (∀ L : Word → Bool, InCC L → InNC2 L) ∧
     OpenCC_eq_P = (∀ L : Word → Bool, InBM_P L → InCC L)) :=
  ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   firstHardTable_useful_yet_anti_large,
   ⟨three_barriers_p_vs_np_synthesis.2.2.2.2.1, three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩,
   vcc_pich_vl_vnl_vnc2_positioning_synthesis.2.2.2.1,
   unconditional_constructive_separations_choice_free.2.1,
   ⟨rfl, rfl, rfl⟩⟩

/-! ## Section 5: Kernel-Verified `decide` Witness Atlas -/

/-- **Kernel-Verified `decide` Witness Atlas (`gr20_decide_witness_atlas`, Peano-free):**
Conjunction of all six kernel-verified finite `decide` witnesses:
1. `[GR20-E1]` Part 1: published Proposition 4 Case 2 corrupts `x₀ ∧ x₁` to `x₀`;
2. `[GR20-E1]` Part 2: omitting output-wire redirection corrupts `x₀ ∧ x₁` to `false`;
3. `[GR20-E1]` Repair: `repairedCase2Elim` preserves semantics and reaches an all-useful 1-gate circuit;
4. Bubblesort sharpness on `4` wires (`6 = 4 * 3 / 2` all-useful gates);
5. `Parity_3` (`6` wires, `8` gates, exact on all `8` inputs);
6. `ED_{3, 2}` distinct vs. colliding finite witness. -/
theorem gr20_decide_witness_atlas :
    ((∀ x : Fin 2 → Bool, gr20E1Counterexample.eval x = (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)) ∧
     (∀ x : Fin 2 → Bool, gr20E1NaiveBroken.eval x = x ⟨0, by decide⟩) ∧
     (let xBad : Fin 2 → Bool := fun i => decide (i.1 = 0)
      gr20E1Counterexample.eval xBad = false ∧ gr20E1NaiveBroken.eval xBad = true)) ∧
    ((∀ x : Fin 2 → Bool, gr20E1OutWireCounterexample.eval x = (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)) ∧
     (∀ x : Fin 2 → Bool, gr20E1OutWireNaiveBroken.eval x = false) ∧
     (let xBad : Fin 2 → Bool := fun _ => true
      gr20E1OutWireCounterexample.eval xBad = true ∧ gr20E1OutWireNaiveBroken.eval xBad = false)) ∧
    ((∀ x : Fin 2 → Bool, gr20E1RepairedOnce.eval x = gr20E1Counterexample.eval x) ∧
     (∀ x : Fin 2 → Bool, gr20E1RepairedFinal.eval x = gr20E1Counterexample.eval x) ∧
     gr20E1RepairedFinal.gateCount = 1 ∧ gr20E1RepairedFinal.AllGatesUseful) ∧
    ((bubblesortCircuit 4 (by decide)).gateCount = 6 ∧
     (bubblesortCircuit 4 (by decide)).AllGatesUseful) ∧
    ((parityCompCircuit 3 (by decide)).gateCount = 8 ∧
     ∀ a b c : Bool,
       (parityCompCircuit 3 (by decide)).eval
         (fun i => if i.1 = 0 then a else if i.1 = 1 then b else c) = xor (xor a b) c) ∧
    (elemDistinct 3 2 (fun i => if i.1 = 2 ∨ i.1 = 5 then true else false) = true ∧
     elemDistinct 3 2 (fun i => if i.1 = 2 then true else false) = false) :=
  ⟨gr20E1_naive_corrupts_witness,
   gr20E1_missing_outWire_witness,
   gr20E1_repaired_sound_witness,
   bubblesort_four_sharpness_witness,
   parity_three_witness,
   elemDistinct_small_witness⟩

/-! ## Section 6: Peano-Conditional Grand Synthesis Capstone -/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Grand Non-Monotone Comparator Circuits Peano-Conditional Capstone
(`grand_non_monotone_comparator_circuits_peano_synthesis`):**
Strictly isolates `[FFL.Entailment.Consistent Peano]` to this final synthesis uniting Gál–Robere's
Theorem 1 (`Ω((n / log n)^{3/2})` on live `CompCircuit`), `ISA_k` (`Ω((n / log n)^{3/2})`), the
`O(n)` vs. `Ω(n²)` `Parity_n` separation, Repaired Proposition 4 (`[GR20-E1]`), Repaired Lemma 6
(`[GR20-E2]`), and the `CC` containment chain with `GrandBarrierSynthesis` and
`NaturalProofsBarrier`'s Gödelian unprovability theorem. -/
theorem grand_non_monotone_comparator_circuits_peano_synthesis [Entailment.Consistent Peano] :
    -- (1) Gál–Robere '20 Theorem 1 on live `CompCircuit` & `ISA_k` `Ω((n / log n)^{3/2})`
    ((∀ {r : Nat}, 2 ≤ r → ∀ (C : CompCircuit), C.WellFormed → C.varCount = 2 ^ r * (2 * r) →
        (∀ x : Fin (2 ^ r * (2 * r)) → Bool,
          C.eval (finToWord x) = elemDistinct (2 ^ r) (2 * r) x) →
        let n := 2 ^ r * (2 * r)
        (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (C.numWires : ℝ) ∧
        (1 / (21 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ)) ∧
     (∀ {k w : Nat}, 4 ≤ k → ∀ (C : SeqCompCircuit (isaLen k) w),
        (∀ x, C.eval x = isaFn k x) →
        let n := isaLen k
        (1 / (63 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ (w : ℝ) ∧
        (1 / (63 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) ≤ ((C.gateCount + 1 : Nat) : ℝ))) ∧
    -- (2) `O(n)` vs. `Ω(n²)` `Parity_n` separation, Repaired Prop 4 (`[GR20-E1]`), & Repaired Lemma 6 (`[GR20-E2]`)
    ((∀ {n : Nat}, 1 ≤ n →
        (∃ C : CompCircuit,
          C.WellFormed ∧ C.varCount = n ∧ C.numWires = 2 * n ∧ C.gateCount ≤ 4 * (n - 1) ∧
          ∀ x : Fin n → Bool, C.eval (finToWord x) = parityFn n x) ∧
        n ^ 2 ≤ minLeafSize (parityFn n)) ∧
     (∀ {n w : Nat} (C : SeqCompCircuit n w),
        ∃ C' : SeqCompCircuit n w,
          C'.inits = C.inits ∧ C'.gateCount ≤ C.gateCount ∧
          C'.AllGatesUseful ∧ ∀ x : Fin n → Bool, C'.eval x = C.eval x) ∧
     (∀ {n w : Nat}, 1 ≤ w → ∀ (I : Fin w → WireLabel n),
        (computableWithLabeling I).card ≤ w * (w * (w - 1) + 1) ^ (w * (w - 1) / 2))) ∧
    -- (3) Live `L ⊆ NL ⊆ CC ⊆ P` chain & `GrandBarrierSynthesis` / Gödelian unprovability
    ((∀ L : Word → Bool, InL L → InCC L) ∧
     (∀ L : Word → Bool, InNL L → InCC L) ∧
     (∀ L : Word → Bool, InCC L → InBM_P L) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) :=
  ⟨⟨fun hr C hW hvar hCf => theorem1_compCircuit_real_lb hr C hW hvar hCf,
    fun hk C hCf => ⟨(isa_comparator_lb hk C hCf).2.2.1, (isa_comparator_lb hk C hCf).2.2.2⟩⟩,
   ⟨parity_formula_vs_comparator_separation,
    fun C => proposition4_remove_useless_gates C,
    fun hw I => (lemma6_fixed_labeling_count hw I).1⟩,
   ⟨cc_robustness_and_containment_synthesis.2.2.2.2.1,
    cc_robustness_and_containment_synthesis.2.2.2.2.2.1,
    cc_robustness_and_containment_synthesis.2.2.2.2.2.2,
    unconditional_proved_separations_and_conservativity_panorama.1.1.1,
    pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩⟩

end PNP.NonMonotoneComparatorCircuitsAtlas
