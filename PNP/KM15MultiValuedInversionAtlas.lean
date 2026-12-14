/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz92SubmodularMeasureCore
import PNP.KM15MultiValuedCircuitCore
import PNP.KM15ChainDecreaseAndConnector
import PNP.KM15PostLukasiewiczInversionTheorem

/-!
# Inversion Complexity of Multi-Valued Logic Functions: Unified Atlas

This atlas module imports no `Mathlib` modules directly and packages the complete formalization
of V. V. Kochergin and A. V. Mikhailovich, *Inversion Complexity of Functions of Multi-Valued
Logic* (published as *The minimum number of negations in circuits for systems of multi-valued
functions*, *Discrete Mathematics and Applications* 27(3):163–168, 2017,
`doi:10.1515/dma-2017-0030`; Russian original *Diskretnaya Matematika* 28(4):69–76, 2016,
`doi:10.4213/dm1394`; `arXiv:1510.05942`), anchored on `PNP.Raz92SubmodularMeasureCore`.

## Packaged Results

1. **General Bounds and Sharpness (`Lemma 1`, `Theorem 1`, `Remark`, `Lemma 2`, `Theorem 2`):**
   - Arbitrary non-monotone basis lower bound `Nat.clog (d(B) + 1) (d(F) + 1) ≤ I_B(F)` and
     upper bound `I_B(F) ≤ Nat.clog (u(B)) (d(F) + 1)`.
   - Universal `k = 2` sharpness remark on `{¬x, ¬y}` with a strict gap witness over `M_2 ∪ {¬parity_3}`.
   - Constructive `s`-connector synthesis (`Lemma 2`) over any single-gate basis `M_k ∪ {ω}`.
2. **Exact Post and Łukasiewicz Theorems (`Theorem 3`) and Markov's Boolean Theorem:**
   - Exact equalities `I_{B_P}(F) = Nat.clog 2 (d(F) + 1)` and `I_{B_L}(F) = Nat.clog k (d(F) + 1)`
     for all `k ≥ 2` and all multi-output systems `F`, together with the `k = 3` refutation of
     the printed `log_{k-1}` base erratum.
   - A. A. Markov's 1957/1963 exact Boolean inversion complexity theorem for multi-output systems,
     for `PNP.Raz92SubmodularMeasureCore.BoolDAG`, and for `PNP.Raz92SubmodularMeasureCore.parityFn`.
3. **Exact Shannon Functions (`Theorem 4`) and Post-vs-Łukasiewicz Separations:**
   - All four exact Shannon equalities for `B_P` and `B_L` (`shannonT k n = (k - 2) * n + ⌈n / k⌉ + 1`
     for single functions and `(k - 1) * n + 1` for `m ≥ 2` systems).
   - Concrete `k = 3`, `k = 4`, and general `k ≥ 3` strict separations `I_{B_L} < I_{B_P}`.
   - Kernel-checked `decide` witnesses verifying concrete chains, decreases, Shannon tables, and
     `B_2` monotonicity classification.
-/

namespace PNP.KM15MultiValuedInversionAtlas

open PNP.Raz92SubmodularMeasureCore
open PNP.KM15MultiValuedCircuitCore
open PNP.KM15ChainDecreaseAndConnector
open PNP.KM15PostLukasiewiczInversionTheorem

/-- Complete packaged theorem bundle for Kochergin–Mikhailovich (2016/2017) and Markov's
1957/1963 Boolean inversion complexity theorem. -/
structure KM15MultiValuedInversionPackage : Prop where
  -- Lemma 1: every circuit `C` computing `F` satisfies `d(F) + 1 ≤ (d(B) + 1) ^ nmCost C`.
  lemma1_circuit : ∀ {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
      (C : KValCircuit k n m B), C.Computes F →
      decrease F + 1 ≤ (basisDecrease B + 1) ^ C.nmCost
  -- Theorem 1: unconditional lower bound `Nat.clog (d(B) + 1) (d(F) + 1) ≤ I_B(F)`.
  theorem1 : ∀ {k n m : Nat} (B : NMBasis k) (F : KValSys k n m),
      Nat.clog (basisDecrease B + 1) (decrease F + 1) ≤ invComplexity B F
  -- Sharp k = 2 Remark: `{¬x, ¬y}` has decrease 2 and requires ≥ 2 non-monotone gates in any basis.
  remark_k2_universal_lb : decrease notXYPair = 2 ∧
      ∀ (B : NMBasis 2) (C : KValCircuit 2 2 2 B), C.Computes notXYPair → 2 ≤ C.nmCost
  -- Sharp k = 2 Remark strict gap witness over `M_2 ∪ {¬parity_3}`.
  remark_k2_strict_gap : ∀ (C : KValCircuit 2 2 2 basisNotParity3),
      C.Computes notXYPair →
      Nat.clog (basisDecrease basisNotParity3 + 1) (decrease notXYPair + 1) < C.nmCost
  -- Lemma 2: constructive s-connector over any single-gate basis `B = M_k ∪ {ω}`.
  lemma2_sConnector : ∀ {k n m s r : Nat} {B : NMBasis k},
      B.gates.length = 1 → (hk : 2 ≤ k) → (Fs : Fin s → KValSys k n m) →
      (∀ i : Fin s, ∃ C : KValCircuit k n m B, C.Computes (Fs i) ∧ C.nmCost ≤ r) →
      ∃ (G : KValSys k (s + n) m) (C : KValCircuit k (s + n) m B),
        IsSConnector hk Fs G ∧ C.Computes G ∧ C.nmCost ≤ r
  -- Theorem 2: unconditional upper bound `I_B(F) ≤ Nat.clog (u(B)) (d(F) + 1)`.
  theorem2 : ∀ {k n m : Nat} (B : NMBasis k) (F : KValSys k n m),
      invComplexity B F ≤ Nat.clog (basisInvPower B) (decrease F + 1)
  -- Theorem 3 (Post basis): exact `I_{B_P}(F) = Nat.clog 2 (d(F) + 1)`.
  theorem3_post : ∀ {k n m : Nat} (hk : 2 ≤ k) (F : KValSys k n m),
      invComplexity (basisPost k hk) F = Nat.clog 2 (decrease F + 1)
  -- Theorem 3 (Łukasiewicz basis, repaired `log_k` base): exact `I_{B_L}(F) = Nat.clog k (d(F) + 1)`.
  theorem3_luk : ∀ {k n m : Nat} (hk : 2 ≤ k) (F : KValSys k n m),
      invComplexity (basisLuk k hk) F = Nat.clog k (decrease F + 1)
  -- Refutation of the printed `log_{k-1}` base erratum at `k = 3`, `F = {2 - x}`.
  erratum_log_base_refutation :
      invComplexity (basisLuk 3 (by decide)) (singleSys (lukNeg 3 (by decide))) = 1 ∧
      Nat.clog (3 - 1) (decrease (singleSys (lukNeg 3 (by decide))) + 1) = 2
  -- Markov 1957/1963 Boolean inversion complexity for multi-output Boolean systems.
  markov_bool_system : ∀ {n m : Nat} (F : Fin m → BoolFn n),
      invComplexity (basisPost 2 (by decide)) (boolSysToKVal F) =
        Nat.clog 2 (decrease (boolSysToKVal F) + 1)
  -- Markov 1957 Boolean inversion complexity directly on `Raz92SubmodularMeasureCore.BoolDAG`.
  markov_boolDAG : ∀ {n : Nat} (f : BoolFn n),
      boolDAGInvComplexity f = Nat.clog 2 (decrease (singleSys (boolFnToKVal f)) + 1)
  -- Exact inversion complexity of `Raz92SubmodularMeasureCore.parityFn n`.
  markov_parityFn : ∀ n : Nat,
      boolDAGInvComplexity (parityFn n) = Nat.clog 2 (n / 2 + 1)
  -- Exact algebraic form of the Shannon decrease parameter `T(k, n)`.
  shannonT_identity : ∀ (k n : Nat), 2 ≤ k →
      shannonT k n = (k - 2) * n + (n + k - 1) / k + 1
  -- Theorem 4 (all four exact Shannon equalities for `B_P` and `B_L`).
  theorem4_post_single : ∀ (k n : Nat) (hk : 2 ≤ k),
      shannonSingle (basisPost k hk) n = Nat.clog 2 (shannonT k n)
  theorem4_luk_single : ∀ (k n : Nat) (hk : 2 ≤ k),
      shannonSingle (basisLuk k hk) n = Nat.clog k (shannonT k n)
  theorem4_post_sys : ∀ (k n m : Nat) (hk : 2 ≤ k), 2 ≤ m →
      shannonSys (basisPost k hk) n m = Nat.clog 2 ((k - 1) * n + 1)
  theorem4_luk_sys : ∀ (k n m : Nat) (hk : 2 ≤ k), 2 ≤ m →
      shannonSys (basisLuk k hk) n m = Nat.clog k ((k - 1) * n + 1)
  -- Concrete `k = 3`, `k = 4`, and general `k ≥ 3` Post-vs-Łukasiewicz separations.
  sep_k3_k4_and_general :
      (invComplexity (basisLuk 3 (by decide)) (singleSys (lukNeg 3 (by decide))) = 1 ∧
        invComplexity (basisPost 3 (by decide)) (singleSys (lukNeg 3 (by decide))) = 2) ∧
      (invComplexity (basisLuk 4 (by decide)) (singleSys (lukNeg 4 (by decide))) = 1 ∧
        invComplexity (basisPost 4 (by decide)) (singleSys (lukNeg 4 (by decide))) = 2) ∧
      (shannonSingle (basisLuk 3 (by decide)) 4 = 2 ∧
        shannonSingle (basisPost 3 (by decide)) 4 = 3) ∧
      (shannonSingle (basisLuk 4 (by decide)) 5 = 2 ∧
        shannonSingle (basisPost 4 (by decide)) 5 = 4) ∧
      (∀ (k : Nat) (hk : 3 ≤ k),
        invComplexity (basisLuk k (by omega)) (singleSys (lukNeg k (by omega))) = 1 ∧
        2 ≤ invComplexity (basisPost k (by omega)) (singleSys (lukNeg k (by omega))))

/-- Canonical witness inhabiting `KM15MultiValuedInversionPackage`. -/
theorem km15MultiValuedInversionPackage : KM15MultiValuedInversionPackage where
  lemma1_circuit := fun C hC => km15_lemma1_circuit C hC
  theorem1 := fun B F => km15_theorem1 B F
  remark_k2_universal_lb := ⟨decrease_notXYPair, km15_remark_notXYPair_lb⟩
  remark_k2_strict_gap := km15_remark_strict_gap
  lemma2_sConnector := fun hsingle hk Fs hFs => km15_lemma2_sConnector hsingle hk Fs hFs
  theorem2 := fun B F => km15_theorem2 B F
  theorem3_post := fun hk F => km15_theorem3_post hk F
  theorem3_luk := fun hk F => km15_theorem3_luk hk F
  erratum_log_base_refutation := km15_e1_log_base_refutation
  markov_bool_system := fun F => markov57_63_bool_system F
  markov_boolDAG := fun f => markov57_boolDAG f
  markov_parityFn := markov57_parityFn
  shannonT_identity := shannonT_eq
  theorem4_post_single := km15_theorem4_post_single
  theorem4_luk_single := km15_theorem4_luk_single
  theorem4_post_sys := km15_theorem4_post_sys
  theorem4_luk_sys := km15_theorem4_luk_sys
  sep_k3_k4_and_general :=
    ⟨km15_sep_k3_lukNeg, km15_sep_k4_lukNeg, km15_sep_k3_shannon_n4,
      km15_sep_k4_shannon_n5, km15_sep_general_k⟩

/-! ## Kernel-Checked `decide` Witnesses -/

/-- Kernel-checked `decide` verification of Post and Łukasiewicz negations on `E_3` and `E_4`. -/
theorem km15_witness_negations_decide :
    postNeg 3 (by decide) (fun _ => ⟨0, by decide⟩) = ⟨1, by decide⟩ ∧
    postNeg 3 (by decide) (fun _ => ⟨1, by decide⟩) = ⟨2, by decide⟩ ∧
    postNeg 3 (by decide) (fun _ => ⟨2, by decide⟩) = ⟨0, by decide⟩ ∧
    lukNeg 3 (by decide) (fun _ => ⟨0, by decide⟩) = ⟨2, by decide⟩ ∧
    lukNeg 3 (by decide) (fun _ => ⟨2, by decide⟩) = ⟨0, by decide⟩ ∧
    lukNeg 4 (by decide) (fun _ => ⟨0, by decide⟩) = ⟨3, by decide⟩ ∧
    lukNeg 4 (by decide) (fun _ => ⟨1, by decide⟩) = ⟨2, by decide⟩ := by
  decide

/-- Kernel-checked `decide` verification of the `Theorem 4` Shannon table `T(k, n)` and exact
ceil-logarithm counts across `k ∈ {2, 3, 4}` and `n ∈ {1, 2, 3, 4, 5}`. -/
theorem km15_witness_shannon_table_decide :
    shannonT 2 4 = 3 ∧ Nat.clog 2 (shannonT 2 4) = 2 ∧
    shannonT 3 1 = 3 ∧ Nat.clog 2 (shannonT 3 1) = 2 ∧ Nat.clog 3 (shannonT 3 1) = 1 ∧
    shannonT 3 4 = 7 ∧ Nat.clog 2 (shannonT 3 4) = 3 ∧ Nat.clog 3 (shannonT 3 4) = 2 ∧
    shannonT 4 1 = 4 ∧ Nat.clog 2 (shannonT 4 1) = 2 ∧ Nat.clog 4 (shannonT 4 1) = 1 ∧
    shannonT 4 5 = 13 ∧ Nat.clog 2 (shannonT 4 5) = 4 ∧ Nat.clog 4 (shannonT 4 5) = 2 := by
  decide

/-- Kernel-checked `decide` verification of `B_2` gate monotonicity classification on
`Raz92SubmodularMeasureCore.B2Op` (`andOp`, `orOp` monotone; `xorOp`, negation non-monotone). -/
theorem km15_witness_b2op_monotone_decide :
    b2OpIsMonotone B2Op.andOp = true ∧
    b2OpIsMonotone B2Op.orOp = true ∧
    b2OpIsMonotone B2Op.xorOp = false ∧
    b2OpIsMonotone ⟨true, true, false, false⟩ = false := by
  decide

/-- Kernel-checked `decide` verification of exact chain jumps for `notXYPair` and `notParity3`. -/
theorem km15_witness_chains_decide :
    IsStrictChain
      [(fun _ : Fin 2 => (⟨0, by decide⟩ : Fin 2)),
       (fun i : Fin 2 => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩),
       (fun _ : Fin 2 => (⟨1, by decide⟩ : Fin 2))] ∧
    decreaseOnChain notXYPair
      [(fun _ : Fin 2 => (⟨0, by decide⟩ : Fin 2)),
       (fun i : Fin 2 => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩),
       (fun _ : Fin 2 => (⟨1, by decide⟩ : Fin 2))] = 2 ∧
    decreaseOnChain (singleSys notParity3)
      [(fun _ : Fin 3 => (⟨0, by decide⟩ : Fin 2)),
       (fun i : Fin 3 => if i.val < 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩),
       (fun i : Fin 3 => if i.val < 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩),
       (fun _ : Fin 3 => (⟨1, by decide⟩ : Fin 2))] = 2 := by
  decide

/-- Kernel-checked `decide` verification of the `stepFn` threshold-zero constant `1` property
and `phiBoost` multiplexer values on `E_4`. -/
theorem km15_witness_threshold_and_boost_decide :
    stepFn 4 (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    stepFn 4 (by decide) ⟨0, by decide⟩ ⟨3, by decide⟩ = ⟨1, by decide⟩ ∧
    stepFn 4 (by decide) ⟨2, by decide⟩ ⟨1, by decide⟩ = ⟨0, by decide⟩ ∧
    stepFn 4 (by decide) ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨1, by decide⟩ ∧
    phiBoost 4 (by decide) ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    phiBoost 4 (by decide) ⟨1, by decide⟩ = ⟨3, by decide⟩ := by
  decide

end PNP.KM15MultiValuedInversionAtlas
