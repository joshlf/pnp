/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ovens23SwapModelCore
import PNP.Imbs15BitwiseModelCore
import PNP.Imbs15ConsensusAlgorithmsTheorem
import PNP.Imbs15BitwiseLowerBoundsTheorem

/-!
# Unified Consensus-Number Atlas for Atomic Bitwise Registers (Imbs 2015)

Zero-Mathlib top-level verification atlas unifying the complete mechanization of:
- Damien Imbs, *"The Synchronization Power of Atomic Bitwise Operations"*,
  *19th International Conference on Principles of Distributed Systems (OPODIS 2015)*,
  LIPIcs Vol. 46, Art. 26, pp. 26:1–26:17, `doi:10.4230/LIPIcs.OPODIS.2015.26`.

## Verified Theorem Map

1. **Wait-Free Consensus Algorithms (`Lemmas 1–3`, `Theorems 4 & 6`, `Corollaries 5 & 7`):**
   - `andOr_consensus_algorithms_suite`: Figure 2 `(2n - 1)`-bit `AND/OR` protocol over `Option V`
     (`fig2_validity`, `fig2_agreement`, `fig2_waitFree`, `fig2_solves_waitFreeConsensus`,
     `corollary5_andOr_cn_ge`, `andOr_solves_le_half_succ`).
   - `xor_consensus_algorithms_suite`: polarized Figure 3 `n`-bit protocols covering `OR/XOR`,
     `AND/OR/XOR`, and `[1, ..., 1]`-initialized `AND/XOR` (`theorem6_*`, `corollary7_*`,
     `andOrXor_solves_le_x`).
2. **Critical Configuration & Impossibility Bounds (`Lemmas 8, 9, 11, 12`):**
   - `critical_and_upper_bounds_suite`: inline Herlihy critical-configuration **Lemma 8**
     (`[Imbs15-E4]`), complete `k`-partite spanning double-star bound, **Lemma 9** (`2n - 1 ≤ x`),
     indexed-family `GF(2)` parity pigeonhole **Lemma 11** (`[Imbs15-E3]`), and repaired
     **Lemma 12** (`n ≤ x`, `[Imbs15-E2]`, `[Imbs15-P2-2]`, `[Imbs15-P2-3]`).
3. **Exact Consensus Numbers & Hierarchy Separations (`Theorems 10 & 13`, `§5.4`):**
   - `imbs15_exact_consensus_numbers` (`1 ≤ x`) and `imbs15_exact_consensus_numbers_all`
     (`x : ℕ`, `[Imbs15-E1]`): `CN(AND/OR_x) = max 1 ((x + 1) / 2)`,
     `CN(AND/OR/XOR_x) = CN(OR/XOR_x) = CN(AND/XOR_x) = max 1 x`, and `CN = 1` for pure
     `AND`, `OR`, `XOR` registers (`§5.4`).
   - `bitwise_bitWidth_strict_separation`: strict consensus-number separations between pure
     `AND`/`OR`/`XOR` (`1`), `AND/OR` (`(x + 1) / 2`), and `AND/OR/XOR` (`x`).
4. **Audit Repairs & Concrete Witnesses (`[Imbs15-E1..E4]`, `[Imbs15-P2-1..3]`):**
   - `imbs15_audit_repairs_and_witnesses` and `atlas_arithmetic_witness`: sentinel `Option V`
     counterexample (`rawSentinelCounterexample`), `x = 0` boundary, `v_i = v_xor` trace,
     indexed-family pigeonhole separation, and bit-sharing witnesses.
-/

set_option autoImplicit false

namespace PNP.Imbs15BitwiseConsensusAtlas

open PNP.Ovens23SwapModelCore
open PNP.Imbs15BitwiseModelCore
open PNP.Imbs15ConsensusAlgorithmsTheorem
open PNP.Imbs15BitwiseLowerBoundsTheorem

/-! ## Section 1: Constructive Algorithm Suites (`Theorems 4 & 6`, `Corollaries 5 & 7`) -/

/-- **Figure 2 `AND/OR` Algorithm Suite (`Lemmas 1–3`, `Theorem 4`, `Corollary 5`):**
Bundles `Option V` validity (`Lemma 1`), agreement (`Lemma 2`), `3n + 2` bounded wait-freedom
(`Lemma 3`), full wait-free consensus correctness (`Theorem 4`), and the bit-padded lower bound
on consensus number (`Corollary 5`, `x ≥ 1`, `[Imbs15-E1]`, `[Imbs15-P2-1]`). -/
theorem andOr_consensus_algorithms_suite :
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type), (fig2Algo hn V).Validity) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type), AlgoAgreement (fig2Algo hn V)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type), AlgoWaitFree (fig2Algo hn V)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type), SolvesWaitFreeConsensus (fig2Algo hn V)) ∧
    (∀ {x : ℕ}, 1 ≤ x → ∀ (V : Type) {n : ℕ},
      1 ≤ n → n ≤ max 1 ((x + 1) / 2) → BitwiseConsensusSolvable andOrAllowed x n V) ∧
    (∀ {n x : ℕ}, 1 ≤ n → 2 * n - 1 ≤ x → ∀ (V : Type),
      BitwiseConsensusSolvable andOrAllowed x n V) :=
  ⟨fun hn V => fig2_validity hn V,
   fun hn V => fig2_agreement hn V,
   fun hn V => fig2_waitFree hn V,
   fun hn V => fig2_solves_waitFreeConsensus hn V,
   fun {_x} hx V {_n} hn1 hn => corollary5_andOr_cn_ge hx V hn1 hn,
   fun hn hx V => andOr_solves_le_half_succ hn hx V⟩

/-- **Figure 3 Polarized `XOR` Algorithm Suite (`Theorem 6`, `Corollary 7`, `§5.4`):**
Bundles polarized Figure 3 (`OR/XOR` with `0`-init, `AND/OR/XOR`, and `[1, ..., 1]`-initialized
`AND/XOR`), simulation soundness (`ObjSimSpec`, `simDetAlgo_preserves_waitFreeConsensus`), and
the `n ≤ max 1 x` consensus solvability bounds (`Theorem 6`, `Corollary 7`). -/
theorem xor_consensus_algorithms_suite :
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type),
      SolvesWaitFreeConsensus (fig3PolAlgo false hn V)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type),
      SolvesWaitFreeConsensus (fig3PolAlgo false hn V) ∧
        BitwiseSystem andOrXorAllowed n (fig3PolObj false n V)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (V : Type),
      SolvesWaitFreeConsensus (fig3PolAlgo true hn V) ∧
        BitwiseSystem andXorAllowed n (fig3PolObj true n V)) ∧
    (∀ {x : ℕ}, 1 ≤ x → ∀ (V : Type) {n : ℕ},
      1 ≤ n → n ≤ max 1 x → BitwiseConsensusSolvable orXorAllowed x n V) ∧
    (∀ {x : ℕ}, 1 ≤ x → ∀ (V : Type) {n : ℕ},
      1 ≤ n → n ≤ max 1 x → BitwiseConsensusSolvable andOrXorAllowed x n V) ∧
    (∀ {x : ℕ}, 1 ≤ x → ∀ (V : Type) {n : ℕ},
      1 ≤ n → n ≤ max 1 x → BitwiseConsensusSolvable andXorAllowed x n V) ∧
    (∀ {n x : ℕ}, 1 ≤ n → n ≤ x → ∀ (V : Type),
      BitwiseConsensusSolvable andOrXorAllowed x n V) :=
  ⟨fun hn V => theorem6_orXor_consensus hn V,
   fun hn V => theorem6_andOrXor_consensus hn V,
   fun hn V => theorem6_andXor_consensus hn V,
   fun {_x} hx V {_n} hn1 hn => corollary7_orXor_cn_ge hx V hn1 hn,
   fun {_x} hx V {_n} hn1 hn => corollary7_andOrXor_cn_ge hx V hn1 hn,
   fun {_x} hx V {_n} hn1 hn => corollary7_andXor_cn_ge hx V hn1 hn,
   fun hn hx V => andOrXor_solves_le_x hn hx V⟩

/-! ## Section 2: Critical Configuration and Impossibility Suite (`Lemmas 8, 9, 11, 12`) -/

/-- **Critical Configuration & Impossibility Suite (`Lemmas 8, 9, 11, 12`):**
Combines:
1. Inline Herlihy critical-configuration **Lemma 8** (`[Imbs15-E4]`),
2. Complete `k`-partite edge bound (`≥ n - 1` unordered pairs with distinct forced values),
3. **Lemma 9** `AND/OR_x` upper bound (`max 1 ((x + 1) / 2) < n` impossible),
4. Indexed-family `GF(2)` parity pigeonhole **Lemma 11** (`[Imbs15-E3]`), and
5. Repaired **Lemma 12** general bitwise upper bound (`max 1 x < n` impossible, `[Imbs15-E2]`). -/
theorem critical_and_upper_bounds_suite :
    (∀ {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
      {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val},
      2 ≤ n → SolvesWaitFreeConsensus A → BitwiseSystem allowed x obj →
      ∀ {C : DetConfig A}, A.Reachable C → Multivalent A C →
      ∃ (E : DetConfig A) (X : Fin numObj) (_ : BitwiseView allowed x (obj X))
        (valOf : Fin n → Val),
        ReachableFrom A C E ∧ Multivalent A E ∧
        (∀ p : Fin n, Univalent A (A.step E p) (valOf p)) ∧
        (∃ p₀ p₁ : Fin n, valOf p₀ ≠ valOf p₁) ∧
        (∀ p : Fin n, ∃ op : (obj X).Op,
          A.decided (E.procState p) = none ∧
          A.nextAct p (E.procState p) = some ⟨X, op⟩ ∧
          (A.step E p).objVal X ≠ E.objVal X)) ∧
    (∀ {n : ℕ} {Val : Type} [DecidableEq Val] (valOf : Fin n → Val),
      (∃ p₀ p₁ : Fin n, valOf p₀ ≠ valOf p₁) →
      n - 1 ≤ (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        (fun e => ∀ p ∈ e, ∀ q ∈ e, p ≠ q → valOf p ≠ valOf q)).card) ∧
    (∀ {x n : ℕ} {Val : Type},
      max 1 ((x + 1) / 2) < n → (∃ v₀ v₁ : Val, v₀ ≠ v₁) →
      ¬ BitwiseConsensusSolvable andOrAllowed x n Val) ∧
    (∀ {ι S : Type} [Fintype ι] [Fintype S] [DecidableEq ι] [DecidableEq S],
      Fintype.card S < Fintype.card ι → ∀ f : ι → Finset S,
      ∃ T : Finset ι, T.Nonempty ∧ ∀ s : S, Even (T.filter (fun i => s ∈ f i)).card) ∧
    (∀ (allowed : BitOpsAllowed) {x n : ℕ} {Val : Type},
      max 1 x < n → (∃ v₀ v₁ : Val, v₀ ≠ v₁) →
      ¬ BitwiseConsensusSolvable allowed x n Val) :=
  ⟨fun {_n _numObj _x _obj _Val _allowed _A} hn hsol hsys {_C} hC hbiv =>
     lemma8_critical_configuration hn hsol hsys hC hbiv,
   fun valOf hdiff => complete_k_partite_pairs_card_ge valOf hdiff,
   fun hgt hne => lemma9_andOr_upper_bound hgt hne,
   fun hlt f => lemma11_gf2_parity_pigeonhole hlt f,
   fun allowed {_x _n _Val} hgt hne => lemma12_bitwise_upper_bound_general allowed hgt hne⟩

/-! ## Section 3: Exact Consensus Numbers and Strict Separations (`Theorems 10 & 13`, `§5.4`) -/

/-- **Main Exact Consensus-Number Theorem (`1 ≤ x`, `Theorems 10 & 13`, `§5.4`):**
For every positive bit width `1 ≤ x`:
1. `AND/OR_x` has exact wait-free consensus number `(x + 1) / 2` (**Theorem 10**);
2. `AND/OR/XOR_x` has exact wait-free consensus number `x` (**Theorem 13**);
3. `OR/XOR_x` and `AND/XOR_x` each have exact wait-free consensus number `x` (`§5.4`);
4. pure `AND_x`, `OR_x`, and `XOR_x` each have exact wait-free consensus number `1` (`§5.4`). -/
theorem imbs15_exact_consensus_numbers {x : ℕ} (hx : 1 ≤ x) :
    HasConsensusNumber andOrAllowed x ((x + 1) / 2) ∧
    HasConsensusNumber andOrXorAllowed x x ∧
    HasConsensusNumber orXorAllowed x x ∧
    HasConsensusNumber andXorAllowed x x ∧
    HasConsensusNumber (pureAllowed .and) x 1 ∧
    HasConsensusNumber (pureAllowed .or) x 1 ∧
    HasConsensusNumber (pureAllowed .xor) x 1 :=
  ⟨theorem10_andOr_consensus_number hx,
   theorem13_andOrXor_consensus_number hx,
   theorem13_orXor_consensus_number hx,
   theorem13_andXor_consensus_number hx,
   theorem_and_cn_one x,
   theorem_or_cn_one x,
   theorem_xor_cn_one x⟩

/-- **Universal Bit-Width Consensus-Number Theorem (all `x : ℕ`, `[Imbs15-E1]`):**
Extends `imbs15_exact_consensus_numbers` cleanly to every `x : ℕ` (including `x = 0`), establishing
`max 1 ((x + 1) / 2)` for `AND/OR_x`, `max 1 x` for `AND/OR/XOR_x`/`OR/XOR_x`/`AND/XOR_x`,
`1` for pure `AND`/`OR`/`XOR`, and `1` at `x = 0` for any `allowed : BitOpsAllowed`. -/
theorem imbs15_exact_consensus_numbers_all (x : ℕ) :
    HasConsensusNumber andOrAllowed x (max 1 ((x + 1) / 2)) ∧
    HasConsensusNumber andOrXorAllowed x (max 1 x) ∧
    HasConsensusNumber orXorAllowed x (max 1 x) ∧
    HasConsensusNumber andXorAllowed x (max 1 x) ∧
    (∀ kind : PureBitOpKind, HasConsensusNumber (pureAllowed kind) x 1) ∧
    (∀ allowed : BitOpsAllowed, HasConsensusNumber allowed 0 1) :=
  ⟨theorem10_andOr_consensus_number_all x,
   theorem13_andOrXor_consensus_number_all x,
   theorem13_orXor_consensus_number_all x,
   theorem13_andXor_consensus_number_all x,
   fun kind => section54_pureBitOp_consensus_number kind x,
   fun allowed => zeroBit_consensus_number_one allowed⟩

/-- **Strict Consensus-Power Separation Across Bitwise Primitives:**
1. At `x = 2`, `2`-bit `OR/XOR`, `AND/XOR`, and `AND/OR/XOR` solve `2`-process consensus whereas
   `2`-bit `AND/OR` (and pure `AND`/`OR`/`XOR`) cannot (`CN = 1 < 2`).
2. At `x = 3`, `3`-bit `AND/OR` solves `2`-process consensus whereas pure `AND`/`OR`/`XOR` cannot
   (`1 < 2`), while `3`-bit `AND/OR/XOR` solves `3`-process consensus whereas `3`-bit `AND/OR`
   cannot (`2 < 3`). -/
theorem bitwise_bitWidth_strict_separation :
    (BitwiseConsensusSolvable orXorAllowed 2 2 Bool ∧
      BitwiseConsensusSolvable andXorAllowed 2 2 Bool ∧
      BitwiseConsensusSolvable andOrXorAllowed 2 2 Bool ∧
      ¬ BitwiseConsensusSolvable andOrAllowed 2 2 Bool) ∧
    (BitwiseConsensusSolvable andOrAllowed 3 2 Bool ∧
      ¬ BitwiseConsensusSolvable (pureAllowed .and) 3 2 Bool ∧
      ¬ BitwiseConsensusSolvable (pureAllowed .or) 3 2 Bool ∧
      ¬ BitwiseConsensusSolvable (pureAllowed .xor) 3 2 Bool ∧
      BitwiseConsensusSolvable andOrXorAllowed 3 3 Bool ∧
      ¬ BitwiseConsensusSolvable andOrAllowed 3 3 Bool) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact corollary7_orXor_cn_ge (by decide) Bool (by decide) (by decide)
  · exact corollary7_andXor_cn_ge (by decide) Bool (by decide) (by decide)
  · exact corollary7_andOrXor_cn_ge (by decide) Bool (by decide) (by decide)
  · exact lemma9_andOr_upper_bound_pos (by decide) (by decide) ⟨false, true, Bool.false_ne_true⟩
  · exact corollary5_andOr_cn_ge (by decide) Bool (by decide) (by decide)
  · exact (theorem_and_cn_one 3).2 Bool (by decide) ⟨false, true, Bool.false_ne_true⟩
  · exact (theorem_or_cn_one 3).2 Bool (by decide) ⟨false, true, Bool.false_ne_true⟩
  · exact (theorem_xor_cn_one 3).2 Bool (by decide) ⟨false, true, Bool.false_ne_true⟩
  · exact corollary7_andOrXor_cn_ge (by decide) Bool (by decide) (by decide)
  · exact lemma9_andOr_upper_bound_pos (by decide) (by decide) ⟨false, true, Bool.false_ne_true⟩

/-! ## Section 4: Audit Repairs and Concrete Arithmetic Witnesses -/

/-- **Audited Errata & Boundary Suite (`[Imbs15-E1..E4]`, `[Imbs15-P2-1..3]`):**
Bundles all executable counterexamples, boundary witnesses, and simulation morphisms:
1. `[Imbs15-P2-1]` `Option V` sentinel fix (`rawSentinelCounterexample` and `ObjSimSpec` padding),
2. `[Imbs15-E1]` `x = 0` solvability guard (`negControl_e1_x_zero_andOr_solvable`),
3. `[Imbs15-E2]` `v_i = v_xor` trace witness (`negControl_e2_lemma12_vi_eq_vxor_trace`),
4. `[Imbs15-E3]` indexed-family vs deduplicated image witness
   (`negControl_e3_dedup_finset_fails_on_duplicate_subsets`), and
5. `[Imbs15-P2-2, P2-3]` non-`P_xor`-unique and `|P_xor| = 1` bit-sharing witness
   (`witness_p2_2_and_p2_3_bit_sharing`). -/
theorem imbs15_audit_repairs_and_witnesses :
    (let bot : ℕ := 0
     let in0 : ℕ := 0
     let in1_before : ℕ := bot
     let in1_after : ℕ := 99
     let p0_decision := if in0 == bot then in1_before else in0
     let p1_decision := if in0 == bot then in1_after else in0
     p0_decision ≠ p1_decision) ∧
    (BitwiseConsensusSolvable andOrAllowed 0 1 Bool ∧ (0 + 1) / 2 = 0) ∧
    (let init : Fin 2 → Bool := fun _ => false
     let p0Mask : Fin 2 → Bool := fun i => decide (i.val = 0)
     let p1Mask : Fin 2 → Bool := fun i => decide (i.val = 1)
     let p2Mask : Fin 2 → Bool := fun _ => true
     let after_p0_p2 := applyBitVec .or (applyBitVec .or init p0Mask) p2Mask
     let after_p2 := applyBitVec .or init p2Mask
     let after_p0_p1_p2 := applyBitVec .or (applyBitVec .xor (applyBitVec .or init p0Mask) p1Mask) p2Mask
     let after_p1_p2 := applyBitVec .or (applyBitVec .xor init p1Mask) p2Mask
     (after_p0_p2 0 = after_p2 0 ∧ after_p0_p2 1 = after_p2 1) ∧
     (after_p0_p1_p2 0 = after_p1_p2 0 ∧ after_p0_p1_p2 1 = after_p1_p2 1)) ∧
    (let f : Fin 2 → Finset (Fin 1) := fun _ => ({0} : Finset (Fin 1))
     let img : Finset (Finset (Fin 1)) := Finset.univ.image f
     let T : Finset (Fin 2) := Finset.univ
     img.card = 1 ∧ Fintype.card (Fin 1) = 1 ∧ T.Nonempty ∧
       (T.filter (fun i => (0 : Fin 1) ∈ f i)).card = 2) ∧
    (let init : Fin 2 → Bool := fun _ => false
     let p1Mask : Fin 2 → Bool := fun _ => true
     let p2Mask : Fin 2 → Bool := fun i => decide (i.val = 1)
     (applyBitVec .or (applyBitVec .xor init p1Mask) p2Mask) 1 =
       (applyBitVec .or init p2Mask) 1) :=
  ⟨rawSentinelCounterexample,
   negControl_e1_x_zero_andOr_solvable,
   negControl_e2_lemma12_vi_eq_vxor_trace,
   negControl_e3_dedup_finset_fails_on_duplicate_subsets,
   witness_p2_2_and_p2_3_bit_sharing⟩

/-- Concrete bit-width consensus-number arithmetic check for `x = 0, 1, 2, 3, 4`. -/
theorem atlas_arithmetic_witness :
    max 1 ((0 + 1) / 2) = 1 ∧
    (1 + 1) / 2 = 1 ∧
    (2 + 1) / 2 = 1 ∧ (1 : ℕ) < 2 ∧
    (3 + 1) / 2 = 2 ∧ (2 : ℕ) < 3 ∧
    (4 + 1) / 2 = 2 ∧ (2 : ℕ) < 4 := by
  decide

end PNP.Imbs15BitwiseConsensusAtlas
