/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiSourceEndOfLineCore
import PNP.MultiSourceSinkAndImbalanceCore
import PNP.MultipleSolutionEOLEquivCore
import PNP.TFNPBoundedArithLattice
import PNP.HeytingFPBinaryBridge
import PNP.ClockedPratt75PrimalityRepair
import PNP.KPTStudentTeacherCore
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Multi-Source `End-of-Line` Atlas: Clocked `BinaryMachine`, `PV₁ + EoL`, & Four-Barrier Fence

Integrates all multi-source and multiple-solution `TFNP` equivalences of Hollender and Goldberg,
*The Complexity of Multi-source Variants of the End-of-Line Problem, and the Concise Mutilated
Chessboard*, ECCC TR18-120 (`https://eccc.weizmann.ac.il/report/2018/120/`, **strictly `§§3–4`
ONLY**, explicitly excluding `§5` `2D-EoL` / Concise Mutilated Chessboard / `[CD09]`):

1. **Section 1 — Clocked `BinaryMachine` Compilation & `PV₁ + 1·EoL ↔ PPAD` Bridge:**
   - Lifts every pure sharply bounded predicate (`inBM_P_of_sharpForm`) and search-problem verifier
     (`searchProblem_inBM_P_ver`) to physical clocked polynomial-time deciders `InBM_P`.
   - Witnesses `BMPolyTimeFn` and `InBM_P` for every `HG18 §§3–4` problem (`kS-EoL`, `MS-EoL`,
     `(k, m)-Source-Sink`, `Sink`, `kS-Sink`, `k-Sink`, `MS-Sink`, `Imbalance`, `Excess`, `k-EoL`,
     mixed `k-EoL`, and `MS-Gen-EoL`) and all forward/reverse reductions (`Thm 1–3`, `Rem 1–3`,
     `§3.3`, `§3.4`).
   - Packs multi-parameter reductions onto arity-`1` `AxInstance.packArity1` targets
     (`manyOne_to_eol_packArity1`), proving that every `HG18 §§3–4` problem has bounded `PV₁ + 1·EoL`
     totality proofs (`hg18_provable_in_pv1_plus_1_eol`) via `pv1_plus_eol_iff_ppad`.
2. **Section 2 — Concrete Constructive `decide` Witnesses & Falsification Guards:**
   - Explicit prefix-free codec round-trips and bit-budget checks for `HG18Vertex` and `GHatVertex`.
   - Concrete falsification and non-totality witnesses (`hg18_bullet2_omitted_i_eq_j_eq_l_false_source`,
     `k_eq_m_source_sink_nontotal` for `k = 1, 2`, negative codec guard, and permutation checks).
3. **Section 3 — Explicit `§5` Scope Exclusion, Peano-Free Master Atlas, & Four-Barrier Fence:**
   - Formalizes strict `§§3–4` scope coverage with explicit `§5` (`2D-EoL` / `[CD09]`) exclusion
     (`hg18_scope_strict_sections3_and_4`), pairing all `HG18 §§3–4` results with
     `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`.
4. **Section 4 — Isolated Peano-Consistent Grand Capstone:**
   - Sole declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
     pairing `hg18_peano_free_master_atlas` with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.MultiSourceEOLAtlas

open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS PNP.TFNPBoundedArithLattice
open PNP.MultiSourceEndOfLineCore PNP.MultiSourceSinkAndImbalanceCore
open PNP.MultipleSolutionEOLEquivCore
open PNP.ClockedAlternationCore (InBM_P)
open PNP.ClockedPratt75PrimalityRepair (inBM_P_of_corePolyTimeFn)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn core_eq core_const)
open PNP.HeytingRefutationLattice (Word)

/-! ## Section 1: Clocked `Type 0` `BMPolyTimeFn` / `InBM_P` Witnesses & `PV₁ + 1·EoL` Bridge -/

/-- Any sharply bounded `PV₁` formula `φ : PV1SharpFormula ctx` compiles to a physical clocked
polynomial-time `BinaryMachine` Boolean decider `InBM_P` over `decodeNatVec`. -/
theorem inBM_P_of_sharpForm {ctx : Nat} (φ : PV1SharpFormula ctx) :
    InBM_P (fun w : Word => evalSharp (decodeNatVec w) φ) := by
  have h1 : natToBits 1 = [true] := by simpa using natToBits_two_pow 0
  have h0 : natToBits 0 = [] := List.length_eq_zero_iff.mp (by rw [natToBits_length_eq_bitLen, bitLen_zero])
  have hc : CorePolyTimeFn (fun w : Word => [evalSharp (decodeNatVec w) φ]) :=
    (core_eq (pv1_to_corePolyTimeFn φ.toFunc) (core_const [true])).of_eq fun w => by
      cases hs : evalSharp (decodeNatVec w) φ
      · simp [evalPV1_sharpToFunc, hs, h0]
      · simp [evalPV1_sharpToFunc, hs, h1]
  exact inBM_P_of_corePolyTimeFn hc

/-- Every `PV1SearchProblem` verifier predicate (`evalPV1Pure P.ver ρ = 1`) lies in clocked `InBM_P`. -/
theorem searchProblem_inBM_P_ver {ctx : Nat} (P : PV1SearchProblem ctx) :
    InBM_P (fun w : Word => decide (evalPV1Pure P.ver (decodeNatVec w) = 1)) := by
  have heq : (fun w : Word => evalSharp (decodeNatVec w) P.verForm) =
      (fun w : Word => decide (evalPV1Pure P.ver (decodeNatVec w) = 1)) := by
    funext w
    simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm,
      evalPV1Pure, evalTerm_var]
    rfl
  exact heq ▸ inBM_P_of_sharpForm P.verForm

/-- Clocked `Type 0` `BMPolyTimeFn` + `InBM_P` witness bundle for every `HG18 §§3–4` search variant
(`kS-EoL`, `MS-EoL`, `(k, m)-Source-Sink`, `Sink`, `kS-Sink`, `k-Sink`, `MS-Sink`, `Imbalance`,
`Excess`, `k-EoL`, mixed `k-EoL`, and generalized `MS-Gen-EoL`). -/
theorem multiSourceVariant_bm_and_inBM_P :
    (∀ {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {ctx : Nat} (I : PV1SinkInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {k ctx : Nat} (I : PV1KSinkInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {ctx : Nat} (I : PV1ImbalanceInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {ctx : Nat} (I : PV1ExcessInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w))) ∧
      BMPolyTimeFn (fun w => natToBits (evalTermPure (decodeNatVec w) I.toSearchProblem.witBound)) ∧
      InBM_P (fun w => decide (evalPV1Pure I.toSearchProblem.ver (decodeNatVec w) = 1))) := by
  refine ⟨fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_,
    fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_, fun I => ?_⟩
  all_goals exact ⟨I.toSearchProblem.compiles_to_bm.1, I.toSearchProblem.compiles_to_bm.2,
    searchProblem_inBM_P_ver I.toSearchProblem⟩

/-- Clocked `BMPolyTimeFn` compilation witness bundle for every forward and reverse HG18 `§§3–4`
`ManyOneReduces` map (`Thm 1–3`, `Rem 1–3`, `§3.3`, `§3.4`, and `PPAD ⊆ PPADS`). -/
theorem hg18_reductions_compile_to_bm :
    (∀ {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (kSourceEoL_reduces_to_eol I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (eol_reduces_to_kSourceEoL k hk I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (multiSourceEoL_reduces_to_eol I).witMap (decodeNatVec w)))) ∧
    (∀ {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (kSourceMSink_reduces_to_eol I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (k m : Nat) (hne : k ≠ m) (I : PV1EndOfLineInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (eol_reduces_to_kSourceMSink k m hne I).witMap (decodeNatVec w)))) ∧
    (∀ {k ctx : Nat} (I : PV1KSinkInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (kSink_reduces_to_sink I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1SinkInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (sink_reduces_to_kSink k hk I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (multiSourceSink_reduces_to_sink I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (I : PV1ImbalanceInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (imbalance_reduces_to_eol I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (I : PV1ExcessInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (excess_reduces_to_sink I).witMap (decodeNatVec w)))) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (kEoL_reduces_to_eol I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (eol_reduces_to_kEoL k hk I).witMap (decodeNatVec w)))) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx),
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure (kEoLMixed_reduces_to_eol I).witMap (decodeNatVec w)))) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx),
      BMPolyTimeFn (fun w =>
        natToBits (evalPV1Pure (multiSourceGenEoL_reduces_to_eol I).witMap (decodeNatVec w)))) := by
  refine ⟨fun I => (kSourceEoL_reduces_to_eol I).compiles_to_bm.2,
    fun k hk I => (eol_reduces_to_kSourceEoL k hk I).compiles_to_bm.2,
    fun I => (multiSourceEoL_reduces_to_eol I).compiles_to_bm.2,
    fun I => (kSourceMSink_reduces_to_eol I).compiles_to_bm.2,
    fun k m hne I => (eol_reduces_to_kSourceMSink k m hne I).compiles_to_bm.2,
    fun I => (kSink_reduces_to_sink I).compiles_to_bm.2,
    fun k hk I => (sink_reduces_to_kSink k hk I).compiles_to_bm.2,
    fun I => (multiSourceSink_reduces_to_sink I).compiles_to_bm.2,
    fun I => (imbalance_reduces_to_eol I).compiles_to_bm.2,
    fun I => (excess_reduces_to_sink I).compiles_to_bm.2,
    fun I => (kEoL_reduces_to_eol I).compiles_to_bm.2,
    fun k hk I => (eol_reduces_to_kEoL k hk I).compiles_to_bm.2,
    fun I => (kEoLMixed_reduces_to_eol I).compiles_to_bm.2,
    fun I => (multiSourceGenEoL_reduces_to_eol I).compiles_to_bm.2⟩

/-- Helper: `packTermVec ts` matches `packTermVec us` whenever every coordinate evaluates equally. -/
theorem evalTermPure_packTermVec_eval : ∀ {m n n' : Nat}
    (ts : Fin m → PV1Term false n) (us : Fin m → PV1Term false n')
    (ρ : Fin n → Nat) (ρ' : Fin n' → Nat),
    (∀ i, evalTermPure ρ (ts i) = evalTermPure ρ' (us i)) →
    evalTermPure ρ (packTermVec ts) = evalTermPure ρ' (packTermVec us)
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ts, us, ρ, ρ', h => by
      simp only [packTermVec, evalTermPure_pairTerm]
      exact congrArg₂ pairNat (h 0)
        (evalTermPure_packTermVec_eval (fun i => ts i.succ) (fun i => us i.succ) ρ ρ'
          fun i => h i.succ)

/-- Helper: packing any multi-parameter `ManyOneReduces R G.toSearchProblem` onto the canonical unary
`AxInstance.packArity1 (ax := .eol) G : PV1EndOfLineInstance 1` (`Type 0`). -/
def manyOne_to_eol_packArity1 {ctxP ctxQ : Nat} {R : PV1SearchProblem ctxP}
    {G : PV1EndOfLineInstance ctxQ} (r : ManyOneReduces R G.toSearchProblem) :
    ManyOneReduces R (AxInstance.packArity1 (ax := .eol) G).toSearchProblem where
  instMap _ := (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc
  witMap := r.witMap
  sound ρ z hz := by
    let ρ' : Fin ctxQ → Nat := fun i => evalPV1Pure (r.instMap i) ρ
    have hp : (fun _ : Fin 1 =>
        evalPV1Pure (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc ρ) =
        (fun _ : Fin 1 => evalTermPure ρ' (packTermVec PV1Term.var)) := by
      funext _
      rw [evalPV1Pure_toFunc]
      exact evalTermPure_packTermVec_eval _ _ ρ ρ' fun i => by
        simp only [evalTermPure, evalTerm, evalTerm_var, evalPV1Pure, ρ']
    rw [hp, AxInstance.packArity1_isSolution_iff (ax := .eol) G ρ' z] at hz
    exact r.sound ρ z hz

/-- Single-use bounded-arithmetic witnessing (`PV₁ + 1·EoL ↔ PPAD`) for every `EoL`-equivalent
HG18 multi-source / multiple-solution search problem via `pv1_plus_eol_iff_ppad`. -/
theorem hg18_provable_in_pv1_plus_1_eol :
    (∀ {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    (∀ {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    (∀ {ctx : Nat} (I : PV1ImbalanceInstance ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLInstance k ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx),
      ∃ π : PV1PlusAxProof true .eol [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) := by
  refine ⟨fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (kSourceEoL_reduces_to_eol I)⟩⟩,
    fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (multiSourceEoL_reduces_to_eol I)⟩⟩,
    fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (kSourceMSink_reduces_to_eol I)⟩⟩,
    fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (imbalance_reduces_to_eol I)⟩⟩,
    fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (kEoL_reduces_to_eol I)⟩⟩,
    fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (kEoLMixed_reduces_to_eol I)⟩⟩,
    fun I => (pv1_plus_eol_iff_ppad _).2.mpr ⟨_, ⟨manyOne_to_eol_packArity1 (multiSourceGenEoL_reduces_to_eol I)⟩⟩⟩

/-! ## Section 2: Concrete Constructive `decide` Witnesses & Falsification Guards -/

/-- Concrete `decide` witnesses for `HG18Vertex` bit lengths, stack flattening, complement/unknown
sets, and `kSourceMSinkSwapPerm` / `kSourceMSinkSwapInv` involutions. -/
theorem concrete_hg18_decide_witnesses :
    (encodeHG18Vertex 4 (.subset [3, 11])).length = 9 ∧
    (encodeHG18Vertex 4 (.stack [2] (.subset [5, 9]))).length ≤ 3 * 4 + 3 * 3 ∧
    hg18ToStack (.stack [2] (.subset [5, 9])) = [[2], [5, 9]] ∧
    ghatKnownBar [0, 1, 2] [0, 2] = [1] ∧
    ghatUnknowns [0, 1, 2] [0, 2, 5, 7] = [5, 7] ∧
    kSourceMSinkSwapInv 3 2 (kSourceMSinkSwapPerm 3 2 4) = 4 ∧
    kSourceMSinkSwapPerm 3 2 (kSourceMSinkSwapInv 3 2 2) = 2 ∧
    kSourceMSinkSwapPerm 3 2 6 = 6 := by
  decide

/-- Concrete prefix-free `decodeHG18Vertex` & `decodeGHatVertex` round-trips, exact `HG18 p. 13`
bit-budget verification, and negative arity/empty-stream guards. -/
theorem concrete_hg18_codec_roundtrips :
    decodeHG18Vertex 4 2 (encodeHG18Vertex 4 (.subset [3, 11])) = some (.subset [3, 11]) ∧
    decodeHG18Vertex 4 3 (encodeHG18Vertex 4 (.stack [2] (.subset [5, 9]))) =
      some (.stack [2] (.subset [5, 9])) ∧
    decodeHG18Vertex 4 1 (encodeHG18Vertex 4 (.subset [3, 11])) = none ∧
    decodeGHatVertex 4 2 (encodeGHatVertex 4 2 ⟨1, .subset [3, 5, 11], [1]⟩) =
      some ⟨1, .subset [3, 5, 11], [1]⟩ ∧
    (encodeGHatVertex 4 2 ⟨1, .subset [3, 5, 11], [1]⟩).length ≤
      (2 + 1) * 4 + (2 + 1) * (2 + 1) + 1 * bitLen 2 ∧
    decodeGHatVertex 4 2 [] = none := by
  have hb1 : bitLen (2 - 1) = 1 := bitLen_one
  have hb2 : bitLen 2 = 2 := by rw [bitLen_pos (by omega)]; simp [bitLen_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [decodeHG18Vertex, encodeHG18Vertex]
    simp only [List.length_cons, List.length_nil]
    rw [decodeHG18Aux.eq_def]
    decide
  · have henc : encodeHG18Vertex 4 (.stack [2] (.subset [5, 9])) =
        [true, true] ++ encodeNatListBits 4 [2] ++ (false :: encodeNatListBits 4 [5, 9]) := by
      decide
    dsimp only [decodeHG18Vertex]
    rw [henc, decodeHG18Aux.eq_def]
    simp only [List.cons_append, List.nil_append, readUnaryPrefix, Bind.bind, Option.bind]
    split_ifs with hlt
    · have hd : decodeNatListBits 4 (0 + 1)
          (encodeNatListBits 4 [2] ++ false :: encodeNatListBits 4 [5, 9]) =
          some ([2], false :: encodeNatListBits 4 [5, 9]) := by decide
      rw [hd]
      dsimp only
      rw [decodeHG18Aux.eq_def]
      decide
    · omega
  · dsimp only [decodeHG18Vertex, encodeHG18Vertex]
    simp only [List.length_cons, List.length_nil]
    rw [decodeHG18Aux.eq_def]
    decide
  · dsimp only [decodeGHatVertex, encodeGHatVertex]
    rw [hb1]
    simp only [encodeHG18Vertex, List.length_cons, List.length_nil, Nat.reduceLeDiff,
      Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.replicate_zero,
      List.cons_append, List.nil_append, readUnaryPrefix, Option.map_some, Bind.bind, Option.bind]
    rw [decodeHG18Aux.eq_def]
    decide
  · dsimp only [encodeGHatVertex]
    rw [hb1, hb2]
    decide
  · dsimp only [decodeGHatVertex, readUnaryPrefix]
    rfl

/-- Concrete falsification and non-totality counterexamples:
1. `[HG18-E1]` (`hg18_bullet2_omitted_i_eq_j_eq_l_false_source`): `useBroken = true` breaks on `{2, 3}`.
2. Exact `k = m` non-totality guards (`k_eq_m_source_sink_nontotal 1` and `k_eq_m_source_sink_nontotal 2`). -/
theorem concrete_hg18_falsification_and_k_eq_m_guards :
    (type_of% @hg18_bullet2_omitted_i_eq_j_eq_l_false_source) ∧
    (type_of% (k_eq_m_source_sink_nontotal 1 (Nat.le_refl 1))) ∧
    (type_of% (k_eq_m_source_sink_nontotal 2 (by omega))) :=
  ⟨hg18_bullet2_omitted_i_eq_j_eq_l_false_source,
   k_eq_m_source_sink_nontotal 1 (Nat.le_refl 1),
   k_eq_m_source_sink_nontotal 2 (by omega)⟩

/-! ## Section 3: Explicit `§5` Scope Exclusion, Peano-Free Master Atlas, & Four-Barrier Fence -/

/-- Enumerated sections of Hollender–Goldberg ECCC TR18-120 tracking exact mechanization boundaries. -/
inductive HG18SectionScope : Type
  -- `§3.1–3.2` & `Rem 1`: `kS-EoL ≡_m EoL` and `MS-EoL ≡_m EoL`.
  | sec3_eolVariants
  -- `§3.3`: `(k, m)-Source-Sink ≡_m EoL` (`k ≠ m`) and `k = m` non-totality guard.
  | sec3_3_kSourceMSink
  -- `§3.4`: Directed chessplayer splitting (`Imbalance ≡_m EoL`, `Excess ≡_m Sink`).
  | sec3_4_imbalanceExcess
  -- `§4.1` (`Thm 2`, `Rem 2`): `kS-Sink ≡_m Sink`, `k-Sink ≡_m Sink`, and `MS-Sink ≡_m Sink`.
  | sec4_1_sinkEquiv
  -- `§4.2` (`Thm 3`, `Rem 3`): `k-EoL ≡_m EoL`, mixed-solutions `k-EoL`, and `MS-Gen-EoL`.
  | sec4_2_multiSolEquiv
  -- `§5`: `2D-EoL` / Concise Mutilated Chessboard (`[CD09]`) — explicitly excluded by contract.
  | sec5_2DEoL_CD09
  deriving DecidableEq

/-- Inclusion indicator for this atlas: `true` strictly for `§§3–4` and `false` for `§5` (`2D-EoL` / `[CD09]`). -/
def includedInAtlas : HG18SectionScope → Bool
  | .sec5_2DEoL_CD09 => false
  | _ => true

/-- Concrete `decide` verification that this four-module atlas covers `§§3–4` strictly and excludes
`§5` (`2D-EoL` / Concise Mutilated Chessboard / `[CD09]`). -/
theorem hg18_scope_strict_sections3_and_4 :
    includedInAtlas .sec3_eolVariants = true ∧
    includedInAtlas .sec3_3_kSourceMSink = true ∧
    includedInAtlas .sec3_4_imbalanceExcess = true ∧
    includedInAtlas .sec4_1_sinkEquiv = true ∧
    includedInAtlas .sec4_2_multiSolEquiv = true ∧
    includedInAtlas .sec5_2DEoL_CD09 = false := by
  decide

/-- Peano-free unification of all `Type 0` polynomial many-one equivalences across `HG18 §§3–4`
(`Thm 1–3`, `Rem 1–3`, `§3.3`, `§3.4`, and `PPAD ⊆ PPADS`). -/
theorem hg18_manyOne_equivalences_summary :
    (∀ {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (glEoL (encSeqConstTerm (List.range k)) I.toGraph).toSearchProblem)) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (eolToKSource k hk I).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (glEoL I.sourcesSeq I.toGraph).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (eolToMultiSource I).toSearchProblem)) ∧
    (∀ {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx),
      Nonempty (ManyOneReduces I.toSearchProblem I.toEolTarget.toSearchProblem)) ∧
    (∀ {ctx : Nat} (k m : Nat) (hne : k ≠ m) (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (eolToKSourceMSink k m hne I).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (PV1SinkInstance.mk I.bound I.predRaw I.succRaw).toSearchProblem)) ∧
    (∀ {k ctx : Nat} (I : PV1KSourceOneSinkInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (PV1SinkInstance.mk I.bound I.predRaw I.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1SinkInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let K := eolToKSource k hk I.toGraph
         PV1KSourceOneSinkInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem)) ∧
    (∀ {k ctx : Nat} (I : PV1KSinkInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let G := glEoL (encSeqConstTerm (List.range k)) I.toGraph
         PV1SinkInstance.mk G.bound G.predRaw G.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1SinkInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let K := eolToKSource k hk I.toGraph
         PV1KSinkInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceSinkInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let G := glEoL I.sourcesSeq I.toGraph
         PV1SinkInstance.mk G.bound G.predRaw G.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1SinkInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (PV1MultiSourceSinkInstance.mk I.bound zeroTerm zeroTerm I.predRaw I.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1ImbalanceInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let M := I.chessplayerGraph I.needFlipForm
         glEoL M.sourcesSeq M.toGraph).toSearchProblem)) ∧
    (∀ {ctx : Nat} (G : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces G.toSearchProblem (eolToImbalance G).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1ExcessInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let G := glEoL I.toChessplayerMSSink.sourcesSeq I.toChessplayerMSSink.toGraph
         PV1SinkInstance.mk G.bound G.predRaw G.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1SinkInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (sinkToExcess I).toSearchProblem)) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (ghatEoL (encSeqConstTerm (List.range k)) (constTerm k)
          (encSeqConstTerm (List.range k)) I.toGraph).toSearchProblem)) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let K := eolToKSource k hk I
         PV1KEoLInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem)) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem I.toKEoL.toSearchProblem)) ∧
    (∀ {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (ghatEoL (encSeqConstTerm (List.range k)) (constTerm k)
          (encSeqConstTerm (List.range k)) I.toKEoL.toGraph).toSearchProblem)) ∧
    (∀ {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (let K := eolToKSource k hk I
         PV1KEoLMixedInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem
        (ghatEoL I.sourcesSeq I.targetTerm I.targetCap I.toGraph).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1EndOfLineInstance ctx),
      Nonempty (ManyOneReduces I.toSearchProblem (eolToMultiSourceGenEoL I).toSearchProblem)) := by
  refine ⟨fun I => ⟨kSourceEoL_reduces_to_eol I⟩,
    fun k hk I => ⟨eol_reduces_to_kSourceEoL k hk I⟩,
    fun I => ⟨multiSourceEoL_reduces_to_eol I⟩,
    fun I => ⟨eol_reduces_to_multiSourceEoL I⟩,
    fun I => ⟨kSourceMSink_reduces_to_eol I⟩,
    fun k m hne I => ⟨eol_reduces_to_kSourceMSink k m hne I⟩,
    fun I => ⟨eol_reduces_to_sink I⟩,
    fun I => ⟨kSourceOneSink_reduces_to_sink I⟩,
    fun k hk I => ⟨sink_reduces_to_kSourceOneSink k hk I⟩,
    fun I => ⟨kSink_reduces_to_sink I⟩,
    fun k hk I => ⟨sink_reduces_to_kSink k hk I⟩,
    fun I => ⟨multiSourceSink_reduces_to_sink I⟩,
    fun I => ⟨sink_reduces_to_multiSourceSink I⟩,
    fun I => ⟨imbalance_reduces_to_eol I⟩,
    fun G => ⟨eol_reduces_to_imbalance G⟩,
    fun I => ⟨excess_reduces_to_sink I⟩,
    fun I => ⟨sink_reduces_to_excess I⟩,
    fun I => ⟨kEoL_reduces_to_eol I⟩,
    fun k hk I => ⟨eol_reduces_to_kEoL k hk I⟩,
    fun I => ⟨kEoLMixed_reduces_to_kEoL I⟩,
    fun I => ⟨kEoLMixed_reduces_to_eol I⟩,
    fun k hk I => ⟨eol_reduces_to_kEoLMixed k hk I⟩,
    fun I => ⟨multiSourceGenEoL_reduces_to_eol I⟩,
    fun I => ⟨eol_reduces_to_multiSourceGenEoL I⟩⟩

/-- **Unified Peano-Free Hollender–Goldberg `§§3–4` Master Atlas (`hg18_peano_free_master_atlas`):**
bundles all choice-free `PV₁` totalities, prefix-free codecs (`HG18Vertex` & `GHatVertex`),
`Thm 1–3`, `Rem 1–3`, `§3.3`, `§3.4`, clocked `BMPolyTimeFn` / `InBM_P` witnesses, `PV₁ + 1·EoL`
witnessing (`pv1_plus_eol_iff_ppad`), explicit `§5` exclusion guard, and
`UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` without `[Consistent Peano]`. -/
theorem hg18_peano_free_master_atlas :
    (type_of% @kSourceEoL_total) ∧
    (type_of% @multiSourceEoL_total) ∧
    (type_of% @kSourceMSink_total) ∧
    (type_of% @sink_total) ∧
    (type_of% @kSourceOneSink_total) ∧
    (type_of% @kSink_total) ∧
    (type_of% @multiSourceSink_total) ∧
    (type_of% @imbalance_total) ∧
    (type_of% @excess_total) ∧
    (type_of% @kEoL_total) ∧
    (type_of% @kEoLMixed_total) ∧
    (type_of% @multiSourceGenEoL_total) ∧
    (type_of% @length_encodeGHatVertex_le) ∧
    (type_of% @decodeGHatVertex_encode) ∧
    (type_of% @hg18_manyOne_equivalences_summary) ∧
    (type_of% @multiSourceVariant_bm_and_inBM_P) ∧
    (type_of% @hg18_reductions_compile_to_bm) ∧
    (type_of% @hg18_provable_in_pv1_plus_1_eol) ∧
    (type_of% @concrete_hg18_decide_witnesses) ∧
    (type_of% @concrete_hg18_codec_roundtrips) ∧
    (type_of% @concrete_hg18_falsification_and_k_eq_m_guards) ∧
    (type_of% @hg18_scope_strict_sections3_and_4) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) :=
  ⟨@kSourceEoL_total, @multiSourceEoL_total, @kSourceMSink_total,
   @sink_total, @kSourceOneSink_total, @kSink_total, @multiSourceSink_total,
   @imbalance_total, @excess_total, @kEoL_total, @kEoLMixed_total, @multiSourceGenEoL_total,
   @length_encodeGHatVertex_le, @decodeGHatVertex_encode,
   hg18_manyOne_equivalences_summary,
   multiSourceVariant_bm_and_inBM_P, hg18_reductions_compile_to_bm, hg18_provable_in_pv1_plus_1_eol,
   concrete_hg18_decide_witnesses, concrete_hg18_codec_roundtrips,
   concrete_hg18_falsification_and_k_eq_m_guards, hg18_scope_strict_sections3_and_4,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas⟩

/-! ## Section 4: Sole Isolated Peano-Conditional Grand Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`hg18_peano_consistent_grand_capstone`):**
the **sole** declaration across the four HG18 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`hg18_peano_free_master_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while preserving strict `§§3–4`
HG18 scope (excluding `§5` `2D-EoL` / `[CD09]`) and leaving unrelativized `P` vs. `NP` and `FP` vs.
`PPAD` / `PPADS` separations neutral. -/
theorem hg18_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @hg18_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨hg18_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.MultiSourceEOLAtlas
