/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19SocketWidthFlatteningLowerBoundsTheorem
import PNP.CJZ18TensorRankNonMultiplicativity
import PNP.HeytingFPBinaryBridge
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# AKK '19 Tensor Network Complexity of Multilinear Maps — Synthesis Atlas

This atlas module unifies the twelve-module arbitrary-field formalization of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`,

with zero direct `Mathlib.*` imports, zero black-boxes, and zero `Spec` predicates:

1. **Clocked `BMPolyTimeFn` & `InBM_P` Contraction-Schedule Cost Verifier (`Section 1`):**
   - Canonical binary codecs `encodeContractionStepB` and `encodeContractionScheduleB` for
     arbitrary-length lists of binary contraction steps `(volL, volR, sharedVol)` against a cost
     budget `cap`, verifying `1 ≤ sharedVol ∧ volL * volR ≤ cap * sharedVol` (equivalent to
     `(volL * volR) / sharedVol ≤ cap` whenever `sharedVol ∣ volL * volR`).
   - Exact soundness and completeness (`tnScheduleBudgetLang_spec`, `tnStepBudgetOkB_div_iff`) and
     uniform clocked `BinaryMachine` polynomial-time execution (`tnScheduleBudgetVerifier_bmPolyTimeFn`
     and `tnScheduleBudgetLang_in_BM_P`).
2. **Kernel-Decided Separations & CJZ '18 Kronecker Rank Contrast (`Section 2`):**
   - Concrete `decide` separations (`akk19_concrete_numerical_separations`) witnessing the `K_4`
     three-way gap `2^3 = 8 < 14 < 16 = 2^4`, the `K_4` / `K_5` improvements over generic
     branchwidth (`14^2 < 7^3` and `28 < 7^2`), the `ℓ = 1` Kruskal socket-width refutation
     (`2 < 10`), and exact binomial / branchwidth evaluations.
   - Structural contrast (`akk19_vs_cjz18_kronecker_contrast`) pairing strict Kronecker
     non-multiplicativity of tensor rank (`R(W_3 ⊗ W_3) ≤ 8 < 9` over `ZMod 7` and
     `R(Str_7^3 ⊗ Str_7^3) ≤ 192 < 196` over `ZMod 5`) with AKK '19 amortized Kronecker
     submultiplicativity (`c(A^{⊗k}) ≤ a(T)^{k-1} c(T)`), Strassen `4 * 7^k`, and `K_4` `7 * 14^k`.
3. **Complete AKK '19 Upper/Lower Bound Synthesis & Five-Barriers Bridge (`Section 3`):**
   - `akk19_tensor_network_complexity_main_synthesis`: packages `Theorem 1.3 / 5.1`, Strassen
     `4 * 7^k`, Ryser `n * 2^n` (`Theorem 1.1 / Lemma 5.12`), parametric branchwidth homomorphism
     contraction with the `[P2-AKK19-E5]` leaf hyperedge arity guard + witness, parametric tall/wide
     Kruskal contraction, `K_4` / `K_5` clique contraction, `[AKK19-E1]`-guarded `Theorem 1.4`
     (`w(A) ≤ c(A)` for `2 ≤ A.numSockets`), all-field `det_n` and `per_n` `≥ C(n, ⌈n/3⌉)`
     (including `char(F) = 2` where `det_n = per_n`), `[AKK19-E3]`-guarded `Lemma 7.4` + direct
     `|E(P)| = 1` discharge, exact `bw(K_v) = ⌈2v/3⌉` and `bw(C([v], k)) = v` (`Lemma 7.5`), and
     `[AKK19-E2]`-repaired Kruskal lower bounds + `ℓ = 1` socket-width refutation (`Lemma 7.6`).
   - `akk19_five_barriers_synthesis` (`Peano`-free) and `akk19_peano_consistent_barrier_capstone`
     (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely on the final
     capstone theorem).
-/

set_option autoImplicit false

namespace PNP.AKK19TensorNetworkComplexityAtlas

open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19BranchwidthEvalHelpersCore
open PNP.AKK19BranchwidthHomomorphismContractionCore
open PNP.AKK19KruskalAndCliqueNetworksCore
open PNP.AKK19KruskalAndCliqueContractionCore
open PNP.AKK19CliqueNetworksCore
open PNP.AKK19SocketWidthCore
open PNP.AKK19SocketWidthFlatteningLowerBoundsTheorem
open PNP.HK71BilinearTensorRankCore (BilinearDecomp matMulTensor)
open PNP.AFTExplicitOrderThreeTensorRank
open PNP.CJZ18TensorDegenerationAndDeborderingCore
open PNP.CJZ18TensorRankNonMultiplicativity
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
    sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_const core_snd core_pair core_ite core_loopBits_bounded)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_encodeNatB ltNatB ltNatB_iff mulNatB mulNatB_spec
    foldl_const_step core_fst_of core_snd_of core_isNil_of core_headBool_of core_notW
    core_ltNatB_of core_mulNatB_of)
open PNP.ClockedPratt75PrimalityRepair (core_andW inBM_P_of_corePolyTimeFn)

/-! ## Section 1: Clocked `BMPolyTimeFn` & `InBM_P` Contraction-Schedule Cost Verifier -/

/-- Canonical binary word encoding of a single binary tensor-network contraction step's boundary
volumes `(volL, volR, sharedVol)`. -/
def encodeContractionStepB (volL volR sharedVol : Nat) : Word :=
  pairWord (pairWord (encodeNatB volL) (encodeNatB volR)) (encodeNatB sharedVol)

/-- Canonical binary word encoding of a finite list of contraction steps
`[(volL_1, volR_1, shared_1), …]` via nested self-delimiting `pairWord` cells (`[]` for empty). -/
def encodeContractionScheduleB : List (Nat × Nat × Nat) → Word
  | [] => []
  | (volL, volR, sharedVol) :: rest =>
      pairWord (encodeContractionStepB volL volR sharedVol) (encodeContractionScheduleB rest)

/-- Single-step contraction cost check on binary words: verifies `1 ≤ sharedVol` and
`volL * volR ≤ cap * sharedVol`. -/
def tnStepBudgetOkB (capW stepW : Word) : Bool :=
  ltNatB [] (sndWord stepW) &&
    !ltNatB (mulNatB capW (sndWord stepW))
      (mulNatB (fstWord (fstWord stepW)) (sndWord (fstWord stepW)))

/-- Exact arithmetic specification of `tnStepBudgetOkB` on canonically encoded inputs. -/
theorem tnStepBudgetOkB_spec (cap volL volR sharedVol : Nat) :
    tnStepBudgetOkB (encodeNatB cap) (encodeContractionStepB volL volR sharedVol) = true ↔
      1 ≤ sharedVol ∧ volL * volR ≤ cap * sharedVol := by
  dsimp only [tnStepBudgetOkB, encodeContractionStepB]
  simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true']
  have h1 : ltNatB [] (encodeNatB sharedVol) = true ↔ 1 ≤ sharedVol := by
    rw [ltNatB_iff, decodeNatB_encodeNatB]
    change 0 < sharedVol ↔ 1 ≤ sharedVol
    omega
  have h2 : ltNatB (mulNatB (encodeNatB cap) (encodeNatB sharedVol))
      (mulNatB (encodeNatB volL) (encodeNatB volR)) = false ↔ volL * volR ≤ cap * sharedVol := by
    rw [← Bool.not_eq_true, ← not_iff_not, not_not, ltNatB_iff,
      (mulNatB_spec _ _).2.1, (mulNatB_spec _ _).2.1,
      decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
    omega
  rw [h1, h2]

/-- Exact division-cost corollary for `tnStepBudgetOkB`: whenever `sharedVol ∣ volL * volR` (as holds
at every binary hypergraph contraction step `|J(∂U ∪ ∂W)| = (|J(∂U)| · |J(∂W)|) / |J(∂U ∩ ∂W)|`),
`tnStepBudgetOkB` decides `1 ≤ sharedVol ∧ (volL * volR) / sharedVol ≤ cap`. -/
theorem tnStepBudgetOkB_div_iff (cap volL volR sharedVol : Nat)
    (hDiv : sharedVol ∣ volL * volR) :
    tnStepBudgetOkB (encodeNatB cap) (encodeContractionStepB volL volR sharedVol) = true ↔
      1 ≤ sharedVol ∧ (volL * volR) / sharedVol ≤ cap := by
  rw [tnStepBudgetOkB_spec]
  refine and_congr_right fun hPos => ?_
  obtain ⟨q, hq⟩ := hDiv
  rw [hq, Nat.mul_div_right q hPos]
  constructor <;> intro h <;> nlinarith

/-- `CorePolyTimeFn` closure for `tnStepBudgetOkB`. -/
theorem core_tnStepBudgetOkB {fCap fStep : Word → Word}
    (hCap : CorePolyTimeFn fCap) (hStep : CorePolyTimeFn fStep) :
    CorePolyTimeFn (fun x => [tnStepBudgetOkB (fCap x) (fStep x)]) :=
  core_andW
    (core_ltNatB_of (core_const []) (core_snd_of hStep))
    (core_notW (core_ltNatB_of
      (core_mulNatB_of hCap (core_snd_of hStep))
      (core_mulNatB_of (core_fst_of (core_fst_of hStep)) (core_snd_of (core_fst_of hStep)))))

/-- One transition of the clocked schedule-verification fold over `acc = pairWord remSteps [ok]`. -/
private def tnScheduleFoldStep (capW acc : Word) : Word :=
  let rem := fstWord acc
  let ok := (sndWord acc).headD false
  if rem.isEmpty then acc
  else pairWord (sndWord rem) [ok && tnStepBudgetOkB capW (fstWord rem)]

private theorem pairWord_isEmpty_false (a b : Word) : (pairWord a b).isEmpty = false := by
  cases h : pairWord a b with
  | nil =>
      have hL := pairWord_length a b
      rw [h, List.length_nil] at hL; omega
  | cons _ _ => rfl

private theorem tnScheduleFoldStep_done (capW : Word) (m : Nat) (ok : Bool) :
    (List.replicate m false).foldl (fun acc _ => tnScheduleFoldStep capW acc)
      (pairWord [] [ok]) = pairWord [] [ok] := by
  induction m with
  | zero => rfl
  | succ m ihm =>
      simp only [List.replicate_succ, List.foldl_cons]
      have hs : tnScheduleFoldStep capW (pairWord [] [ok]) = pairWord [] [ok] := by
        simp [tnScheduleFoldStep]
      rw [hs]
      exact ihm

private theorem tnScheduleFoldStep_encode (cap : Nat) :
    ∀ (steps : List (Nat × Nat × Nat)) (k : Nat) (ok : Bool),
      (encodeContractionScheduleB steps).length ≤ k →
      (List.replicate k false).foldl (fun acc _ => tnScheduleFoldStep (encodeNatB cap) acc)
        (pairWord (encodeContractionScheduleB steps) [ok]) =
      pairWord []
        [ok && steps.all fun s =>
          tnStepBudgetOkB (encodeNatB cap) (encodeContractionStepB s.1 s.2.1 s.2.2)]
  | [], k, ok, _ => by
      simpa [encodeContractionScheduleB] using tnScheduleFoldStep_done (encodeNatB cap) k ok
  | (vL, vR, sh) :: rest, k, ok, hle => by
      cases k with
      | zero =>
          simp only [encodeContractionScheduleB, pairWord_length] at hle
          omega
      | succ k' =>
          have hRestLe : (encodeContractionScheduleB rest).length ≤ k' := by
            simp only [encodeContractionScheduleB, pairWord_length] at hle
            omega
          simp only [encodeContractionScheduleB, List.replicate_succ, List.foldl_cons,
            List.all_cons]
          have hStep :
              tnScheduleFoldStep (encodeNatB cap)
                (pairWord (pairWord (encodeContractionStepB vL vR sh)
                  (encodeContractionScheduleB rest)) [ok]) =
              pairWord (encodeContractionScheduleB rest)
                [ok && tnStepBudgetOkB (encodeNatB cap) (encodeContractionStepB vL vR sh)] := by
            simp only [tnScheduleFoldStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte]
          rw [hStep, tnScheduleFoldStep_encode cap rest k' _ hRestLe, Bool.and_assoc]

/-- Boolean language deciding whether every contraction step in an encoded multi-step tensor-network
schedule `w = pairWord (encodeNatB cap) (encodeContractionScheduleB steps)` satisfies its positive
shared-volume and budget inequality `1 ≤ sharedVol ∧ volL * volR ≤ cap * sharedVol`. -/
def tnScheduleBudgetLang (w : Word) : Bool :=
  let capW := fstWord w
  let stepsW := sndWord w
  (sndWord (stepsW.foldl (fun acc _ => tnScheduleFoldStep capW acc)
    (pairWord stepsW [true]))).headD false

/-- Single-bit word transducer `[tnScheduleBudgetLang w]` for `BMPolyTimeFn` complexity claims. -/
def tnScheduleBudgetVerifier (w : Word) : Word :=
  [tnScheduleBudgetLang w]

/-- **Soundness & Completeness of the Multi-Step Schedule Verifier (`tnScheduleBudgetLang_spec`):**
`tnScheduleBudgetLang` accepts `pairWord (encodeNatB cap) (encodeContractionScheduleB steps)` if and
only if every step `(volL, volR, sharedVol) ∈ steps` satisfies `1 ≤ sharedVol` and
`volL * volR ≤ cap * sharedVol`. -/
theorem tnScheduleBudgetLang_spec (cap : Nat) (steps : List (Nat × Nat × Nat)) :
    tnScheduleBudgetLang (pairWord (encodeNatB cap) (encodeContractionScheduleB steps)) = true ↔
      ∀ s ∈ steps, 1 ≤ s.2.2 ∧ s.1 * s.2.1 ≤ cap * s.2.2 := by
  dsimp only [tnScheduleBudgetLang]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [foldl_const_step (tnScheduleFoldStep (encodeNatB cap)),
    tnScheduleFoldStep_encode cap steps _ true le_rfl]
  simp only [sndWord_pairWord, List.headD_cons, Bool.true_and, List.all_eq_true]
  exact ⟨fun h s hs => (tnStepBudgetOkB_spec cap s.1 s.2.1 s.2.2).mp (h s hs),
    fun h s hs => (tnStepBudgetOkB_spec cap s.1 s.2.1 s.2.2).mpr (h s hs)⟩

/-- `tnScheduleBudgetVerifier` is computable in the pure functional fragment `CorePolyTimeFn`. -/
theorem core_tnScheduleBudgetVerifier : CorePolyTimeFn tnScheduleBudgetVerifier := by
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hcap := core_fst_of hu
  have hrem := core_fst_of hacc
  have hok := core_headBool_of (core_snd_of hacc)
  let step : Bool → Word → Word → Word := fun _ acc u => tnScheduleFoldStep (fstWord u) acc
  have hpairStep : CorePolyTimeFn (fun p : Word =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem)
        (core_andW hok (core_tnStepBudgetOkB hcap (core_fst_of hrem))))).of_eq
      fun p => by
        dsimp only [step, tnScheduleFoldStep]
        cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  have hinit : CorePolyTimeFn (fun u : Word => pairWord (sndWord u) [true]) :=
    core_pair core_snd (core_const [true])
  have hloop := core_loopBits_bounded core_snd hinit hpairStep
    (fun u acc => ∃ rem ok, acc = pairWord rem [ok] ∧ rem.length ≤ (sndWord u).length)
    3 1
    (fun u => ⟨sndWord u, true, rfl, le_rfl⟩)
    (fun u _ acc ⟨rem, ok, ha, hrl⟩ => by
      subst ha
      have hu_le : (sndWord u).length ≤ u.length := sndWord_length_le u
      have hbd : (pairWord rem [ok]).length ≤ 3 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, List.length_singleton, Nat.pow_one]
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, tnScheduleFoldStep]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases rem.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨sndWord rem, _, rfl, le_trans (sndWord_length_le rem) hrl⟩
      · simp only [↓reduceIte]
        exact ⟨rem, ok, rfl, hrl⟩)
  exact (core_headBool_of (core_snd_of hloop)).of_eq fun _ => rfl

/-- **Clocked `BMPolyTimeFn` & `InBM_P` Realization of the Tensor-Network Schedule Verifier:**
`tnScheduleBudgetVerifier` is computable in polynomial time by a physical clocked `BinaryMachine`
transducer (`BMPolyTimeFn`), and `tnScheduleBudgetLang` lies in `ClockedAlternationCore.InBM_P`. -/
theorem tnScheduleBudget_in_BM_P :
    BMPolyTimeFn tnScheduleBudgetVerifier ∧
    PNP.ClockedAlternationCore.InBM_P tnScheduleBudgetLang :=
  ⟨(corePolyTimeFn_iff_bmPolyTimeFn tnScheduleBudgetVerifier).mp core_tnScheduleBudgetVerifier,
   inBM_P_of_corePolyTimeFn core_tnScheduleBudgetVerifier⟩

/-! ## Section 2: Concrete Kernel `decide` Separations & CJZ '18 Kronecker Rank Contrast -/

/-- **Concrete Kernel-Checked Separations (`akk19_concrete_numerical_separations`):**
1. `K_4` (`n = 2^k`) three-way amortized separation between socket-width (`2^3 = 8`), Strassen
   tensor-network contraction (`7 * 2 = 14`), and naive vertex rank (`2^4 = 16`): `8 < 14 < 16`;
2. `K_4` and `K_5` specialized clique networks strictly improve on generic `bw(K_4) = 3` and
   `bw(K_5) = 4` Strassen branchwidth exponents (`14^2 = 196 < 343 = 7^3` and `28 < 49 = 7^2`);
3. `[AKK19-E2]` `ℓ = 1, n = 2, r = 5` Kruskal socket-width refutation (`2 < 2^1 * 5 = 10`);
4. Concrete `det_6` / `per_6` binomial cut lower bound `Nat.choose 6 2 = 15` and exact `K_4, K_5`
   branchwidths `⌈8/3⌉ = 3, ⌈10/3⌉ = 4`;
5. Concrete execution of `tnScheduleBudgetLang` accepting a valid 2-step Strassen schedule at budget
   `28` and rejecting budget `27`. -/
theorem akk19_concrete_numerical_separations :
    (2 ^ 3 < 7 * 2 ∧ 7 * 2 < 2 ^ 4) ∧
    (14 ^ 2 < 7 ^ 3 ∧ 28 < 7 ^ 2) ∧
    (2 < 2 ^ ((1 + 1) / 2) * 5) ∧
    (Nat.choose 6 ((6 + 2) / 3) = 15 ∧ (2 * 4 + 2) / 3 = 3 ∧ (2 * 5 + 2) / 3 = 4) ∧
    (tnScheduleBudgetLang
        (pairWord (encodeNatB 28)
          (encodeContractionScheduleB [(4, 28, 4), (28, 28, 28)])) = true ∧
      tnScheduleBudgetLang
        (pairWord (encodeNatB 27)
          (encodeContractionScheduleB [(4, 28, 4), (28, 28, 28)])) = false) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact (tnScheduleBudgetLang_spec 28 [(4, 28, 4), (28, 28, 28)]).mpr (by simp)
  · apply Bool.eq_false_iff.mpr
    intro h
    have h1 := (tnScheduleBudgetLang_spec 27 [(4, 28, 4), (28, 28, 28)]).mp h (4, 28, 4) (by simp)
    dsimp only at h1
    omega

/-- **CJZ '18 Tensor Rank Non-Multiplicativity vs. AKK '19 Amortized Tensor-Network Complexity
(`akk19_vs_cjz18_kronecker_contrast`):**
pairs CJZ '18 finite-field strict non-multiplicativity of order-3 tensor rank under outer/Kronecker
products (`R(W_3 ⊗ W_3) ≤ 8 < 9 = R(W_3)^2` over `ZMod 7` and
`R(Str_7^3 ⊗ Str_7^3) ≤ 192 < 196 = R(Str_7^3)^2` over `ZMod 5`) with AKK '19's amortized Kronecker
submultiplicativity `c(A^{⊗k}) ≤ a(T)^{k-1} c(T)` (`Theorem 1.3 / 5.1`), Strassen's `4 * 7^k`
hypergraph realization (`c = 28`, `a = 7`), and the `K_4` `8 < 14 < 16` separation between
socket-width, tensor-network complexity, and tensor rank. -/
theorem akk19_vs_cjz18_kronecker_contrast :
    (orderDTensorRank (outerTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) ≤ 8 ∧
      8 < 9 ∧
      orderDTensorRank (wTensorD (ZMod 7) 3) = 3 ∧
      orderDTensorRank (kronTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) ≤ 8) ∧
    (orderDTensorRank
        (outerTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
          (strassenTensorD (ZMod 5) 3 7 (by decide))) ≤ 192 ∧
      192 < 196 ∧
      orderDTensorRank
        (kronTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
          (strassenTensorD (ZMod 5) 3 7 (by decide))) ≤ 192) ∧
    (∀ (R : Type) [CommRing R] (k : Nat), 1 ≤ k →
      ((matMulSocketMap R 2 2 2 (by omega) (by omega) (by omega)).kroneckerPow k).mapCost ≤
        4 * 7 ^ k ∧
      ((homCountMap R (completeGraphHypergraph 4) 2 (by decide)).kroneckerPow k).mapCost ≤
        7 * 14 ^ k) := by
  have h14 := cjz18_prop_14_zmod7
  have h17 := cjz18_prop_17_q7_zmod5
  refine ⟨⟨h14.1, h14.2.1, h14.2.2.1, h14.2.2.2.2⟩,
    ⟨h17.1, h17.2.1, h17.2.2.2.2⟩, fun R _ k hk => ?_⟩
  exact ⟨(strassen_kroneckerPow_mapCost_le R k hk).2.2.1, (k4_three_way_separation R k hk).1⟩

/-! ## Section 3: Unified AKK '19 Main Synthesis & Five-Barriers Capstones -/

/-- **Complete AKK '19 Arbitrary-Field Tensor-Network Complexity Synthesis
(`akk19_tensor_network_complexity_main_synthesis`):**
unites all upper bounds, all socket-width flattening rank lower bounds, and all five verified
structural guards/witnesses (`[AKK19-E1..E4]` and `[P2-AKK19-E5]`):
1. **Amortized Kronecker Submultiplicativity (`Theorem 1.3 / 5.1`) & Strassen `4 * 7^k`:**
   `c(A^{⊗k}) ≤ a(T)^{k-1} c(T)` on `≤ k * |V|` vertices, with `⟨2, 2, 2⟩^{⊗k}` at `≤ 4 * 7^k`;
2. **Ryser Permanent Network (`Theorem 1.1 / Lemma 5.12`):** `c(per_n) ≤ n * 2^n` on `2n + 1`
   vertices over every `[CommRing R]`;
3. **Parametric Branchwidth Homomorphism Contraction (`[AKK19-E4]`, `[P2-AKK19-E5]`):** Strassen
   `homCount` bound with explicit leaf hyperedge arity guard plus `leafDominanceHypergraph_witness`
   (`bw ≤ 1`, arity `4`, `16 ≤ mapCost`);
4. **Parametric Tall & Wide Kruskal Contraction + `K_4, K_5` Clique Networks (`Lemma 5.11`):**
   `bundledKruskalMap_cost_le_tall`, `bundledKruskalMap_cost_le_wide`, and `K_4 ≤ 7 * 14^k`,
   `K_5 ≤ 7 * 28^k`;
5. **Socket-Width Flattening Rank Barrier (`Theorem 1.4`, `[AKK19-E1]`-Guarded):** `w(A) ≤ c(A)`
   whenever `2 ≤ A.numSockets` over every `[Field F]`;
6. **All-Field Determinant & Permanent Lower Bounds (`Lemma 7.2`):** `C(n, ⌈n/3⌉) ≤ w ≤ c` for both
   `det_n` and `per_n` (`n ≥ 2`) over every `[Field F]` (including `char(F) = 2` where
   `detSocketMap = permSocketMap`);
7. **Homomorphism & Exact Branchwidth Lower Bounds (`Lemma 7.4`, `Lemma 7.5`, `[AKK19-E3]`):**
   `n^{bw(P)} ≤ w ≤ c` for `2 ≤ P.numE`, direct `c = n^{|e_0|}` for `P.numE = 1`, exact
   `bw(K_v) = (2v + 2) / 3` (`v ≥ 3`), and exact `bw(C([v], k)) = v` (`3 ≤ k < v`);
8. **Kruskal Lower Bounds & `ℓ = 1` Socket-Width Refutation (`Lemma 7.6`, `[AKK19-E2]`):**
   `socketWidth ≤ 2 < 10` at `(ℓ, n, r) = (1, 2, 5)`, `max(n^ℓ, n^{⌈ℓ/2⌉} r) ≤ w(A)` for `2 ≤ ℓ`,
   and `max(n^ℓ, n^{⌈ℓ/2⌉} r) ≤ c(A)` for all `1 ≤ ℓ`. -/
theorem akk19_tensor_network_complexity_main_synthesis :
    (∀ {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}, 1 ≤ ℓ →
        ∀ (A : SocketedMultilinearMap R J ℓ) (R_A : A.Realization),
        R_A.net.IsLoopless → ∀ (T : BTree Nat), R_A.net.IsExecTree T → ∀ (k : Nat) (hk : 1 ≤ k),
        (A.kroneckerPow k).mapCost ≤
          (R_A.net.amortizedCost R_A.sockVertSet T) ^ (k - 1) * R_A.net.treeCost T ∧
        (R_A.kroneckerPow k hk).net.verts.card ≤ k * R_A.net.verts.card) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (hn : 1 ≤ n),
        (permSocketMap R n hn).mapCost ≤ n * 2 ^ n) ∧
    (∀ (R : Type) [CommRing R],
        (∀ (P : FiniteHypergraph), 1 ≤ P.numE → ∀ {w : Nat} (bd : BranchDecomp P), bd.width ≤ w →
          ∀ (k : Nat), 1 ≤ k → ∃ C_int : Nat,
            ((homCountMap R P 2 (by decide)).kroneckerPow k).mapCost ≤
              max (7 * Finset.univ.sup (fun e : Fin P.numE => (2 ^ k) ^ (P.incVerts e).length))
                  (7 * C_int) ∧
            C_int * C_int ≤ 7 ^ (w * k)) ∧
        (branchWidth leafDominanceHypergraph ≤ 1 ∧
          16 ≤ (homCountMap R leafDominanceHypergraph 2 (by decide)).mapCost)) ∧
    (∀ (R : Type) [CommRing R] {ℓ q d k m : Nat}, 1 ≤ ℓ → (hq : 2 ≤ q) → q * q ≤ d →
        BilinearDecomp R (matMulTensor R q q q) d →
        (1 ≤ k → ((ℓ + 1) / 2) * k ≤ m →
          (bundledKruskalMap R ℓ q (by omega) k m).mapCost ≤
            q ^ (m - ((ℓ + 1) / 2) * k) * (q * q * d ^ (((ℓ + 1) / 2) * k))) ∧
        (1 ≤ m → m ≤ ((ℓ + 1) / 2) * k →
          (bundledKruskalMap R ℓ q (by omega) k m).mapCost ≤
            q ^ (2 * (((ℓ + 1) / 2) * k - m)) * (q * q * d ^ m))) ∧
    (∀ {K M : Type} [Field K] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
        (A : SocketedMultilinearMap K J ℓ) (h2 : 2 ≤ A.numSockets),
        socketWidth A (Finset.card_pos.mp (by rw [A.activeSockets_card]; omega)) ≤ A.mapCost) ∧
    (∀ (F : Type) [Field F] {n : Nat} (hn2 : 2 ≤ n),
        Nat.choose n ((n + 2) / 3) ≤ (detSocketMap F n (by omega)).mapCost ∧
        Nat.choose n ((n + 2) / 3) ≤ (permSocketMap F n (by omega)).mapCost ∧
        (∀ [CharP F 2], detSocketMap F n (by omega) = permSocketMap F n (by omega))) ∧
    ((∀ {v : Nat}, 3 ≤ v → branchWidth (completeGraphHypergraph v) = (2 * v + 2) / 3) ∧
      (∀ {v k : Nat}, 3 ≤ k → k < v → branchWidth (completeUniformHypergraph v k) = v) ∧
      (∀ (R : Type) [CommRing R] (P : FiniteHypergraph) {n : Nat} (hn : 1 ≤ n) (hE1 : P.numE = 1),
        (homCountMap R P n hn).mapCost = n ^ (P.incVerts ⟨0, by omega⟩).length) ∧
      (∀ (F : Type) [Field F] (P : FiniteHypergraph) {n : Nat} (hn : 1 ≤ n),
        2 ≤ P.numE → (∀ e : Fin P.numE, ∃ v : Fin P.numV, P.inc e v = true) →
        n ^ branchWidth P ≤ (homCountMap F P n hn).mapCost)) ∧
    (∀ (F : Type) [Field F],
        (let A := kruskalMap F 1 2 5 (by omega) (by omega)
         have hNE : A.activeSockets.Nonempty := by
           rw [kruskalMap_activeSockets (by omega)]; exact ⟨none, Finset.mem_univ _⟩
         socketWidth A hNE ≤ 2 ∧ 2 < 2 ^ ((1 + 1) / 2) * 5) ∧
        (∀ {ℓ n r : Nat}, 1 ≤ ℓ → ∀ (hn : 1 ≤ n) (hr : 1 ≤ r),
          max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ (kruskalMap F ℓ n r hn hr).mapCost)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R M _ _ J ℓ hℓ A R_A hLoop T hExec k hk
    exact A.mapCost_kroneckerPow_le hℓ R_A hLoop T hExec k hk
  · intro R _ n hn
    exact (permSocketMap_mapCost_le_ryser R n hn).1
  · intro R _
    refine ⟨fun P hE w bd hW k hk => homCount_kroneckerPow_cost_le_strassen P hE bd hW k hk, ?_⟩
    have hL := leafDominanceHypergraph_witness R
    exact ⟨hL.1, hL.2.2.2.1⟩
  · intro R _ ℓ q d k m hℓ hq hd B
    exact ⟨fun hk hm => bundledKruskalMap_cost_le_tall hℓ hq hd B hk hm,
      fun hm hmk => bundledKruskalMap_cost_le_wide hℓ hq hd B hm hmk⟩
  · intro K M _ _ J ℓ A h2
    exact socketWidth_le_mapCost A h2
  · intro F _ n hn2
    have hD := detSocketMap_socketWidth_and_mapCost_ge F hn2
    have hP := permSocketMap_socketWidth_and_mapCost_ge F hn2
    exact ⟨le_trans hD.1 hD.2, le_trans hP.1 hP.2,
      detSocketMap_eq_permSocketMap_of_char_two F n (by omega)⟩
  · refine ⟨fun hv => branchWidth_completeGraphHypergraph hv,
      fun hk hkv => branchWidth_completeUniformHypergraph hk hkv,
      fun R _ P n hn hE1 => homCountMap_mapCost_eq_of_numE_one P hn hE1, ?_⟩
    intro F _ P n hn hE2 hNE
    have hH := homCountMap_socketWidth_and_mapCost_ge (F := F) P hn hE2 hNE
    exact le_trans hH.1 hH.2
  · intro F _
    exact ⟨kruskalMap_ell1_socketWidth_refutation F,
      fun hℓ hn hr => kruskalMap_mapCost_ge F hℓ hn hr⟩

/-- **Peano-Free Five-Barriers Synthesis (`akk19_five_barriers_synthesis`):**
unites AKK '19's clocked `BMPolyTimeFn` / `InBM_P` contraction-schedule verifier and all-field
tensor-network upper/lower bounds (`det_n`, `per_n`, `homCount`, `Kruskal`) with the five unconditional
meta-complexity barriers (bounded arithmetic, Razborov–Rudich natural proofs, AW09 algebrization,
FSV18/GKSS17 algebraic natural proofs ↔ universal hitting sets, and `V0` vs. `VTC0` parity-prefix
witnessing) with **zero** `Peano` consistency assumption. -/
theorem akk19_five_barriers_synthesis :
    (BMPolyTimeFn tnScheduleBudgetVerifier ∧
      PNP.ClockedAlternationCore.InBM_P tnScheduleBudgetLang) ∧
    ((∀ (R : Type) [CommRing R] (n : Nat) (hn : 1 ≤ n),
        (permSocketMap R n hn).mapCost ≤ n * 2 ^ n) ∧
      (∀ (F : Type) [Field F] {n : Nat} (hn2 : 2 ≤ n),
        Nat.choose n ((n + 2) / 3) ≤ (detSocketMap F n (by omega)).mapCost ∧
        Nat.choose n ((n + 2) / 3) ≤ (permSocketMap F n (by omega)).mapCost)) ∧
    (PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P_b : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  let hMain := akk19_tensor_network_complexity_main_synthesis
  let h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  let hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  ⟨tnScheduleBudget_in_BM_P,
   ⟨hMain.2.1, fun F _ _ hn2 => ⟨(hMain.2.2.2.2.2.1 F hn2).1, (hMain.2.2.2.2.2.1 F hn2).2.1⟩⟩,
   ⟨h5.1.2.2.2, h5.1.2.1, h5.1.2.2.1.2, h5.2.2.2.2.2.1, hv.1.2.2.2.2.2, hv.1.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone (`akk19_peano_consistent_barrier_capstone`):**
combines `akk19_five_barriers_synthesis` and `akk19_tensor_network_complexity_main_synthesis` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
typeclass hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem akk19_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (BMPolyTimeFn tnScheduleBudgetVerifier ∧
      PNP.ClockedAlternationCore.InBM_P tnScheduleBudgetLang) ∧
    (∀ (F : Type) [Field F] {n : Nat} (hn2 : 2 ≤ n),
      Nat.choose n ((n + 2) / 3) ≤ (detSocketMap F n (by omega)).mapCost ∧
      Nat.choose n ((n + 2) / 3) ≤ (permSocketMap F n (by omega)).mapCost) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let h5 := akk19_five_barriers_synthesis
  ⟨h5.1, h5.2.1.2, ⟨hg.1.1.1, hg.1.1.2.2.2.2.2.2⟩, hg.2.2.2.1, hg.2.2.2.2.2.1⟩

end PNP.AKK19TensorNetworkComplexityAtlas
