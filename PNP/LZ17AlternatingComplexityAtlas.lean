/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LZ17AlternatingDegreeAndSensCore
import PNP.LZ17AlternatingBlockSensTheorem
import PNP.LZ17LogRankXORAndANDTheorem
import PNP.HHLXORProtocolToPDTReduction
import PNP.ANDFunctionLogRankAndLiftingAtlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.OptimalProofSystems
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Lin–Zhang '17 Alternating-Number Complexity, Lifting Dominance, and Barrier Atlas

Master integration atlas synthesizing Chengyu Lin and Shengyu Zhang (*ICALP 2017*, LIPIcs Vol. 80,
pp. 51:1–51:15, `https://doi.org/10.4230/LIPIcs.ICALP.2017.51`; full preprint `arXiv:1602.06627v2`,
`https://doi.org/10.48550/arXiv.1602.06627`) with zero direct Mathlib imports in this atlas
module:

1. **Concrete `Type 0` Clocked Adapters & Choice-Free `decide` Witnesses (`Section 1`):**
   - Explicit clocked `BinaryMachine.Program` deciders and verifiers (`and2Word` via `and2Prog`,
     `constTrueWord` via `constTrueProg`, plus `SATCertificate.satWord` verifier existence via
     `OptimalProofSystems.inNP_iff_exists_polyBounded_verifier`), bridging directly to
     `HeytingFPBinaryBridge.{BMDecidableInP, BMPolyTimeFn}` and `OptimalProofSystems.ClockedVerifierFor`.
   - Kernel-checked `decide` witnesses for `lzBound`, `lzC`, `[LZ17-E1]` (`3^k > 2^k`), `[LZ17-E3]`
     (`6 > 4`, `6 > 1`, `3 * (n + 1)` vs small `n`), `HHL '18` vs `LZ17` at `n = 10`, and
     `KLMY '21` vs `LZ17` at `r = 2, n = 2`.
2. **Complete `LZ17AlternatingPackage` & Unconditional Dominance Contrasts (`Section 2`):**
   - Bundles `Fact 4/5/7/8`, `Theorem 6`, `Lemma 12`, `Theorem 13` (`bs ≤ C_t · s`), `Theorem 1`
     (`bs = O(alt² · s)`), `[LZ17-E4]` guard receipt, `Theorem 11`, `[LZ17-E2]` refutations,
     `Theorem 14`, `Corollary 15`, repaired `Theorem 2` with `[LZ17-E1]` (`MAJ_3^{∘ k}`),
     `Bound 1–3`, repaired `Theorem 3` (`n`-free and `with-log-n` forms) with `[LZ17-E3]`
     refutations, and unconditional dominance over quartic `s^4`, `BBCMW` `deg^2`, `HHL '18`
     (`https://doi.org/10.1137/17m1136869`), and `KLMY '21`
     (`https://doi.org/10.1145/3406325.3450999`).
3. **Peano-Free Master Atlas & Four-Barrier Anchor Bridges (`Section 3`):**
   - `lz17_alternating_master_atlas` unites `LZ17AlternatingPackage` and all dominance contrasts
     with the four Peano-free barrier anchors (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`).
4. **Single `Peano`-Guarded Grand Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `lz17_alternating_and_barriers_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.LZ17AlternatingComplexityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT HasDTDepth HasCCCost)
open PNP.CommunicationComplexityClassesCore (MonoRectCover HasN1Cost HasN0Cost)
open PNP.LovettDiscrepancyAndRankCore (matRank)
open PNP.XORCommFourierSparsityCore (vecZero xorLift xorMatrix boolZeroOne boolSign fourierSparsity)
open PNP.HHLAffineSubspaceFourierCore (f2Deg)
open PNP.BBCMWQuantumQueryPolyCore (exactDeg)
open PNP.BBCMWBlockSensitivityDegreeCore (bsAt bs orFn)
open PNP.KLMY21ANDLogRankAndLiftingTheorem (andLift)
open PNP.LZ17AlternatingDegreeAndSensCore
open PNP.LZ17AlternatingBlockSensTheorem
open PNP.LZ17LogRankXORAndANDTheorem

/-! ## Section 1: Concrete `Type 0` Clocked Adapters & Choice-Free `decide` Witnesses -/

/-- Two-bit conjunction language on binary words (`Type 0`). -/
def and2Word (w : PNP.BinaryMachine.Word) : Bool :=
  match w with
  | b₀ :: b₁ :: _ => b₀ && b₁
  | _ => false

/-- Concrete 3-state clocked `BinaryMachine.Program` deciding `and2Word` in at most `2` steps. -/
def and2Prog : PNP.BinaryMachine.Program :=
  [[(2, 4), (2, 0), (1, 2)],
   [(2, 4), (1, 0), (1, 0)],
   [(2, 0), (2, 0), (2, 0)]]

/-- Concrete clocked `BinaryMachine` decider witness `BMDecidableInP and2Word`. -/
theorem and2Word_bmDecidableInP : PNP.HeytingFPBinaryBridge.BMDecidableInP and2Word :=
  ⟨{ prog := and2Prog
     coeff := 2
     deg := 0
     spec := fun x => by
       cases x with
       | nil => rfl
       | cons b₀ r =>
           cases r with
           | nil => cases b₀ <;> rfl
           | cons b₁ _ => cases b₀ <;> cases b₁ <;> rfl }⟩

/-- Pure `WordExpr.PolyTimeFn` compilation of `and2Word` via `bmDecider_to_wordExpr_polyTimeFn`. -/
theorem and2Word_wordExpr_polyTimeFn :
    PNP.HeytingRefutationLattice.PolyTimeFn (fun x => [and2Word x]) :=
  PNP.HeytingFPBinaryBridge.bmDecider_to_wordExpr_polyTimeFn and2Word_bmDecidableInP

/-- Clocked `BinaryMachine` `BMPolyTimeFn` transducer compilation of `and2Word`. -/
theorem and2Word_bmPolyTimeFn :
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [and2Word x]) :=
  (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (PNP.HeytingFPBinaryBridge.bmDecider_to_coreWordExpr_polyTimeFn and2Word_bmDecidableInP)

/-- Total constant-true language on binary words (`Type 0`). -/
def constTrueWord (_ : PNP.BinaryMachine.Word) : Bool := true

/-- Concrete 2-state clocked `BinaryMachine.Program` accepting every word in `1` transition. -/
def constTrueProg : PNP.BinaryMachine.Program :=
  [[(1, 5), (1, 5), (1, 5)],
   [(1, 0), (1, 0), (1, 0)]]

/-- Concrete clocked verifier instance `ClockedVerifierFor constTrueWord` (`Type 0`). -/
def constTrueVerifier : PNP.OptimalProofSystems.ClockedVerifierFor constTrueWord where
  prog := constTrueProg
  c := 1
  k := 0
  total := fun z => ⟨true, by
    cases z with
    | nil => rfl
    | cons b _ => cases b <;> rfl⟩
  sound := fun _ _ _ => rfl
  complete := fun x _ => ⟨[], by
    cases x <;> rfl⟩

/-- `OptimalProofSystems` clocked verifier existence for `SATCertificate.satWord` paired with
the concrete `constTrueVerifier` and Heyting physical search-lattice synthesis. -/
theorem lz17_type0_clocked_and_verifier_bridge :
    PNP.HeytingFPBinaryBridge.BMDecidableInP and2Word ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun x => [and2Word x]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [and2Word x]) ∧
    Nonempty (PNP.OptimalProofSystems.ClockedVerifierFor constTrueWord) ∧
    (∃ V : PNP.OptimalProofSystems.ClockedVerifierFor PNP.SATCertificate.satWord,
      PNP.OptimalProofSystems.PolyBoundedFor V) ∧
    (∀ f : PNP.BinaryMachine.Word → PNP.BinaryMachine.Word,
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
    (∀ I J K : PNP.HeytingFPBinaryBridge.BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) :=
  ⟨and2Word_bmDecidableInP,
   and2Word_wordExpr_polyTimeFn,
   and2Word_bmPolyTimeFn,
   ⟨constTrueVerifier⟩,
   (PNP.OptimalProofSystems.inNP_iff_exists_polyBounded_verifier _).mp
     PNP.OptimalProofSystems.inNP_satWord,
   PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis.1,
   PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis.2.1⟩

/-- Choice-free kernel-checked `decide` witnesses for `lzBound`, `lzC`, `[LZ17-E1]`, `[LZ17-E3]`,
and the concrete numeric separations over quartic `s^4`, `HHL '18`, and `KLMY '21`. -/
theorem lz17_concrete_separations_decide :
    (lzBound 0 = 0 ∧ lzBound 1 = 1 ∧ lzBound 2 = 3 ∧ lzBound 3 = 4 ∧
      lzBound 4 = 7 ∧ lzBound 6 = 12) ∧
    (lzC 1 = 3 ∧ lzC 2 = 7 ∧ lzC 3 = 12) ∧
    (3 ^ 1 > 1 * 2 ^ 1 ∧ 3 ^ 2 > 1 * 2 ^ 2 ∧ 3 ^ 3 > 1 * 2 ^ 3) ∧
    (Nat.choose 4 (Nat.log 2 (11 + 1)) = 4 ∧ Nat.choose 4 (Nat.clog 2 11) = 1 ∧
      4 < 6 ∧ 1 < 6 ∧ 6 ≤ (4 + 1) ^ 3 ∧
      3 * (1 + 1) > 1 ^ 3 ∧ 3 * (2 + 1) > 2 ^ (3 * 1 * 1)) ∧
    (2 * 1 * 10 ^ 2 < 2 * (5 * (Nat.sqrt (2 ^ 10) + 1) * (Nat.log 2 (2 ^ 10 + 1) + 1) +
      (Nat.log 2 (2 ^ 10) + 1) * (Nat.log 2 (2 ^ 10 + 1) + 2) + 1)) ∧
    ((Nat.clog 2 2 + 3) ^ 4 * (4 * Nat.clog 2 2 + 1) <
      2 * (8 * 3 ^ 5 + 1) * Nat.clog 2 (2 + 1)) := by
  decide

/-! ## Section 2: Complete `LZ17AlternatingPackage` & Dominance Contrasts -/

/-- Complete formalized theorem suite for Lin–Zhang '17 (`ICALP 2017`, `arXiv:1602.06627v2`),
bundling alternating-number foundations, the Sensitivity Conjecture bound (`Theorem 13` / `1`),
deterministic cover-to-CC (`Theorem 11`), decision-tree and XOR log-rank bounds (`Theorem 14`,
`Corollary 15`, `Theorem 2`), AND log-rank bounds (`Bound 1–3`, `Theorem 3`), all verified repairs
and concrete witnesses (`[LZ17-E1]`–`[LZ17-E5]`), and dominance over quartic `s^4`, `BBCMW`,
`HHL '18`, and `KLMY '21`. -/
structure LZ17AlternatingPackage : Prop where
  endpointParity : ∀ {n : ℕ} (f : Assignment n → Bool),
    altNum f % 2 = 0 ↔ f (vecZero n) = f (allOnes n)
  fact4DegParity : ∀ {n : ℕ}, 1 ≤ n → ∀ f : Assignment n → Bool,
    f2Deg f = n ↔ Odd (Finset.univ.filter fun x : Assignment n => f x = true).card
  fact5AndCounterexample :
    (∀ {n : ℕ} (f : Assignment n → Bool), (∃ x, f x = true) →
      2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f)) ∧
    (let f : Assignment 1 → Bool := fun _ => false;
      f2Deg f = 0 ∧ fourierSparsity ℚ (boolZeroOne ℚ f) = 0 ∧
      ¬ (2 ^ f2Deg f ≤ fourierSparsity ℚ (boolZeroOne ℚ f)))
  fact7AndFact8SmallAlt :
    (∀ {n : ℕ} {f : Assignment n → Bool}, altNum f ≤ 1 →
      sens f = bs f ∧ bs f = cert f) ∧
    (∀ {n : ℕ} {f : Assignment n → Bool}, altNum f ≤ 1 →
      sens f ≤ f2Deg f)
  theorem6AndLemma12 :
    (∀ {n : ℕ} (f : Assignment n → Bool),
      HasDTDepth f (minCertClo f * f2Deg f)) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool),
      certAt f (vecZero n) ≤ altNum f * min (sens f) (f2Deg f))
  theorem13AndTheorem1Sensitivity :
    (∀ {n : ℕ} (f : Assignment n → Bool), bs f ≤ lzBound (altNum f) * sens f) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool), bs f ≤ altNum f * (altNum f + 2) * sens f)
  e4GuardReceipt :
    (∀ a b : ℕ, a ≤ b → lzBound a ≤ lzBound b) ∧
    (∀ t a : ℕ, 1 ≤ t → a ≤ 2 * t - 1 → lzBound a + 1 ≤ lzC t) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool) (x : Assignment n),
      bsAt f x = 0 → bsAt f x ≤ lzBound (altNum f) * sens f)
  theorem11AndE2Refutations :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (b : Bool)
        (C : MonoRectCover M b),
      HasCCCost M ((Nat.clog 2 C.size + 2) * (Nat.clog 2 (matRank M) + 1))) ∧
    ((∃ C1 : MonoRectCover and1Mat true,
        C1.size = 1 ∧ matRank and1Mat = 1 ∧
        Nat.log 2 C1.size * Nat.log 2 (matRank and1Mat) = 0 ∧ ¬ HasCCCost and1Mat 1) ∧
      (∃ C2 : MonoRectCover eq1Mat true,
        C2.size = 2 ∧ matRank eq1Mat = 2 ∧
        Nat.log 2 C2.size * Nat.log 2 (matRank eq1Mat) = 1 ∧ ¬ HasCCCost eq1Mat 1))
  theorem14Cor15Theorem2XOR :
    (∀ {n : ℕ} (f : Assignment n → Bool), HasDTDepth f (altNum f * (f2Deg f) ^ 2)) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool), HasDTDepth f (altNum f * sens f * f2Deg f)) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool),
      matRank (xorLift f) = fourierSparsity ℚ (boolZeroOne ℚ f) ∧
      HasCCCost (xorLift f) (2 * altNum f * (Nat.log 2 (matRank (xorLift f))) ^ 2))
  e1IterMaj3 : ∀ k : ℕ, 1 ≤ k →
    altNum (iterMaj3 k) = 1 ∧ f2Deg (iterMaj3 k) = 2 ^ k ∧
    HasDTDepth (iterMaj3 k) (3 ^ k) ∧
    (∀ d : ℕ, HasDTDepth (iterMaj3 k) d → 3 ^ k ≤ d) ∧
    ¬ HasDTDepth (iterMaj3 k) (altNum (iterMaj3 k) * f2Deg (iterMaj3 k))
  andBounds123 :
    (∀ {n : ℕ} (f : Assignment n → Bool) (b : Bool), f (allOnes n) = !b → ∀ M : ℕ,
      (∀ u : Assignment n, IsMaxTerm f u →
        ∃ C : MonoRectCover (andLift (restrictBelow f u)) b, C.size ≤ M) →
      ∃ C : MonoRectCover (andLift f) b,
        C.size ≤ (3 * (n + 1)) ^ Nat.log 2 (matRank (andLift f) + 1) * M) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool), f (vecZero n) = false → ∀ M : ℕ,
      (∀ d : Assignment n, IsMinTerm f d →
        ∃ C : MonoRectCover (andLift (negFn1 (restrictAbove f d))) false, C.size ≤ M) →
      ∃ C : MonoRectCover (andLift f) true, C.size ≤ matRank (andLift f) * M) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool) (b : Bool) (c : ℕ),
      (∃ C : MonoRectCover (andLift f) b, C.size ≤ 2 ^ c) →
      HasCCCost (andLift f) ((c + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)))
  theorem3ANDLogRank :
    (∀ {n : ℕ} (f : Assignment n → Bool),
      HasCCCost (andLift f)
        (if altNum f = 0 then 0 else (Nat.clog 2 (matRank (andLift f)) + 3) ^ (altNum f + 1))) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool), 2 ≤ n →
      HasCCCost (andLift f)
        (if altNum f = 0 then 0 else
          (Nat.clog 2 (matRank (andLift f)) + 3) ^ ((altNum f + 1) / 2 + 1) *
            (4 * Nat.clog 2 n + 1))) ∧
    (∀ {n : ℕ} (f : Assignment n → Bool),
      HasCCCost (andLift f)
        (if altNum f = 0 then 0 else
          min ((Nat.clog 2 (matRank (andLift f)) + 3) ^ (altNum f + 1))
              ((Nat.clog 2 (matRank (andLift f)) + 3) ^ ((altNum f + 1) / 2 + 1) *
                (Nat.clog 2 (3 * (n + 1)) + 1))))
  e3BinomialAndSmallN :
    band12Fn (vecZero 4) = false ∧ band12Fn (allOnes 4) = false ∧
    altNum band12Fn = 2 ∧ matRank (andLift band12Fn) = 11 ∧
    Nat.choose 4 (Nat.log 2 (matRank (andLift band12Fn) + 1)) < 6 ∧
    Nat.choose 4 (Nat.clog 2 (matRank (andLift band12Fn))) < 6 ∧
    (∀ n : ℕ, 2 ≤ n → 3 * (n + 1) ≤ n ^ 4)
  beatsQuarticAndBBCMW :
    ∀ n : ℕ, 2 ≤ n →
      altNum (orFn n) = 1 ∧ bs (orFn n) = n ∧ exactDeg (orFn n) = n ∧
      lzBound (altNum (orFn n)) * sens (orFn n) < exactDeg (orFn n) ^ 2 ∧
      lzBound (altNum (orFn n)) * sens (orFn n) < sens (orFn n) ^ 4
  beatsHHL18Uncond :
    ∀ n : ℕ, 10 ≤ n →
      let f := orFn n
      let r01 := matRank (xorLift f)
      let rSign := (xorMatrix (boolSign ℚ f)).rank
      let lzB := 2 * altNum f * (Nat.log 2 r01) ^ 2
      let hhlB := 2 * (5 * (Nat.sqrt rSign + 1) * (Nat.log 2 (rSign + 1) + 1) +
        (Nat.log 2 rSign + 1) * (Nat.log 2 (rSign + 1) + 2) + 1)
      HasCCCost (xorLift f) lzB ∧ HasCCCost (xorLift f) hhlB ∧ lzB < hhlB
  beatsKLMY21ForSmallAlt :
    ∀ {n : ℕ}, 2 ≤ n → ∀ f : Assignment n → Bool,
      altNum f ≤ 6 → 2 ≤ matRank (andLift f) →
      let r := matRank (andLift f)
      let L_lz := Nat.clog 2 r + 1
      let L_klmy := Nat.floor (3 * Real.log (max 1 r)) + 1
      HasCCCost (andLift f) ((L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1)) ∧
      HasCCCost (andLift f) (2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)) ∧
      (L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1) < 2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)

/-- Canonical witness instantiating `LZ17AlternatingPackage`. -/
theorem lz17_alternating_package : LZ17AlternatingPackage where
  endpointParity := altNum_mod_two_eq_endpoints
  fact4DegParity := fun hn f => lz17_fact4_f2Deg_eq_n_iff_odd hn f
  fact5AndCounterexample := ⟨fun f hne => lz17_fact5_two_pow_f2Deg_le_fourierSparsity f hne,
    lz17_e5_fact5_zero_counterexample⟩
  fact7AndFact8SmallAlt :=
    ⟨fun h => lz17_fact7_sens_eq_bs_eq_cert_of_alt_le_one h,
     fun h => lz17_fact8_sens_le_f2Deg_of_alt_le_one h⟩
  theorem6AndLemma12 := ⟨lz17_theorem6_dtDepth_le_minCertClo_mul_f2Deg,
    lz17_lemma12_cert_zero_le_altNum_mul_min⟩
  theorem13AndTheorem1Sensitivity := ⟨lz17_theorem13_bs_le_sens, lz17_theorem1_bs_le_sens⟩
  e4GuardReceipt := lz17_e4_monotonicity_and_guard_receipt
  theorem11AndE2Refutations :=
    ⟨lz17_theorem11_cc_le_clog_cover_mul_clog_rank, lz17_e2_and1_and_eq1_refutations⟩
  theorem14Cor15Theorem2XOR :=
    ⟨lz17_theorem14_dt_le_alt_mul_f2Deg_sq,
     lz17_corollary15_dt_le_alt_mul_sens_mul_f2Deg,
     fun f => ⟨matRank_xorLift_eq_fourierSparsity_zeroOne f, lz17_theorem2_xor_log_rank f⟩⟩
  e1IterMaj3 := lz17_e1_iterMaj3_spec
  andBounds123 :=
    ⟨fun f b htop M hsub => lz17_and_bound1_maxTerm f b htop M hsub,
     fun f hf0 M hsub => lz17_and_bound2_minTerm f hf0 M hsub,
     fun f b c hcov => (lz17_and_bound3_cc f b c hcov).1⟩
  theorem3ANDLogRank :=
    ⟨lz17_theorem3_and_log_rank_n_free,
     fun f hn => (lz17_theorem3_and_log_rank_with_log_n f).2 hn,
     lz17_theorem3_unified⟩
  e3BinomialAndSmallN :=
    let h := lz17_e3_binomial_and_small_n_refutations
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
     by simpa [h.2.2.2.2.1] using h.2.2.2.2.2.1,
     by simpa [h.2.2.2.2.1] using h.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2⟩
  beatsQuarticAndBBCMW := fun n hn =>
    let h := lz17_beats_quartic_sens_and_bbcmw_deg_sq.2 n hn
    ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  beatsHHL18Uncond := fun n hn =>
    let h := lz17_beats_hhl18_xor_uncond n hn
    ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  beatsKLMY21ForSmallAlt := lz17_beats_klmy21_for_small_alt.2

/-- **Unconditional `LZ17` vs. `HHL '18` vs. `KLMY '21` Landscape Synthesis:**
Pairs the full Lin–Zhang '17 package directly alongside live `HHL '18`
(`HHLXORProtocolToPDTReduction.ccCost_xorLift_le_uncond_sqrt_rank`) and live `KLMY '21`
(`ANDFunctionLogRankAndLiftingAtlas.klmy21_and_log_rank_lifting_package`), plus the `n`-free
constant-rank AND-function separation against `KLMY '21`. -/
theorem lz17_vs_hhl18_vs_klmy21_landscape_contrast :
    LZ17AlternatingPackage ∧
    PNP.ANDFunctionLogRankAndLiftingAtlas.KLMY21ANDLogRankLiftingPackage ∧
    (∀ {n : ℕ} (f : Assignment n → Bool),
      let rSign := (xorMatrix (boolSign ℚ f)).rank
      HasCCCost (xorLift f) (2 * (5 * (Nat.sqrt rSign + 1) * (Nat.log 2 (rSign + 1) + 1) +
        (Nat.log 2 rSign + 1) * (Nat.log 2 (rSign + 1) + 2) + 1))) ∧
    (∀ {n a : ℕ} (f : Assignment n → Bool),
      1 ≤ a → altNum f ≤ a → a + 2 ≤ sens f →
      bs f ≤ lzBound (altNum f) * sens f ∧ lzBound (altNum f) * sens f < sens f ^ 4) :=
  ⟨lz17_alternating_package,
   PNP.ANDFunctionLogRankAndLiftingAtlas.klmy21_and_log_rank_lifting_package,
   fun f => PNP.HHLXORProtocolToPDTReduction.ccCost_xorLift_le_uncond_sqrt_rank f,
   lz17_beats_quartic_sens_and_bbcmw_deg_sq.1⟩

/-! ## Section 3: Peano-Free Master Atlas & Four-Barrier Bridges -/

/-- **Peano-Free `LZ17` Alternating-Number Master Atlas (`lz17_alternating_master_atlas`):**
Carries **zero** `Consistent Peano` hypothesis! Unites `LZ17AlternatingPackage`, concrete `Type 0`
clocked decider/verifier bridges, choice-free `decide` witnesses, live `HHL '18` and `KLMY '21`
contrasts, and all four Peano-free complexity barriers (`AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.{unconditional_constructive_separations_choice_free,
seven_way_not_inP_satWord_equivalence}`). -/
theorem lz17_alternating_master_atlas :
    -- (1) Complete LZ17 package + KLMY '21 / HHL '18 landscape + Type 0 clocked witnesses
    (LZ17AlternatingPackage ∧
      PNP.ANDFunctionLogRankAndLiftingAtlas.KLMY21ANDLogRankLiftingPackage ∧
      PNP.HeytingFPBinaryBridge.BMDecidableInP and2Word ∧
      Nonempty (PNP.OptimalProofSystems.ClockedVerifierFor constTrueWord) ∧
      (∃ V : PNP.OptimalProofSystems.ClockedVerifierFor PNP.SATCertificate.satWord,
        PNP.OptimalProofSystems.PolyBoundedFor V)) ∧
    -- (2) Algebrization barrier
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
      ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
       (PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle))))) ∧
    -- (3) Razborov–Rudich Natural Proofs barrier & `switchedHardTable` anti-largeness anchor
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ n : ℕ, 4 ≤ n →
        (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
          n (2 ^ n - 1) ↔
          PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true))) ∧
    -- (4) `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` bounded-arithmetic hierarchy & unconditional `V⁰` LB wall
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- (5) Unconditional constructive separations & `SAT` equivalence
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hL := lz17_vs_hhl18_vs_klmy21_landscape_contrast
  have hT := lz17_type0_clocked_and_verifier_bridge
  have hAlg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hPich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hCore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨⟨hL.1, hL.2.1, hT.1, hT.2.2.2.1, hT.2.2.2.2.1⟩,
    ⟨hAlg.1, hAlg.2.1⟩,
    ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
     fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn⟩,
    ⟨hPich.1.1, hPich.1.2.1, hPich.1.2.2.1, hPich.1.2.2.2.1, hPich.1.2.2.2.2.2⟩,
    ⟨hCore.2.1, h7.1⟩⟩

/-! ## Section 4: Single Strictly Isolated `Peano`-Guarded Grand Capstone -/

/-- **Grand Capstone (`lz17_alternating_and_barriers_grand_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
final theorem, uniting:
1. The complete Peano-free Lin–Zhang '17 Alternating-Number Atlas (`lz17_alternating_master_atlas`);
2. The `Peano`-consistent anti-largeness and Gödel-incompleteness theorems of
   `NaturalProofsBarrier`;
3. The full four-barrier and escape-route synthesis of `GrandBarrierSynthesis`. -/
theorem lz17_alternating_and_barriers_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty LZ17AlternatingPackage ∧
    Nonempty PNP.ANDFunctionLogRankAndLiftingAtlas.KLMY21ANDLogRankLiftingPackage ∧
    ((∀ n : ℕ, PNP.NaturalProofsBarrier.switchedCollapseTrigger n = false) ∧
      (∀ n S : ℕ, PNP.NaturalProofsBarrier.switchedHardTable n S =
        PNP.ConstructiveKarpLipton.firstHardTable n S) ∧
      (∀ n S : ℕ, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S)) ∧
    ((∀ K : ℕ, FFL.FirstOrder.Arithmetic.Peano ⊢
        ∼ PNP.FiniteObstruction.boundedProofLE K) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardBlueprintSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.BinaryMachine.Word) (m T : ℕ) (w : PNP.BinaryMachine.Word),
        w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.BinaryMachine.Word) (m T : ℕ),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) :=
  let hM := lz17_alternating_master_atlas
  let hnat := PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat
  let hpa := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  let h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hM.1.1⟩,
   ⟨hM.1.2.1⟩,
   hnat,
   ⟨hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1⟩,
   h4.1.2⟩

end PNP.LZ17AlternatingComplexityAtlas
