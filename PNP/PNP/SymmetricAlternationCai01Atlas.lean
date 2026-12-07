/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Symmetric Alternation (`S_2^P ⊆ ZPP^{NP}`) Cross-Module Atlas (Cai 2001)

This atlas connects the concrete formalization of Jin-Yi Cai, *"`S_2^P ⊆ ZPP^{NP}`"*,
*Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science (FOCS '01)*,
pp. 620–628 (2001), `doi:10.1109/sfcs.2001.959938`, to five live public modules of the
`PNP` repository without introducing any custom axioms or abstract complexity-class wrappers:

1. **Finite-Automata Bridge (`cai01_finite_automata_bridge`):** Every explicit finite word list
   `ws : List Word` has a concrete product-union DFA (`FiniteAutomata.list_language_regular`)
   whose executable decider `FiniteAutomata.decideWord ws` sits in the concrete inclusion chain
   `InP ⊆ InMA ⊆ InSym2P ⊆ InZPPNP ∩ InSigma2 ∩ InPi2 ⊆ InPH`.
2. **Computable Peano Proof Bridge (`cai01_computable_peano_proof_bridge`):** Connects the
   primitive-recursive Tait/LK2 Peano proof checker (`ComputablePeanoProof.checkProofPeanoNat_iff`,
   `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`) with polynomial-length proof
   verification, showing that every polynomially bounded `InP` proof verifier defines a language
   in `InNP ⊆ InSym2P ⊆ InZPPNP`.
3. **Alternating-Time & `PSPACE` Bridge (`cai01_cks_aptime_pspace_bridge`):** Embeds every
   `L ∈ InSym2P` (via `InSym2P ⊆ InSigma2 ∩ InPi2`) into Chandra–Kozen–Stockmeyer bounded
   alternation (`CKSAPTimeEqPSPACETheorem.QPred`, `sigmaATM`, and `sigma_in_dspace` with
   linearly bounded DFS branch stack), paired with `CKSAPTimeEqPSPACETheorem.alogspace_p_simulations`.
4. **Self-Reducible `PSPACE` (`TQBF`) Contrast Bridge (`cai01_self_reducible_pspace_bridge`):**
   Contrasts Cai's sharp Karp–Lipton collapse (`NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}`) against the
   self-reducible `PSPACE` (`TQBF`) regime (`SelfReduciblePSPACE.passesQBFLocalTests_iff_correct`,
   `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`, and `no_uniform_qbf_collapsing_solver`).
5. **Grand Atlas Synthesis (`cai01_grand_atlas_synthesis`):** Unites Cai's flagship inclusion
   `S_2^P ⊆ ZPP^{NP}` (with arbitrary `2^{-t}` abstention amplification), the sharp Karp–Lipton
   collapse `NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}`, promise-symmetry and deterministic-vs-randomized
   sharpness, kernel-checked finite witnesses, and strictly non-wrapper unconditional separations
   and four-barrier results from `GrandBarrierSynthesis`.

## Honest Scope Notes

- All polynomial-time verifiers, oracle query generators, and output decoders in this stack are
  concrete clocked transducers (`CorePolyTimeFn`, proven equivalent to physical `BinaryMachine`
  polynomial time `InBM_P`), and `ZPP^{NP}` is formalized over concrete finite coin spaces
  `Fin (2 ^ r(|x|))` with exact rational probabilities `acceptFrac : ℚ`.
- The Karp–Lipton collapse `NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}` is conditional on
  `ConstructiveKarpLipton.InPPoly`; both unrelativized `S_2^P =? P` and `NP ⊆? P/poly` remain
  open problems and are not claimed to be resolved here.
-/

set_option autoImplicit false

namespace PNP.SymmetricAlternationCai01Atlas

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_eq core_fst core_snd
  core_pair core_comp)
open PNP.Cai01SymAltAndZPPNPCore
open PNP.Cai01IterativeGameLearningCore
open PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem

/-! ## Section 1: Finite-Automata Bridge -/

/-- The executable finite-list DFA decider `FiniteAutomata.decideWord ws` belongs to concrete
`InP` for every explicit finite word list `ws : List Word`. -/
theorem decideWord_inP (ws : List Word) : InP (PNP.FiniteAutomata.decideWord ws) := by
  induction ws with
  | nil =>
      exact (core_const [false]).of_eq fun x => by
        have h : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
          cases hd : PNP.FiniteAutomata.decideWord ([] : List Word) x with
          | false => rfl
          | true => exact absurd ((PNP.FiniteAutomata.decideWord_iff [] x).mp hd) (by simp)
        simp [h]
  | cons w tl ih =>
      exact (core_orBool (core_eq core_id (core_const w)) ih).of_eq fun x => by
        congr 1
        rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq,
          PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.decideWord_iff, List.mem_cons]

/-- **Bridge 1 (`cai01_finite_automata_bridge`):** Every explicit finite word list `ws` is
recognized by a concrete compiled DFA (`Language.IsRegular`) and its executable decider sits
inside `InP ⊆ InMA ⊆ InSym2P ⊆ InZPPNP ∩ InSigma2 ∩ InPi2 ⊆ InPH`. -/
theorem cai01_finite_automata_bridge (ws : List Word) :
    Language.IsRegular ({x : Word | x ∈ ws} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord ws x = true ↔ x ∈ ws) ∧
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    InMA (PNP.FiniteAutomata.decideWord ws) ∧
    InSym2P (PNP.FiniteAutomata.decideWord ws) ∧
    InZPPNP (PNP.FiniteAutomata.decideWord ws) ∧
    InSigma2 (PNP.FiniteAutomata.decideWord ws) ∧
    InPi2 (PNP.FiniteAutomata.decideWord ws) ∧
    InPH (PNP.FiniteAutomata.decideWord ws) := by
  have hP := decideWord_inP ws
  have hMA := inNP_subset_inMA (inP_subset_inNP hP)
  have hS2 := inMA_subset_inSym2P hMA
  have hZ := cai2001_s2p_subset_zpp_np hS2
  have hSig2 := inSym2P_subset_inSigma2 hS2
  have hPi2 := inSym2P_subset_inPi2 hS2
  have hPH : InPH (PNP.FiniteAutomata.decideWord ws) := ⟨2, hSig2⟩
  exact ⟨PNP.FiniteAutomata.list_language_regular ws, PNP.FiniteAutomata.decideWord_iff ws,
    hP, hMA, hS2, hZ, hSig2, hPi2, hPH⟩

/-! ## Section 2: Computable Peano Proof Bridge -/

/-- Bounded-length existential proof language for a concrete verifier `V` and polynomial proof
length bound `m`. -/
def boundedProofLang (V : Lang) (m : PolyExpr) : Lang := fun x =>
  decide (∃ π : Fin (2 ^ m.eval x.length), V (pairWord x (wordOfFin (m.eval x.length) π)) = true)

open scoped FFL.FirstOrder.Arithmetic in
/-- **Bridge 2 (`cai01_computable_peano_proof_bridge`):** Pairs the primitive-recursive Peano
proof verifier (`ComputablePeanoProof.checkProofPeanoNat_iff`, `primrecPred_proof_peano`,
`checkProofBlueprint_eval_nat`) with the concrete complexity inclusion showing that every
polynomially bounded `InP` proof verifier defines a language in `InNP ⊆ InSym2P ⊆ InZPPNP`. -/
theorem cai01_computable_peano_proof_bridge :
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ (V : Lang) (m : PolyExpr), InP V →
      InNP (boundedProofLang V m) ∧
      InSym2P (boundedProofLang V m) ∧
      InZPPNP (boundedProofLang V m)) := by
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat,
    fun V m hV => ?_⟩
  have hNP : InNP (boundedProofLang V m) := by
    refine ⟨m, V, hV, fun x => ?_⟩
    simp only [boundedProofLang, decide_eq_true_eq]
    constructor
    · rintro ⟨π, hπ⟩
      exact ⟨wordOfFin (m.eval x.length) π, wordOfFin_length _ _, hπ⟩
    · rintro ⟨y, hylen, hy⟩
      refine ⟨finOfWord (m.eval x.length) y hylen, ?_⟩
      simpa [wordOfFin_finOfWord] using hy
  have hS2 : InSym2P (boundedProofLang V m) := inNP_subset_inSym2P hNP
  exact ⟨hNP, hS2, cai2001_s2p_subset_zpp_np hS2⟩

/-! ## Section 3: Chandra–Kozen–Stockmeyer Alternating-Time & `PSPACE` Bridge -/

/-- Pads a `Σ_2^P` verifier `V` onto uniform block length `M = max m₁ m₂` for CKS `QPred`
evaluation. -/
def cksSigma2Pred (V : Lang) (x : Word) (m₁ m₂ : Nat) : List (List Bool) → Bool
  | [y, z] => V (pairWord (pairWord x (y.take m₁)) (z.take m₂))
  | _ => false

/-- **Bridge 3 (`cai01_cks_aptime_pspace_bridge`):** Every `L ∈ InSym2P` belongs to
`InZPPNP ∩ InSigma2 ∩ InPi2`, and its `Σ_2^P` matrix embeds directly into CKS 2-block
alternating computation (`CKSAPTimeEqPSPACETheorem.QPred`, `sigmaATM`, `sigma_in_dspace`) with
deterministic DFS stack depth `≤ 2 * (m(|x|) + 1)` and binary branch indices `< 2`. -/
theorem cai01_cks_aptime_pspace_bridge :
    (∀ L : Lang, InSym2P L →
      InZPPNP L ∧ InSigma2 L ∧ InPi2 L ∧
      ∃ (m : PolyExpr) (V : Lang), InP V ∧
        ∀ x : Word,
          let mN := m.eval x.length
          let Vx := cksSigma2Pred V x mN mN
          (L x = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred mN Vx 2 true []) ∧
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM mN Vx)
              ⟨2, true, [], []⟩ (2 * (mN + 1)) [] = true ↔ L x = true) ∧
          (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM mN Vx)
              ⟨2, true, [], []⟩ (2 * (mN + 1)) [] t' q →
            q.length ≤ 2 * (mN + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  refine ⟨fun L hS2 => ?_, PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩
  refine ⟨cai2001_s2p_subset_zpp_np hS2, inSym2P_subset_inSigma2 hS2, inSym2P_subset_inPi2 hS2, ?_⟩
  rcases hS2 with ⟨m, V, hV, hspec⟩
  refine ⟨m, V, hV, fun x => ?_⟩
  let mN := m.eval x.length
  let Vx := cksSigma2Pred V x mN mN
  have hQPred : L x = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred mN Vx 2 true [] := by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append,
      Vx, cksSigma2Pred]
    constructor
    · intro hT
      rcases (hspec x).1 hT with ⟨y, hylen, hy⟩
      refine ⟨y, hylen, fun z hzlen => ?_⟩
      have hty : y.take mN = y := List.take_of_length_le (le_of_eq hylen)
      have htz : z.take mN = z := List.take_of_length_le (le_of_eq hzlen)
      rw [hty, htz]
      exact hy z hzlen
    · rintro ⟨y, hylen, hy⟩
      cases hLx : L x with
      | true => rfl
      | false =>
          rcases (hspec x).2 hLx with ⟨z, hzlen, hz⟩
          have ht := hy z hzlen
          have hty : y.take mN = y := List.take_of_length_le (le_of_eq hylen)
          have htz : z.take mN = z := List.take_of_length_le (le_of_eq hzlen)
          rw [hty, htz, hz y hylen] at ht
          cases ht
  have hd := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace mN Vx 2 true
  exact ⟨hQPred, hd.1.trans hQPred.symm, hd.2⟩

/-! ## Section 4: Self-Reducible `PSPACE` (`TQBF`) Contrast Bridge -/

/-- **Bridge 4 (`cai01_self_reducible_pspace_bridge`):** Contrasts Cai's sharp Karp–Lipton
collapse (`NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}`) against the self-reducible `PSPACE` (`TQBF`)
regime, uniting exact 3-call Bellman local testing (`passesQBFLocalTests_iff_correct`), strict
length shrinkage under restriction (`encodeQBF_restrict_length_lt`), exact decoding
(`decodeQBF_encodeQBF`), and unconditional uniform-oracle refutation
(`no_uniform_qbf_collapsing_solver`). -/
theorem cai01_self_reducible_pspace_bridge :
    ((∀ L : Lang, InNP L → PNP.ConstructiveKarpLipton.InPPoly L) →
      (∀ L : Lang, InPH L ↔ InSym2P L) ∧ (∀ L : Lang, InPH L → InZPPNP L)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) ∧
    ¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x) :=
  ⟨fun h => let hc := cai2001_karp_lipton_to_s2p_and_zppnp h; ⟨hc.2.1, hc.2.2⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Grand Atlas Synthesis -/

/-- **Bridge 5 / Grand Atlas Synthesis (`cai01_grand_atlas_synthesis`):** Unites the complete
Cai (2001) symmetric-alternation stack (`S_2^P ⊆ ZPP^{NP}`, `MA ⊆ S_2^P ⊆ ZPP^{NP}`, arbitrary
`2^{-t}` abstention amplification, sharp Karp–Lipton collapse `NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}`,
promise-symmetry and deterministic-vs-randomized sharpness, and kernel-checked finite witnesses)
with strictly non-wrapper unconditional separations (`satActiveVars = sat`,
`diagonalHardLang ∉ P/poly`) and the four-barrier synthesis from `GrandBarrierSynthesis`. -/
theorem cai01_grand_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Cai (2001) Flagship Inclusion `MA ⊆ S_2^P ⊆ ZPP^{NP}` + symmetry + amplification:
    ((∀ L : Lang, InSym2P L → InZPPNP L) ∧
      (∀ L : Lang, InMA L → InSym2P L ∧ InZPPNP L) ∧
      (∀ L : Lang, InSym2P (fun x => !L x) ↔ InSym2P L) ∧
      (∀ L : Lang, InZPPNP (fun x => !L x) ↔ InZPPNP L)) ∧
    -- (2) Cai (2001) Sharp Karp–Lipton Collapse `NP ⊆ P/poly → PH = S_2^P ⊆ ZPP^{NP}`:
    ((∀ L : Lang, InNP L → PNP.ConstructiveKarpLipton.InPPoly L) →
      (∀ L : Lang, InSigma2 L → InSym2P L) ∧
      (∀ L : Lang, InPH L ↔ InSym2P L) ∧
      (∀ L : Lang, InPH L → InZPPNP L)) ∧
    -- (3) Promise-symmetry sharpness, deterministic-vs-randomized sharpness, and `decide` witnesses:
    ((¬HasAllOneRow idMat2 ∧ ¬HasAllZeroCol idMat2 ∧ ¬Sym2GamePromise idMat2) ∧
      (∀ m : Nat, 1 ≤ m →
        HasAllZeroCol (triMat (2 ^ m)) ∧
        (∀ t < 2 ^ m, (Surv (triMat (2 ^ m)) (advCols (2 ^ m) t)).card = 2 ^ m - t) ∧
        acceptFrac (fun _ coins => (caiLearnGame m (triMat (2 ^ m)) coins).isNone) [] (caiCoins m) ≤
          (1 : ℚ) / 2) ∧
      (HasAllOneRow yesMat4 ∧ HasAllZeroCol noMat4 ∧
        acceptCount (fun _ h => isolatesAt 2 2 ({0, 1} : Finset (Fin 4)) 0 h) [] 6 = 12)) ∧
    -- (4) Strictly non-wrapper `GrandBarrierSynthesis` constructive core (`.1`, `.2.1`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) Non-extensional tableau compilation & Razborov–Rudich natural-proofs barrier:
    ((∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hwit := cai01_kernel_checked_witnesses
  refine ⟨⟨fun _ h => cai2001_s2p_subset_zpp_np h,
      fun _ h => cai2001_ma_subset_s2p_subset_zpp_np h,
      inSym2P_compl_iff, inZPPNP_compl_iff⟩,
    cai2001_karp_lipton_to_s2p_and_zppnp,
    ⟨promise_symmetry_sharpness_2x2,
      fun m hm => let hs := deterministic_vs_random_sharpness m hm; ⟨hs.1, hs.2.2.1, hs.2.2.2.2⟩,
      ⟨hwit.1.1, hwit.2.1.1, hwit.2.2.2.2.1⟩⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨hbar.1.2, hbar.2.1.1⟩⟩

end PNP.SymmetricAlternationCai01Atlas
