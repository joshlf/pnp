/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.Nisan91AC0DesignCore
import PNP.OS17PseudodeterministicModelCore
import PNP.OS17PSPACEWinWinAndNWGeneratorCore
import PNP.OS17SubexpConstructionsAndSharpnessTheorem
import PNP.SelfReduciblePSPACE

/-!
# Oliveira–Santhanam (`2017`) Subexponential Pseudodeterministic Constructions Atlas

This module is the fourth and capstone module formalizing Igor C. Oliveira and Rahul Santhanam,
*Pseudodeterministic Constructions in Subexponential Time*, in *Proceedings of the 49th Annual ACM
SIGACT Symposium on Theory of Computing (STOC '17)*, pp. 619–631, ACM, 2017
(`doi:10.1145/3055399.3055500`).

It connects the three core Oliveira–Santhanam modules to five live public modules in `PNP`,
isolating the arithmetic consistency assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly to Bridge 5 and the unified atlas theorem:

1. **Bridge 1 — `PNP.Nisan91AC0DesignCore` (`os17_bridge_nisan91_design_and_hsg`):**
   Unites Nisan's polynomial-graph combinatorial design (`polyDesignFull`) and Yao next-bit hybrid
   averaging (`yao_hybrid_next_bit_predictor`) with Oliveira–Santhanam's subexponential hitting-set
   generator (`os17PolyDesign`, `nwGen_hits_b2_of_avgCaseHard`, and `iw01_uniform_nw_sampler_success_prob`).
2. **Bridge 2 — `PNP.SelfReduciblePSPACE` (`os17_bridge_self_reducible_pspace`):**
   Connects prenex `QBF` downward self-reducibility (`evalQBF`, `qbfLocalTest`,
   `passesQBFLocalTests_iff_correct`, `combineQBFCandidates_correct`) with Oliveira–Santhanam's
   Case-1 zero-error pseudodeterministic lexicographically-first witness assembly
   (`qbf_dsr_localCheck_exact`, `zppBitOracle_to_zeroErrorPseudoDet`).
3. **Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`os17_bridge_cks_aptime_eq_pspace`):**
   Connects the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulations (`aptime_pspace_simulations`,
   `qbfATM_eval`, `qbf_in_dspace`) with the concrete polynomial-space `lexFirstBitDTM` construction
   for every `P`-checkable property (`isDTimeCheckable_lexFirstBit_in_pspace`).
4. **Bridge 4 — `PNP.FiniteAutomata` (`os17_bridge_finite_automata_density_contrast`):**
   Contrasts finite-support `O(1)`-state regular properties (`compile`, `decideWord`,
   `list_language_regular`) with dense `P`-checkable properties: any finite word list `words` is
   regular and has count at most `words.length` (hence fails `1/2`-density for all large `n`),
   while its complement `fun x => !decideWord words x` is unconditionally `1/2`-dense for all
   `n ≥ words.length + 1` (and `isNBitPrime` achieves `1 / (12 * n)` density for all `n ≥ 4`).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`os17_bridge_grand_barrier_synthesis`):**
   Unites Oliveira–Santhanam's unconditional `i.o.-SUBEXP` win-win and Chebyshev prime density with
   the non-hierarchy constructive separations (`satActiveVars_eq_sat`,
   `¬ InPPoly diagonalHardLang`) and barrier contrasts (white-box non-extensionality,
   Razborov–Rudich natural proofs vs. `firstHardTable` anti-largeness, and Williams's frontier).
6. **Unified Capstone Theorem (`oliveira_santhanam_2017_subexp_pseudodeterministic_atlas`):**
   Packages the unconditional hardness-vs-HSG dichotomy, the `UniformPSPACECollapseBridge`
   `i.o.-SUBEXP` zero-error pseudodeterministic theorem, Chebyshev's `n`-bit prime density and
   prime-construction corollary, all four executable sharpness witnesses, and all five public
   `PNP` bridges into a single theorem.
-/

set_option autoImplicit false

namespace PNP.PseudodeterministicSubexpOS17Atlas

open PNP.OS17PseudodeterministicModelCore
open PNP.OS17PSPACEWinWinAndNWGeneratorCore
open PNP.OS17SubexpConstructionsAndSharpnessTheorem
open PNP.Nisan91AC0DesignCore
open PNP.SelfReduciblePSPACE
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis

/-! ## Bridge 1: `PNP.Nisan91AC0DesignCore` — Algebraic Designs, Yao Hybrids, and OS17 NW HSG -/

/-- **Bridge 1 (`os17_bridge_nisan91_design_and_hsg`):**
Connects Nisan's `polyDesignFull` and `yao_hybrid_next_bit_predictor` from `PNP.Nisan91AC0DesignCore`
directly with Oliveira–Santhanam's Bertrand prime-scale design `os17PolyDesign`, the average-case
hardness-to-hitting theorem `nwGen_hits_b2_of_avgCaseHard`, and the IW01 uniform NW sampler bound
`iw01_uniform_nw_sampler_success_prob`. -/
theorem os17_bridge_nisan91_design_and_hsg {k c n : Nat} (hk : 1 ≤ k) (hn : os17DesignThreshold k ≤ n)
    (F : (m : Nat) → (Fin m → Bool) → Bool) :
    -- (1) Explicit Bertrand prime-scale polynomial-graph design parameters:
    (Nat.Prime (os17PrimeScale k n) ∧
      n ≤ os17PrimeScale k n ^ (4 * k + 1) ∧
      ∀ i j : Fin n, i ≠ j →
        ((os17PolyDesign hk hn).sets i ∩ (os17PolyDesign hk hn).sets j).card ≤ 4 * k) ∧
    -- (2) Yao next-bit hybrid averaging on any generator `G` (`m ≥ 1`):
    (∀ {t m : Nat}, 1 ≤ m → ∀ (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool),
      ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
        distAdv G E / (m : ℚ) ≤
          genProb G (fun y => Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
            (1 : ℚ) / 2) ∧
    -- (3) Average-case hardness at `n ≥ 1` forces `os17PolyDesign` NW generator to hit every
    --     dense small `B2Circuit`, and unconditionally the IW01 Markov sampler guarantees a
    --     `distAdv / (2n)` fraction of good suffixes for any distinguisher `E`:
    (1 ≤ n →
      (IsOS17AvgCaseHardAt F k c n →
        ∀ B : PNP.NearMaxCircuitAndLinearBounds.B2Circuit,
          B.WellFormed → B.varCount = n → B.size ≤ (n + 1) ^ (c + 2) →
          2 ^ n ≤ (n + 1) ^ c * countSatisfying B.eval n →
            ∃ z : Fin (2 ^ (os17PrimeScale k n * os17PrimeScale k n)),
              B.eval (vecToList (PNP.HardnessVsRandomnessNW.nwGen (os17PolyDesign hk hn).sets
                (F (os17PrimeScale k n)) (finPowToVec z))) = true) ∧
      (∀ E : (Fin n → Bool) → Bool,
        let G := PNP.HardnessVsRandomnessNW.nwGen (os17PolyDesign hk hn).sets
          (F (os17PrimeScale k n))
        ∃ (i : Fin n) (flip : Bool),
          let acc : (Fin n → Bool) → ℚ := fun r =>
            genProb G (fun y => Nisan91AC0DesignCore.nextBitPred E flip i r y == y i)
          distAdv G E / (2 * n : ℚ) ≤
            ((Finset.univ.filter
                (fun r : Fin n → Bool =>
                  (1 : ℚ) / 2 + distAdv G E / (2 * n : ℚ) ≤ acc r)).card : ℚ) /
              (2 ^ n : ℚ))) := by
  have hbounds := os17PrimeScale_bounds hk hn
  refine ⟨⟨hbounds.1, hbounds.2.2.2.2.1, fun i j hij => (os17PolyDesign hk hn).inter_le i j hij⟩,
    fun hm G E => yao_hybrid_next_bit_predictor hm G E,
    fun hn1 =>
      ⟨fun hHard B hwf hvc hsz hdense =>
         nwGen_hits_b2_of_avgCaseHard hn1 (os17PolyDesign hk hn) hHard B hwf hvc hsz hdense,
       fun E => iw01_uniform_nw_sampler_success_prob hn1
         (PNP.HardnessVsRandomnessNW.nwGen (os17PolyDesign hk hn).sets
           (F (os17PrimeScale k n))) E⟩⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` — Downward Self-Reducibility and Zero-Error Assembly -/

/-- **Bridge 2 (`os17_bridge_self_reducible_pspace`):**
Unites prenex `QBF` local Bellman self-verification (`passesQBFLocalTests_iff_correct`,
`combineQBFCandidates_correct`) from `PNP.SelfReduciblePSPACE` with the downward-self-reducible
certification lemma (`qbf_dsr_localCheck_exact`) and Oliveira–Santhanam's zero-error
pseudodeterministic witness assembly (`zppBitOracle_to_zeroErrorPseudoDet`). -/
theorem os17_bridge_self_reducible_pspace :
    -- (1) Local Bellman check equivalence on prenex `QBF`:
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    -- (2) Finite candidate combiner soundness:
    (∀ rs : List BoundedQBFCandidate,
      (∃ r ∈ rs, ∀ qs f, qbfLocalTest r qs f = true) →
        ∀ qs f, combineQBFCandidates rs qs f = some (evalQBF qs f)) ∧
    -- (3) Downward-self-reducible bounded-depth certification:
    (∀ (cand : BoundedQBFCandidate) (d : Nat),
      (∀ qs f, qs.length ≤ d → qbfLocalTest cand qs f = true) →
      ∀ qs f, qs.length ≤ d → cand qs f = some (evalQBF qs f)) ∧
    -- (4) Any zero-error `lexFirstBit` bit-oracle yields `a.e.` zero-error pseudodeterministic
    --     witness construction preserving polynomial time:
    (∀ (Q : StringProp) (n₀ : Nat) (num den : Nat → Nat),
      IsDensePropertyFrom Q n₀ num den → (∀ n, n₀ ≤ n → 0 < num n) →
      ∀ B : ZeroErrorRandBitOracle (lexFirstBit Q),
        (IsPolyBound B.timeBound → IsPolyBound (assembleFromZeroError B).timeBound) ∧
        ∀ n : Nat, max n₀ B.threshold ≤ n →
          ∃ y : List Bool, lexFirstWitness Q n = some y ∧
            IsZeroErrorPseudoDetAt (assembleFromZeroError B) Q n y) :=
  ⟨passesQBFLocalTests_iff_correct,
   combineQBFCandidates_correct,
   qbf_dsr_localCheck_exact,
   fun _ _ _ _ hDense hNum B => zppBitOracle_to_zeroErrorPseudoDet hDense hNum B⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `APTIME = PSPACE` and Concrete `lexFirstBitDTM` -/

/-- **Bridge 3 (`os17_bridge_cks_aptime_eq_pspace`):**
Unites the Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulations and `TQBF ∈ ATIME(n) ∩ PSPACE`
from `PNP.CKSAPTimeEqPSPACETheorem` with the concrete polynomial-space machine `lexFirstBitDTM`
computing the canonical lexicographically first witness of every `P`-checkable property. -/
theorem os17_bridge_cks_aptime_eq_pspace :
    -- (1) `APTIME ⊆ PSPACE` path-replay evaluator, `PSPACE ⊆ NPSPACE`, `APTIME` complementation:
    ((∀ L, APTIME L → ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
        ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PSPACE L → NPSPACE L) ∧
      (∀ L, APTIME L → APTIME (fun x => !L x))) ∧
    -- (2) `TQBF` in alternating linear time and linear-stack `PSPACE`:
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval qbfATM ⟨qs, f⟩ qs.length [] = evalQBF qs f) ∧
    -- (3) Every `DTIME(O(n^c))`-checkable property `Q` has a concrete polynomial-space `lexFirstBit`
    --     deterministic machine:
    (∀ (c : Nat) (Q : StringProp), IsDTimeCheckable c Q →
      ∃ (k C : Nat) (QState Γ : Type) (_ : Fintype QState) (_ : DecidableEq QState)
        (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.PippengerFischerObliviousTMCore.MultiTapeTM k QState Γ),
        let T : Nat → Nat := fun n => C * (n + 1) ^ c + C
        IsPolyBound (fun n => n + Nat.size (T n) + k * (n + 2 * T n + 1) + 2) ∧
        ∀ (n i : Nat),
          (lexFirstBitDTM M (T n) n i).run (2 ^ n * (T n + 1)) (lexFirstBitInit M n) =
            lexFirstBit Q n i ∧
          (lexFirstBitDTM M (T n) n i).toATM.SpaceBound (LexSearchCfg.spaceUsed n (T n))
            (n + Nat.size (T n) + k * (n + 2 * T n + 1) + 2) (lexFirstBitInit M n)) :=
  ⟨aptime_pspace_simulations,
   fun qs f => ⟨qbfATM_eval qs f, (qbf_in_dspace qs f).1⟩,
   fun _ _ hQ => isDTimeCheckable_lexFirstBit_in_pspace hQ⟩

/-! ## Bridge 4: `PNP.FiniteAutomata` — Regular Finite-Support vs. Dense Properties Contrast -/

private theorem two_mul_le_two_pow_of_le (w n : Nat) (h : w + 1 ≤ n) : 2 * w ≤ 2 ^ n := by
  have h1 : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have h2 : 2 ^ (w + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h
  have h3 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ, mul_comm]
  omega

/-- **Bridge 4 (`os17_bridge_finite_automata_density_contrast`):**
Contrasts finite-support regular languages compiled by `PNP.FiniteAutomata.compile` with dense
`P`-checkable properties:
1. Every explicit finite word list `words : List (List Bool)` is regular (`list_language_regular`)
   and decided executably by `decideWord words` (`decideWord_iff`);
2. At every length `n`, `countSatisfying (decideWord words) n ≤ words.length`, so no finite-support
   regular language can maintain `1 / 2`-density once `2 * words.length < 2 ^ n`;
3. Conversely, the complement property `fun x => !decideWord words x` is unconditionally `1 / 2`-dense
   for all `n ≥ words.length + 1`, matching the density regime of `isNBitPrime` (`1 / (12 * n)` for
   all `n ≥ 4`). -/
theorem os17_bridge_finite_automata_density_contrast (words : List (List Bool)) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ input : List Bool, decideWord words input = true ↔ input ∈ words) ∧
    (∀ n : Nat, countSatisfying (decideWord words) n ≤ words.length) ∧
    IsDensePropertyFrom (fun x => !decideWord words x) (words.length + 1)
      (fun _ => 1) (fun _ => 2) ∧
    IsDensePropertyFrom isNBitPrime 4 (fun _ => 1) (fun n => 12 * n) := by
  have hcnt_le : ∀ n : Nat, countSatisfying (decideWord words) n ≤ words.length := by
    intro n
    unfold countSatisfying
    let S := Finset.univ.filter (fun idx : Fin (2 ^ n) => decideWord words (finToBits n idx) = true)
    have hmap : S.image (finToBits n) ⊆ words.toFinset := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hx
      have hd := (Finset.mem_filter.mp hidx).2
      exact List.mem_toFinset.mpr ((decideWord_iff words _).mp hd)
    have hinj : Set.InjOn (finToBits n) (S : Set (Fin (2 ^ n))) := by
      intro a _ b _ hab
      have hval := congrArg bitsToNat hab
      rw [bitsToNat_finToBits, bitsToNat_finToBits] at hval
      exact Fin.ext hval
    calc S.card = (S.image (finToBits n)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ words.toFinset.card := Finset.card_le_card hmap
      _ ≤ words.length := List.toFinset_card_le words
  refine ⟨list_language_regular words, decideWord_iff words, hcnt_le, ?_,
    nBitPrimes_isDensePropertyFrom⟩
  intro n hn
  refine ⟨by dsimp only; omega, ?_⟩
  have hpart : countSatisfying (decideWord words) n +
      countSatisfying (fun x => !decideWord words x) n = 2 ^ n := by
    unfold countSatisfying
    have hdisj : Disjoint
        (Finset.univ.filter (fun idx : Fin (2 ^ n) => decideWord words (finToBits n idx) = true))
        (Finset.univ.filter (fun idx : Fin (2 ^ n) =>
          (!decideWord words (finToBits n idx)) = true)) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      simp [hb1] at hb2
    have hunion :
        Finset.univ.filter (fun idx : Fin (2 ^ n) => decideWord words (finToBits n idx) = true) ∪
        Finset.univ.filter (fun idx : Fin (2 ^ n) =>
          (!decideWord words (finToBits n idx)) = true) = Finset.univ := by
      ext idx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases decideWord words (finToBits n idx) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle := hcnt_le n
  have h2w := two_mul_le_two_pow_of_le words.length n hn
  dsimp only
  omega

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Barriers, Anti-Largeness, and OS17 Win-Win -/

/-- **Bridge 5 (`os17_bridge_grand_barrier_synthesis`):**
Unites Oliveira–Santhanam's unconditional hardness-vs-HSG dichotomy and Chebyshev `n`-bit prime
density with the non-hierarchy constructive separations (`satActiveVars_eq_sat`,
`¬ InPPoly diagonalHardLang`) and barrier contrasts (white-box non-extensionality, Razborov–Rudich
natural proofs vs. `firstHardTable` anti-largeness with `uniformHits = 1`, and Williams's
algorithmic lower-bound frontier) from `PNP.GrandBarrierSynthesis`. The arithmetic consistency
premise `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this
bridge and the unified atlas theorem below. -/
theorem os17_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c : Nat} (hk : 1 ≤ k) (C_F : Nat) :
    -- (1) OS17 unconditional hardness-vs-subexponential-HSG dichotomy:
    ((∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ IsOS17AvgCaseHardAt F k c n) ∨
      (∀ (Q : StringProp) (checkTime : Nat → Nat),
        IsDTimeCheckable c Q → IsInvPolyDense Q c → IsPolyBound checkTime →
          let P := os17NWSearchProg F k C_F Q checkTime
          IsSubexpTimeBound k P.timeBound ∧
          SolvesDetIO P Q ∧
          SolvesZeroErrorPseudoDetIO (detToRandSearchProg P) Q)) ∧
    -- (2) Elementary Chebyshev `n`-bit prime density:
    (∀ n : Nat, 4 ≤ n → 2 ^ n ≤ 12 * n * countSatisfying isNBitPrime n) ∧
    -- (3) Constructive separations from `GrandBarrierSynthesis` (strictly non-hierarchy conjuncts):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier contrasts from `GrandBarrierSynthesis` (non-extensionality,
    --     Razborov–Rudich natural proofs vs. `firstHardTable` anti-largeness, Williams frontier):
    ((∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : Nat → Nat} (E : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure E invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := unconditional_constructive_separations_choice_free
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨os17_unconditional_hardness_vs_subexp_hsg_dichotomy F (c := c) hk C_F,
    chebyshev_nbit_prime_density,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨hbar.1.2, hbar.2.1.1, hbar.2.1.2, hbar.2.2.2.1⟩⟩

/-! ## Unified Capstone Atlas Theorem -/

/-- **Oliveira–Santhanam (`2017`) Subexponential Pseudodeterministic Constructions Unified Atlas
(`oliveira_santhanam_2017_subexp_pseudodeterministic_atlas`):**
Master capstone combining:
1. Unconditional hardness-vs-subexponential-HSG dichotomy (`os17_unconditional_hardness_vs_subexp_hsg_dichotomy`);
2. Full `i.o.-SUBEXP` zero-error pseudodeterministic constructions under
   `UniformPSPACECollapseBridge` (`os17_unconditional_io_subexp_zeroErrorPseudoDet`);
3. Elementary Chebyshev `n`-bit prime density (`chebyshev_nbit_prime_density`,
   `paddedNBitPrime_invPolyDense`) and the subexponential prime-construction corollary
   (`os17_subexp_prime_construction_corollary`);
4. All four executable sharpness witnesses (sampling vs. pseudodeterminism separation, `3/4 → 27/32`
   majority amplification, small NW design overlap and hitting-set witness, and `n = 4, 5` prime
   counts);
5. Live integration with `PNP.Nisan91AC0DesignCore`, `PNP.SelfReduciblePSPACE`,
   `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.FiniteAutomata`, and `PNP.GrandBarrierSynthesis`. -/
theorem oliveira_santhanam_2017_subexp_pseudodeterministic_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (F : (m : Nat) → (Fin m → Bool) → Bool) {k c : Nat} (hk : 1 ≤ k) (hc : 3 ≤ c) (C_F : Nat) :
    -- (1) Unconditional hardness-vs-subexponential-HSG dichotomy:
    ((∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ IsOS17AvgCaseHardAt F k c n) ∨
      (∀ (Q : StringProp) (checkTime : Nat → Nat),
        IsDTimeCheckable c Q → IsInvPolyDense Q c → IsPolyBound checkTime →
          let P := os17NWSearchProg F k C_F Q checkTime
          IsSubexpTimeBound k P.timeBound ∧
          SolvesDetIO P Q ∧
          SolvesZeroErrorPseudoDetIO (detToRandSearchProg P) Q)) ∧
    -- (2) Under `UniformPSPACECollapseBridge`, unconditional `i.o.-SUBEXP` zero-error
    --     pseudodeterministic constructions for all `1/(n+1)^c`-dense `DTIME(O(n^c))` properties:
    (UniformPSPACECollapseBridge F k c →
      ∀ Q : StringProp, IsDTimeCheckable c Q → IsInvPolyDense Q c →
        ∃ A : RandSearchProg, IsSubexpTimeBound k A.timeBound ∧ SolvesZeroErrorPseudoDetIO A Q) ∧
    -- (3) Elementary Chebyshev `n`-bit prime density & prime construction corollary:
    ((∀ n : Nat, 4 ≤ n → 2 ^ n ≤ 12 * n * countSatisfying isNBitPrime n) ∧
      IsInvPolyDense paddedNBitPrime 3 ∧
      (UniformPSPACECollapseBridge F k c → IsDTimeCheckable c paddedNBitPrime →
        ∃ A : RandSearchProg, IsSubexpTimeBound k A.timeBound ∧
          ∀ N₀ : Nat, ∃ n : Nat, max N₀ 4 ≤ n ∧ ∃ y : List Bool,
            IsZeroErrorPseudoDetAt A isNBitPrime n y ∧
            y.length = n ∧ 2 ^ (n - 1) ≤ bitsToNat y ∧ Nat.Prime (bitsToNat y))) ∧
    -- (4) Four executable sharpness witnesses:
    ((∀ y : List Bool, ¬ IsPseudoDetAt uniformOneBitSampler (fun _ => true) 1 y) ∧
      IsPseudoDetAt canonicalOneBitProg (fun _ => true) 1 [true] ∧
      outputCount (majorityAmplify canonicalOneBitProg 3) 1 [true] = 54 ∧
      (∀ i j : Fin 3, i ≠ j → (smallNWDesignSets i ∩ smallNWDesignSets j).card ≤ 1) ∧
      countSatisfying isNBitPrime 4 = 2 ∧
      countSatisfying isNBitPrime 5 = 5) ∧
    -- (5) Public `PNP` cross-module coherence (`SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`,
    --     `FiniteAutomata`, `GrandBarrierSynthesis`):
    ((∀ run : BoundedQBFCandidate,
        (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) ∧
      (∀ words : List (List Bool),
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        IsDensePropertyFrom (fun x => !decideWord words x) (words.length + 1)
          (fun _ => 1) (fun _ => 2)) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hGB := os17_bridge_grand_barrier_synthesis F (c := c) hk C_F
  refine ⟨os17_unconditional_hardness_vs_subexp_hsg_dichotomy F (c := c) hk C_F,
    fun hBridge => os17_unconditional_io_subexp_zeroErrorPseudoDet F hk C_F hBridge,
    ⟨chebyshev_nbit_prime_density, paddedNBitPrime_invPolyDense,
      fun hBridge hAKS => os17_subexp_prime_construction_corollary F hk hc C_F hBridge hAKS⟩,
    ⟨witness1_noncanonical_sampling_vs_canonical_pseudodet.2.1,
      witness1_noncanonical_sampling_vs_canonical_pseudodet.2.2,
      witness2_majority_amplify_three_trials.1,
      witness3_small_nw_design_and_hsg.1,
      witness4_small_nbit_prime_density.1,
      witness4_small_nbit_prime_density.2.2.1⟩,
    ⟨passesQBFLocalTests_iff_correct,
      qbfATM_eval,
      fun words => ⟨(os17_bridge_finite_automata_density_contrast words).1,
        (os17_bridge_finite_automata_density_contrast words).2.2.2.1⟩,
      hGB.2.2.1.2⟩⟩

end PNP.PseudodeterministicSubexpOS17Atlas
