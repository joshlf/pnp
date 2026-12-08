/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YanFullAutomataReductionCore
import PNP.TightLevelRankingCombinatoricsCore
import PNP.YanTightBuchiComplementLowerBoundTheorem
import PNP.Buchi62OmegaAutomataCore
import PNP.Buchi62RamseyComplementationCore
import PNP.Buchi62S1SDecidabilityTheorem
import PNP.OmegaAutomataBuchi62Atlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Tight Büchi & Generalized Büchi Complementation Bounds Atlas

This zero-direct-Mathlib capstone module synthesizes the three tight `ω`-automata complementation
core libraries (`YanFullAutomataReductionCore`, `TightLevelRankingCombinatoricsCore`, and
`YanTightBuchiComplementLowerBoundTheorem`) with the live Büchi (`1962`) `ω`-automata and `S1S`
decidability suite (`Buchi62OmegaAutomataCore`, `Buchi62RamseyComplementationCore`,
`Buchi62S1SDecidabilityTheorem`, `OmegaAutomataBuchi62Atlas`) and all four live Peano-free
complexity-theoretic barrier declarations:

1. **Full-Automata Reduction & Tight `Fin 7` `NBW` Lower Bound (`Section 1`):**
   - Unites Yan's full-automata pullback reductions (`fullNBW_complement_reduction`,
     `fullNGBW_complement_reduction`), the exact small `q`-ranking table for `n = 2..5`
     (`qRankingCount_concrete_small`), the exact `Fin 7` Büchi complementation lower bound
     `yanLowerBound n ≤ B.states` (`yan_buchi_complement_lower_bound_exact`), and the verbatim
     asymptotic `Θ((0.76 n)^n)` discharge (`yan_buchi_complement_lower_bound_discharged`).
2. **Tight Level-Ranking Upper Bound (`FKV '06`) & Live Büchi (`1962`) Ramsey Bridge
   (`Section 2`):**
   - Unites the constructive tight level-ranking complementation automaton `fkvComplement`
     (`fkvComplement_lang`, `fkvComplement_states_le`, `eventually_fkvComplement_states_le`), the
     exponential-generating-function upper bound on `totalQRankingCount`
     (`totalQRankingCount_upper_bound`), and the concrete `n = 4, |F| = 1` state-space compression
     (`fkv_compression_n4_f1`: `349` states vs. `19,773` naive, `61` tight rankings vs. `1,372` /
     `3,645`) directly with live `2^{O(n²)}` Ramsey complementation (`nbwComplement_lang`,
     `buchi62_nbw_complement`), `S1S` decidability (`buchi62_s1s_decidable`), and the non-`DFA`-limit
     separation (`not_exists_dfa_limitLang_eq_L_finA`).
3. **Generalized Büchi (`NGBW`) Tight Complementation Bounds (`Section 3`):**
   - Unites the conflict-set lower-bound principle (`conflictSet_ngbw_complement_lower_bound`),
     Yan (`2008`) and Schewe–Varghese (`2012`) tight `NGBW` complementation lower bound
     `(n - 1)! · ⌊k / 2⌋^{n - 1} ≤ B.states` (`exists_ngbw_complement_lower_bound`), the matching
     generalized rank-based complementation upper bound `≤ 2^n + ((k + 2) * n + 1)^n`
     (`ngbwRankComplement_lang`, `ngbwRankComplement_states_le`), and standard `NGBW`-to-`NBW`
     degeneralization (`NGBW.toNBW_lang`).
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live **Peano-free** complexity-barrier declarations —
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     and `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` — plus
     Peano-free `PNP.GrandBarrierSynthesis` constructive separations, with **ZERO**
     `FFL.Entailment.Consistent Peano` assumptions.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to
     `tight_buchi_complementation_grand_atlas`, uniting Section 4 with
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Literature (Peer-Reviewed Publications Only)

- Qiqi Yan (2008), *Lower Bounds for Complementation of `ω`-Automata Via the Full Automata
  Technique*, *Logical Methods in Computer Science* **4**(1:5):1–20,
  `doi:10.2168/LMCS-4(1:5)2008`.
- Ehud Friedgut, Orna Kupferman, and Moshe Y. Vardi (2006), *Büchi Complementation Made Tighter*,
  *International Journal of Foundations of Computer Science* **17**(4):821–834,
  `doi:10.1142/S0129054106004145`.
- Sven Schewe and Thomas Varghese (2012), *Tight Bounds for the Determinisation and Complementation
  of Generalised Büchi Automata*, *Automated Technology for Verification and Analysis (ATVA 2012)*,
  LNCS 7561, pp. 42–56, `doi:10.1007/978-3-642-33386-6_5`.
- J. Richard Büchi (1962), *On a Decision Method in Restricted Second Order Arithmetic*,
  *Logic, Methodology and Philosophy of Science*, pp. 1–11,
  `doi:10.1016/s0049-237x(09)70564-6`.

## Prior-Art Deductions, Credits, & Barrier Honesty

- Strictly credits and deducts (without re-claiming as novel):
  * `https://github.com/facebookresearch/atlas-lean` (`BuchiMichel.lean` for Michel's `n!` lower
    bound, `BuchiRankComplement.lean` for standard Kupferman–Vardi rank complementation, and commit
    `318818235c2ad117413fb337069da2550ba04241`
    `WantedExt/TheoryOfComputation/BuchiComplementLowerBoundWanted.lean#L51-L56` for the open
    `Θ((0.76 n)^n)` `Fin 7` specification discharged verbatim by
    `PNP.YanTightBuchiComplementLowerBoundTheorem.yan_buchi_complement_lower_bound_discharged`),
  * `https://github.com/google-deepmind/formal-papers` (`BuchiComplementation.lean` and
    `SafraTree.lean`),
  * Live `PNP.Buchi62OmegaAutomataCore`, `PNP.Buchi62RamseyComplementationCore`,
    `PNP.Buchi62S1SDecidabilityTheorem`, and `PNP.OmegaAutomataBuchi62Atlas` (`2^{O(n²)}`
    Ramsey-based complementation and `S1S` decidability).
- **Barrier Honesty:** Tight `ω`-automata state-complexity bounds (`Ω((0.76 n)^n)` for `NBW` and
  `(n - 1)! · ⌊k / 2⌋^{n - 1}` for `NGBW`, matched by tight level-ranking upper bounds) are
  unconditional finite-state combinatorial theorems for Büchi automata and do **not** transfer to
  Boolean circuit lower bounds, proof-complexity lower bounds, or `P ≠ NP`. All four live
  complexity-theoretic barrier fences (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
  `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`) remain intact alongside these theorems.
-/

set_option autoImplicit false

namespace PNP.TightBuchiComplementationBoundsAtlas

open PNP.Buchi62OmegaAutomataCore
open PNP.Buchi62RamseyComplementationCore
open PNP.Buchi62S1SDecidabilityTheorem
open PNP.OmegaAutomataBuchi62Atlas
open PNP.YanFullAutomataReductionCore
open PNP.TightLevelRankingCombinatoricsCore
open PNP.YanTightBuchiComplementLowerBoundTheorem

/-! ## Section 1: Full-Automata Reduction & Tight `Fin 7` `NBW` Lower Bound -/

section FullAutomataAndLowerBoundBridge

/-- **Full-Automata Reduction & Tight `Fin 7` `NBW` Lower Bound Bridge
(`bridge_yan_full_automata_and_tight_nbw_lower_bound`):**
Unites:
1. Yan's universal full-automata complementation pullback reductions for both `NBW`
   (`fullNBW_complement_reduction`) and `NGBW` (`fullNGBW_complement_reduction`),
2. The exact `q`-ranking enumeration at small sizes `n = 2..5` (`qRankingCount_concrete_small`),
3. The exact finite-`n` `Fin 7` Büchi complementation lower bound `yanLowerBound n ≤ B.states`
   (`yan_buchi_complement_lower_bound_exact`) and the verbatim `Θ((0.76 n)^n)` asymptotic lower
   bound discharge (`yan_buchi_complement_lower_bound_discharged`). -/
theorem bridge_yan_full_automata_and_tight_nbw_lower_bound :
    -- (1) Universal full-automata pullback reductions (`NBW` and `NGBW`):
    ((∀ {α : Type} (A : NBW α) (C : NBW (FullRel A.states)),
        C.lang = (fullNBW A.states A.start A.accept).langᶜ →
        (pullbackNBW (relMap A) C).lang = A.langᶜ ∧
          (pullbackNBW (relMap A) C).states = C.states) ∧
      (∀ {α : Type} {k k' : ℕ} (A : NGBW α k) (C : NGBW (FullRel A.states) k'),
        C.lang = (fullNGBW A.states k A.start A.accept).langᶜ →
        (pullbackNGBW (ngbwRelMap A) C).lang = A.langᶜ ∧
          (pullbackNGBW (ngbwRelMap A) C).states = C.states)) ∧
    -- (2) Concrete small `q`-ranking table (`n = 2..5`):
    ((yanLowerBound 2 = 1 ∧ totalQRankingCount 2 = 1) ∧
      (qRankingCount 3 1 = 3 ∧ qRankingCount 3 2 = 2 ∧
        yanLowerBound 3 = 3 ∧ totalQRankingCount 3 = 5) ∧
      (qRankingCount 4 1 = 7 ∧ qRankingCount 4 2 = 18 ∧ qRankingCount 4 3 = 6 ∧
        yanLowerBound 4 = 18 ∧ totalQRankingCount 4 = 31) ∧
      (qRankingCount 5 1 = 15 ∧ qRankingCount 5 2 = 110 ∧ qRankingCount 5 3 = 108 ∧
        qRankingCount 5 4 = 24 ∧ yanLowerBound 5 = 110 ∧ totalQRankingCount 5 = 257)) ∧
    -- (3) Exact finite-`n` `Fin 7` lower bound and verbatim `Θ((0.76 n)^n)` discharge:
    ((∀ {n : ℕ} (hn : 1 < n) (B : NBW (Fin 7)),
        B.lang = (yanSevenNBW n hn).langᶜ → yanLowerBound n ≤ B.states) ∧
      (∃ L : ℕ → ℕ,
        (fun n : ℕ => (L n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => ((0.76 : ℝ) * (n : ℝ)) ^ n) ∧
        ∀ n : ℕ, 1 < n →
          ∃ A : NBW (Fin 7), A.states = n ∧
            ∀ B : NBW (Fin 7), B.lang = A.langᶜ → L n ≤ B.states)) :=
  ⟨⟨fun A C hC => fullNBW_complement_reduction A C hC,
    fun A C hC => fullNGBW_complement_reduction A C hC⟩,
   qRankingCount_concrete_small,
   ⟨fun hn B hcomp => yan_buchi_complement_lower_bound_exact hn B hcomp,
    yan_buchi_complement_lower_bound_discharged⟩⟩

end FullAutomataAndLowerBoundBridge

/-! ## Section 2: Tight `FKV '06` Complementation & Live Büchi (`1962`) Ramsey Bridge -/

section FKVAndBuchi62Bridge

/-- **Tight Level-Ranking Complementation (`FKV '06`) & Live Büchi (`1962`) Bridge
(`bridge_fkv_tight_complementation_and_buchi62_ramsey`):**
Unites:
1. Constructive tight level-ranking complementation `fkvComplement` (`fkvComplement_lang`,
   `fkvComplement_states_le`, `eventually_fkvComplement_states_le`),
2. Exponential-generating-function upper bound `totalQRankingCount n ≤ 4 n (0.765 n)^n`
   (`totalQRankingCount_upper_bound`) and concrete `n = 4, |F| = 1` state-space compression
   (`fkv_compression_n4_f1`: `349` states and `61` tight rankings),
3. Live Büchi (`1962`) `2^{O(n²)}` Ramsey complementation (`nbwComplement_lang`,
   `buchi62_nbw_complement`), `S1S` decidability (`buchi62_s1s_decidable`), and the non-`DFA`-limit
   separation (`not_exists_dfa_limitLang_eq_L_finA`). -/
theorem bridge_fkv_tight_complementation_and_buchi62_ramsey :
    -- (1) Constructive tight level-ranking complementation (`FKV '06`):
    ((∀ {α : Type} (A : NBW α),
        (fkvComplement A).lang = (A.lang)ᶜ ∧
        (fkvComplement A).states ≤ 2 ^ A.states + fkvPhase2StateCount A.states) ∧
      (∀ {α : Type}, ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (A : NBW α), A.states = n →
          ((fkvComplement A).states : ℝ) ≤ ((0.97 : ℝ) * (n : ℝ)) ^ n)) ∧
    -- (2) EGF `q`-ranking upper bound & concrete `n = 4, |F| = 1` compression:
    ((∀ {n : ℕ}, 2 ≤ n →
        (totalQRankingCount n : ℝ) ≤ 4 * (n : ℝ) * ((0.765 : ℝ) * (n : ℝ)) ^ n) ∧
      (fkvConcreteN4F1States = 349 ∧
        fkvConcreteN4F1States * 56 < 9 * 13 ^ 3 ∧
        fkvConcreteN4F1Rankings = 61 ∧
        fkvConcreteN4F1Rankings * 22 < 4 * 7 ^ 3 ∧
        fkvConcreteN4F1Rankings * 59 < 5 * 9 ^ 3)) ∧
    -- (3) Live Büchi (`1962`) Ramsey complementation, `S1S` decidability, & `DFA`-limit separation:
    ((∀ {α : Type} [FinAlpha α] (A : NBW α), (nbwComplement A).lang = (A.lang)ᶜ) ∧
      (∀ {α : Type} [Fintype α] {L : OmegaLang α},
        IsNBWRecognizable L → IsNBWRecognizable Lᶜ) ∧
      (∀ φ : S1SSentence, decideS1S φ = true ↔ φ.Valid) ∧
      (¬ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA Bool σ),
        dfaLimitLang D = L_finA)) :=
  ⟨⟨fun A => ⟨fkvComplement_lang A, fkvComplement_states_le A⟩,
    fun {_} => eventually_fkvComplement_states_le⟩,
   ⟨fun hn => totalQRankingCount_upper_bound hn, fkv_compression_n4_f1⟩,
   ⟨fun A => nbwComplement_lang A,
    fun hL => buchi62_nbw_complement hL,
    buchi62_s1s_decidable,
    not_exists_dfa_limitLang_eq_L_finA⟩⟩

end FKVAndBuchi62Bridge

/-! ## Section 3: Generalized Büchi (`NGBW`) Tight Complementation Bounds -/

section NGBWTightBoundsBridge

/-- **Generalized Büchi (`NGBW`) Tight Complementation Bounds Bridge
(`bridge_ngbw_tight_complementation_bounds`):**
Unites:
1. Yan's conflict-set lower-bound principle for `NGBW` complementation
   (`conflictSet_ngbw_complement_lower_bound`),
2. Yan (`2008`) / Schewe–Varghese (`2012`) tight `NGBW` complementation lower bound
   `(n - 1)! · ⌊k / 2⌋^{n - 1} ≤ B.states` for all `1 < n`, `1 < k ≤ C(n - 1, ⌊(n - 1)/2⌋)`
   (`exists_ngbw_complement_lower_bound`),
3. Constructive generalized rank-based `NGBW` complementation (`ngbwRankComplement_lang`,
   `ngbwRankComplement_states_le`: `≤ 2^n + ((k + 2) n + 1)^n`) together with standard
   `NGBW`-to-`NBW` degeneralization (`NGBW.toNBW_lang`). -/
theorem bridge_ngbw_tight_complementation_bounds :
    -- (1) Conflict-set lower-bound principle for `NGBW`:
    (∀ {α : Type} {k : ℕ} (A : NGBW α k) (W : Finset (List α)),
      IsConflictSet A W → ∀ B : NBW α, B.lang = (A.lang)ᶜ → W.card ≤ B.states) ∧
    -- (2) Yan (`2008`) / Schewe–Varghese (`2012`) tight `NGBW` lower bound:
    (∀ {n k : ℕ}, 1 < n → 1 < k → k ≤ (n - 1).choose ((n - 1) / 2) →
      ∃ A : NGBW (FullRel n) k, A.states = n ∧
        ∀ B : NBW (FullRel n), B.lang = A.langᶜ →
          (n - 1).factorial * (k / 2) ^ (n - 1) ≤ B.states) ∧
    -- (3) Constructive generalized rank complementation & degeneralization equivalence:
    (∀ {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k),
      (ngbwRankComplement A hk).lang = (A.lang)ᶜ ∧
      (ngbwRankComplement A hk).states ≤ 2 ^ A.states + ((k + 2) * A.states + 1) ^ A.states ∧
      (A.toNBW hk).lang = A.lang) :=
  ⟨fun A W hW B hcomp => conflictSet_ngbw_complement_lower_bound A W hW B hcomp,
   fun hn hk1 hk => exists_ngbw_complement_lower_bound hn hk1 hk,
   fun A hk => ⟨ngbwRankComplement_lang A hk, ngbwRankComplement_states_le A hk, A.toNBW_lang hk⟩⟩

end NGBWTightBoundsBridge

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`tight_buchi_complementation_unconditional_core`):**
Unites the entire tight Büchi and generalized Büchi complementation suite (Sections 1–3) and live
Büchi (`1962`) bridges with all four live **Peano-free** complexity-barrier declarations —
`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
`v0_vtc0_vnc1_unconditional_witnessing_contrast` — plus Peano-free `GrandBarrierSynthesis`
constructive separations, with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem tight_buchi_complementation_unconditional_core :
    -- (1) Verbatim `Θ((0.76 n)^n)` `Fin 7` `NBW` lower bound & exact small values:
    ((∃ L : ℕ → ℕ,
        (fun n : ℕ => (L n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => ((0.76 : ℝ) * (n : ℝ)) ^ n) ∧
        ∀ n : ℕ, 1 < n →
          ∃ A : NBW (Fin 7), A.states = n ∧
            ∀ B : NBW (Fin 7), B.lang = A.langᶜ → L n ≤ B.states) ∧
      (yanLowerBound 4 = 18 ∧ yanLowerBound 5 = 110)) ∧
    -- (2) Tight `FKV '06` complementation, `n = 4, |F| = 1` compression, & `Buchi62` `S1S`:
    ((∀ {α : Type} (A : NBW α),
        (fkvComplement A).lang = (A.lang)ᶜ ∧
        (fkvComplement A).states ≤ 2 ^ A.states + fkvPhase2StateCount A.states) ∧
      (fkvConcreteN4F1States = 349 ∧ fkvConcreteN4F1Rankings = 61) ∧
      (∀ φ : S1SSentence, decideS1S φ = true ↔ φ.Valid)) ∧
    -- (3) Tight `NGBW` lower bound `(n - 1)! * (k / 2)^(n - 1)` & generalized rank upper bound:
    ((∀ {n k : ℕ}, 1 < n → 1 < k → k ≤ (n - 1).choose ((n - 1) / 2) →
        ∃ A : NGBW (FullRel n) k, A.states = n ∧
          ∀ B : NBW (FullRel n), B.lang = A.langᶜ →
            (n - 1).factorial * (k / 2) ^ (n - 1) ≤ B.states) ∧
      (∀ {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k),
        (ngbwRankComplement A hk).lang = (A.lang)ᶜ ∧
        (ngbwRankComplement A hk).states ≤
          2 ^ A.states + ((k + 2) * A.states + 1) ^ A.states)) ∧
    -- (4) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨bridge_yan_full_automata_and_tight_nbw_lower_bound.2.2.2,
    ⟨bridge_yan_full_automata_and_tight_nbw_lower_bound.2.1.2.2.1.2.2.2.1,
     bridge_yan_full_automata_and_tight_nbw_lower_bound.2.1.2.2.2.2.2.2.2.1⟩⟩,
   ⟨bridge_fkv_tight_complementation_and_buchi62_ramsey.1.1,
    ⟨bridge_fkv_tight_complementation_and_buchi62_ramsey.2.1.2.1,
     bridge_fkv_tight_complementation_and_buchi62_ramsey.2.1.2.2.2.1⟩,
    bridge_fkv_tight_complementation_and_buchi62_ramsey.2.2.2.2.1⟩,
   ⟨bridge_ngbw_tight_complementation_bounds.2.1,
    fun A hk => ⟨(bridge_ngbw_tight_complementation_bounds.2.2 A hk).1,
      (bridge_ngbw_tight_complementation_bounds.2.2 A hk).2.1⟩⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    by intro S invDenom F hsec P
       exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
    by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
         hP hn hs hsp hf hR
       exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
         hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone (`tight_buchi_complementation_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `tight_buchi_complementation_unconditional_core` with the consistency-scoped
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem tight_buchi_complementation_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ L : ℕ → ℕ,
      (fun n : ℕ => (L n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => ((0.76 : ℝ) * (n : ℝ)) ^ n) ∧
      ∀ n : ℕ, 1 < n →
        ∃ A : NBW (Fin 7), A.states = n ∧
          ∀ B : NBW (Fin 7), B.lang = A.langᶜ → L n ≤ B.states) ∧
    (∀ {α : Type} (A : NBW α),
      (fkvComplement A).lang = (A.lang)ᶜ ∧
      (fkvComplement A).states ≤ 2 ^ A.states + fkvPhase2StateCount A.states) ∧
    (∀ {n k : ℕ}, 1 < n → 1 < k → k ≤ (n - 1).choose ((n - 1) / 2) →
      ∃ A : NGBW (FullRel n) k, A.states = n ∧
        ∀ B : NBW (FullRel n), B.lang = A.langᶜ →
          (n - 1).factorial * (k / 2) ^ (n - 1) ≤ B.states) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨tight_buchi_complementation_unconditional_core.1.1,
   tight_buchi_complementation_unconditional_core.2.1.1,
   tight_buchi_complementation_unconditional_core.2.2.1.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.TightBuchiComplementationBoundsAtlas
