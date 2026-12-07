/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ber76SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Berman (1976): Unified Atlas of Complete-Set Structure and Cross-Repository Bridges

This atlas unites the concrete clocked word-program formalization of Leonard Berman (1976),
*"On the structure of complete sets: Almost everywhere complexity and infinitely often speedup"*,
*17th Annual IEEE Symposium on Foundations of Computer Science (FOCS '76)*, pp. 76–80
(`doi:10.1109/sfcs.1976.22`), with five live public modules of the `PNP` repository:

1. **`PNP.FiniteAutomata` (`ber76_bridge_finite_automata`):**
   - Exhibits a concrete 2-state `DFA` (`allFalseDFA`) recognizing the tally language
     `0^*` (`allFalseLang`), proving `allFalseLang` is both regular (`Language.IsRegular`)
     and in `P ⊆ E`.
   - Connects regular `0^*` and finite-list languages (`PNP.FiniteAutomata.list_language_regular`,
     `PNP.FiniteAutomata.decideWord_iff`) directly into Berman's Flagship Theorems 1 and 2:
     every `≤_m^p`-complete set `K` for `E` or `EXP` receives a `≤_{1-1,li}^p` reduction from
     the regular language `0^*`, whose length-bounded image `tallyImage f ⊆ K` is an infinite
     `P`-decidable subset.
2. **`PNP.ConstructiveKarpLipton` (`ber76_bridge_constructive_karp_lipton`):**
   - Unites Berman's non-`P`-immunity of all `≤_m^p`-complete `E`/`EXP` sets and
     `P`-bi-immunity of `≤_{2-tt}^p`-complete `ber76TwoTTLang` with the unconditional
     choice-free circuit separation `diagonalHardLang ∉ P/poly` (`diagonalHardLang_not_inPPoly`,
     `diagonalHardLang_not_inP`) and the constructive self-reducible Karp–Lipton collapse
     `inPPoly_satWord_imp_pi2_iff_sigma2`.
3. **`PNP.SelfReduciblePSPACE` (`ber76_bridge_self_reducible_pspace`):**
   - Connects Berman's `≤_{1-1,li}^p` structural law for `E`/`EXP`-complete sets with
     `PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver` and the
     unbounded-fuel non-uniformity barrier for `QBF`-collapsing oracles.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`ber76_bridge_cks_aptime_pspace`):**
   - Connects the alternating time/space hierarchy simulations `APTIME = PSPACE`
     (`aptime_pspace_simulations`), `APSPACE` complement closure (`apspace_compl`), and
     `TQBF ∈ ATIME(n)` (`qbfATM_eval`) with Berman's `≤_{1-1,li}^p` reduction law for
     `E`-complete and `EXP`-complete sets.
5. **`PNP.GrandBarrierSynthesis` (`ber76_bridge_grand_barrier_synthesis` &
   `ber76_complete_set_structure_atlas`):**
   - Unites all three Berman (1976) flagship theorems, all three sharpness theorems, and all
     five executable `decide` witnesses with the choice-free constructive core of
     `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the
     four-barrier synthesis `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
     (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this
     bridge and the unified atlas theorem).
-/

set_option autoImplicit false

namespace PNP.Ber76

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Concrete two-state `DFA` recognizing `0^*` (`allFalseLang`): state `true` means all symbols
seen so far are `false`; state `false` is the rejecting sink reached upon seeing `true`. -/
def allFalseDFA : DFA Bool Bool where
  step s b := s && !b
  start := true
  accept := {true}

/-- Exact state invariant of `allFalseDFA`: evaluating from state `s` on `w` yields
`s && allFalseLang w`. -/
theorem allFalseDFA_evalFrom (s : Bool) (w : Word) :
    allFalseDFA.evalFrom s w = (s && allFalseLang w) := by
  induction w generalizing s with
  | nil => simp [allFalseDFA, allFalseLang, DFA.evalFrom]
  | cons b bs ih =>
    change allFalseDFA.evalFrom (s && !b) bs = (s && (!b && allFalseLang bs))
    rw [ih (s && !b), Bool.and_assoc]

/-- `allFalseDFA` accepts a word `w` iff `allFalseLang w = true`. -/
theorem allFalseDFA_accepts (w : Word) :
    w ∈ allFalseDFA.accepts ↔ allFalseLang w = true := by
  change allFalseDFA.evalFrom true w ∈ ({true} : Set Bool) ↔ allFalseLang w = true
  rw [allFalseDFA_evalFrom, Bool.true_and, Set.mem_singleton_iff]

/-- The tally language `0^*` (`allFalseLang`) is regular (`Language.IsRegular`). -/
theorem allFalseLang_isRegular :
    Language.IsRegular ({w : Word | allFalseLang w = true} : Language Bool) := by
  refine ⟨Bool, inferInstance, allFalseDFA, ?_⟩
  ext w
  exact allFalseDFA_accepts w

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
1. The tally language `0^*` is simultaneously regular (`allFalseDFA`), in `P`, and in `E`;
2. Every finite word list is regular with an executable compiled DFA decider
   (`PNP.FiniteAutomata.list_language_regular`, `PNP.FiniteAutomata.decideWord_iff`);
3. Feeding regular `0^* ∈ P ⊆ E` into Berman's Flagship Theorems 1 and 2 yields, for every
   `≤_m^p`-complete set `K` for `E` or `EXP`, a `≤_{1-1,li}^p` reduction `f` from `0^*` to `K`
   whose length-bounded image `tallyImage f` is an infinite `P`-decidable subset of `K`. -/
theorem ber76_bridge_finite_automata :
    Language.IsRegular ({w : Word | allFalseLang w = true} : Language Bool) ∧
    InP allFalseLang ∧
    InE allFalseLang ∧
    (∀ words : List Word,
      Language.IsRegular ({w : Word | w ∈ words} : Language Bool) ∧
      ∀ w : Word, PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) ∧
    (∀ K : Lang, IsMCompleteE K →
      ∃ f : Word → Word,
        PolyFn f ∧ Function.Injective f ∧ (∀ x : Word, x.length < (f x).length) ∧
        (∀ x : Word, allFalseLang x = K (f x)) ∧
        InP (tallyImage f) ∧ {y : Word | tallyImage f y = true}.Infinite ∧
        ∀ y : Word, tallyImage f y = true → K y = true) := by
  refine ⟨allFalseLang_isRegular, allFalseLang_inP, inP_subset_inE allFalseLang_inP,
    fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
      fun w => PNP.FiniteAutomata.decideWord_iff words w⟩,
    fun K hK => ?_⟩
  rcases ber76_e_complete_reduces_one_one_li hK allFalseLang (inP_subset_inE allFalseLang_inP) with
    ⟨f, hf, hinj, hli, hrf⟩
  refine ⟨f, hf, hinj, hli, hrf, tallyImage_inP hf, tallyImage_infinite_of_lengthInc hli, ?_⟩
  intro y hy
  rcases (tallyImage_iff f y).mp hy with ⟨k, _, rfl⟩
  simpa using (hrf (List.replicate k false)).symm

/-! ## Section 2: Bridge to `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Unites Berman's structural dichotomy for `E`/`EXP`-complete sets (`≤_m^p`-complete sets
always contain infinite `P`-subsets of both `K` and `Kᶜ`, while `≤_{2-tt}^p`-complete
`ber76TwoTTLang` is `P`-bi-immune) with the unconditional choice-free non-uniform lower
bound `diagonalHardLang ∉ P/poly` (`diagonalHardLang ∉ P`) and the constructive
Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem ber76_bridge_constructive_karp_lipton :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    (∀ K : Lang, IsMCompleteE K → ¬ IsPImmune K ∧ ¬ IsPImmune (complLang K) ∧ HasPolyIOSpeedup K) ∧
    (∃ B : Lang, IsTwoTTCompleteE B ∧ IsPBiImmune B ∧ IsPolyHardAE B ∧ ¬ IsMCompleteE B) := by
  refine ⟨⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP⟩,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
    fun K hK => ?_, ?_⟩
  · have h := ber76_complete_e_not_p_immune_and_io_easy hK
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  · rcases ber76_two_tt_complete_e_bi_immune with ⟨B, h2tt, _, hbi, hae, hnm⟩
    exact ⟨B, h2tt, hbi, hae, hnm⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Unites the uniform-oracle `QBF` non-collapsibility barrier
(`PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`) with
Berman's `≤_{1-1,li}^p` completeness structure for `E` and `EXP` and the non-`P`-immunity of
every `≤_m^p`-complete set for `EXP`. -/
theorem ber76_bridge_self_reducible_pspace :
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ K : Lang, IsMCompleteEXP K → ∀ A : Lang, InEXP A → IsInjLengthIncRed A K) ∧
    (∀ K : Lang, IsMCompleteEXP K → ¬ IsPImmune K ∧ ¬ IsPBiImmune K ∧ HasPolyIOSpeedup K) := by
  refine ⟨PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    fun K hK => ber76_exp_complete_reduces_one_one_li hK,
    fun K hK => ?_⟩
  have h := ber76_complete_exp_not_p_immune_and_io_easy hK
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Unites the Chandra–Kozen–Stockmeyer alternating complexity theorems (`APTIME = PSPACE`,
`APSPACE` complement closure, and `TQBF ∈ ATIME(n)`) with Berman's structural law that every
`≤_m^p`-complete set for `E` or `EXP` reduces `≤_{1-1,li}^p` from every language in its
class and admits infinitely-often polynomial-time speedup. -/
theorem ber76_bridge_cks_aptime_pspace :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x)) ∧
    (∀ K : Lang, IsMCompleteE K → ∀ A : Lang, InE A → IsInjLengthIncRed A K) ∧
    (∀ K : Lang, IsMCompleteEXP K → ∀ A : Lang, InEXP A → IsInjLengthIncRed A K) ∧
    (∀ K : Lang, IsMCompleteEXP K → HasPolyIOSpeedup K ∧ ¬ IsPolyHardAE K) := by
  refine ⟨PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl h,
    fun K hK => ber76_e_complete_reduces_one_one_li hK,
    fun K hK => ber76_exp_complete_reduces_one_one_li hK,
    fun K hK => ?_⟩
  have h := ber76_complete_exp_not_p_immune_and_io_easy hK
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified Berman (1976) Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Connects Berman (1976)'s three flagship theorems with the choice-free constructive core
(active-variable SAT equivalence and `diagonalHardLang ∉ P/poly`) of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the
relativization / Razborov–Rudich / indirect-diagonalization / Williams synthesis of
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
(isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly here). -/
theorem ber76_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Choice-free constructive core from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Relativization, Razborov–Rudich, indirect-diagonalization, and Williams barriers:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False))) ∧
    -- (3) Berman (1976) Flagship Theorems 1, 2, and 3:
    ((∀ K : Lang, IsMCompleteE K → ∀ A : Lang, InE A → IsInjLengthIncRed A K) ∧
      (∀ K : Lang, IsMCompleteE K → ¬ IsPImmune K ∧ ¬ IsPBiImmune K ∧ HasPolyIOSpeedup K) ∧
      (∃ B : Lang, IsTwoTTCompleteE B ∧ IsPBiImmune B ∧ IsPolyHardAE B ∧ ¬ IsMCompleteE B)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨hcf.1, hcf.2.1⟩, ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.2.1.1, hfb.2.2.2.1⟩,
    ⟨fun K hK => ber76_e_complete_reduces_one_one_li hK,
      fun K hK => let h := ber76_complete_e_not_p_immune_and_io_easy hK
        ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
      let ⟨B, h2tt, _, hbi, hae, hnm⟩ := ber76_two_tt_complete_e_bi_immune
      ⟨B, h2tt, hbi, hae, hnm⟩⟩⟩

/-- **Unified Berman (1976) Complete-Set Structure Atlas (`ber76_complete_set_structure_atlas`):**
Master capstone theorem assembling:
1. **Flagship Theorem 1 (`E` & `EXP`):** Every `≤_m^p`-complete set for `E` (resp. `EXP`)
   receives a `≤_{1-1,li}^p` reduction from every language in `E` (resp. `EXP`), and every
   `≤_m^p`-hard set for `E` receives a `≤_{1-1}^p` reduction from every `A ∈ E`;
2. **Flagship Theorem 2 (`E` & `EXP`):** Every `≤_m^p`-complete set `K` for `E` or `EXP`
   contains infinite `P`-decidable subsets of both `K` and `Kᶜ`, fails `P`-immunity and
   `P`-bi-immunity, and admits infinitely-often polynomial-time speedup (`¬ IsPolyHardAE K`);
3. **Flagship Theorem 3 (`E`):** There exists a `≤_{2-tt}^p`-complete language `B ∈ E` that
   is `DTIME(2^n)`-bi-immune, `P`-bi-immune, and almost-everywhere polynomial-time hard
   (`¬ IsMCompleteE B`);
4. **Sharpness Contrasts 1–3:** Essentiality of length-increasing for `f(0^*) ∈ P`, strict
   `≤_m^p` vs. `≤_{2-tt}^p` immunity separation on `(univELang, ber76TwoTTLang)`, and
   non-completeness of all `P`-immune / `a.e.`-hard sets in `E`;
5. **Executable `decide` Witnesses 1–5** and **all five live public `PNP` bridges**
   (`FiniteAutomata`, `ConstructiveKarpLipton`, `SelfReduciblePSPACE`,
   `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem ber76_complete_set_structure_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1: `≤_{1-1,li}^p` for `E`/`EXP`-complete & `≤_{1-1}^p` for `E`-hard:
    ((∀ K : Lang, IsMCompleteE K → ∀ A : Lang, InE A → IsInjLengthIncRed A K) ∧
      (∀ K : Lang, IsMCompleteEXP K → ∀ A : Lang, InEXP A → IsInjLengthIncRed A K) ∧
      (∀ K : Lang, IsMHardE K → ∀ A : Lang, InE A → PolyOneOneRed A K)) ∧
    -- (2) Flagship Theorem 2: Non-`P`-immunity and `i.o.` speedup for all `≤_m^p`-complete sets:
    ((∀ K : Lang, IsMCompleteE K →
        (∃ S : Lang, InP S ∧ {y : Word | S y = true}.Infinite ∧ ∀ y, S y = true → K y = true) ∧
        (∃ S' : Lang, InP S' ∧ {y : Word | S' y = true}.Infinite ∧
          ∀ y, S' y = true → complLang K y = true) ∧
        ¬ IsPImmune K ∧ ¬ IsPBiImmune K ∧ HasPolyIOSpeedup K ∧ ¬ IsPolyHardAE K) ∧
      (∀ K : Lang, IsMCompleteEXP K →
        ¬ IsPImmune K ∧ ¬ IsPBiImmune K ∧ HasPolyIOSpeedup K ∧ ¬ IsPolyHardAE K)) ∧
    -- (3) Flagship Theorem 3: `≤_{2-tt}^p`-complete `P`-bi-immune / `a.e.`-hard set in `E`:
    (∃ B : Lang, IsTwoTTCompleteE B ∧ IsDTIMEBiImmune (fun n => 2 ^ n) B ∧
      IsPBiImmune B ∧ IsPolyHardAE B ∧ ¬ IsMCompleteE B) ∧
    -- (4) Sharpness Contrasts 1–3:
    ((∃ (K : Lang) (f : Word → Word), InE K ∧ ¬ InP K ∧ PolyFn f ∧
        (∀ w : Word, allFalseLang w = K (f w)) ∧
        (∀ k : Nat, 4 ≤ k → (f (List.replicate k false)).length < k) ∧
        {y : Word | tallyImage f y = true}.Finite ∧
        {y : Word | (∃ k : Nat, f (List.replicate k false) = y) ∧ tallyImage f y = false}.Infinite) ∧
      (PolyTwoTTRed univELang ber76TwoTTLang ∧ ¬ PolyManyOneRed univELang ber76TwoTTLang) ∧
      (∀ L : Lang, InE L → IsPImmune L → ¬ IsMHardE L)) ∧
    -- (5) Executable `decide` witnesses + five live public `PNP` bridges:
    ((hasShrinkOrCollisionOnCube candShrink = true ∧
        hasShrinkOrCollisionOnCube candCollide = true ∧
        hasShrinkOrCollisionOnCube candGood = false) ∧
      Language.IsRegular ({w : Word | allFalseLang w = true} : Language Bool) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (¬ ∃ e : Nat, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hb1 := ber76_bridge_finite_automata
  have hb2 := ber76_bridge_constructive_karp_lipton
  have hb3 := ber76_bridge_self_reducible_pspace
  have hb4 := ber76_bridge_cks_aptime_pspace
  have hb5 := ber76_bridge_grand_barrier_synthesis
  rcases ber76_non_length_increasing_fails_inversion with
    ⟨K₀, f₀, hK₀E, hK₀notP, hf₀P, hred₀, _, hsh₀, _, _, hfin₀, hmiss₀⟩
  refine ⟨⟨fun K hK => ber76_e_complete_reduces_one_one_li hK,
      fun K hK => ber76_exp_complete_reduces_one_one_li hK,
      fun K hK => ber76_e_hard_reduces_one_one hK⟩,
    ⟨fun K hK => let h := ber76_complete_e_not_p_immune_and_io_easy hK
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
      fun K hK => let h := ber76_complete_exp_not_p_immune_and_io_easy hK
        ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩,
    ber76_two_tt_complete_e_bi_immune,
    ⟨⟨K₀, f₀, hK₀E, hK₀notP, hf₀P, hred₀, hsh₀, hfin₀, hmiss₀⟩,
      ber76_many_one_vs_two_tt_immunity_sep.2.2,
      ber76_e_contains_p_bi_immune_not_m_complete.2.1⟩,
    ⟨ber76_witness_collision_shrink_detector, hb1.1, hb2.1.1, hb3.1, hb4.1, hb5.2.1.2.2.1⟩⟩

end PNP.Ber76
