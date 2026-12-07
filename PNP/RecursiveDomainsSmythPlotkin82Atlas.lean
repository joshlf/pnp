/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SP82OmegaCPOAndEPPairCore
import PNP.SP82BilinearLimitColimitCore
import PNP.SP82RecursiveDomainEqTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Category-Theoretic Solution of Recursive Domain Equations (Smyth & Plotkin 1982 Atlas)

This capstone atlas synthesizes the complete four-module formalization of M. B. Smyth and
G. D. Plotkin's landmark paper *The Category-Theoretic Solution of Recursive Domain Equations*,
SIAM Journal on Computing **11**(4):761–783 (November 1982), `doi:10.1137/0211062`, together
with five live cross-module bridges across the repository's computability, automata, and
complexity-barrier infrastructure:

1. **Pointed `ω`-CPOs & Embedding–Projection Pairs (`PNP.SP82OmegaCPOAndEPPairCore`):**
   - Pointed `ω`-CPOs (`PCPO`), `ω`-chains (`OmegaChain`), double-chain diagonal/Fubini laws
     (`PCPO.lub_diag`, `PCPO.lub_swap`), Scott-continuous maps (`ContMap`), strict maps
     (`StrictMap`), order-isomorphisms (`CPOIso`), and Kleene's least fixed-point theorem
     (`kleeneFix_eq`, `kleeneFix_le`, Scott induction `kleeneFix_admissible_ind`, strict fusion
     `kleeneFix_strict_fusion`, and continuity `kleeneFix_lub`).
   - Embedding–projection pairs `EPPair A B` (`p ∘ e = id_A`, `e ∘ p ≤ id_B`), mutual
     uniqueness (`ep_p_unique`, `ep_e_unique`), automatic strictness (`ep_strict_e`,
     `ep_strict_p`), order-reflection and injectivity (`ep_e_order_reflecting`,
     `ep_e_injective`), the category `CPO_EP` (`epId`, `epComp`) with initial object `OneCPO`
     (`initEP`, `initEP_unique`).
   - Concrete `PCPO` constructors `Flat`, `ProdCPO`, `LiftCPO`, coalesced `SumCPO`, separated
     `SepSumCPO`, and continuous function space `FunCPO` (Cartesian closed via `evalMap` and
     `curryMap`), with functorial and locally continuous mixed-variance `EPPair` actions
     (`EPPair.funMap`, `ContMap.funMap_lub`).
2. **Bilimits & Limit–Colimit Coincidence (`PNP.SP82BilinearLimitColimitCore`):**
   - Projective-limit `PCPO` `Bilimit D` of an `ω`-chain `D` in `CPO_EP` with canonical cone
     `EPPair`s `coneEP D n`.
   - **Flagship Theorem 1 (Smyth–Plotkin Theorem 2 — Limit–Colimit Coincidence):**
     - `sp82_bilimit_lub_id`: `⨆ n, (coneEP D n).e ∘ (coneEP D n).p = id_{Bilimit D}`,
     - `sp82_bilimit_is_limit`, `sp82_bilimit_is_colimit_cont`, `sp82_bilimit_is_colimit_ep`,
     - `sp82_lub_id_implies_colimit` and `sp82_limit_colimit_coincidence`: five-way equivalence
       between `IsBilimitCocone μ`, `mediatingEP μ` being an isomorphism, universal colimit in
       `CPO_EP`, universal colimit in `PCPO`, and universal projective limit in `PCPO`,
     - Shift invariance `bilimitShiftIso : CPOIso (Bilimit (shiftChain D)) (Bilimit D)`.
3. **Recursive Domain Equations, Minimal Invariants, `D_∞`, & Sharpness
   (`PNP.SP82RecursiveDomainEqTheorem`):**
   - Locally continuous endofunctors (`LocContEndo`), mixed-variance bifunctors
     (`LocContBifunctor`), covariant functors (`LocContCovFunctor`), and bilimit preservation
     (`sp82_locCont_preserves_bilimit`).
   - **Flagship Theorem 2 (Smyth–Plotkin Theorem 3 & Minimal Invariant):**
     - `sp82_recursive_domain_iso_from` and `sp82_recursive_domain_iso`:
       `F.obj (FixDomain F) ≅_CPO FixDomain F`,
     - `sp82_minimal_invariant`: for any mixed-variance `LocContBifunctor B`,
       `kleeneFix (fixStepMap B) = ContMap.id (FixDomain B.diag)`,
     - Freyd algebraic compactness: final `F`-coalgebra in `PCPO` (`sp82_final_coalgebra`) and
       initial `F`-algebra in `CPO_⊥` (`sp82_initial_algebra`).
   - **Flagship Theorem 3 (Canonical Applications & Sharpness Contrasts):**
     - **Scott's Extensional `D_∞`:** `sp82_dInf_iso : CPOIso (FunCPO DInf DInf) DInf`,
       non-triviality (`sp82_dInf_nontrivial`), extensional untyped lambda-calculus model
       (`sp82_dInf_extensional_lambda_model`, with `β`, `η`, and internal `Y`), plus
       minimal-invariant `DInfLifted` (`sp82_dInfLifted_nontrivial_and_minimal`),
     - **Lazy Natural Numbers `LNat`:** injective finite numerals `lnatOfNat`, strictly
       ascending partial chain `lnatApprox`, and maximal fixed point `lnatOmega` distinct from
       every finite numeral,
     - **Sharpness Contrasts:** Cantor's `Set`-level diagonal obstruction
       (`cantor_no_equiv_fun_bool`, `cantor_no_equiv_self_fun`) directly juxtaposed against the
       continuous bypass `DInf ≅_CPO [DInf → DInf]` (`sp82_cantor_contrast`), failure of bilimit
       uniqueness for non-continuous monotone maps on `LNat`
       (`noncontinuous_monotone_fails_bilimit`), and `rfl`/`decide`-verified finite witnesses
       (`sp82_concrete_finite_ep_witness`).
4. **Five Live Cross-Module Atlas Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     with Cantor's `Set` diagonal obstruction vs. `D_∞`'s continuous bypass (`sp82_cantor_contrast`,
     `sp82_dInf_extensional_lambda_model`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular decidability and diagonal
     DFA languages with finite `Flat Bool`/`LiftVal` `EPPair` witnesses and the separation
     between finite numerals `lnatOfNat` and the non-finite limit `lnatOmega` in `LNat`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating-time / bounded-space
     simulation (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Smyth–Plotkin
     Limit–Colimit Coincidence (`sp82_limit_colimit_coincidence`) and the strict necessity of
     continuity (`noncontinuous_monotone_fails_bilimit`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `TQBF` local downward self-testing
     certification with Smyth–Plotkin recursive domain isomorphisms, the Freyd–Pitts minimal
     invariant (`sp82_minimal_invariant`), and initial-algebra / final-coalgebra coincidence.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Smyth–Plotkin 1982
     formalization with the repository's unconditional constructive separations and
     consistency-conditional four-barrier synthesis.

## Prior Art Credit & Honest Scope Disclosure

- **Prior Art:** This formalization builds on Dana Scott's `D_∞` construction (1972), M. B.
  Smyth and G. D. Plotkin's category-theoretic unification (1982, `doi:10.1137/0211062`), Peter
  Freyd's algebraic compactness (1990/1991), and Andrew Pitts's minimal invariants (1996).
  Notable prior mechanizations in interactive theorem provers include Isabelle/HOLCF
  (Müller–Nipkow–von Oheimb–Slotosch) and Coq/Lean domain-theory libraries.
- **Honest Scope Notes:**
  - This development formalizes the concrete `O`-category `PCPO` of pointed `ω`-complete partial
    orders and Scott-continuous functions (and its embedding–projection subcategory `CPO_EP`)
    instantiating Smyth–Plotkin's `O`-category Theorems 2 and 3, rather than an abstract
    `CPO`-enriched 2-category axiomatization over an arbitrary base category `K`.
  - Classical choice (`Classical.choice`) is used only for the `lub` decision branches in
    `Flat`, `LiftCPO`, `SumCPO`, and the classical diagonal constructions (`cantor_no_equiv_self_fun`,
    `noncontinuous_monotone_fails_bilimit`); `OneCPO`, `ProdCPO`, `FunCPO`, `Bilimit`,
    `sp82_limit_colimit_coincidence`, `sp82_recursive_domain_iso`, `sp82_minimal_invariant`,
    `sp82_final_coalgebra`, and `sp82_initial_algebra` are completely constructive.
-/

namespace PNP.RecursiveDomainsSmythPlotkin82Atlas

open PNP.SP82OmegaCPOAndEPPairCore
open PNP.SP82BilinearLimitColimitCore
open PNP.SP82RecursiveDomainEqTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs primitive-recursive Peano proof checking and syntactic diagonalization
(`primrecRel_proof_peano`, `primrecPred_badCode`) with Cantor's `Set`-level diagonal
obstruction (`cantor_no_equiv_fun_bool`, `cantor_no_equiv_self_fun`) and Smyth–Plotkin's
continuous bypass in `D_∞` (`sp82_cantor_contrast`, `sp82_dInf_extensional_lambda_model`). -/
theorem sp82_bridge_peano_cantor_vs_dInf :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    ((∀ α : Type, ¬ Nonempty (α ≃ (α → Bool))) ∧
     ¬ Nonempty (DInf ≃ (DInf → DInf)) ∧
     Nonempty (CPOIso DInf (FunCPO DInf DInf))) ∧
    ((∀ (f : ContMap DInf DInf) (x : DInf), dInfApp (dInfLam f) x = f x) ∧
     (∀ d₁ d₂ : DInf, (∀ x : DInf, dInfApp d₁ x = dInfApp d₂ x) → d₁ = d₂) ∧
     (∀ d : DInf, dInfApp dInfY d = dInfApp d (dInfApp dInfY d))) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   ⟨cantor_no_equiv_fun_bool, sp82_cantor_contrast.1, sp82_cantor_contrast.2⟩,
   sp82_dInf_extensional_lambda_model⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Pairs finite-state regular decidability and diagonal DFA languages (`list_language_regular`,
`decideWord_iff`, `diagonal_language_regular`) with finite `Flat Bool`/`LiftVal` `EPPair`
witnesses (`sp82_concrete_finite_ep_witness`) and the separation between finite numerals
`lnatOfNat` and the maximal non-finite limit `lnatOmega` in `LNat`. -/
theorem sp82_bridge_finite_automata_and_lnat :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    (Function.Injective lnatOfNat ∧
     StrictMono lnatApprox ∧
     lnatSucc lnatOmega = lnatOmega ∧
     (∀ n, lnatApprox n < lnatOmega) ∧
     (∀ n, lnatOmega ≠ lnatOfNat n)) ∧
    ((concreteOneToFlatBoolP (concreteOneToFlatBoolE OneVal.bot) = OneVal.bot) ∧
     (concreteFlatToLiftP (concreteFlatToLiftE (FlatVal.val true)) = FlatVal.val true) ∧
     (FlatVal.val false ≠ FlatVal.val true)) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨lnatOfNat_injective, lnatApprox_strictMono, lnatSucc_omega,
    lnatApprox_lt_omega, lnatOmega_ne_ofNat⟩,
   ⟨sp82_concrete_finite_ep_witness.1,
    sp82_concrete_finite_ep_witness.2.2.2.1,
    sp82_concrete_finite_ep_witness.2.2.2.2.2⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs Chandra–Kozen–Stockmeyer alternating-time / bounded-space closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Smyth–Plotkin's Limit–Colimit
Coincidence (`sp82_limit_colimit_coincidence`), locally continuous bilimit preservation
(`sp82_locCont_preserves_bilimit`), and the necessity of continuity
(`noncontinuous_monotone_fails_bilimit`). -/
theorem sp82_bridge_cks_pspace_and_bilimits :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ (D : EPChain), IsBilimitCocone (bilimitCocone D)) ∧
     (∀ (F : LocContEndo) (D : EPChain), IsBilimitCocone (F.mapCocone (bilimitCocone D))) ∧
     (∀ {D : EPChain} {L : PCPO} (μ : EPCocone D L),
        (IsBilimitCocone μ ↔
          ∀ (X : PCPO) (c : EPCocone D X),
            ∃! u : EPPair L X, ∀ n, epComp u (μ.ep n) = c.ep n) ∧
        (IsBilimitCocone μ ↔
          ∀ (X : PCPO) (q : ProjCone D X),
            ∃! u : ContMap X L, ∀ n, (μ.ep n).p.comp u = q.proj n))) ∧
    (∃ (f : LNat → Flat Bool) (hmono : Monotone f),
      (∀ n (a : (iterChain lnatFunctor.toEndo).obj n),
        f ((coneEP (iterChain lnatFunctor.toEndo) n).e a) = FlatVal.bot) ∧
      f lnatOmega = FlatVal.val true ∧
      f (LNat.lub (kleeneChain lnatSucc)) ≠
        (Flat Bool).lub ((kleeneChain lnatSucc).map f hmono)) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨sp82_bilimit_lub_id,
    sp82_locCont_preserves_bilimit,
    fun μ => ⟨(sp82_limit_colimit_coincidence μ).2.1,
              (sp82_limit_colimit_coincidence μ).2.2.2⟩⟩,
   noncontinuous_monotone_fails_bilimit⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Smyth–Plotkin's recursive domain
isomorphism (`sp82_recursive_domain_iso`), the Freyd–Pitts minimal invariant
(`sp82_minimal_invariant`), and algebraic compactness (`sp82_final_coalgebra`,
`sp82_initial_algebra`). -/
theorem sp82_bridge_self_reducible_qbf_and_minimal_invariants :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ F : LocContEndo, Nonempty (CPOIso (F.obj (FixDomain F)) (FixDomain F))) ∧
     (∀ B : LocContBifunctor, kleeneFix (fixStepMap B) = ContMap.id (FixDomain B.diag))) ∧
    ((∀ (F : LocContCovFunctor) (A : PCPO) (β : ContMap A (F.obj A)),
        ∃! h : ContMap A (FixDomain F.toEndo),
          (fixUnfold F.toEndo).comp h = (F.map h).comp β) ∧
     (∀ (F : LocContCovFunctor),
        (∀ {X Y : PCPO} (g : ContMap X Y), g X.bot = Y.bot →
          (F.map g) (F.obj X).bot = (F.obj Y).bot) →
        ∀ (A : PCPO) (α : StrictMap (F.obj A) A),
        ∃! h : StrictMap (FixDomain F.toEndo) A,
          h.toContMap.comp (fixFold F.toEndo) = α.toContMap.comp (F.map h.toContMap))) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨fun F => ⟨sp82_recursive_domain_iso F⟩, sp82_minimal_invariant⟩,
   ⟨sp82_final_coalgebra, fun F hstr A α => sp82_initial_algebra F hstr A α⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Smyth–Plotkin (1982) Flagship Theorems—`EPPair` uniqueness and category laws,
Limit–Colimit Coincidence, locally continuous recursive domain equations with minimal invariants
and algebraic compactness, Scott's extensional `D_∞ ≅ [D_∞ → D_∞]` vs. Cantor's `Set`
obstruction, and lazy natural numbers `LNat`—with the repository's unconditional constructive
complexity separations. -/
theorem recursiveDomains_smythPlotkin82_grand_atlas :
    -- 1. EP-pair uniqueness, strictness, and initiality of OneCPO
    ((∀ {A B : PCPO} {ep₁ ep₂ : EPPair A B}, ep₁.e = ep₂.e → ep₁.p = ep₂.p) ∧
     (∀ {A B : PCPO} {ep₁ ep₂ : EPPair A B}, ep₁.p = ep₂.p → ep₁.e = ep₂.e) ∧
     (∀ {A B : PCPO} (ep : EPPair A B), ep.e A.bot = B.bot ∧ ep.p B.bot = A.bot) ∧
     (∀ (A : PCPO) (ep : EPPair OneCPO A), ep = initEP A)) ∧
    -- 2. Flagship Theorem 1: Limit-Colimit Coincidence (SP82 Theorem 2)
    (∀ {D : EPChain} {L : PCPO} (μ : EPCocone D L),
      (IsBilimitCocone μ ↔ (mediatingEP μ).e.comp (mediatingEP μ).p = ContMap.id L) ∧
      (IsBilimitCocone μ ↔
        ∀ (X : PCPO) (c : EPCocone D X),
          ∃! u : EPPair L X, ∀ n, epComp u (μ.ep n) = c.ep n) ∧
      (IsBilimitCocone μ ↔
        ∀ (X : PCPO) (c : ContCocone D X),
          ∃! u : ContMap L X, ∀ n, u.comp (μ.ep n).e = c.map n) ∧
      (IsBilimitCocone μ ↔
        ∀ (X : PCPO) (q : ProjCone D X),
          ∃! u : ContMap X L, ∀ n, (μ.ep n).p.comp u = q.proj n)) ∧
    -- 3. Flagship Theorem 2: Recursive Domain Solution & Minimal Invariant (SP82 Theorem 3)
    ((∀ F : LocContEndo, Nonempty (CPOIso (F.obj (FixDomain F)) (FixDomain F))) ∧
     (∀ B : LocContBifunctor, kleeneFix (fixStepMap B) = ContMap.id (FixDomain B.diag))) ∧
    -- 4. Flagship Theorem 3: D_∞ ≅ [D_∞ → D_∞], Cantor obstruction, LNat, & non-continuity
    ((¬ Nonempty (DInf ≃ (DInf → DInf)) ∧
      Nonempty (CPOIso DInf (FunCPO DInf DInf)) ∧
      (∃ x y z : DInf, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x < z)) ∧
     (Function.Injective lnatOfNat ∧
      lnatSucc lnatOmega = lnatOmega ∧
      ∀ n, lnatOmega ≠ lnatOfNat n) ∧
     (∃ (f : LNat → Flat Bool) (hmono : Monotone f),
        (∀ n (a : (iterChain lnatFunctor.toEndo).obj n),
          f ((coneEP (iterChain lnatFunctor.toEndo) n).e a) = FlatVal.bot) ∧
        f lnatOmega = FlatVal.val true ∧
        f (LNat.lub (kleeneChain lnatSucc)) ≠
          (Flat Bool).lub ((kleeneChain lnatSucc).map f hmono))) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat,
       PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
       ∀ n ≥ 2 ^ (c + k + 5),
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
           (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨ep_p_unique, ep_e_unique, fun ep => ⟨ep_strict_e ep, ep_strict_p ep⟩, initEP_unique⟩,
   sp82_limit_colimit_coincidence,
   ⟨fun F => ⟨sp82_recursive_domain_iso F⟩, sp82_minimal_invariant⟩,
   ⟨⟨sp82_cantor_contrast.1, sp82_cantor_contrast.2, sp82_dInf_nontrivial⟩,
    ⟨lnatOfNat_injective, lnatSucc_omega, lnatOmega_ne_ofNat⟩,
    noncontinuous_monotone_fails_bilimit⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Smyth–Plotkin 1982 Cantor-vs.-`D_∞` continuous bypass and minimal
invariant with the repository's consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem recursiveDomains_smythPlotkin82_with_barriers [Entailment.Consistent Peano] :
    ((¬ Nonempty (DInf ≃ (DInf → DInf)) ∧
      Nonempty (CPOIso DInf (FunCPO DInf DInf))) ∧
     (∀ B : LocContBifunctor, kleeneFix (fixStepMap B) = ContMap.id (FixDomain B.diag))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨sp82_cantor_contrast, sp82_minimal_invariant⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.RecursiveDomainsSmythPlotkin82Atlas
