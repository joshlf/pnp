/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Winskel87EventStructureCore
import PNP.Winskel87ConfigDomainCore
import PNP.Winskel87PrimeAlgebraicEquivTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Event Structures & Prime Algebraic Coherent Domains (Winskel 1987 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Glynn Winskel's
*Event structures* (*Advances in Petri Nets 1986, Part II: Petri Nets: Applications and
Relationships to Other Models of Concurrency*, LNCS 255, pp. 325–392, 1987,
`doi:10.1007/3-540-17906-2_31`), together with five genuine structural bridges to live public
automata, computability, alternation, self-reducibility, and barrier-synthesis modules:

1. **Prime Event Structures & Morphisms (`PNP.Winskel87EventStructureCore`):**
   - Prime event structures `PES E` (`(E, ≤, #)` with finite causes, symmetric irreflexive
     conflict, and conflict heredity), concurrency `co`, the 5-way event-relation partition
     (`event_relation_partition`), configurations `Config 𝔼`, finite configurations
     `FinConfig 𝔼`, principal configurations `⌈e⌉ := ↓e`, single-event transitions (`Enabled`,
     `Step`), the True-Concurrency Diamond (`co_diamond`), Winskel's partial-function morphisms
     (`PESHom`, identity, Kleisli composition, category laws, functorial `mapConfig`), and
     event-structure isomorphisms (`PESIso`, `toConfigOrderIso`).
2. **Configuration Domain Structure (`PNP.Winskel87ConfigDomainCore`):**
   - Coherence (`configSup`, `isLUB_configSup`, `config_coherent`), nonempty GLBs
     (`isGLB_configInf`), complete distributivity (`config_distributive_inter_sup`), morphism
     continuity (`pesHom_mapConfig_configSup`), exact compactness characterization
     (`config_isCompact_iff_finite`), unique complete-prime characterization
     (`config_isCompletePrime_iff_existsUnique`), prime algebraicity (`config_prime_algebraic`),
     and finitariness of complete primes (`config_completePrime_finite_below`).
3. **Representation Theorem, True-Concurrency Separation & Sharpness
   (`PNP.Winskel87PrimeAlgebraicEquivTheorem`):**
   - **Flagship Theorem 1 (`winskel87_representation_theorem`):** Every prime algebraic
     coherent domain `PACDomain D` yields a canonical prime event structure `Pr D` with
     `Config (Pr D) ≃o D` (`winskel87_domain_iso`), and every prime event structure `𝔼`
     satisfies `PESIso 𝔼 (Pr (Config 𝔼))` (`winskel87_pes_iso`).
   - **Flagship Theorem 2 (`winskel87_true_concurrency_vs_interleaving`):** Exact separation of
     concurrent `pesParallel` (`a ‖ b`, `4` configurations, `a co b`) from interleaved choice
     `pesChoice` (`a.b + b.a`, `5` configurations, zero concurrent pairs): identical
     interleaving trace language `{[], [a], [b], [a, b], [b, a]}` yet strictly non-isomorphic
     configuration domains (`IsEmpty (Config pesParallel ≃o Config pesChoice)`) and event
     structures (`IsEmpty (PESIso pesParallel pesChoice)`).
   - **Flagship Theorem 3 (`winskel87_sharpness_and_witnesses`):** Conflict-heredity necessity
     (`noHeredityPrePES`: `↓2` fails conflict-freeness and `2` belongs to no configuration),
     `M₃` non-representability (`M3` is coherent and finite yet non-distributive, has zero
     complete primes, is not prime algebraic, and admits no `Config 𝔼 ≃o M3` for any `𝔼`),
     and kernel-checked `decide` finite-PES enumeration witnesses.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles the shared trace list of `pesParallel` and
     `pesChoice` into a single concrete DFA (`decideWord sharedTraceList`), proving both
     `TraceLang pesParallel id` and `TraceLang pesChoice choiceLabel` are regular languages
     decided identically by that DFA, while their Winskel configuration domains are strictly
     non-isomorphic — directly formalizing finite-automaton interleaving blindness.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive proof checking in
     Peano arithmetic (`primrecRel_proof_peano`, `primrecPred_badCode`) with computable
     finite-PES configuration/prime verification (`isConfigFinset_eq_true_iff`,
     `mem_allPrimesFinset_iff`) and Winskel's representation isomorphism.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating time/space branching and
     DFS evaluation (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with
     true-concurrency diamond commutation (`co_diamond`), conflict-heredity branching, and
     `M₃` non-representability.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs downward local self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with prime-algebraic
     downward reconstruction (`config_prime_algebraic`), finite compactness
     (`config_isCompact_iff_finite`), and morphism continuity (`pesHom_mapConfig_configSup`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Winskel (1987) theory with
     the repository's unconditional constructive complexity separations
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art Credit & Honest Scope Notes

- **Foundations:** M. Nielsen, G. Plotkin, and G. Winskel, *Petri nets, event structures and
  domains, Part I*, *Theor. Comput. Sci.* **13**(1):85–108 (1981); G. Winskel, *Event
  structures*, LNCS 255, pp. 325–392 (1987), `doi:10.1007/3-540-17906-2_31`; G. Winskel and
  M. Nielsen, *Models for Concurrency*, *Handbook of Logic in Computer Science*, Vol. 4 (1995).
- **Prior Mechanizations:** Event structures, Petri-net unfoldings, and true-concurrency
  domains have prior formalizations in Coq (including concurrent-game / event-structure
  libraries), Isabelle/HOL, and Agda. This four-module Lean 4 formalization builds on Mathlib's
  order-theoretic primitives (`PartialOrder`, `IsLUB`, `IsGLB`, `OrderIso`) and integrates
  directly with this repository's finite automata, computability, and complexity modules.
- **Scope Notes:** All finite-PES checkers (`isConfigFinset`, `allConfigsFinset`,
  `allPrimesFinset`), example event structures (`pesParallel`, `pesChoice`, `pesDiamond3`),
  `M3` lattice operations, and enumeration witnesses (`winskel87_finite_pes_decide_witnesses`)
  are kernel-computable and checked by `decide`. General arbitrary-type domain isomorphisms
  (`winskel87_domain_iso`, `winskel87_pes_iso`, `configToDomain`) use standard classical
  choice (`Classical.choice`) to select least upper bounds and invert bijections.
-/

namespace PNP.EventStructuresWinskel87Atlas

open PNP.Winskel87EventStructureCore
open PNP.Winskel87ConfigDomainCore
open PNP.Winskel87PrimeAlgebraicEquivTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

universe u

/-- **Bridge 1 (`PNP.FiniteAutomata` — Interleaving Trace Regularity & DFA True-Concurrency
Blindness):**
Compiling `sharedTraceList` via `PNP.FiniteAutomata` yields a single concrete finite automaton
whose decider `PNP.FiniteAutomata.decideWord sharedTraceList` recognizes BOTH
`TraceLang pesParallel id` (`a ‖ b`) and `TraceLang pesChoice choiceLabel` (`a.b + b.a`) —
proving both trace languages are regular (`Language.IsRegular`) and indistinguishable to any
DFA — even though the underlying Winskel configuration domains (`4` vs. `5` configurations)
and prime event structures are strictly non-isomorphic. -/
theorem winskel87_bridge_finite_automata_trace_regularity :
    Language.IsRegular (TraceLang pesParallel id : Language Act) ∧
    Language.IsRegular (TraceLang pesChoice choiceLabel : Language Act) ∧
    (∀ w : List Act,
      PNP.FiniteAutomata.decideWord sharedTraceList w = true ↔
        w ∈ TraceLang pesParallel id) ∧
    (∀ w : List Act,
      PNP.FiniteAutomata.decideWord sharedTraceList w = true ↔
        w ∈ TraceLang pesChoice choiceLabel) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) ∧
    IsEmpty (Config pesParallel ≃o Config pesChoice) ∧
    IsEmpty (PESIso pesParallel pesChoice) := by
  have hreg : Language.IsRegular ({ w : List Act | w ∈ sharedTraceList } : Language Act) :=
    PNP.FiniteAutomata.list_language_regular sharedTraceList
  have hdec : ∀ w : List Act,
      PNP.FiniteAutomata.decideWord sharedTraceList w = true ↔ w ∈ sharedTraceList :=
    PNP.FiniteAutomata.decideWord_iff sharedTraceList
  refine ⟨?_, ?_, ?_, ?_,
          PNP.FiniteAutomata.diagonal_language_regular,
          pesParallel_not_orderIso_pesChoice,
          winskel87_true_concurrency_vs_interleaving.2.2.2.2.2.2.2⟩
  · simpa [traceLang_pesParallel] using hreg
  · simpa [traceLang_pesChoice] using hreg
  · intro w
    rw [traceLang_pesParallel]
    exact hdec w
  · intro w
    rw [traceLang_pesChoice]
    exact hdec w

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proof Checking vs. Effective
Finite-PES Verification & Winskel Representation):**
Pairs primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with computable finite-PES configuration/prime verification
(`isConfigFinset_eq_true_iff`, `mem_allPrimesFinset_iff`) and Winskel's representation
isomorphisms (`winskel87_representation_theorem`). -/
theorem winskel87_bridge_peano_effective_verification :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {E : Type} [Fintype E] [DecidableEq E] (𝔼 : PES E)
      [DecidableRel 𝔼.le] [DecidableRel 𝔼.conflict] (s : Finset E),
      (isConfigFinset 𝔼 s = true ↔
        IsDownClosed 𝔼 (s : Set E) ∧ IsConflictFree 𝔼 (s : Set E)) ∧
      (s ∈ allPrimesFinset 𝔼 ↔
        ∃ p : Config 𝔼, IsCompletePrime p ∧ p.carrier = (s : Set E))) ∧
    ((∀ (E : Type u) (𝔼 : PES E), Nonempty (PESIso 𝔼 (Pr (Config 𝔼)))) ∧
     (∀ (D : Type u) [PACDomain D], Nonempty (Config (Pr D) ≃o D))) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun 𝔼 _ _ s => ⟨isConfigFinset_eq_true_iff 𝔼 s, mem_allPrimesFinset_iff 𝔼 s⟩,
   winskel87_representation_theorem⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Alternation Branching & Space-Bounded DFS vs.
True-Concurrency Diamonds, Conflict Heredity & `M₃` Obstruction):**
Pairs Chandra–Kozen–Stockmeyer alternating time/space closure and DFS evaluation
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with the concurrency diamond
(`co_diamond`), conflict-heredity necessity (`winskel87_heredity_sharpness`), and the
impossibility of representing non-distributive `M₃` as any prime event structure's
configuration domain (`winskel87_M3_no_pes_representation`). -/
theorem winskel87_bridge_cks_alternation_concurrency :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {E : Type u} {𝔼 : PES E} {x : Config 𝔼} {e₁ e₂ : E},
      𝔼.co e₁ e₂ → Enabled 𝔼 x e₁ → Enabled 𝔼 x e₂ →
      ∃ y₁ y₂ z : Config 𝔼,
        Step 𝔼 x e₁ y₁ ∧ Step 𝔼 y₁ e₂ z ∧
        Step 𝔼 x e₂ y₂ ∧ Step 𝔼 y₂ e₁ z ∧
        z.carrier = insert e₁ (insert e₂ x.carrier)) ∧
    ((∀ X : Set M3, PairwiseCompatible X → ∃ u : M3, IsLUB X u) ∧
     (∀ p : M3, ¬ IsCompletePrime p) ∧
     (∀ (E : Type u) (𝔼 : PES E), IsEmpty (Config 𝔼 ≃o M3))) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun hco h₁ h₂ => co_diamond hco h₁ h₂,
   ⟨m3_coherent, m3_no_completePrimes, fun _ 𝔼 => winskel87_M3_no_pes_representation 𝔼⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Downward Local Self-Testing vs. Prime-Algebraic
Downward Reconstruction & Morphism Continuity):**
Pairs local downward self-testing certification for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Winskel's downward causal decomposition: every configuration is the
exact join of its finite causal histories (`config_prime_algebraic`), compact elements coincide
with finite configurations (`config_isCompact_iff_finite`), and event-structure morphisms
preserve arbitrary compatible suprema (`pesHom_mapConfig_configSup`). -/
theorem winskel87_bridge_self_reducible_prime_algebraicity :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {E : Type u} (𝔼 : PES E) (x : Config 𝔼),
      IsLUB { p : Config 𝔼 | IsCompletePrime p ∧ p ≤ x } x ∧
      (IsCompact x ↔ x.carrier.Finite)) ∧
    (∀ {E₁ E₂ : Type u} {𝔼₁ : PES E₁} {𝔼₂ : PES E₂} (f : PESHom 𝔼₁ 𝔼₂)
      (X : Set (Config 𝔼₁)) (hX : PairwiseCompatible X),
      ∃ hfX : PairwiseCompatible (f.mapConfig '' X),
        f.mapConfig (configSup X hX) = configSup (f.mapConfig '' X) hfX) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun _ x => ⟨config_prime_algebraic x, config_isCompact_iff_finite x⟩,
   fun f X hX => pesHom_mapConfig_configSup f X hX⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Winskel (1987) flagship theorems — the `PES ↔ PACDomain` representation
isomorphisms, the `a ‖ b` vs. `a.b + b.a` true-concurrency separation (with DFA regularity),
and conflict-heredity + `M₃` sharpness + `decide` witnesses — with the repository's
unconditional constructive complexity separations (`satActiveVars`, `¬ InPPoly`, and explicit
circuit-size lower bounds). -/
theorem eventStructures_winskel87_grand_atlas :
    -- 1. Flagship Theorem 1: Winskel's Representation Isomorphisms (`PES ↔ PACDomain`)
    ((∀ (E : Type u) (𝔼 : PES E), Nonempty (PESIso 𝔼 (Pr (Config 𝔼)))) ∧
     (∀ (D : Type u) [PACDomain D], Nonempty (Config (Pr D) ≃o D))) ∧
    -- 2. Flagship Theorem 2: True-Concurrency vs. Interleaving Separation + DFA Regularity
    ((TraceLang pesParallel id = TraceLang pesChoice choiceLabel) ∧
     Language.IsRegular (TraceLang pesParallel id : Language Act) ∧
     ((allConfigsFinset pesParallel).card = 4 ∧ (allConfigsFinset pesChoice).card = 5) ∧
     IsEmpty (Config pesParallel ≃o Config pesChoice) ∧
     IsEmpty (PESIso pesParallel pesChoice)) ∧
    -- 3. Flagship Theorem 3: Conflict-Heredity & `M₃` Sharpness + `decide` Witnesses
    ((¬ ∀ a b, noHeredityPrePES.le a 2 → noHeredityPrePES.le b 2 →
        ¬ noHeredityPrePES.conflict a b) ∧
     (∀ X : Set M3, PairwiseCompatible X → ∃ u : M3, IsLUB X u) ∧
     (∀ p : M3, ¬ IsCompletePrime p) ∧
     (∀ (E : Type u) (𝔼 : PES E), IsEmpty (Config 𝔼 ≃o M3)) ∧
     ((allConfigsFinset pesDiamond3).card = 5 ∧ (allPrimesFinset pesDiamond3).card = 3)) ∧
    -- 4. Configuration-Domain Coherence, Compactness, Complete Primes & Distributivity
    (∀ {E : Type u} (𝔼 : PES E) (x : Config 𝔼),
      (IsCompact x ↔ x.carrier.Finite) ∧
      (IsCompletePrime x ↔ ∃! e : E, x = Config.principal 𝔼 e) ∧
      IsLUB { p : Config 𝔼 | IsCompletePrime p ∧ p ≤ x } x) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨winskel87_representation_theorem,
         ⟨winskel87_true_concurrency_vs_interleaving.1,
          winskel87_bridge_finite_automata_trace_regularity.1,
          winskel87_true_concurrency_vs_interleaving.2.2.2.2.1,
          pesParallel_not_orderIso_pesChoice,
          winskel87_true_concurrency_vs_interleaving.2.2.2.2.2.2.2⟩,
         ⟨winskel87_heredity_sharpness.2.1,
          m3_coherent,
          m3_no_completePrimes,
          fun _ 𝔼 => winskel87_M3_no_pes_representation 𝔼,
          ⟨winskel87_finite_pes_decide_witnesses.1, winskel87_finite_pes_decide_witnesses.2.1⟩⟩,
         fun _ x => ⟨config_isCompact_iff_finite x,
                     config_isCompletePrime_iff_existsUnique x,
                     config_prime_algebraic x⟩,
         ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Winskel's representation theorem and `M₃` non-representability with the
consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem eventStructures_winskel87_with_barriers [Entailment.Consistent Peano] :
    ((∀ (D : Type u) [PACDomain D], Nonempty (Config (Pr D) ≃o D)) ∧
     (∀ (E : Type u) (𝔼 : PES E), IsEmpty (Config 𝔼 ≃o M3))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨winskel87_representation_theorem.2, fun _ 𝔼 => winskel87_M3_no_pes_representation 𝔼⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.EventStructuresWinskel87Atlas
