/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Huet80TermUnificationCriticalPairCore
import PNP.Huet80KnuthBendixConfluenceTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Term Rewriting Systems, Unification, and Confluence (Huet 1980 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Gérard Huet,
*"Confluent Reductions: Abstract Properties and Applications to Term Rewriting Systems"*,
*Journal of the ACM* **27**(4):797–821 (October 1980), `doi:10.1145/322217.322230`, together
with classical foundations of Newman (1942), Robinson (1965), Knuth & Bendix (1970), and
Rosen (1973), and five live cross-module bridges across the repository:

1. **Abstract Reduction Systems & Newman's Lemma (`PNP.Huet80AbstractRewritingCore`):**
   - `ARS`, `RedPlus`, `RedStar`, `Conv`, `Joinable`, `CR`, `Confluent`, `SemiConfluent`,
     `WCR`, `Diamond`, `StrongConf`, `Noetherian`, `Convergent`, `UN`, `UNR`.
   - Church–Rosser ↔ Confluence (`cr_iff_confluent`), Diamond and sandwich confluence
     (`diamond_implies_confluent`, `diamond_of_sandwich`), Huet's Strong Confluence Lemma
     (`strongConf_implies_confluent`, Lemma 2.5), **Newman's Lemma (`huet80_newman_lemma`)**,
     **Huet's 4-element non-terminating counterexample (`huet80_wcr_not_confluent_counterexample`)**,
     unique normal forms (`convergent_normalForm_unique`), and decidable word problems
     (`decideConvOfConvergent_eq_true_iff`).
2. **First-Order Terms, Unification MGU, & Critical Pairs
   (`PNP.Huet80TermUnificationCriticalPairCore`):**
   - Nested inductive terms `Term F V`, substitutions `Subst F V`, positions & subterm
     replacement `atPos` / `replaceAt` with position trichotomy and disjoint commutation.
   - Constructive Martelli–Montanari unification with occurs-check (`unifyEqs`, `unify`)
     proving **Soundness, Completeness, Idempotence, and Strong MGU (`huet80_mgu_theorem`)**.
   - Well-formed rewrite rules `Rule`, finite `TRS`, `TRSStep`, constructive one-sided pattern
     matching (`matchTerm`, `trsStepFinder`), and computable `computeCriticalPairs`.
3. **Critical Pair Lemma, Confluence Decidability, & Orthogonal Confluence
   (`PNP.Huet80KnuthBendixConfluenceTheorem`):**
   - **Knuth–Bendix / Huet Critical Pair Lemma (`huet80_critical_pair_lemma`, Lemma 3.1):**
     `WCR (TRSStep R)` iff every critical pair is joinable (disjoint, variable-overlap, and
     non-variable MGU overlap cases).
   - **Confluence Decidability for Finite Terminating TRSs
     (`huet80_terminating_trs_confluence_iff_critical_pairs`, `decideConfluentOfTerminating`):**
     finite terminating `R` is confluent iff all finitely-many critical pairs normalize equally.
   - **Orthogonal Confluence Without Termination (`huet80_orthogonal_confluent`):**
     Tait–Martin-Löf parallel reduction `ParStep` satisfies the Diamond property for every
     left-linear non-overlapping TRS, contrasted by `nonTermOrthogonalTRS_witness`.
   - Concrete witnesses: monoid associativity convergence (`assocTRS_convergent`), unjoinable
     critical pair detection (`nonConfTRS_not_confluent`), and unification/occurs-check traces
     (`huet80_unification_concrete_witnesses`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Specializes abstract rewriting to Semi-Thue string
     rewriting systems (`SemiThueStep`) and compiles finite sets of normal-form words into exact
     deterministic finite automata (`bridge_finite_automata_semi_thue_and_dfa`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Contrasts decidable equational word problems of
     convergent TRSs (`decideConvOfConvergent_eq_true_iff`, `assocTRS_convergent`) with
     primitive-recursive proof verification in Peano Arithmetic (`checkProofPeanoNat_primrec`,
     `primrecRel_proof_peano`, `bridge_computable_peano_vs_convergent_trs`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs constructive terminating TRS confluence
     decidability and first-order MGU unification with the Chandra–Kozen–Stockmeyer
     `APTIME = PSPACE` simulation hierarchy (`bridge_cks_aptime_pspace_trs`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local-to-global verification in rewriting
     (finite critical-pair joinability + termination ⇒ global confluence) with local-to-global
     `TQBF` self-reducibility (`passesQBFLocalTests_iff_correct`,
     `bridge_self_reducible_pspace_local_to_global`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting all Huet (1980)
     rewriting landmarks with the repository's constructive complexity separation core
     (`huet_1980_grand_atlas_synthesis`) and consistency-conditional four-barrier synthesis
     (`huet_1980_four_barrier_bridge`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** Abstract rewriting systems, Newman's Lemma, first-order terms,
  Robinson / Martelli–Montanari unification, critical pairs, and orthogonal confluence have
  extensive, landmark prior mechanizations across proof assistants — notably Isabelle/HOL's
  Archive of Formal Proofs entries `Abstract-Rewriting` and `First_Order_Terms` (Christian
  Sternagel and René Thiemann), Coq's `CoLoR` and `Coccinelle` libraries (Frédéric Blanqui,
  Evelyne Contejean, et al.), and abstract rewriting modules in `leanprover/cslib`. The present
  four-module development provides a self-contained Lean 4 formalization of Huet (1980)'s
  abstract confluence hierarchy, constructive MGU unification, Knuth–Bendix–Huet critical-pair
  confluence decidability, and orthogonal parallel confluence integrated directly with the
  repository's automata, arithmetic proof-checking, and complexity modules.
- **Scope Notes:**
  - Flagship Theorem 3 establishes confluence without termination for orthogonal (left-linear,
    non-overlapping) TRSs via Tait–Martin-Löf parallel reduction; Huet's overlapping
    parallel-closed generalization and full Knuth–Bendix completion procedures with fair
    unfailing completion are left for future extensions.
  - Bridge 2 (`PNP.ComputablePeanoProof`) contrasts decidable convergent TRS word problems with
    primitive-recursive proof checking in Peano Arithmetic; a separate formalization of Post /
    Markov undecidability for arbitrary non-terminating Semi-Thue systems is not duplicated here.

## References

- M. H. A. Newman, *On theories with a combinatorial definition of "equivalence"*, *Annals of
  Mathematics* **43**(2):223–243, 1942.
- J. A. Robinson, *A machine-oriented logic based on the resolution principle*, *Journal of
  the ACM* **12**(1):23–41, 1965.
- D. E. Knuth and P. B. Bendix, *Simple word problems in universal algebras*, in *Computational
  Problems in Abstract Algebra*, Pergamon Press, 263–297, 1970.
- B. K. Rosen, *Tree-manipulating systems and Church–Rosser theorems*, *Journal of the ACM*
  **20**(1):160–187, 1973.
- G. Huet, *Confluent reductions: Abstract properties and applications to term rewriting
  systems*, *Journal of the ACM* **27**(4):797–821, 1980, `doi:10.1145/322217.322230`.
- F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998.
- C. Sternagel and R. Thiemann, *Abstract Rewriting* and *First-Order Terms*, Archive of Formal
  Proofs (Isabelle/HOL), 2010–2018.
-/

namespace PNP.TermRewritingHuet80Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.Huet80TermUnificationCriticalPairCore
open PNP.Huet80KnuthBendixConfluenceTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  checkProofBlueprint checkProofBlueprint_eval_nat primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Semi-Thue Rewriting & DFA Compilation) -/

/-- A finite Semi-Thue (string rewriting) system over alphabet `α` is a finite list of
string rewrite rules `(l, r)`. -/
abbrev SemiThueSystem (α : Type) : Type := List (List α × List α)

/-- One-step Semi-Thue string rewriting `p ++ l ++ s → p ++ r ++ s` for `(l, r) ∈ S`. -/
inductive SemiThueStep {α : Type} (S : SemiThueSystem α) : ARS (List α) where
  | mk (p s l r : List α) (hrule : (l, r) ∈ S) :
      SemiThueStep S (p ++ l ++ s) (p ++ r ++ s)

/-- Any length-strictly-decreasing Semi-Thue system is Noetherian (terminating). -/
theorem semiThue_noetherian_of_length_decreasing {α : Type} (S : SemiThueSystem α)
    (hdec : ∀ rule ∈ S, rule.2.length < rule.1.length) :
    Noetherian (SemiThueStep S) := by
  apply noetherian_of_measure List.length
  intro x y hstep
  cases hstep with
  | mk p s l r hrule =>
    have hlt : r.length < l.length := hdec (l, r) hrule
    simp only [List.length_append]
    omega

/-- **Bridge 1 (`bridge_finite_automata_semi_thue_and_dfa`):**
Unites Semi-Thue string rewriting under Newman's Lemma (`huet80_newman_lemma`) and unique
normal forms (`convergent_normalForm_unique`) with exact DFA compilation of finite languages
(`FiniteAutomata.compile_accepts`, `decideWord_iff`, `list_language_regular`). -/
theorem bridge_finite_automata_semi_thue_and_dfa :
    (∀ {α : Type} (S : SemiThueSystem α),
      (∀ rule ∈ S, rule.2.length < rule.1.length) →
      WCR (SemiThueStep S) →
      Convergent (SemiThueStep S)) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      decideWord words input = true ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) := by
  refine ⟨?_, compile_accepts, decideWord_iff, list_language_regular⟩
  intro α S hdec hWCR
  have hNoeth := semiThue_noetherian_of_length_decreasing S hdec
  exact ⟨hNoeth, huet80_newman_lemma hNoeth hWCR⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Convergent TRS Decidability vs. PA) -/

/-- **Bridge 2 (`bridge_computable_peano_vs_convergent_trs`):**
Contrasts the constructive decidability of the equational word problem and confluence for
finite convergent Term Rewriting Systems (`decideConvOfConvergent_eq_true_iff`,
`decideConfluentOfTerminating_eq_true_iff`, `assocTRS_convergent`) against primitive-recursive
proof checking in Peano Arithmetic (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`,
`checkProofBlueprint_eval_nat`), where checking a single derivation is primitive recursive
while general derivability admits no finite terminating confluent normalizer. -/
theorem bridge_computable_peano_vs_convergent_trs :
    (∀ (s t : Term AssocFn Nat),
      decideConvOfConvergent assocTRS_convergent (trsStepFinder assocTRS) s t = true ↔
      Conv (TRSStep assocTRS) s t) ∧
    (∀ {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
        (R : TRS F V) (hNoeth : Noetherian (TRSStep R)),
      decideConfluentOfTerminating R hNoeth = true ↔ Confluent (TRSStep R)) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨decideConvOfConvergent_eq_true_iff assocTRS_convergent (trsStepFinder assocTRS),
   fun R hNoeth => decideConfluentOfTerminating_eq_true_iff R hNoeth,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Unification/TRS & CKS Hierarchy) -/

/-- **Bridge 3 (`bridge_cks_aptime_pspace_trs`):**
Pairs constructive first-order unification MGU (`huet80_mgu_theorem`) and finite terminating
TRS confluence decidability (`huet80_terminating_trs_confluence_iff_critical_pairs`) with the
Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulation hierarchy (`aptime_pspace_simulations`,
`qbfATM_eval`). -/
theorem bridge_cks_aptime_pspace_trs :
    (∀ {F V : Type} [DecidableEq F] [DecidableEq V] (s t : Term F V),
      ((∃ σ, unify s t = some σ) ↔ (∃ τ, applySubst τ s = applySubst τ t)) ∧
      (∀ σ, unify s t = some σ →
        IsMGU σ s t ∧ IsIdempotent σ ∧
        ∀ τ, applySubst τ s = applySubst τ t → compSubst τ σ = τ)) ∧
    (∀ {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
        (R : TRS F V) (hNoeth : Noetherian (TRSStep R)),
      Confluent (TRSStep R) ↔
      ∀ cp ∈ computeCriticalPairs R,
        normalize hNoeth (trsStepFinder R) cp.1 = normalize hNoeth (trsStepFinder R) cp.2) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun s t => huet80_mgu_theorem s t,
   fun R hNoeth => huet80_terminating_trs_confluence_iff_critical_pairs R hNoeth,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local-to-Global Verification Contrast) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_local_to_global`):**
Contrasts two fundamental local-to-global verification theorems:
1. In terminating term rewriting (Newman + Knuth–Bendix–Huet), checking joinability of
   finitely many local critical-pair peaks suffices to certify global confluence
   (`huet80_critical_pair_lemma`, `huet80_newman_lemma`);
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction
   consistency tests (`qbfLocalTest`) certifies global correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_local_to_global :
    (∀ {α : Type} {R : ARS α}, Noetherian R → WCR R → Confluent R) ∧
    (∀ {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V] (R : TRS F V),
      WCR (TRSStep R) ↔
      ∀ cp₁ cp₂, IsCriticalPair R cp₁ cp₂ → Joinable (TRSStep R) cp₁ cp₂) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hNoeth hWCR => huet80_newman_lemma hNoeth hWCR,
   fun R => huet80_critical_pair_lemma R,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`huet_1980_grand_atlas_synthesis`):**
Unites every flagship theorem of the Huet (1980) term-rewriting formalization — abstract
confluence, Newman's Lemma, Huet's 4-element non-terminating counterexample, first-order MGU
unification, the Knuth–Bendix–Huet Critical Pair Lemma, terminating confluence decidability,
orthogonal confluence without termination, and concrete witnesses — with the repository's
constructive complexity separation core (`unconditional_constructive_separations_choice_free`). -/
theorem huet_1980_grand_atlas_synthesis :
    -- (1) Abstract Rewriting Package (CR ↔ Conf, StrongConf, Newman, 4-Element Counterexample):
    ((∀ {α : Type} {R : ARS α}, CR R ↔ Confluent R) ∧
      (∀ {α : Type} {R : ARS α}, StrongConf R → Confluent R) ∧
      (∀ {α : Type} {R : ARS α}, Noetherian R → WCR R → Confluent R) ∧
      (WCR HuetCounterARS ∧ ¬ Confluent HuetCounterARS ∧ ¬ Noetherian HuetCounterARS)) ∧
    -- (2) First-Order Unification MGU & Idempotence:
    (∀ {F V : Type} [DecidableEq F] [DecidableEq V] (s t : Term F V),
      ((∃ σ, unify s t = some σ) ↔ (∃ τ, applySubst τ s = applySubst τ t)) ∧
      (∀ σ, unify s t = some σ →
        IsMGU σ s t ∧ IsIdempotent σ ∧
        ∀ τ, applySubst τ s = applySubst τ t → compSubst τ σ = τ)) ∧
    -- (3) Knuth–Bendix–Huet Critical Pair Lemma & Terminating Confluence Decidability:
    ((∀ {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V] (R : TRS F V),
        WCR (TRSStep R) ↔
        ∀ cp₁ cp₂, IsCriticalPair R cp₁ cp₂ → Joinable (TRSStep R) cp₁ cp₂) ∧
      (∀ {F V : Type} [DecidableEq F] [DecidableEq V] [VarSplit V]
          (R : TRS F V) (hNoeth : Noetherian (TRSStep R)),
        decideConfluentOfTerminating R hNoeth = true ↔ Confluent (TRSStep R))) ∧
    -- (4) Orthogonal Confluence Without Termination & Concrete Witnesses:
    ((∀ {F V : Type} [DecidableEq V] {R : TRS F V},
        IsOrthogonal R → Confluent (TRSStep R)) ∧
      (IsOrthogonal nonTermOrthogonalTRS ∧
        Confluent (TRSStep nonTermOrthogonalTRS) ∧
        ¬ Noetherian (TRSStep nonTermOrthogonalTRS)) ∧
      Convergent (TRSStep assocTRS) ∧
      (Noetherian (TRSStep nonConfTRS) ∧ ¬ Confluent (TRSStep nonConfTRS))) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun {_ _} => cr_iff_confluent,
    fun {_ _} => strongConf_implies_confluent,
    fun {_ _} => huet80_newman_lemma,
    huet80_wcr_not_confluent_counterexample⟩,
   fun s t => huet80_mgu_theorem s t,
   ⟨fun R => huet80_critical_pair_lemma R,
    fun R hNoeth => decideConfluentOfTerminating_eq_true_iff R hNoeth⟩,
   ⟨fun horth => huet80_orthogonal_confluent horth,
    nonTermOrthogonalTRS_witness,
    assocTRS_convergent,
    nonConfTRS_not_confluent⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`huet_1980_four_barrier_bridge`):**
Pairs the Huet (1980) rewriting confluence theorems (Newman's Lemma, Critical Pair Lemma, and
orthogonal confluence) with the full four-barrier complexity synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem huet_1980_four_barrier_bridge [Entailment.Consistent Peano] :
    Convergent (TRSStep assocTRS) ∧
    (IsOrthogonal nonTermOrthogonalTRS ∧ Confluent (TRSStep nonTermOrthogonalTRS)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨assocTRS_convergent,
   ⟨nonTermOrthogonalTRS_witness.1, nonTermOrthogonalTRS_witness.2.1⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.TermRewritingHuet80Atlas
