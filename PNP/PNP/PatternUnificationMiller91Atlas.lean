/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Miller91PatternSyntaxCore
import PNP.Miller91PruningRaisingMGUCore
import PNP.Miller91DecidableMGUAndSharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Higher-Order Pattern Unification (`L_λ`, Miller 1991 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Dale Miller's 1991
*Journal of Logic and Computation* landmark (*A Logic Programming Language with Lambda-Abstraction,
Function Variables, and Simple Unification*, Vol. 1, No. 4, pp. 497–536, July 1991,
`doi:10.1093/logcom/1.4.497`), establishing decidability and unitary Most General Unifiers (`MGU`)
for the `L_λ` higher-order pattern fragment, sharpness at the pattern boundary, and five live
cross-module bridges across the repository's computability, automata, and complexity modules:

1. **Pattern Syntax & Hereditary Substitution (`PNP.Miller91PatternSyntaxCore`):**
   - Concrete `β-η` normal-form term language `PTerm` (`lam`, `rigid`, `mvar`) with de Bruijn
     bound variables (`bvar`), rigid constants (`const`), and meta-variable spine applications
     (`mvar F args`).
   - Computably decidable Miller `L_λ` pattern predicate (`IsPattern`, `isPatternB`,
     `instDecidableIsPattern`) requiring every meta-variable argument list `args` to consist of
     distinct bound variables (`args.Nodup` and every argument a `bvar`).
   - Hereditary pattern substitution (`psubst σ t`), composition (`compSubst`), and partial
     abstraction (`abstractOver`), proving closure of patterns under pattern substitution
     (`isPattern_psubst`), substitution composition (`psubst_comp`, `validSubst_comp`), and
     binding-respecting abstraction (`abstractOver_spec`).
2. **Miller's Three Canonical Operations, MGU Minimality & Termination Measure
   (`PNP.Miller91PruningRaisingMGUCore`):**
   - **Operation 1 (Flex–Flex Same-Head Intersection, `flexSameSubst`):**
     `F(x₁..x_n) =?= F(y₁..y_n)` binds `F ↦ λz₁..z_n. H(z_{i_1}..z_{i_k})` retaining only
     matching positions (`x_i = y_i`), proving soundness (`flexSameSubst_sound`), MGU factoring
     (`flexSameSubst_mgu`), and strict arity drop (`samePosRev_length_lt`).
   - **Operation 2 (Flex–Flex Distinct-Head Intersection, `flexDiffSubst`):**
     `F(x̄) =?= G(ȳ)` (`F ≠ G`) introduces fresh `H` over `xs ∩ ys`, binding both `F` and `G` to
     project onto common bound variables (`flexDiffSubst_sound`, `flexDiffSubst_mgu`).
   - **Operation 3 (Flex–Rigid Pruning, Occurs Check & Direct Solve, `scanPrune`,
     `pruneSingleSubst`, `flexRigidSolveSubst`):**
     Recursively prunes meta-variables inside `t` to keep only variables in `xs`
     (`pruneSingleSubst_mgu`), rejects rigid scope escapes (`rigidEscape_no_unifier`) and rigid
     occurs-check cycles (`occurs_no_unifier`), and solves `F ↦ λx̄. t'`
     (`flexRigidSolveSubst_sound`, `flexRigidSolveSubst_mgu`).
   - Strict Finset-weight termination lemmas on `mvarWeight ar E = ∑ F ∈ fmvEqs E, (1 + ar F)`.
3. **Executable Decidable Unifier, Unitary MGU & Boundary Sharpness
   (`PNP.Miller91DecidableMGUAndSharpnessTheorem`):**
   - **Flagship Theorem 1 (`miller91_pattern_unification_decidable_mgu`):**
     Total well-founded executable unifier `unifyPattern : Eqs → Option PSubst` terminating on the
     lexicographic measure `(canonWeight E, eqsSize E)`, with:
     - **Soundness** (`unifyPattern_sound`),
     - **Completeness & Unitary MGU** (`unifyPattern_complete_mgu`: every valid unifier `θ`
       factors as `δ ∘ σ` on `fmvEqs E` and on every pattern term over `< freshStart E`), and
     - **Exact Decidability** (`unifyPattern_none_iff_no_unifier`).
   - **Flagship Theorem 2 (`miller91_pattern_boundary_sharpness`):**
     - **(a) Repeated bound variable (`λx. F(x, x) =?= λx. x`):** breaks `args.Nodup` and admits
       two incomparable unifiers (`λu v. u`, `λu v. v`) with no single MGU
       (`sharpness_repeated_var_no_mgu`).
     - **(b) Constant argument (`F(a) =?= g(a, a)`):** breaks bound-variable-only arguments and
       admits four pairwise incomparable unifiers with no single MGU
       (`sharpness_const_arg_no_mgu`).
     - **(c) Scope-escape failure (`λx. F() =?= λx. x`):** cleanly rejected by `unifyPattern = none`
       with zero valid unifiers (`sharpness_scope_escape_unsolvable`), alongside five kernel `rfl`
       MGU traces (`trace_swap_args`, `trace_flex_same`, `trace_flex_diff`, `trace_prune`,
       `trace_prune_multi`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with Miller's decidable `L_λ` pattern
     unification and hereditary substitution closure.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with decidable
     pattern syntax recognition, flex–flex intersection soundness, and kernel `rfl` unification
     traces.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer alternating
     time/space results (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with
     flex–rigid pruning, rigid scope-escape/occurs-check refutation, and exact decidability.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local downward self-testing certification for
     prenex `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with
     unitary MGU certification inside `L_λ` versus non-MGU sharpness outside `L_λ`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full Miller (1991) formalization with
     choice-free active-variable SAT equivalence (`unconditional_constructive_separations_choice_free`),
     as well as consistency-conditional `BinaryMachine` lower bounds, Friedman `Π₂⁰` conservativity,
     and four-barrier relativization separations (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Prior Mechanizations:** Higher-order pattern unification (`L_λ`) was introduced
  by Dale Miller (1991 *JLC*, `doi:10.1093/logcom/1.4.497`; 1992 *JSC*). Functional formulations,
  linear-time algorithms, and dependent-type extensions were developed by Tobias Nipkow (LICS 1993,
  and the classic Isabelle/HOL `Pattern` kernel unification mechanization), Zhenyu Qian (1996),
  and Andreas Abel & Brigitte Pientka (2011). Numerous mechanizations of Miller's pattern
  unification exist across Isabelle/HOL, Coq, Agda, and Lean. This four-module development provides
  a self-contained Lean 4 mechanization of the `L_λ` fragment integrated with this repository's
  computability, automata, and complexity modules.
- **Scope Notes:**
  - Consistent with Miller (1991)'s simply-typed `β-η`-long normal form setting, every meta-variable
    `F` carries a fixed syntactic arity `ar F` enforced by `HasArity ar` and `ValidSubst`
    (`ar F ≤ leadingLams (applyVar σ ar F)`). This guarantees that hereditary substitution keeps
    every term in `β-η`-long normal form and avoids untyped `η`-contraction anomalies in occurs
    checks.
  - Because `unifyPattern` recurses by well-founded induction on `(canonWeight E, eqsSize E)`,
    the primitive-recursive mirror `unifyPatternFuel` is proven to agree identically with
    `unifyPattern` (`unifyPatternFuel_agrees`) so all concrete traces reduce by kernel `rfl`.
  - All core theorems in Modules 1–3 and the choice-free bridges use only standard Lean axioms
    (`[propext, Classical.choice, Quot.sound]`); Bridge 5b explicitly scopes its barrier theorems
    to `[Entailment.Consistent Peano]`.

## References

- D. Miller, *A Logic Programming Language with Lambda-Abstraction, Function Variables, and Simple
  Unification*, Journal of Logic and Computation 1(4):497–536, July 1991,
  `doi:10.1093/logcom/1.4.497`.
- D. Miller, *Unification under a mixed prefix*, Journal of Symbolic Computation 14(4):321–358,
  1992.
- T. Nipkow, *Functional Unification of Higher-Order Patterns*, LICS 1993, pp. 64–74, 1993
  (and Isabelle/HOL `Pattern`).
- Z. Qian, *Unification of higher-order patterns in linear time and space*, Journal of Logic and
  Computation 6(3):315–341, 1996.
- A. Abel and B. Pientka, *Higher-Order Dynamic Pattern Unification for Dependent Types and
  Records*, TLCA 2011, LNCS 6690, pp. 10–26, 2011.
-/

namespace PNP.PatternUnificationMiller91Atlas

open PNP.Miller91PatternSyntaxCore
open PNP.Miller91PruningRaisingMGUCore
open PNP.Miller91DecidableMGUAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof checking in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with closure of Miller `L_λ` patterns under hereditary substitution
(`isPattern_psubst`, `psubst_comp`) and exact decidability of `unifyPattern`
(`miller91_pattern_unification_decidable_mgu`), contrasting syntactic proof/pattern decidability
with undecidable general semantic validity. -/
theorem miller91_bridge_peano_pattern_decidability :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {ar₁ ar₂ ar₃ : MVarId → Nat} {σ δ : PSubst},
      ValidSubst ar₁ ar₂ σ → ValidSubst ar₂ ar₃ δ →
      ValidSubst ar₁ ar₃ (compSubst δ σ) ∧
      ∀ {t : PTerm}, HasArity ar₁ t → IsPattern t →
        IsPattern (psubst σ t) ∧ psubst δ (psubst σ t) = psubst (compSubst δ σ) t) ∧
    (∀ {ar : MVarId → Nat} {E : Eqs}, HasArityEqs ar E → IsPatternEqs E →
      (unifyPattern E = none ↔ ¬ ∃ arOut θ, ValidSubst ar arOut θ ∧ IsUnifier θ E)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          fun hσ hδ => ⟨validSubst_comp hσ hδ,
            fun ha hp => ⟨isPattern_psubst hσ ha hp, psubst_comp hσ hδ ha hp⟩⟩,
          fun ha hp => unifyPattern_none_iff_no_unifier ha hp⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects finite-state regular language recognition and diagonal DFA decidability
(`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with computable
decidability of the `L_λ` pattern syntax predicate (`isPatternB_eq_true_iff`,
`isPatternEqsB_eq_true_iff`), flex–flex intersection soundness (`flexSameSubst_sound`,
`flexDiffSubst_sound`), and concrete `rfl`-verified unification traces. -/
theorem miller91_bridge_finite_automata_pattern_syntax :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ t : PTerm, isPatternB t = true ↔ IsPattern t) ∧
     (∀ E : Eqs, isPatternEqsB E = true ↔ IsPatternEqs E) ∧
     (∀ (F H : MVarId) {xs ys : List BVarId}, xs.length = ys.length →
        psubst (flexSameSubst F xs ys H) (.mvar F (xs.map PTerm.bvar)) =
          psubst (flexSameSubst F xs ys H) (.mvar F (ys.map PTerm.bvar))) ∧
     (∀ {F G H : MVarId}, F ≠ G → ∀ xs ys : List BVarId,
        psubst (flexDiffSubst F xs G ys H) (.mvar F (xs.map PTerm.bvar)) =
          psubst (flexDiffSubst F xs G ys H) (.mvar G (ys.map PTerm.bvar)))) ∧
    (unifyPattern eqSwapArgs =
        some [(0, PTerm.lams 2 (PTerm.appConst 1 [PTerm.bvar 0, PTerm.bvar 1]))] ∧
     unifyPattern eqFlexSameTrace =
        some [(0, PTerm.lams 2 (.mvar 1 [PTerm.bvar 1]))] ∧
     unifyPattern eqFlexDiffTrace =
        some [(0, PTerm.lams 2 (.mvar 2 [PTerm.bvar 0])),
              (1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1]))]) := by
  refine ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                         PNP.FiniteAutomata.decideWord_iff words⟩,
           PNP.FiniteAutomata.diagonal_language_regular⟩,
          ⟨isPatternB_eq_true_iff, isPatternEqsB_eq_true_iff,
           fun F H {_ _} hlen => flexSameSubst_sound F H hlen,
           fun hFG xs ys => flexDiffSubst_sound hFG xs ys⟩,
          ⟨trace_swap_args, trace_flex_same, trace_flex_diff⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer bounded-space / alternating-time closure
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Miller's flex–rigid pruning
and occurs-check refutation (`rigidEscape_no_unifier`, `occurs_no_unifier`,
`flexRigidSolveSubst_sound`), scope-escape unsolvability (`sharpness_scope_escape_unsolvable`),
and iterative multi-occurrence pruning witnesses (`trace_prune`, `trace_prune_multi`). -/
theorem miller91_bridge_cks_pspace_pruning_occurs :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ {ar arOut : MVarId → Nat} {θ : PSubst}, ValidSubst ar arOut θ →
        ∀ {F : MVarId} {xs : List BVarId} {t : PTerm} {v : BVarId} {d' : Nat},
          xs.length = ar F → scanPrune 0 xs t = .rigidEscape v d' →
          psubst θ (.mvar F (xs.map PTerm.bvar)) ≠ psubst θ t) ∧
     (∀ {ar arOut : MVarId → Nat} {θ : PSubst}, ValidSubst ar arOut θ →
        ∀ {F : MVarId} {xs : List BVarId} {t : PTerm},
          xs.length = ar F → HasArity ar t → IsPattern t →
          F ∈ fmv t → (∀ mv args, t ≠ .mvar mv args) →
          psubst θ (.mvar F (xs.map PTerm.bvar)) ≠ psubst θ t) ∧
     (∀ {F : MVarId} {xs : List BVarId} {t body : PTerm},
        F ∉ fmv t → abstractOver 0 xs t = some body →
        psubst (flexRigidSolveSubst F xs body) (.mvar F (xs.map PTerm.bvar)) =
          psubst (flexRigidSolveSubst F xs body) t)) ∧
    (unifyPattern eqScopeEscape = none ∧
     unifyPattern eqPruneTrace =
       some [(1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1])),
             (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 2 [PTerm.bvar 0], PTerm.bvar 0]))] ∧
     unifyPattern eqPruneMultiTrace =
       some [(1, PTerm.lams 2 (.mvar 3 [])),
             (2, PTerm.lams 1 (.mvar 3 [])),
             (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 3 [], .mvar 3 []]))]) := by
  refine ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
           fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
           fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
          ⟨fun {_ _ _} hθ {_ _ _ _ _} harF hesc => rigidEscape_no_unifier hθ harF hesc,
           fun {_ _ _} hθ {_ _ _} harF hat hpt hocc hnon =>
             occurs_no_unifier hθ harF hat hpt hocc hnon,
           fun hnot habs => flexRigidSolveSubst_sound hnot habs⟩,
          ⟨sharpness_scope_escape_unsolvable.2.1, trace_prune, trace_prune_multi⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `decodeQBF_sound`, `qbfWord_primrec`) with Miller's unitary
Most General Unifier certification inside `L_λ` (`unifyPattern_sound`, `unifyPattern_complete_mgu`)
and its sharp breakdown just outside `L_λ` on repeated bound variables
(`sharpness_repeated_var_no_mgu`) and constant arguments (`sharpness_const_arg_no_mgu`). -/
theorem miller91_bridge_self_reducible_qbf_mgu_sharpness :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     (∀ {xs : PNP.SATCertificate.Word} {qs : List Bool} {f : PNP.FiniteSearch.Formula qs.length},
        PNP.SelfReduciblePSPACE.decodeQBF xs = some ⟨qs, f⟩ →
          xs = PNP.SelfReduciblePSPACE.encodeQBF qs f) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {ar : MVarId → Nat} {E : Eqs}, HasArityEqs ar E → IsPatternEqs E →
      (∀ σ, unifyPattern E = some σ →
        ∃ ar', (∀ v < freshStart E, ar' v = ar v) ∧ ValidSubst ar' ar' σ ∧ IsUnifier σ E) ∧
      (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
        ∃ σ ar' δ,
          unifyPattern E = some σ ∧
          (∀ v < freshStart E, ar' v = ar v) ∧
          ValidSubst ar' ar' σ ∧ ValidSubst ar' arOut δ ∧ IsUnifier σ E ∧
          (∀ v ∈ fmvEqs E, applyVar (compSubst δ σ) ar' v = applyVar θ ar v))) ∧
    ((¬ IsPatternEqs eqRepeat ∧
      ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
        ValidSubst arRepeat arOut σ ∧ IsUnifier σ eqRepeat ∧
        (∃ δ₁, applyVar (compSubst δ₁ σ) arRepeat 0 = applyVar thetaProj1 arRepeat 0) ∧
        (∃ δ₂, applyVar (compSubst δ₂ σ) arRepeat 0 = applyVar thetaProj2 arRepeat 0)) ∧
     (¬ IsPatternEqs eqConstArg ∧
      ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
        ValidSubst arConstArg arOut σ ∧ IsUnifier σ eqConstArg ∧
        ∀ b₁ b₂ : Bool, ∃ δ : PSubst,
          applyVar (compSubst δ σ) arConstArg 0 = applyVar (thetaConst b₁ b₂) arConstArg 0)) := by
  refine ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
           fun h => PNP.SelfReduciblePSPACE.decodeQBF_sound h,
           PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
          fun ha hp => ⟨fun _ h => unifyPattern_sound ha hp h, fun arOut θ hθ hu => by
            obtain ⟨σ, ar', δ, h1, h2, h3, h4, h5, h6, _⟩ :=
              unifyPattern_complete_mgu ha hp hθ hu
            exact ⟨σ, ar', δ, h1, h2, h3, h4, h5, h6⟩⟩,
          ⟨⟨sharpness_repeated_var_no_mgu.1, sharpness_repeated_var_no_mgu.2.2.2.2.2.2⟩,
           ⟨sharpness_const_arg_no_mgu.1, sharpness_const_arg_no_mgu.2.2.2.2⟩⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites hereditary pattern substitution closure (`isPattern_psubst`, `psubst_comp`),
Flagship Theorem 1 (`miller91_pattern_unification_decidable_mgu`), and Flagship Theorem 2
(`miller91_pattern_boundary_sharpness`) with the choice-free active-variable SAT equivalence
in `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem patternUnification_miller91_grand_atlas :
    -- 1. Hereditary substitution closure & composition on `L_λ` patterns
    (∀ {ar₁ ar₂ ar₃ : MVarId → Nat} {σ δ : PSubst},
      ValidSubst ar₁ ar₂ σ → ValidSubst ar₂ ar₃ δ →
      ∀ {t : PTerm}, HasArity ar₁ t → IsPattern t →
        IsPattern (psubst σ t) ∧ psubst δ (psubst σ t) = psubst (compSubst δ σ) t) ∧
    -- 2. Flagship Theorem 1: Decidability & unitary MGU for `unifyPattern`
    (∀ {ar : MVarId → Nat} {E : Eqs}, HasArityEqs ar E → IsPatternEqs E →
      (∀ σ, unifyPattern E = some σ →
        ∃ ar', (∀ v < freshStart E, ar' v = ar v) ∧ ValidSubst ar' ar' σ ∧ IsUnifier σ E) ∧
      (∀ arOut θ, ValidSubst ar arOut θ → IsUnifier θ E →
        ∃ σ ar' δ,
          unifyPattern E = some σ ∧
          (∀ v < freshStart E, ar' v = ar v) ∧
          ValidSubst ar' ar' σ ∧ ValidSubst ar' arOut δ ∧ IsUnifier σ E ∧
          (∀ v ∈ fmvEqs E, applyVar (compSubst δ σ) ar' v = applyVar θ ar v) ∧
          (∀ t, AllMVarsLt (freshStart E) t → HasArity ar t → IsPattern t →
            psubst δ (psubst σ t) = psubst θ t)) ∧
      (unifyPattern E = none ↔ ¬ ∃ arOut θ, ValidSubst ar arOut θ ∧ IsUnifier θ E)) ∧
    -- 3. Flagship Theorem 2: Boundary sharpness & 5 concrete kernel-verified MGU traces
    ((¬ IsPatternEqs eqRepeat ∧
      ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
        ValidSubst arRepeat arOut σ ∧ IsUnifier σ eqRepeat ∧
        (∃ δ₁, applyVar (compSubst δ₁ σ) arRepeat 0 = applyVar thetaProj1 arRepeat 0) ∧
        (∃ δ₂, applyVar (compSubst δ₂ σ) arRepeat 0 = applyVar thetaProj2 arRepeat 0)) ∧
     (¬ IsPatternEqs eqConstArg ∧
      (∀ b₁ b₂ c₁ c₂ : Bool, (b₁, b₂) ≠ (c₁, c₂) →
        ¬ ∃ δ : PSubst,
          applyVar (compSubst δ (thetaConst b₁ b₂)) arConstArg 0 =
          applyVar (thetaConst c₁ c₂) arConstArg 0) ∧
      ¬ ∃ (arOut : MVarId → Nat) (σ : PSubst),
        ValidSubst arConstArg arOut σ ∧ IsUnifier σ eqConstArg ∧
        ∀ b₁ b₂ : Bool, ∃ δ : PSubst,
          applyVar (compSubst δ σ) arConstArg 0 = applyVar (thetaConst b₁ b₂) arConstArg 0) ∧
     (unifyPattern eqScopeEscape = none ∧
      unifyPattern eqSwapArgs =
        some [(0, PTerm.lams 2 (PTerm.appConst 1 [PTerm.bvar 0, PTerm.bvar 1]))] ∧
      unifyPattern eqFlexSameTrace =
        some [(0, PTerm.lams 2 (.mvar 1 [PTerm.bvar 1]))] ∧
      unifyPattern eqFlexDiffTrace =
        some [(0, PTerm.lams 2 (.mvar 2 [PTerm.bvar 0])),
              (1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1]))] ∧
      unifyPattern eqPruneTrace =
        some [(1, PTerm.lams 2 (.mvar 2 [PTerm.bvar 1])),
              (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 2 [PTerm.bvar 0], PTerm.bvar 0]))] ∧
      unifyPattern eqPruneMultiTrace =
        some [(1, PTerm.lams 2 (.mvar 3 [])),
              (2, PTerm.lams 1 (.mvar 3 [])),
              (0, PTerm.lams 1 (PTerm.appConst 1 [.mvar 3 [], .mvar 3 []]))])) ∧
    -- 4. Live GrandBarrierSynthesis choice-free active-variable SAT equivalence
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) := by
  refine ⟨fun {_ _ _ _ _} hσ hδ {_} ha hp =>
            ⟨isPattern_psubst hσ ha hp, psubst_comp hσ hδ ha hp⟩,
          fun ha hp => miller91_pattern_unification_decidable_mgu ha hp,
          ⟨miller91_pattern_boundary_sharpness.1,
           miller91_pattern_boundary_sharpness.2.1,
           ⟨miller91_pattern_boundary_sharpness.2.2.1,
            miller91_pattern_boundary_sharpness.2.2.2.2.1,
            miller91_pattern_boundary_sharpness.2.2.2.2.2.1,
            miller91_pattern_boundary_sharpness.2.2.2.2.2.2.1,
            miller91_pattern_boundary_sharpness.2.2.2.2.2.2.2.1,
            miller91_pattern_boundary_sharpness.2.2.2.2.2.2.2.2⟩⟩,
          fun f => PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 f⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Under `[Entailment.Consistent Peano]`, pairs Miller's decidability and unitary MGU theorem for
`L_λ` with the repository's physical `BinaryMachine` crossing-sequence lower bounds on
`SATCertificate.satWord`, uniform Friedman `Π₂⁰` conservativity between `Peano` and `Heyting`,
and the four relativization barriers (`¬ RelativizedQ1` through `¬ RelativizedQ4`). -/
theorem patternUnification_miller91_with_barriers [Entailment.Consistent Peano] :
    (∀ {ar : MVarId → Nat} {E : Eqs}, HasArityEqs ar E → IsPatternEqs E →
      (unifyPattern E = none ↔ ¬ ∃ arOut θ, ValidSubst ar arOut θ ∧ IsUnifier θ E)) ∧
    ((¬∃ (p : BinaryMachine.Program) (c : Nat),
        ∀ x : PNP.GrandBarrierSynthesis.Word,
          BinaryMachine.evaluate p x (c * (x.length + 1) ^ 1) =
            some (PNP.SATCertificate.satWord x)) ∧
     (∀ (R : ArithmeticSemisentence 2),
        PNP.BoundedTranslation.Bounded R →
        ((Peano ⊢ ∀¹ (∃¹ R)) ↔
          (PNP.StandardRoot.Heyting ⊢
            ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R))))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hpan := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun ha hp => unifyPattern_none_iff_no_unifier ha hp,
         ⟨hpan.2.1.2.1, hpan.2.2.1.1⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.PatternUnificationMiller91Atlas
