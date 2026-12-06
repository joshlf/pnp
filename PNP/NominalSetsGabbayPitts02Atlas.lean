/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GP02NominalSetAndSupportCore
import PNP.GP02AlphaEquivAndAbstractionCore
import PNP.GP02FreshnessInductionAndSharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Nominal Sets, Finite Support, and Abstract Syntax with Binders (Gabbay & Pitts 2002 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Murdoch J. Gabbay and
Andrew M. Pitts's landmark paper *"A New Approach to Abstract Syntax with Variable Binding"*,
*Formal Aspects of Computing* **13**(3–5):341–363 (July 2002), `doi:10.1007/s001650200016`
(extended journal version of LICS 1999), together with five live cross-module bridges across
the repository's computability, automata, alternation, QBF self-reducibility, and barrier
infrastructure:

1. **Nominal Sets, Finite Support, Freshness & Some–Any (`PNP.GP02NominalSetAndSupportCore`):**
   - Countable atom set `Atom := ℕ`, computable `freshAtom`, extensional finite-support
     permutation group `AtomPerm` with transposition decomposition
     (`atomPerm_eq_ofSwapList_avoiding`), permutation sets (`PermSet`), finite support (`Supports`,
     `supports_iff_swap`, `supports_inter`), nominal sets (`NominalSet`), freshness (`Fresh`,
     `fresh_iff_cofinite_swap`), unique smallest finite support (`supp`, `isLeast_supp`,
     `supp_act`), the Gabbay–Pitts `И` quantifier (`NewQuant`), `И` self-duality
     (`newQuant_not_iff_of_supports`), and the **Some–Any Equivalence Theorem**
     (`some_any_equiv_of_equivRel`, `some_any_newQuant_equiv_of_equivRel`,
     `some_any_equiv_of_equivPred`).
2. **Atom Abstraction `[a]x` & Nominal `λ`-Calculus (`PNP.GP02AlphaEquivAndAbstractionCore`):**
   - Atom-abstraction quotient `AtomAbs X` (`⟪a⟫ x`), freshness (`fresh_mkAbs_iff`,
     `fresh_mkAbs_self`), smallest support `supp (⟪a⟫ x) = (supp x).erase a`, concretion (`concr`,
     `concr_mkAbs`, `mkAbs_concr`, `concr_act`), and the **Universal Property of Atom Abstraction**
     (`atomAbs_universal_supported`, `atomAbs_universal_equivariant`, `fcb_some_iff_any`).
   - Concrete nominal `λ`-calculus (`RawLam`, `AlphaEq`, `alphaEqBool`, `DecidableRel AlphaEq`,
     quotient `NomLam`), proving `NomLam` is a `NominalSet` with `supp t = t.fv`
     (`NomLam.supp_eq_fv`) and `NomLam.lam a t = NomLam.lam b u ↔ ⟪a⟫ t = ⟪b⟫ u`.
3. **Freshness Induction, Nominal Recursion, Substitution Algebra & Sharpness
   (`PNP.GP02FreshnessInductionAndSharpnessTheorem`):**
   - **Flagship Theorem 1 (`gp02_nominal_recursion_and_induction`):** Context-avoiding freshness
     structural induction (`nomLam_fresh_ind`, `nomLam_fresh_ind_ctx`) and existence/uniqueness of
     the finitely supported nominal recursor `nomRec` under the Freshness Condition for Binders,
     instantiated to canonical capture-avoiding substitution `subst t x u`.
   - **Flagship Theorem 2 (`gp02_substitution_algebra`):** Freshness cancellation
     (`subst_fresh`), equivariance (`subst_act`, `subst_swap`), renaming (`subst_rename_var`),
     freshness preservation (`fv_subst_subset`, `fresh_subst`), and Barendregt's substitution
     composition lemma (`subst_comp`), plus exact agreement with kernel-reducible `rawSubstExec`.
   - **Flagship Theorem 3 (`gp02_finite_support_sharpness`, `gp02_concrete_nomLam_witnesses`):**
     Explicit infinite-support counterexample `evenAtoms : Set Atom` (`¬ HasFinSupp evenAtoms`,
     `∀ a, ¬ (a #ₐ evenAtoms)`), failure of Some–Any and `И` self-duality on `evenPred`, and
     kernel-checked `rfl`/`decide` witnesses for `λx. x ∼ λy. y`, `λx. λy. x ∼ λz. λw. z`,
     `λx. λy. x ≁ λx. λy. y`, and capture-avoiding `(λx. y)[y := x] = λz. x ≠ λx. x`.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking and
     numeral substitution (`primrecRel_proof_peano`, `primrecPred_badCode`,
     `substNumeralNat_primrec`) with nominal recursion and equivariant capture-avoiding
     substitution (`gp02_substitution_algebra`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Pairs finite-state regular decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with finite-support
     minimality (`isLeast_supp`, `NomLam.supp_eq_fv`) in contrast to `evenAtoms`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs alternating `∃`/`∀` complexity
     (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Gabbay–Pitts `И`
     self-duality and Some–Any collapse (`some_any_newQuant_equiv_of_equivRel`,
     `newQuant_not_iff_of_supports`) vs. its breakdown on `evenPred`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `QBF` local downward self-testing
     (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with the universal property of atom
     abstraction (`atomAbs_universal_supported`), freshness induction (`nomLam_fresh_ind_ctx`),
     and the `NomLam.lam` ↔ `AtomAbs NomLam` correspondence.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full Gabbay–Pitts (2002) nominal-sets
     and nominal `λ`-calculus formalization with active-variable finite-support SAT equivalence
     (`satActiveVars f = sat f`), constructive non-uniform circuit separation
     (`¬ InPPoly diagonalHardLang`), and the consistency-conditional four-barrier synthesis
     (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Nominal sets, finite support, freshness, atom
  abstraction `[a]x`, the `И` quantifier, and α-structural recursion/induction were founded by
  M. J. Gabbay and A. M. Pitts (*A New Approach to Abstract Syntax with Variable Binding*, LICS
  1999; FAC 2002, `doi:10.1007/s001650200016`) and developed further by A. M. Pitts (*Nominal
  Logic*, Inf. Comput. 2003; *Alpha-Structural Recursion and Induction*, JACM 2006; *Nominal
  Sets*, CUP 2013). Landmark prior mechanizations in interactive theorem provers include
  C. Urban and C. Tasson (*Nominal Techniques in Isabelle/HOL*, CADE 2005; *Nominal Isabelle*,
  2008), B. Aydemir, A. Bohannon, and S. Weirich (Coq), and subsequent Agda, Coq, Isabelle, and
  Lean formalizations. The present four-module development provides a self-contained Lean 4
  formalization integrated with this repository's computability, automata, and complexity
  libraries.
- **Scope Notes:**
  - `AtomPerm` operations (`1`, `*`, `⁻¹`, `swap`, `ofSwapList`), `RawLam` actions, `freeVars`,
    and the list-based executors `alphaEqExec` and `rawSubstExec` are fully kernel-computable
    and exercised directly by `rfl`/`decide`.
  - General `supp` on arbitrary `[NominalSet X]` uses classical choice (`Classical.choose`) to
    filter an arbitrary finite support down to `{a | ¬ (a #ₐ x)}`; on `NomLam`, `supp t` is
    proved equal to the computable finite set `t.fv` (`NomLam.supp_eq_fv`).

## References

- M. J. Gabbay and A. M. Pitts, *A New Approach to Abstract Syntax with Variable Binding*,
  Formal Aspects of Computing **13**(3–5):341–363, 2002, `doi:10.1007/s001650200016`.
- A. M. Pitts, *Nominal Logic, a First Order Theory of Names and Binding*, Information and
  Computation **186**(2):165–193, 2003.
- A. M. Pitts, *Nominal Sets: Names and Symmetry in Computer Science*, Cambridge University
  Press, 2013.
- C. Urban and C. Tasson, *Nominal Techniques in Isabelle/HOL*, CADE-20, LNAI 3632,
  pp. 38–53, 2005.
-/

namespace PNP.NominalSetsGabbayPitts02Atlas

open PNP.GP02NominalSetAndSupportCore
open PNP.GP02NominalSetAndSupportCore.AtomPerm
open PNP.GP02AlphaEquivAndAbstractionCore
open PNP.GP02FreshnessInductionAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive Peano proof checking and Gödel-coded numeral substitution
(`primrecRel_proof_peano`, `primrecPred_badCode`, `substNumeralNat_primrec`) with Gabbay–Pitts
equivariant capture-avoiding substitution and Barendregt substitution composition on `NomLam`
(`gp02_substitution_algebra`), contrasting arithmetic coding of bound variables with
permutation-based nominal binding. -/
theorem gp02_bridge_peano_binding_and_substitution :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode ∧
     Primrec₂ PNP.ComputablePeanoProof.substNumeralNat) ∧
    (∀ (x : Atom) (t u : NomLam), x #ₐ t → subst t x u = t) ∧
    (∀ (π : AtomPerm) (t : NomLam) (x : Atom) (u : NomLam),
      π •ₐ subst t x u = subst (π •ₐ t) (π x) (π •ₐ u)) ∧
    (∀ (x y : Atom) (t u v : NomLam), x ≠ y → x #ₐ v →
      subst (subst t x u) y v = subst (subst t y v) x (subst u y v)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    PNP.ComputablePeanoProof.substNumeralNat_primrec⟩,
   gp02_substitution_algebra.1,
   gp02_substitution_algebra.2.1,
   gp02_substitution_algebra.2.2.2.1⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects finite-state regular decidability over finite word lists (`list_language_regular`,
`decideWord_iff`, `diagonal_language_regular`) with finite-support minimality in nominal sets
(`isLeast_supp`, `NomLam.supp_eq_fv`) and contrasts finite support against the infinite-support
subset `evenAtoms` (`evenAtoms_no_fin_supp`, `evenAtoms_no_fresh`). -/
theorem gp02_bridge_finite_automata_finite_support :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ {X : Type} [NominalSet X] (x : X),
        IsLeast { S : Finset Atom | Supports S x } (supp x)) ∧
     (∀ t : NomLam, supp t = t.fv) ∧
     (¬ HasFinSupp evenAtoms ∧ ∀ a : Atom, ¬ (a #ₐ evenAtoms))) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨fun x => isLeast_supp x,
    NomLam.supp_eq_fv,
    ⟨evenAtoms_no_fin_supp, evenAtoms_no_fresh⟩⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer alternating `∃`/`∀` quantifier blocks and bounded-space
closure (`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with Gabbay–Pitts `И`
freshness quantification: on finitely supported predicates, `∃`-fresh collapses to `∀`-fresh and
`И` is self-dual (`some_any_newQuant_equiv_of_equivRel`, `newQuant_not_iff_of_supports`), whereas
without finite support `evenPred` breaks both principles. -/
theorem gp02_bridge_cks_alternation_vs_new_quant :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    ((∀ {X : Type} [NominalSet X] {R : Atom → X → Prop}, EquivariantRel R → ∀ x : X,
        ((∃ a : Atom, a #ₐ x ∧ R a x) ↔ (∀ a : Atom, a #ₐ x → R a x)) ∧
        ((∀ a : Atom, a #ₐ x → R a x) ↔ NewQuant (fun a => R a x))) ∧
     (∀ {P : Atom → Prop} {S : Finset Atom}, Supports S P →
        (NewQuant (fun a => ¬ P a) ↔ ¬ NewQuant P))) ∧
    (((∃ a : Atom, a #ₐ (0 : Atom) ∧ evenPred a) ∧
       ¬ (∀ a : Atom, a #ₐ (0 : Atom) → evenPred a)) ∧
     (¬ NewQuant evenPred ∧ ¬ NewQuant (fun a => ¬ evenPred a))) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   ⟨fun hR x => some_any_newQuant_equiv_of_equivRel hR x,
    fun hS => newQuant_not_iff_of_supports hS⟩,
   ⟨evenPred_fails_some_any, evenPred_fails_newQuant_self_duality⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Connects quantified Boolean formula local downward self-testing
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with the universal property of atom
abstraction (`atomAbs_universal_supported`), context-avoiding freshness induction
(`nomLam_fresh_ind_ctx`), and the exact correspondence between `NomLam.lam` and `AtomAbs NomLam`. -/
theorem gp02_bridge_self_reducible_qbf_binders :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {X Y : Type} [NominalSet X] [NominalSet Y] {S : Finset Atom}
      (f : Atom → X → Y), Supports S f →
      (∀ a : Atom, a ∉ S → ∀ x : X, a #ₐ f a x) →
      ∃! g : AtomAbs X → Y,
        Supports S g ∧ ∀ a : Atom, a ∉ S → ∀ x : X, g (⟪a⟫ x) = f a x) ∧
    ((∀ (a b : Atom) (t u : NomLam), NomLam.lam a t = NomLam.lam b u ↔ (⟪a⟫ t) = (⟪b⟫ u)) ∧
     (∀ {X : Type} [NominalSet X] (ctx : X) (P : NomLam → Prop),
        (∀ a : Atom, P (.var a)) →
        (∀ t u : NomLam, P t → P u → P (.app t u)) →
        (∀ (a : Atom) (t : NomLam), a #ₐ ctx → P t → P (.lam a t)) →
        ∀ t : NomLam, P t)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun f hf hfcb => atomAbs_universal_supported f hf hfcb,
   ⟨NomLam.lam_eq_iff_mkAbs_eq,
    fun ctx _ hv ha hl t => nomLam_fresh_ind_ctx ctx hv ha hl t⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Gabbay–Pitts (2002) Flagship Theorems, least finite support, Some–Any
equivalence, the universal property of atom abstraction, nominal structural recursion and
freshness induction, capture-avoiding substitution algebra, finite-support sharpness, and
concrete `rfl`/`decide` witnesses with the repository's unconditional active-variable finite-support
SAT equivalence and constructive non-uniform circuit separation. -/
theorem nominalSets_gabbayPitts02_grand_atlas :
    -- 1. Least finite support, Some–Any equivalence, and И self-duality
    ((∀ {X : Type} [NominalSet X] (x : X),
        IsLeast { S : Finset Atom | Supports S x } (supp x)) ∧
     (∀ {X : Type} [NominalSet X] {R : Atom → X → Prop}, EquivariantRel R → ∀ x : X,
        ((∃ a : Atom, a #ₐ x ∧ R a x) ↔ (∀ a : Atom, a #ₐ x → R a x)) ∧
        ((∀ a : Atom, a #ₐ x → R a x) ↔ NewQuant (fun a => R a x)))) ∧
    -- 2. Atom abstraction [a]x, concretion, universal property, and NomLam support = fv
    ((∀ {X : Type} [NominalSet X] (a : Atom) (x : X),
        a #ₐ (⟪a⟫ x) ∧ supp (⟪a⟫ x) = (supp x).erase a) ∧
     (∀ {X Y : Type} [NominalSet X] [NominalSet Y] (f : Atom → X → Y),
        EquivariantFun₂ f → (∀ a x, a #ₐ f a x) →
        ∃! g : AtomAbs X → Y, EquivariantFun g ∧ ∀ a x, g (⟪a⟫ x) = f a x) ∧
     (∀ t : NomLam, supp t = t.fv)) ∧
    -- 3. Flagship Theorem 1 & 2: Freshness induction, nominal recursion, and substitution algebra
    ((∀ {Y : Type} [NominalSet Y] (spec : NomRecSpec Y),
        ∃! f : NomLam → Y,
          Supports spec.suppSet f ∧
          (∀ a : Atom, f (.var a) = spec.fvar a) ∧
          (∀ t u : NomLam, f (.app t u) = spec.fapp t u (f t) (f u)) ∧
          (∀ a : Atom, a ∉ spec.suppSet → ∀ t : NomLam, f (.lam a t) = spec.flam a t (f t))) ∧
     (∀ (x : Atom) (t u : NomLam), x #ₐ t → subst t x u = t) ∧
     (∀ (a b c : Atom) (t u : NomLam),
        swap a b •ₐ subst t c u = subst (swap a b •ₐ t) (swap a b c) (swap a b •ₐ u)) ∧
     (∀ (x y : Atom) (t u v : NomLam), x ≠ y → x #ₐ v →
        subst (subst t x u) y v = subst (subst t y v) x (subst u y v))) ∧
    -- 4. Flagship Theorem 3: Finite-support sharpness & concrete NomLam α/substitution witnesses
    ((¬ HasFinSupp evenAtoms ∧ (∀ a : Atom, ¬ (a #ₐ evenAtoms)) ∧
       ¬ NewQuant evenPred ∧ ¬ NewQuant (fun a => ¬ evenPred a)) ∧
     (NomLam.lam 0 (.var 0) = NomLam.lam 1 (.var 1) ∧
      NomLam.lam 0 (.lam 1 (.var 0)) = NomLam.lam 2 (.lam 3 (.var 2)) ∧
      subst (NomLam.lam 0 (.var 1)) 1 (.var 0) = NomLam.lam 2 (.var 0) ∧
      subst (NomLam.lam 0 (.var 1)) 1 (.var 0) ≠ NomLam.lam 0 (.var 0))) ∧
    -- 5. Live GrandBarrierSynthesis unconditional finite-support SAT & circuit separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun x => isLeast_supp x, fun hR x => some_any_newQuant_equiv_of_equivRel hR x⟩,
   ⟨fun a x => ⟨fresh_mkAbs_self a x, supp_mkAbs a x⟩,
    fun f hf hfcb => atomAbs_universal_equivariant f hf hfcb,
    NomLam.supp_eq_fv⟩,
   ⟨gp02_nominal_recursion_and_induction.2,
    gp02_substitution_algebra.1,
    gp02_substitution_algebra.2.2.1,
    gp02_substitution_algebra.2.2.2.1⟩,
   ⟨⟨evenAtoms_no_fin_supp, evenAtoms_no_fresh,
     evenPred_fails_newQuant_self_duality.1, evenPred_fails_newQuant_self_duality.2⟩,
    ⟨gp02_concrete_nomLam_witnesses.1, gp02_concrete_nomLam_witnesses.2.1,
     gp02_concrete_nomLam_witnesses.2.2.2.1, gp02_concrete_nomLam_witnesses.2.2.2.2⟩⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs the unconditional Gabbay–Pitts (2002) nominal-sets core with the consistency-conditional
four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem nominalSets_gabbayPitts02_with_barriers [Entailment.Consistent Peano] :
    (∀ (x y : Atom) (t u v : NomLam), x ≠ y → x #ₐ v →
      subst (subst t x u) y v = subst (subst t y v) x (subst u y v)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun _ _ _ _ _ hxy hxv => subst_comp hxy hxv,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.NominalSetsGabbayPitts02Atlas
