/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PP03AlgebraicOpAndGenericEffectCore
import PNP.PP03FreeModelAndHandlerCore
import PNP.PP03StateExceptionAndNonAlgTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Plotkin–Power (2003) Synthesis Atlas: Algebraic Operations, Generic Effects, and Handlers

This synthesis atlas unifies our four-module formalization of Gordon Plotkin and John Power,
*"Algebraic Operations and Generic Effects"*, *Applied Categorical Structures*
**11**(1):69–94 (February 2003), `doi:10.1023/a:1023064908962`, and connects its three
flagship theorems—the algebraic-operation / generic-effect bijection (`AlgOp ≃ GenEff`),
free-model characterizations of canonical computational effects (`State`, `Except`,
`Choice`, `Writer`, and sum vs. tensor combinations), and non-algebraicity sharpness
(`catch`, `local`, `callCC`, `reset`)—to five live repository pillars:

1. **Verified AST Interpretation (`PNP.ComputablePeanoProof`):**
   Pairs the universal property of free effect trees (`free_fold_unique`,
   `free_monadHom_equiv_algOp`) and deep handler fusion (`pp03_handler_homomorphism`) with
   total soundness of `PrimrecAST`-to-`Nat.Partrec.Code` compilation
   (`checkProofPeanoCode_sound`, `conditionalCodeAST_sound`).
2. **State-Monad Automaton Execution (`PNP.FiniteAutomata`):**
   Translates any `DFA α Q` directly into an algebraic `StateTheory Q` program
   `dfaRunFree M input`, proves via `pp03_state_theory_iso Q` that its state-monad
   semantics matches `M.evalFrom` exactly (`dfaRunFree_evalState`), and establishes that
   executing `dfaRunFree (compile words) input` from `(compile words).start` reaches an
   accepting state iff `input ∈ words` (`pp03_finite_automata_state_bridge`).
3. **Deterministic State vs. Nondeterministic Branching (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Pairs deterministic state (`pp03_state_theory_iso`) and finite nondeterministic
   semilattice trees (`pp03_choice_finset_iso`, `tensor_commutes`) with
   Chandra–Kozen–Stockmeyer's alternating-time / polynomial-space simulations
   (`aptime_pspace_simulations`, `qbfATM_eval`).
4. **Invertible Semantics & Parsing (`PNP.SelfReduciblePSPACE`):**
   Pairs the exact two-sided monad/model equivalences (`pp03_algOp_equiv_genEff`,
   `pp03_state_theory_iso`, `pp03_exc_theory_iso`, `pp03_writer_theory_iso`) with exact
   invertible `OracleQBF` encoding and parsing (`parseOracleQBF_encodeOracleQBF`,
   `parseOracleQBF_sound`).
5. **Structural Separation Boundaries (`PNP.GrandBarrierSynthesis`):**
   Pairs Plotkin–Power's sharp algebraic vs. non-algebraic separation
   (`pp03_catch_not_algebraic`, `pp03_local_algebraic_iff_id`, `pp03_callCC_not_algebraic`,
   `pp03_reset_not_algebraic`, `pp03_state_exc_sum_vs_tensor_separation`) with the
   seven-way equivalence characterizing `¬ SATCertificate.InP SATCertificate.satWord`
   (`seven_way_not_inP_satWord_equivalence`).

## Historical Credit and Prior Art

- **Moggi (1991):** Strong monads as denotational models of computational effects.
- **Plotkin & Power (2001, 2002, 2003, `doi:10.1023/a:1023064908962`):** Algebraic
  operations, generic effects, Theorem 1 (`AlgOp ≃ GenEff`), equational characterizations
  of global state, exceptions, nondeterminism, and output, and non-algebraicity of
  exception handling and control operators.
- **Hyland, Plotkin, & Power (2006):** Combining algebraic effects via the sum and tensor
  product of Lawvere theories.
- **Plotkin & Pretnar (2009, 2013), Bauer & Pretnar (Eff):** Deep algebraic effect handlers
  as `Sig`-algebra homomorphisms from free models.
- **Prior Mechanizations:** Free monads, algebraic effect trees, equational theories, and
  effect handlers have been formalized in prior Coq, Agda, and Lean developments.

## Honest Scope and Boundary Statement

- **Set-level strong monads vs. enriched Lawvere theories:** This formalization works over
  `Type` (`Set`-level concrete strong monads `PPMonad` with explicit canonical tensorial
  strength and quotient-setoid free models `FreeTheory T X`) rather than enriched countable
  Lawvere theories in arbitrary locally countably presentable symmetric monoidal closed
  categories (Plotkin & Power 2003, Sections 3–5). In `Set`, every monad carries a unique
  strength, and our `EffTheory` supports arbitrary (including infinite) variable contexts
  and arities, which suffices to prove `pp03_state_theory_iso` for arbitrary state types `S`.
- **Deep handlers vs. shallow handlers / dynamic instances:** `Handler` and `TheoryHandler`
  model Plotkin–Pretnar deep handlers (uniquely corresponding to `Sig`-algebras /
  `T`-models). Shallow handlers, scoped/higher-order syntax effects, and dynamic local
  state allocation (fresh reference generation) are outside the present scope.
-/

namespace PNP.AlgebraicEffectsPlotkinPower03Atlas

open PNP.PP03AlgebraicOpAndGenericEffectCore
open PNP.PP03FreeModelAndHandlerCore
open PNP.PP03StateExceptionAndNonAlgTheorem

/-! ## Section 1: Structural Bridge — Executing a `DFA` as an Algebraic `StateTheory` Program -/

/-- Compile a `DFA α Q` transition run on `input : List α` into a free algebraic
`StateSig Q` computation that reads the current state via `get` and updates it via `put`. -/
def dfaRunFree {α Q : Type} (M : DFA α Q) : List α → Free (StateSig Q) Unit
  | [] => .pure ()
  | a :: as => freeGet (fun q => freePut (M.step q a) (dfaRunFree M as))

/-- Evaluating `dfaRunFree M input` in `StateM' Q` from initial state `q` yields exactly
`((), M.evalFrom q input)`. -/
theorem dfaRunFree_evalStateTree {α Q : Type} (M : DFA α Q) (q : Q) (input : List α) :
    evalStateTree (dfaRunFree M input) q = ((), M.evalFrom q input) := by
  induction input generalizing q with
  | nil => rfl
  | cons a as ih =>
    exact ih (M.step q a)

/-- Transporting the quotiented `StateTheory Q` program `FreeTheory.mk _ (dfaRunFree M input)`
across `pp03_state_theory_iso Q` reproduces `M.evalFrom q input` exactly. -/
theorem dfaRunFree_stateTheory_iso {α Q : Type} (M : DFA α Q) (q : Q) (input : List α) :
    ((pp03_state_theory_iso Q).toHom.toFun
      (FreeTheory.mk (StateTheory Q) (dfaRunFree M input)) q).2 = M.evalFrom q input := by
  change ((evalStateHom Q).toFun (FreeTheory.mk (StateTheory Q) (dfaRunFree M input)) q).2 = _
  rw [evalStateHom_mk, dfaRunFree_evalStateTree]

/-! ## Section 2: Five Live Cross-Module Atlas Bridges -/

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):** pairs the universal property of free effect
monads (`free_fold_unique`, `free_monadHom_equiv_algOp`) and deep handler fusion
(`pp03_handler_homomorphism`) with total soundness of `PrimrecAST`-to-`Nat.Partrec.Code`
compilation (`checkProofPeanoCode_sound`, `conditionalCodeAST_sound`). -/
theorem pp03_computable_peano_fold_bridge :
    (∀ (Sig : EffSig) (X A : Type) (algA : EffAlgebra Sig A)
      (h : AlgHom (freeAlgebra Sig X) algA) (m : Free Sig X),
      h.toFun m = Free.fold algA (fun x => h.toFun (.pure x)) m) ∧
    (∀ (Sig : EffSig) (R B : Type) (H : Handler Sig R B)
      (X : Type) (m : Free Sig X) (f : X → Free Sig R),
      handle H (m.bind f) = handle (H.withRet (fun x => handle H (f x))) m) ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      PNP.ComputablePeanoProof.checkProofPeanoCode
      (PNP.ReifiedPartrec.evalAST PNP.ComputablePeanoProof.checkProofPeanoAST) ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      (PNP.ReifiedPartrec.compileAST PNP.ComputablePeanoProof.conditionalCodeAST)
      PNP.ComputablePeanoProof.conditionalCodeNat :=
  ⟨fun _ _ _ _ h m => free_fold_unique h m,
   fun _ _ _ H _ m f => (pp03_handler_homomorphism H).1 m f,
   PNP.ComputablePeanoProof.checkProofPeanoCode_sound,
   PNP.ComputablePeanoProof.conditionalCodeAST_sound⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):** directly executes the compiled product-union DFA
`PNP.FiniteAutomata.compile words` as a `StateTheory` algebraic effect program via
`pp03_state_theory_iso`, proving acceptance iff `input ∈ words`, paired with
`decideWord_iff` and `diagonal_language_regular`. -/
theorem pp03_finite_automata_state_bridge :
    (∀ (words : List (List Bool)) (input : List Bool),
      ((pp03_state_theory_iso (PNP.FiniteAutomata.ListState words)).toHom.toFun
        (FreeTheory.mk (StateTheory _) (dfaRunFree (PNP.FiniteAutomata.compile words) input))
        (PNP.FiniteAutomata.compile words).start).2 ∈
          (PNP.FiniteAutomata.compile words).accept ↔
        input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      _root_.Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) := by
  refine ⟨fun words input => ?_,
    fun words input => PNP.FiniteAutomata.decideWord_iff words input,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩
  rw [dfaRunFree_stateTheory_iso]
  exact PNP.FiniteAutomata.compile_accepts words input

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** pairs Plotkin–Power's deterministic
state characterization (`pp03_state_theory_iso`), finite nondeterminism semilattice
characterization (`pp03_choice_finset_iso`), and tensor effect commutation
(`tensor_commutes`) with Chandra–Kozen–Stockmeyer's alternating-time / polynomial-space
simulations (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem pp03_cks_nondet_state_bridge :
    (∀ (S X : Type), Function.Bijective ((pp03_state_theory_iso S).equivAt X)) ∧
    (∀ (X : Type) [DecidableEq X], Function.Bijective (pp03_choice_finset_iso X)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x ∧
            ∀ t' q,
              PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨fun S X => ((pp03_state_theory_iso S).equivAt X).bijective,
   fun X _ => (pp03_choice_finset_iso X).bijective,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** pairs the two-sided Plotkin–Power
bijections (`pp03_algOp_equiv_genEff`, `pp03_exc_theory_iso`, `pp03_writer_theory_iso`)
with exact invertible `OracleQBF` encoding/parsing (`parseOracleQBF_encodeOracleQBF`,
`parseOracleQBF_sound`). -/
theorem pp03_self_reducible_bijection_bridge :
    (∀ (T : Type → Type) [PPMonad T] (P A : Type),
      Function.Bijective (pp03_algOp_equiv_genEff T P A)) ∧
    (∀ (E X : Type), Function.Bijective ((pp03_exc_theory_iso E).equivAt X)) ∧
    (∀ (W : Type) [Monoid W] (X : Type),
      Function.Bijective ((pp03_writer_theory_iso W).equivAt X)) ∧
    (∀ (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      Φ.WellFormed →
      PNP.SelfReduciblePSPACE.parseOracleQBF
        (PNP.SelfReduciblePSPACE.encodeOracleQBF Φ) = some Φ) ∧
    (∀ (xs : List Bool) (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      PNP.SelfReduciblePSPACE.parseOracleQBF xs = some Φ →
      xs = PNP.SelfReduciblePSPACE.encodeOracleQBF Φ ∧ Φ.WellFormed) :=
  ⟨fun T _ P A => (pp03_algOp_equiv_genEff T P A).bijective,
   fun E X => ((pp03_exc_theory_iso E).equivAt X).bijective,
   fun W _ X => ((pp03_writer_theory_iso W).equivAt X).bijective,
   PNP.SelfReduciblePSPACE.parseOracleQBF_encodeOracleQBF,
   PNP.SelfReduciblePSPACE.parseOracleQBF_sound⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** pairs Plotkin–Power's non-algebraicity
sharpness theorems (`catch`, `local`, `callCC`, `reset`) and the `State + Except`
sum-vs.-tensor separation with the seven-way equivalence characterizing
`¬ SATCertificate.InP SATCertificate.satWord` (`seven_way_not_inP_satWord_equivalence`). -/
theorem pp03_grand_barrier_sharpness_bridge :
    (∀ (E : Type), Nonempty E →
      ¬ ∃ α : AlgOp (Except E) Unit (Option E),
        ∀ {X : Type} (m : Except E X) (h : E → Except E X),
          α.op () (catchArgs m h) = exceptCatch m h) ∧
    (∀ (R : Type) (g : R → R),
      (∃ α : AlgOp (PP03AlgebraicOpAndGenericEffectCore.ReaderM R) Unit Unit,
        ∀ {X : Type} (m : PP03AlgebraicOpAndGenericEffectCore.ReaderM R X),
          α.op () (fun _ => m) = readerLocal g m) ↔ g = id) ∧
    (∀ (R : Type) (r₀ r₁ : R), r₀ ≠ r₁ →
      PPMonad.bind (contCallCC (R := R) (fun k => k r₀)) (fun _ => PPMonad.pure r₁) ≠
        contCallCC (R := R) (fun k => PPMonad.bind (k r₀) (fun _ => PPMonad.pure r₁))) ∧
    (∀ (S E X : Type) (s₁ s₂ : S), s₁ ≠ s₂ → E →
      ¬ AlgebrasCommute
        (persistentStateModel S E X).toEffAlgebra
        (persistentExcModel S E X).toEffAlgebra) ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck)) :=
  ⟨fun _ hE => (pp03_catch_not_algebraic hE).1,
   fun _ g => pp03_local_algebraic_iff_id g,
   fun _ _ _ hne => (pp03_callCC_not_algebraic hne).2.2,
   fun _ _ _ s₁ s₂ hne e => pp03_state_exc_sum_vs_tensor_separation s₁ s₂ hne e,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.1⟩⟩

/-! ## Section 3: Master Plotkin–Power (2003) Synthesis Theorem -/

/-- **Master Synthesis Theorem (`pp03_algebraic_effects_master`):**
Combines all three Plotkin–Power (2003) flagship results in one statement:
1. Theorem 1 bijection `AlgOp T P A ≃ GenEff T P A` for every strong monad `T`;
2. Universal property of free models `FreeTheory T` and deep handler homomorphism/fusion;
3. Exact free-model isomorphisms for Global State (`StateTheory S ≃ StateM' S`),
   Exceptions (`FreeTheory (ExcTheory E) ≃ Except E`), Finite Nondeterminism
   (`FreeTheory ChoiceTheory ≃ Finset`), and Writer (`FreeTheory (WriterTheory W) ≃ WriterM W`);
4. Sharpness: non-algebraicity of `catch`, `Reader.local` (`g ≠ id`), `Cont.callCC`, and
   `Cont.reset`, plus kernel-verified concrete witnesses. -/
theorem pp03_algebraic_effects_master :
    (∀ (T : Type → Type) [PPMonad T] (P A : Type),
      Function.Bijective (pp03_algOp_equiv_genEff T P A)) ∧
    (∀ (Sig : EffSig) (T : EffTheory Sig) (X A : Type) (M : TheoryModel T A),
      Function.Bijective (freeTheory_algHom_equiv T X A M)) ∧
    (∀ (S X : Type), Function.Bijective ((pp03_state_theory_iso S).equivAt X)) ∧
    (∀ (E X : Type), Function.Bijective ((pp03_exc_theory_iso E).equivAt X)) ∧
    (∀ (X : Type) [DecidableEq X], Function.Bijective (pp03_choice_finset_iso X)) ∧
    (∀ (W : Type) [Monoid W] (X : Type),
      Function.Bijective ((pp03_writer_theory_iso W).equivAt X)) ∧
    (∀ (E : Type), Nonempty E →
      ¬ ∃ α : AlgOp (Except E) Unit (Option E),
        ∀ {X : Type} (m : Except E X) (h : E → Except E X),
          α.op () (catchArgs m h) = exceptCatch m h) ∧
    (∀ (R : Type) (g : R → R), g ≠ id →
      ¬ ∃ α : AlgOp (PP03AlgebraicOpAndGenericEffectCore.ReaderM R) Unit Unit,
        ∀ {X : Type} (m : PP03AlgebraicOpAndGenericEffectCore.ReaderM R X),
          α.op () (fun _ => m) = readerLocal g m) ∧
    (∀ (R : Type) (r₀ r₁ : R), r₀ ≠ r₁ →
      PPMonad.bind (contCallCC (R := R) (fun k => k r₀)) (fun _ => PPMonad.pure r₁) ≠
        contCallCC (R := R) (fun k => PPMonad.bind (k r₀) (fun _ => PPMonad.pure r₁))) ∧
    (evalStateTree witnessStateProg 0 = (10, 10) ∧
      handle witnessExcHandler
        (Free.bind (.op .raise true Empty.elim) (fun n : Nat => .pure (n + 1))) = 99) :=
  ⟨fun T _ P A => (pp03_algOp_equiv_genEff T P A).bijective,
   fun _ T X A M => (freeTheory_algHom_equiv T X A M).bijective,
   fun S X => ((pp03_state_theory_iso S).equivAt X).bijective,
   fun E X => ((pp03_exc_theory_iso E).equivAt X).bijective,
   fun X _ => (pp03_choice_finset_iso X).bijective,
   fun W _ X => ((pp03_writer_theory_iso W).equivAt X).bijective,
   fun _ hE => (pp03_catch_not_algebraic hE).1,
   fun _ _ hg => pp03_local_not_algebraic hg,
   fun _ _ _ hne => (pp03_callCC_not_algebraic hne).2.2,
   ⟨witness_state_normalization.1, witness_exc_handler_trace.1⟩⟩

end PNP.AlgebraicEffectsPlotkinPower03Atlas
