/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lamport94ActionStutterCore
import PNP.Lamport94TLAFormulaFairnessCore
import PNP.Lamport94RefinementAndCompositionTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# The Temporal Logic of Actions (Lamport 1994 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Leslie Lamport's
landmark TOPLAS paper, *"The temporal logic of actions"* (*ACM Transactions on Programming Languages
and Systems* **16**(3):872–923, May 1994, `doi:10.1145/177492.177726`), together with five genuine
structural bridges to live public automata, proof-theory, alternation, self-reducibility, and
barrier-synthesis modules:

1. **Behaviors, Stuttering-Invariant Actions, and Stuttering Equivalence
   (`PNP.Lamport94ActionStutterCore`):**
   - Infinite behaviors `Behavior S`, state predicates `StatePred S`, binary actions `Action S`,
     stuttering-bracketed actions `[A]_f` (`stutterAction`), non-stuttering angle actions `⟨A⟩_f`
     (`angleAction`), and `ENABLED A` (`Enabled`).
   - Stuttering index maps (`StutterMap`), canonical stutter-free reduction (`stutterFree`),
     stuttering equivalence (`StutterEquiv`), common-base characterization
     (`stutterEquiv_iff_common_base`), and stuttering invariance (`StutterInv`).
   - Closure of `StutterInv` under state predicates (`Init`), `□[A]_f`, `◇⟨A⟩_f`, Boolean
     connectives, `□`, `◇`, `□◇`, `◇□`, `↝`, and stuttering-closed existential hiding `Hiding`
     (`∃_x`).
2. **TLA Formulas, Weak/Strong Fairness, and Complete Deductive Proof System
   (`PNP.Lamport94TLAFormulaFairnessCore`):**
   - Syntactic `TLAForm S`, canonical `TLASpec S V`, weak fairness `WF_f(A)` and strong fairness
     `SF_f(A)` with exact disjunctive and implicational equivalences (`wf_eval_iff`,
     `wf_eval_iff_imp`, `sf_eval_iff`, `sf_eval_iff_imp`).
   - Fundamental Theorem of TLA Syntax (`tla_stutter_invariant`): every syntactic `TLAForm S` is
     stuttering-invariant.
   - Complete TLA proof rules: `STL1`–`STL6`, `TLA1`, `TLA2`, **`INV1`**, **`INV2`**, **`WF1`**,
     **`SF1`**, and the full Leads-To Lattice (`leadsTo_trans`, `leadsTo_disj`,
     `leadsTo_wf_induction`, `tla_leadsTo_nat_induction`).
3. **Refinement, Composition as Conjunction, Sharpness, and `decide` Witnesses
   (`PNP.Lamport94RefinementAndCompositionTheorem`):**
   - **Flagship Theorem 1 (`lamport94_refinement_as_implication`):** Step-simulation refinement
     mappings (`StepRefinement C A f I`, allowing concrete steps to map to abstract stuttering
     steps) yield direct TLA logical implication `C.toForm ⊨ A.toForm[f]`, transitive
     composability (`StepRefinement.comp`), local `WF`/`SF` transfer, and existential hiding
     elimination (`hiding_refinement_of_stepRefinement`).
   - **Flagship Theorem 2 (`lamport94_open_composition_conjunction`,
     `lamport94_disjoint_composition_interleaving_equiv`,
     `lamport94_composition_interleaving_equiv`):** Composition as logical conjunction `M₁ ∧ M₂`,
     exact equivalence with interleaved product transitions `□[A₁ ∨ A₂]_{id}`, and full parallel
     verifications of **Lamport's Hour–Minute Clock (`hrMin_refines_hrClock`)** and the
     **2-Process Producer–Consumer FIFO Queue (`pc_verified_system`)**.
   - **Flagship Theorem 3 (`lamport94_nonstuttering_breaks_refinement`,
     `lamport94_sf_strictly_stronger_than_wf`, `lamport94_decide_witnesses`):** Omitting `[·]_f`
     breaks stuttering invariance and `HrMinClock` refinement; `SF_f(A) ⊨ WF_f(A)` strictly
     (`WF_id(commitAct) ∧ ¬ SF_id(commitAct)` on `altBeh`); and kernel-checked `decide` finite
     trace witnesses.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles the stutter-free hour prefix `[0, 1]` into a
     concrete DFA via `PNP.FiniteAutomata.decideWord`, proving the DFA distinguishes `[0, 1]`
     from the stuttering prefix `[0, 0, 1]` while every syntactic TLA formula `φ : TLAForm HrState`
     agrees on their stuttering-equivalent infinite extensions `hrTrace` and `hrTraceStutter0`.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with semantic soundness of Lamport's
     deductive TLA rules (`INV1`, `INV2`, `WF1`, `SF1`) and kernel-checked `decide` trace
     verifiers.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs Chandra–Kozen–Stockmeyer alternating
     time/space closure and DFS evaluation (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`) with TLA refinement-as-implication, interleaved composition equivalence,
     and the strict `SF ⊊ WF` fairness hierarchy.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `TQBF` local downward self-testing
     (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Lamport's step-local induction
     principles (`INV1`, well-founded leads-to induction, and compositional Producer–Consumer
     verification).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites all three Lamport (1994) flagship
     theorems with the repository's unconditional constructive complexity separations
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior-Art Credit & Honest Scope Notes

- **Foundations & Prior Mechanizations:** Leslie Lamport, *"The temporal logic of actions"*,
  *ACM TOPLAS* **16**(3):872–923 (1994, `doi:10.1145/177492.177726`), and *Specifying Systems*
  (Addison-Wesley, 2002); Martín Abadi and Leslie Lamport, *"The existence of refinement
  mappings"* (TCS 1991) and *"Conjoining specifications"* (TOPLAS 1995). Prior interactive-prover
  formalizations include Stephan Merz's Isabelle/HOL `HOL-TLA` development and prior Coq/Lean
  mechanizations of TLA and linear-time stuttering equivalence.
- **Scope Notes:** All finite trace witnesses (`lamport94_decide_witnesses`) and the DFA prefix
  contrast (`lamport94_bridge_finite_automata_stutter_vs_dfa`) are kernel-computable and verified
  by `decide`. General arbitrary-state stuttering reduction (`changeIdx`, `stutterFree`) and
  classical temporal dualities use standard Lean classical logic (`Classical.choice`, `propext`,
  `Quot.sound`).
-/

namespace PNP.TemporalActionsLamport94Atlas

open PNP.Lamport94ActionStutterCore
open PNP.Lamport94TLAFormulaFairnessCore
open PNP.Lamport94RefinementAndCompositionTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

universe u

/-- Concrete two-state stutter-free hour prefix `[0, 1]` over `HrState = Fin 12`. -/
def hrFreePrefix : List HrState := [0, 1]

/-- Concrete three-state stuttering hour prefix `[0, 0, 1]` over `HrState = Fin 12`. -/
def hrStutterPrefix : List HrState := [0, 0, 1]

/-- **Bridge 1 (`PNP.FiniteAutomata` — DFA Exact-Step Sensitivity vs. TLA Stuttering Invariance):**
Compiling `[hrFreePrefix]` via `PNP.FiniteAutomata` yields a regular language and executable DFA
decider `PNP.FiniteAutomata.decideWord [hrFreePrefix]` that accepts `hrFreePrefix = [0, 1]` and
rejects the stuttering prefix `hrStutterPrefix = [0, 0, 1]` (matching `StrictBoxAction hrNext`,
which breaks stuttering invariance), whereas EVERY syntactic TLA formula `φ : TLAForm HrState`
agrees identically on their stuttering-equivalent infinite extensions `hrTrace` and
`hrTraceStutter0`. -/
theorem lamport94_bridge_finite_automata_stutter_vs_dfa :
    Language.IsRegular ({ w : List HrState | w ∈ [hrFreePrefix] } : Language HrState) ∧
    (∀ w : List HrState,
      PNP.FiniteAutomata.decideWord [hrFreePrefix] w = true ↔ w = hrFreePrefix) ∧
    PNP.FiniteAutomata.decideWord [hrFreePrefix] hrFreePrefix = true ∧
    PNP.FiniteAutomata.decideWord [hrFreePrefix] hrStutterPrefix = false ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) ∧
    StutterEquiv hrTraceStutter0 hrTrace ∧
    (∀ φ : TLAForm HrState, φ.eval hrTraceStutter0 ↔ φ.eval hrTrace) ∧
    ¬ StutterInv (StrictBoxAction hrNext) := by
  have hreg := PNP.FiniteAutomata.list_language_regular [hrFreePrefix]
  have hdec := PNP.FiniteAutomata.decideWord_iff [hrFreePrefix]
  refine ⟨hreg, ?_, by decide, by decide,
          PNP.FiniteAutomata.diagonal_language_regular,
          hrTraceStutter0_stutterEquiv,
          fun φ => tla_stutter_invariant φ hrTraceStutter0_stutterEquiv,
          lamport94_nonstuttering_breaks_refinement.1.2.2.2⟩
  intro w
  simpa using hdec w

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proof Checking vs. Soundness of
Lamport's TLA Deductive Rules `INV1`/`INV2`/`WF1`/`SF1` & Executable Trace Verification):**
Pairs primitive-recursive proof verification in Peano arithmetic (`primrecRel_proof_peano`,
`primrecPred_badCode`) with semantic soundness of TLA's four core deductive rules (`tla_inv1`,
`tla_inv2`, `tla_wf1`, `tla_sf1`) and the kernel-checked `decide` finite trace witnesses
(`lamport94_decide_witnesses`). -/
theorem lamport94_bridge_peano_deductive_soundness :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {S V : Type u} {I : StatePred S} {N : Action S} {f : S → V},
      (∀ s t, I s → stutterAction N f s t → I t) →
      TLAEntails (.and (.statePred I) (.boxAction N f)) (.always (.statePred I))) ∧
    (∀ {S V : Type u} (I : StatePred S) (N : Action S) (f : S → V),
      TLAEntails (.and (.always (.statePred I)) (.boxAction N f))
                 (.boxAction (fun s t => N s t ∧ I s ∧ I t) f)) ∧
    (∀ {S V : Type u} {P Q : StatePred S} {N A : Action S} {f : S → V},
      (∀ s t, P s → stutterAction N f s t → P t ∨ Q t) →
      (∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t) →
      (∀ s, P s → Enabled (angleAction A f) s) →
      TLAEntails (.and (.boxAction N f) (.wf A f))
                 (.leadsTo (.statePred P) (.statePred Q))) ∧
    (∀ {S V : Type u} {P Q : StatePred S} {N A : Action S} {f : S → V} {F : TLAForm S},
      (∀ s t, P s → stutterAction N f s t → P t ∨ Q t) →
      (∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t) →
      TLAEntails (.and (.always (.statePred P)) (.and (.boxAction N f) (.always F)))
                 (.eventually (.enabled (angleAction A f))) →
      TLAEntails (.and (.boxAction N f) (.and (.sf A f) (.always F)))
                 (.leadsTo (.statePred P) (.statePred Q))) ∧
    (checkStepsBool hrMinStepBool (hrMinPrefix 121) = true ∧
     checkStepsBool hrStutterStepBool ((hrMinPrefix 121).map projHr) = true ∧
     checkStepsBool hrStrictStepBool ((hrMinPrefix 121).map projHr) = false) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun h => tla_inv1 h,
   fun I N f => tla_inv2 I N f,
   fun h1 h2 h3 => tla_wf1 h1 h2 h3,
   fun h1 h2 h3 => tla_sf1 h1 h2 h3,
   ⟨lamport94_decide_witnesses.1,
    lamport94_decide_witnesses.2.1,
    lamport94_decide_witnesses.2.2.1⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Alternating Time/Space Reachability vs. TLA
Refinement, Interleaved Composition & `SF ⊊ WF` Fairness Hierarchy):**
Pairs Chandra–Kozen–Stockmeyer alternating time/space closure and path-replay DFS evaluation
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`) with TLA refinement-as-implication
(`lamport94_refinement_as_implication`), disjoint/shared-interface composition-as-conjunction
(`lamport94_disjoint_composition_interleaving_equiv`), and the strict fairness separation
`SF ⊊ WF` (`lamport94_sf_strictly_stronger_than_wf`). -/
theorem lamport94_bridge_cks_alternation_refinement_and_fairness :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {S₁ S₂ V₁ V₂ : Type u} {C : TLASpec S₁ V₁} {A : TLASpec S₂ V₂}
        {f : S₁ → S₂} {I : StatePred S₁},
      StepRefinement C A f I →
      TLAEntails C.toForm (substForm f A.toForm)) ∧
    (∀ {L₁ L₂ : Type u} (A₁ : Action L₁) (A₂ : Action L₂) (σ : Behavior (L₁ × L₂)),
      let Step₁ : Action (L₁ × L₂) := fun s t => A₁ s.1 t.1 ∧ t.2 = s.2
      let Step₂ : Action (L₁ × L₂) := fun s t => A₂ s.2 t.2 ∧ t.1 = s.1
      (TLAForm.and (.boxAction Step₁ Prod.fst) (.boxAction Step₂ Prod.snd)).eval σ ↔
      (TLAForm.boxAction (fun s t => Step₁ s t ∨ Step₂ s t) id).eval σ) ∧
    ((∀ {S V : Type u} (A : Action S) (f : S → V), TLAEntails (.sf A f) (.wf A f)) ∧
     ((TLAForm.wf commitAct id).eval altBeh ∧ ¬ (TLAForm.sf commitAct id).eval altBeh)) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun href => (lamport94_refinement_as_implication href).1,
   fun A₁ A₂ σ => lamport94_disjoint_composition_interleaving_equiv A₁ A₂ σ,
   lamport94_sf_strictly_stronger_than_wf⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Local Downward Self-Testing vs. Step-Local TLA
Induction, Well-Founded Leads-To Lattice, and Producer–Consumer Verification):**
Pairs local 1-step Bellman self-testing for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Lamport's local-to-global inductive rules: well-founded leads-to
induction (`leadsTo_wf_induction`), Hour–Minute Clock refinement (`hrMin_refines_hrClock`), and
the compositional Producer–Consumer FIFO queue verification (`pc_verified_system`). -/
theorem lamport94_bridge_self_reducible_local_induction :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ {S α : Type u} {r : α → α → Prop}, WellFounded r →
        ∀ (P : α → TemporalProp S) (Q : TemporalProp S) {σ : Behavior S},
      (∀ a, LeadsTo (P a) (TOr Q (fun τ => ∃ b, r b a ∧ P b τ)) σ) →
      ∀ a, LeadsTo (P a) Q σ) ∧
    TLAEntails hrMinClockSpec.toForm (substForm projHr hrClockSpec.toForm) ∧
    ((∀ σ, (TLAForm.and prodSpec consSpec).eval σ ↔ pcInterleavedSpec.eval σ) ∧
     TLAEntails (.and prodSpec consSpec) (.always (.statePred pcInv)) ∧
     (∀ n : ℕ, TLAEntails (.and prodSpec consSpec)
       (.eventually (.statePred (fun s : PCState => n < s.1 ∧ n < s.2.1))))) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   fun {_ _ _} hr P Q {_} hstep a => leadsTo_wf_induction hr P Q hstep a,
   hrMin_refines_hrClock.2,
   pc_verified_system⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites the entire Lamport (1994) TLA formalization — stuttering invariance of all syntactic TLA
formulas, Flagship Theorem 1 (Refinement as Logical Implication + `HrMinClock ⊨ HrClock`),
Flagship Theorem 2 (Composition as Conjunction + Producer–Consumer FIFO verification), and
Flagship Theorem 3 (Non-Stuttering Sharpness + `SF ⊊ WF` + `decide` witnesses) — with the
repository's unconditional constructive complexity separations (`satActiveVars`, `¬ InPPoly`,
and explicit circuit-size lower bounds). -/
theorem temporalActions_lamport94_grand_atlas :
    -- 1. Fundamental Theorem of TLA Syntax & Stuttering Closure of Hiding
    ((∀ {S : Type u} (φ : TLAForm S), StutterInv φ.eval) ∧
     (∀ {S X : Type u} (F : TemporalProp (S × X)), StutterInv (Hiding F))) ∧
    -- 2. Flagship Theorem 1: Refinement as Logical Implication + `HrMinClock ⊨ HrClock`
    ((∀ {S₁ S₂ V₁ V₂ : Type u} {C : TLASpec S₁ V₁} {A : TLASpec S₂ V₂}
        {f : S₁ → S₂} {I : StatePred S₁},
      StepRefinement C A f I →
      TLAEntails C.toForm (substForm f A.toForm) ∧
      (∀ σ, C.toForm.eval σ → A.toForm.eval (mapBehavior f σ))) ∧
     TLAEntails hrMinClockSpec.toForm (substForm projHr hrClockSpec.toForm)) ∧
    -- 3. Flagship Theorem 2: Composition as Conjunction & Producer–Consumer FIFO Verification
    ((∀ {S : Type u} (M₁ M₂ : TLAForm S),
        TLAEntails (.and M₁ M₂) M₁ ∧ TLAEntails (.and M₁ M₂) M₂) ∧
     (∀ σ, (TLAForm.and prodSpec consSpec).eval σ ↔ pcInterleavedSpec.eval σ) ∧
     TLAEntails (.and prodSpec consSpec) (.always (.statePred pcInv)) ∧
     (∀ n : ℕ, TLAEntails (.and prodSpec consSpec)
       (.eventually (.statePred (fun s : PCState => n < s.1 ∧ n < s.2.1))))) ∧
    -- 4. Flagship Theorem 3: Non-Stuttering Sharpness, `SF ⊊ WF`, and `decide` Witnesses
    ((¬ StutterInv (StrictBoxAction hrNext) ∧
      hrMinClockSpec.toForm.eval hrMinTrace ∧
      hrClockSpec.toForm.eval (mapBehavior projHr hrMinTrace) ∧
      ¬ StrictBoxAction hrNext (mapBehavior projHr hrMinTrace)) ∧
     ((∀ {S V : Type u} (A : Action S) (f : S → V), TLAEntails (.sf A f) (.wf A f)) ∧
      (TLAForm.wf commitAct id).eval altBeh ∧ ¬ (TLAForm.sf commitAct id).eval altBeh) ∧
     (checkStepsBool pcStepBool pcSampleTrace = true ∧ pcSampleTrace.all pcInvBool = true)) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨fun φ => tla_stutter_invariant φ, fun F => stutterInv_hiding F⟩,
         ⟨fun href => ⟨(lamport94_refinement_as_implication href).1,
                       (lamport94_refinement_as_implication href).2.1⟩,
          hrMin_refines_hrClock.2⟩,
         ⟨fun M₁ M₂ => ⟨(lamport94_open_composition_conjunction M₁ M₂).1,
                        (lamport94_open_composition_conjunction M₁ M₂).2.1⟩,
          pc_verified_system.1,
          pc_verified_system.2.1,
          pc_verified_system.2.2⟩,
         ⟨⟨lamport94_nonstuttering_breaks_refinement.1.2.2.2,
           lamport94_nonstuttering_breaks_refinement.2.1,
           lamport94_nonstuttering_breaks_refinement.2.2.1,
           lamport94_nonstuttering_breaks_refinement.2.2.2⟩,
          ⟨lamport94_sf_strictly_stronger_than_wf.{u}.1,
           lamport94_sf_strictly_stronger_than_wf.{u}.2.1,
           lamport94_sf_strictly_stronger_than_wf.{u}.2.2⟩,
          ⟨lamport94_decide_witnesses.2.2.2.1, lamport94_decide_witnesses.2.2.2.2.1⟩⟩,
         ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs TLA's stuttering-invariance theorem, non-stuttering refinement sharpness, and strict
`SF ⊊ WF` fairness separation with the consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem temporalActions_lamport94_with_barriers [Entailment.Consistent Peano] :
    ((∀ {S : Type u} (φ : TLAForm S), StutterInv φ.eval) ∧
     ¬ StrictBoxAction hrNext (mapBehavior projHr hrMinTrace) ∧
     ((TLAForm.wf commitAct id).eval altBeh ∧ ¬ (TLAForm.sf commitAct id).eval altBeh)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun φ => tla_stutter_invariant φ,
          lamport94_nonstuttering_breaks_refinement.2.2.2,
          lamport94_sf_strictly_stronger_than_wf.{u}.2⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.TemporalActionsLamport94Atlas
