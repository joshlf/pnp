/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoIPartialInvolutionTraceCore
import PNP.DanosRegnierReversibleIAMCore
import PNP.DalLagoSchoeppLogspaceGoICore
import PNP.BCKLS14TransparentRegisterCore
import PNP.BCKLS14CatalyticSpaceTheorem
import PNP.CatalyticComputingBCKLS14Atlas
import PNP.AllenderKouckySelfReducibilityCore
import PNP.BT88MonoidProgramCore
import PNP.FiniteMonoidsNC1BT88Atlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Geometry of Interaction, Reversible `IAM`, Catalytic Space (`BCKLS`), & `NC¹` Atlas

This synthesis module integrates the constructive Geometry of Interaction (`GoI`), traced monoidal
category `Int(PInj)`, reversible Interaction Abstract Machine (`IAM`), deterministic logspace
(`L`), catalytic space (`BCKLS '14`), and Barrington `NC¹` formalizations into a single unified
atlas anchored against the repository's existing algebraic, catalytic, and complexity-barrier
theorems.

## Architecture & Core Bridges

1. **Girard `EX(u, σ)` & Traced Monoidal `Int(PInj)` under Nilpotency (`Section 1`):**
   - Packages constructive path characterization (`girardExec_toFun_eq_some_iff`), all six traced
     monoidal axioms under explicit nilpotency bounds `IsNilpotentFeedback` (Vanishing I/II,
     Yanking, Superposing, Tightening, Sliding), `Int(PInj)` identities and yanking, and concrete
     divergence counterexamples (`cycle2State` and `shiftNatCounterexample`).
2. **Danos–Regnier Reversible `IAM` & `BCKLS '14` Catalytic Restoration (`Section 2`):**
   - Combines involutive graph transitions (`iamStep_involutive_under_flip`), backward step
     cancellation (`iamRunRev_iamRun`), `iamPInj` / `iamGraphInvolution`, the verified 4-wire
     cut-elimination witness (`cutElim4WireNet`), clean-tape catalytic excursion restoration
     (`catalytic_iam_excursion_restores`), `wirePath_bckls14_cleanup_bridge`, and the live
     catalytic theorems (`bckls14_tc1_subset_cl`, `bckls14_nl_subset_tc1_subset_cl`,
     `bckls14_four_pillar_atlas`, `reversibility_bridge`).
3. **Logspace `GoI` (`L`) vs. Feedback-Free `Fin 5` `Int(PInj)` (`NC¹`) & Open Scope (`Section 3`):**
   - Pairs bounded-token `GoI` compilation to `ConsFreePrograms.InBM_L` (`goiDecides_implies_inBM_L`,
     `goiDecides_implies_inBM_P`, `goiDecides_implies_inBM_PSPACE`, `goiEval_eq_execTrace`) with the
     exact characterization of `InNC1` via feedback-free (`U = Empty`) `Int(PInj)` programs over
     `Fin 5` (`feedbackFree_fin5_intPInj_captures_NC1`,
     `barrington_nc1_to_feedbackFree_fin5_intPInj`), anchored to `wordProblemS5_is_nc1_complete`,
     `bt88_three_level_trichotomy`, and `finite_monoids_nc1_bt88_atlas`.
   - Preserves the distinction between `categorical_feedbackFree_vs_traced_separation` and the
     explicitly open complexity boundaries `OpenProblem_NC1_eq_L`, `OpenProblem_L_ne_NC1`, and
     `OpenProblem_L_eq_CL`.
4. **Unconditional Complexity & Natural-Proofs Barriers (`Section 4`):**
   - Connects Razborov–Rudich (`razborov_rudich_natural_proofs_barrier`,
     `firstHardTable_useful_yet_anti_large`) and the choice-free lower bounds
     (`unconditional_constructive_separations_choice_free`) with the open `GoI` / `L` / `CL` scope.
5. **Grand Capstone under `Peano` Consistency (`Section 5`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone theorem `goi_reversible_catalytic_nc1_grand_capstone`.

## References & Prior Art

- Jean-Yves Girard, *Geometry of Interaction 1: Interpretation of System F* (1989),
  `doi:10.1016/S0049-237X(08)70271-4`.
- Vincent Danos and Laurent Regnier, *Reversible, irreversible and optimal λ-machines*,
  *Theoret. Comput. Sci.* 227(1–2):79–97 (1999), `doi:10.1016/S0304-3975(99)00049-3`.
- Samson Abramsky, Esfandiar Haghverdi, and Philip Scott, *Geometry of Interaction and linear
  combinatory algebras*, *Math. Structures Comput. Sci.* 12(5):625–665 (2002),
  `doi:10.1017/S0960129502003730`.
- Ulrich Schöpp, *Stratified Bounded Affine Logic for Logarithmic Space*, *LICS* (2007),
  `doi:10.1109/LICS.2007.45`.
- Ugo Dal Lago and Ulrich Schöpp, *Computation by interaction for space-bounded functional
  programming*, *Inf. Comput.* 249:169–196 (2016), `doi:10.1016/j.ic.2015.04.006`.
- Naohiko Hoshino, Koko Muroya, and Ichiro Hasuo, *Memoryful geometry of interaction*,
  *CSL-LICS* (2014), `doi:10.1145/2603088.2603124`.
- David A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*, *J. Comput. System Sci.* 38(1):150–164 (1989),
  `doi:10.1016/0022-0000(89)90037-8`.
- Related Lean 4 prior art on `Int` constructions and excursion recursion appears in
  `https://github.com/facebookresearch/atlas-lean` (`IntConstruction`) and
  `https://github.com/cslib-community/cslib-frontier` (`ExcursionRecursion`).
-/

set_option autoImplicit false

namespace PNP.GoIReversibleCatalyticAndNC1Atlas

open PNP.GoIPartialInvolutionTraceCore
open PNP.DanosRegnierReversibleIAMCore
open PNP.DalLagoSchoeppLogspaceGoICore

/-! ## Section 1: Girard Execution Formula & Nilpotent Traced Monoidal `Int(PInj)` -/

/-- **Traced Monoidal & Girard Execution Atlas (`intPInj_nilpotent_trace_atlas`):**
Unifies Girard's `EX(u, σ)` path characterization, all six traced monoidal axioms on `PInj` under
explicit nilpotency (`Vanishing I/II`, `Yanking`, `Superposing`, `Tightening`, `Sliding`),
`Int(PInj)` identity and yanking laws, and the two explicit non-nilpotency counterexamples
(`cycle2State` on `Fin 2` and `shiftNatCounterexample` on `Nat`). -/
theorem intPInj_nilpotent_trace_atlas :
    -- (1) Girard execution formula path characterization:
    (∀ {X Y U : Type _} (u : PInj (X ⊕ U) (Y ⊕ U)) (σ : PartialInvolution U) (k : Nat)
        (hk : IsNilpotentFeedback (girardCutComposite u σ) k) (x : X) (y : Y),
      (girardExec u σ k hk).toFun x = some y ↔
        u.toFun (.inl x) = some (.inl y) ∨
          ∃ u₀ : U, ∃ n < k, ∃ uₙ : U,
            (girardCutComposite u σ).toFun (.inl x) = some (.inr u₀) ∧
            feedbackIter (girardCutComposite u σ) n u₀ = some uₙ ∧
            u.toFun (.inr uₙ) = some (.inl y)) ∧
    -- (2) Vanishing I (`U = Empty`) & Yanking:
    (∀ {X Y : Type _} (f : PInj (X ⊕ Empty) (Y ⊕ Empty)),
      execTrace f (isNilpotentFeedback_empty f) = stripEmpty f) ∧
    (∀ (X : Type _),
      execTrace (PInj.swap X X) (isNilpotentFeedback_swap X) = PInj.id X) ∧
    -- (3) Superposing & Tightening:
    (∀ {X Y Z W U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (g : PInj Z W) {k : Nat}
        (hk : IsNilpotentFeedback f k),
      execTrace (superposeLift f g) (isNilpotentFeedback_superposeLift g hk) =
        (execTrace f hk).sum g) ∧
    (∀ {X' X Y Y' U : Type _} (h : PInj Y Y') (f : PInj (X ⊕ U) (Y ⊕ U)) (g : PInj X' X)
        {k : Nat} (hk : IsNilpotentFeedback f k),
      h.comp ((execTrace f hk).comp g) =
        execTrace ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U))))
          (isNilpotentFeedback_tighten h f g hk)) ∧
    -- (4) Vanishing II (direct sum) & Sliding (dinaturality):
    (∀ {X Y U₁ U₂ : Type _} (f : PInj ((X ⊕ U₁) ⊕ U₂) ((Y ⊕ U₁) ⊕ U₂)) {k₂ k₁ K : Nat}
        (hk₂ : IsNilpotentFeedback f k₂) (hk₁ : IsNilpotentFeedback (execTrace f hk₂) k₁)
        (hK : IsNilpotentFeedback (reassocTrace f) K),
      execTrace (execTrace f hk₂) hk₁ = execTrace (reassocTrace f) hK) ∧
    (∀ {X Y U V : Type _} (f : PInj (X ⊕ V) (Y ⊕ U)) (g : PInj U V) {k₁ k₂ : Nat}
        (hk₁ : IsNilpotentFeedback (((PInj.id Y).sum g).comp f) k₁)
        (hk₂ : IsNilpotentFeedback (f.comp ((PInj.id X).sum g)) k₂),
      execTrace (((PInj.id Y).sum g).comp f) hk₁ =
        execTrace (f.comp ((PInj.id X).sum g)) hk₂) ∧
    -- (5) `Int(PInj)` identities and yanking:
    (∀ {A B : IntObj} (f : IntHom A B),
      intComp (intId A) f (isNilpotentFeedback_intWiring_id_left f) = f ∧
      intComp f (intId B) (isNilpotentFeedback_intWiring_id_right f) = f) ∧
    (∀ A : IntObj, intTrace (intSwap A A) (isNilpotentFeedback_intSwap A) = intId A) ∧
    -- (6) Finite periodic and infinite divergent feedback counterexamples:
    ((¬ ∃ k : Nat, IsNilpotentFeedback cycle2State k) ∧
      (∀ k : Nat, feedbackIter shiftNatCounterexample k 0 = some k) ∧
      (¬ ∃ k : Nat, IsNilpotentFeedback shiftNatCounterexample k) ∧
      (∀ fuel : Nat, traceBounded shiftNatCounterexample fuel ⟨0, by decide⟩ = none)) :=
  ⟨fun {_ _ _} u σ k hk x y => girardExec_toFun_eq_some_iff u σ k hk x y,
   fun {_ _} f => execTrace_vanishing_empty f,
   fun X => execTrace_yanking X,
   fun {_ _ _ _ _} f g {_} hk => execTrace_superposing f g hk,
   fun {_ _ _ _ _} h f g {_} hk => execTrace_tightening h f g hk,
   fun {_ _ _ _} f {_ _ _} hk₂ hk₁ hK => execTrace_vanishing_sum f hk₂ hk₁ hK,
   fun {_ _ _ _} f g {_ _} hk₁ hk₂ => execTrace_sliding f g hk₁ hk₂,
   fun {_ _} f => ⟨intComp_id_left f, intComp_id_right f⟩,
   fun A => intTrace_yanking A,
   ⟨cycle2State_non_nilpotent, shiftNatCounterexample_diverges⟩⟩

/-! ## Section 2: Reversible `IAM` Excursions & `BCKLS '14` Catalytic Space -/

open Classical in
/-- **Reversible `IAM` & `BCKLS '14` Catalytic Restoration Atlas
(`reversible_iam_and_bckls14_catalytic_atlas`):**
Pairs Danos–Regnier reversible proof-net transitions and clean-tape excursions with the
repository's `BCKLS '14` transparent register compression, `TC¹ ⊆ CL`, and `NL ⊆ TC¹ ⊆ CL`
theorems. -/
theorem reversible_iam_and_bckls14_catalytic_atlas :
    -- (1) Danos–Regnier `IAM` reversibility & involutive graph representation:
    (∀ (N : ProofNet), N.WellFormed → ∀ (t₁ t₂ : Token N),
      iamStep N t₁ = some t₂ → iamStep N (flipDir t₂) = some (flipDir t₁)) ∧
    (∀ (N : ProofNet), N.WellFormed → ∀ (k : Nat) (t₀ tₖ : Token N),
      iamRun N k t₀ = some tₖ → iamRunRev N k tₖ = some t₀) ∧
    -- (2) Verified 4-wire cut-elimination witness:
    (cutElim4WireNet.WellFormed ∧
      let t0 : Token cutElim4WireNet := ⟨⟨3, by decide⟩, .down, [.tensorL], []⟩
      let tk : Token cutElim4WireNet := ⟨⟨3, by decide⟩, .up, [.tensorR], []⟩
      iamRun cutElim4WireNet 5 t0 = some tk ∧ iamRunRev cutElim4WireNet 5 tk = some t0) ∧
    -- (3) Clean-tape catalytic `IAM` excursion & linear wire-path `cleanup` bridge:
    (∀ {N : ProofNet}, N.WellFormed → ∀ {R ι ρ : Type _} [DecidableEq ρ] [Ring R]
        (k : Nat) (r : ρ) (readout : Token N → (ι → R) → R) (x : ι → R)
        (st : CatalyticIAMState N R ρ) {tk : Token N},
      iamRun N k st.token = some tk →
      catalyticIAMExcursion k r readout x st =
        some ⟨st.token, Function.update st.regs r (st.regs r + readout tk x)⟩) ∧
    (∀ {N : ProofNet}, N.WellFormed → ∀ {R ι ρ : Type _} [DecidableEq ρ] [Ring R]
        (pA pB : List (ι × R)) {t a b r : ρ}
        (hta : t ≠ a) (htb : t ≠ b), a ≠ b → ∀ (hrt : r ≠ t) (c : R),
      PNP.BCKLS14.ComputesInto
        (PNP.BCKLS14.cleanup
          (PNP.BCKLS14.compress (compileLinearPathProg a pA) (compileLinearPathProg b pB)
            t a b hta htb c)
          t r hrt)
        r (fun x => c * evalLinearPath pA x * evalLinearPath pB x)) ∧
    -- (4) Live `BCKLS '14` `TC¹ ⊆ CL`, `NL ⊆ TC¹ ⊆ CL`, & Cook–Mertz reversibility bridge:
    (∀ (p : Nat) [Fact p.Prime] (C : PNP.BCKLS14.LayeredTC) (W : Nat),
      C.WidthLE W → C.FaninLT p → ∀ (g : Nat) (b : Nat → Bool) (τ : PNP.BCKLS14.Reg → ZMod p),
        (PNP.BCKLS14.catStep (PNP.BCKLS14.compileTC p C)
            (C.depth, g, PNP.BCKLS14.Role.out) (fun i => PNP.BCKLS14.encB (b i)))^[
            2 * (PNP.BCKLS14.compileTC p C).length + 2] ⟨0, 0, τ⟩ =
          ⟨2 * (PNP.BCKLS14.compileTC p C).length + 2,
            PNP.BCKLS14.encB (C.eval b g), τ⟩) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∃ (p : Nat) (_ : Fact p.Prime), n + 2 < p ∧ p ≤ 2 * (n + 2) ∧
        ∀ (b : Nat → Bool) (τ : PNP.BCKLS14.Reg → ZMod p) (s t : Nat), s < n → t < n →
          (PNP.BCKLS14.catStep (PNP.BCKLS14.compileTC p (PNP.BCKLS14.stconnTC n (Nat.clog 2 n)))
              (2 * Nat.clog 2 n + 1, n * s + t, PNP.BCKLS14.Role.out)
              (fun i => PNP.BCKLS14.encB (b i)))^[
              2 * (PNP.BCKLS14.compileTC p
                (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2] ⟨0, 0, τ⟩ =
            ⟨2 * (PNP.BCKLS14.compileTC p
                (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2,
              PNP.BCKLS14.encB
                (decide (PNP.BCKLS14.Reach n (fun i j => b (n * i + j) = true) s t)), τ⟩) ∧
    (∀ {m : Nat} {R : Type} [CommRing R]
        (p : PNP.TreeEvalCatalyticSpace.CatProg m R) (σ : Fin m → R),
      PNP.TreeEvalCatalyticSpace.runCat (PNP.BCKLS14.Atlas.catRingOf R)
        (PNP.TreeEvalCatalyticSpace.revCat (PNP.BCKLS14.Atlas.catRingOf R) p)
        (PNP.TreeEvalCatalyticSpace.runCat (PNP.BCKLS14.Atlas.catRingOf R) p σ) = σ) :=
  ⟨fun N hN _ _ h => iamStep_involutive_under_flip N hN h,
   fun N hN k t₀ tₖ h => iamRunRev_iamRun N hN k t₀ tₖ h,
   ⟨cutElim4WireNet_wellFormed, cutElim4WireNet_excursion_decide⟩,
   fun {_} hN {_ _ _ _ _} k r readout x st {_} htk =>
     catalytic_iam_excursion_restores hN k r readout x st htk,
   fun {_} hN {_ _ _ _ _} pA pB {_ _ _ _} hta htb hab hrt c =>
     (wirePath_bckls14_cleanup_bridge hN pA pB hta htb hab hrt c).2.2,
   fun _ {_} C _ hW hfan g b τ => (PNP.BCKLS14.bckls14_tc1_subset_cl C hW hfan g).1 b τ,
   fun n hn => by
     obtain ⟨p, hp, hlt, hle, hrun, -⟩ := PNP.BCKLS14.bckls14_nl_subset_tc1_subset_cl n hn
     exact ⟨p, hp, hlt, hle, hrun⟩,
   fun {_ _ _} p σ =>
     (PNP.BCKLS14.Atlas.reversibility_bridge (ι := Empty)).1 p σ⟩

/-! ## Section 3: Logspace `GoI` (`L`) vs. Feedback-Free `Fin 5` `Int(PInj)` (`NC¹`) & Open Scope -/

/-- **Logspace `GoI`, Barrington `NC¹`, & Open Scope Atlas (`logspace_goi_nc1_and_open_scope_atlas`):**
Connects bounded-token `GoI` machines compiling into `ConsFreePrograms.InBM_L` (and hence
`InBM_P` and `InBM_PSPACE`) with the feedback-free `Fin 5` `Int(PInj)` characterization of
`InNC1`, anchored to `wordProblemS5_is_nc1_complete` and `finite_monoids_nc1_bt88_atlas`, while
maintaining `categorical_feedbackFree_vs_traced_separation` distinct from the unresolved open
questions `OpenProblem_NC1_eq_L`, `OpenProblem_L_ne_NC1`, and `OpenProblem_L_eq_CL`. -/
theorem logspace_goi_nc1_and_open_scope_atlas :
    -- (1) Bounded-token `GoI` decides ⊆ `ConsFreePrograms.InBM_L` (`⊆ InBM_P`, `⊆ InBM_PSPACE`):
    ((∀ (G : LogspaceGoIMachine) (L : PNP.OracleCircuit.Word → Bool),
        GoIDecides G L → PNP.ConsFreePrograms.InBM_L L) ∧
      (∀ (G : LogspaceGoIMachine) (L : PNP.OracleCircuit.Word → Bool),
        GoIDecides G L → PNP.ClockedAlternationCore.InBM_P L) ∧
      (∀ (G : LogspaceGoIMachine) (L : PNP.OracleCircuit.Word → Bool),
        GoIDecides G L → PNP.LeivantMarionTieredPSpace.InBM_PSPACE L)) ∧
    -- (2) Feedback-free (`U = Empty`) `Fin 5` `Int(PInj)` programs capture `InNC1`:
    (∀ L : PNP.OracleCircuit.Word → Bool,
      PNP.SecondOrderBoundedArith.InNC1 L ↔ PolyFeedbackFreeFin5GoIComputes L) ∧
    (∀ (F : PNP.SecondOrderBoundedArith.NC1Formula) (x : PNP.OracleCircuit.Word),
      (compileNC1ToFeedbackFreeFin5GoI F).length ≤ 4 ^ F.depth ∧
      evalFin5IntCompList ((compileNC1ToFeedbackFreeFin5GoI F).map fun f => f x) =
        if F.eval x then intHomOfPerm5 PNP.AllenderKouckySelfReducibility.barSigma
        else intId fin5IntObj) ∧
    -- (3) Live `S₅` `NC¹`-completeness & `BT88` algebraic trichotomy anchors:
    (PNP.SecondOrderBoundedArith.InNC1 PNP.AllenderKouckySelfReducibility.wordProblemS5Word ∧
      (∀ L : PNP.OracleCircuit.Word → Bool,
        PNP.SecondOrderBoundedArith.InNC1 L ↔
          PNP.AlogtimeAndBFVP.ProjReduces L
            PNP.AllenderKouckySelfReducibility.wordProblemS5Word) ∧
      (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M],
        ¬ PNP.BT88SolvableMonoidACC0Equiv.SolvableMonoid M →
        ∀ L : PNP.OracleCircuit.Word → Bool,
          PNP.SecondOrderBoundedArith.InNC1 L ↔
            PNP.BT88MonoidProgramCore.PolyMonoidComputes M L)) ∧
    -- (4) Categorical separation & preserved open complexity questions (`L ≠ NC¹`, `L = CL`):
    ((∀ (X Y : Type) (f : PInj (X ⊕ Empty) (Y ⊕ Empty)), IsNilpotentFeedback f 0) ∧
      (∀ f g : IntHom fin5IntObj fin5IntObj, IsNilpotentFeedback (intWiring f g) 1) ∧
      (¬ IsNilpotentFeedback twoStepFeedbackWitness 1 ∧
        IsNilpotentFeedback twoStepFeedbackWitness 2) ∧
      (¬ ∃ k : Nat, IsNilpotentFeedback cycle2State k)) ∧
    ((OpenProblem_L_ne_NC1 ↔ ¬ OpenProblem_NC1_eq_L) ∧
      (OpenProblem_NC1_eq_L ∨ OpenProblem_L_ne_NC1) ∧
      (OpenProblem_L_eq_CL ∨ ¬ OpenProblem_L_eq_CL)) :=
  ⟨⟨fun _ _ hG => goiDecides_implies_inBM_L hG,
    fun _ _ hG => goiDecides_implies_inBM_P hG,
    fun _ _ hG => goiDecides_implies_inBM_PSPACE hG⟩,
   feedbackFree_fin5_intPInj_captures_NC1,
   barrington_nc1_to_feedbackFree_fin5_intPInj,
   ⟨PNP.AllenderKouckySelfReducibility.wordProblemS5_is_nc1_complete.2.1,
    PNP.AllenderKouckySelfReducibility.wordProblemS5_is_nc1_complete.2.2.2.2.1,
    PNP.FiniteMonoidsNC1BT88Atlas.finite_monoids_nc1_bt88_atlas.2.2.1⟩,
   categorical_feedbackFree_vs_traced_separation,
   open_complexity_frontiers_preserved.2.2.2.2⟩

/-! ## Section 4: Unconditional Circuit & Natural-Proofs Barrier Integration -/

/-- **Unconditional Barrier & `GoI` / `NC¹` Integration (`unconditional_barriers_and_goi_scope_atlas`):**
Joins the choice-free constructive circuit lower bounds (`diagonalHardLang`, uniform `Σ₃^p` and
`Σ₂^p` Kannan lower bounds) and Razborov–Rudich natural-proofs barrier (`firstHardTable`
anti-largeness) directly with the `GoI` (`InBM_L`), reversible `IAM` (`BCKLS14`), and `NC¹`
results, without assuming arithmetic consistency. -/
theorem unconditional_barriers_and_goi_scope_atlas :
    -- (1) Razborov–Rudich Natural-Proofs barrier & `firstHardTable` anti-largeness:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S)
          invDenom)) ∧
    -- (2) Choice-free constructive separations (`InPPoly` refutation & `Σ₃^p` / `Σ₂^p` bounds):
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) ∧
    -- (3) Logspace `GoI`, feedback-free `Fin 5` `NC¹`, and `BCKLS14` four-pillar summary:
    ((∀ (G : LogspaceGoIMachine) (L : PNP.OracleCircuit.Word → Bool),
        GoIDecides G L → PNP.ConsFreePrograms.InBM_L L) ∧
      (∀ L : PNP.OracleCircuit.Word → Bool,
        PNP.SecondOrderBoundedArith.InNC1 L ↔ PolyFeedbackFreeFin5GoIComputes L) ∧
      (∀ (R ι : Type) [CommRing R] (F : PNP.BenOrCleveThreeRegister.AlgFormula R ι)
          (x : ι → R),
        PNP.TreeEvalCatalyticSpace.CatComputesAndRestores (PNP.BCKLS14.Atlas.catRingOf R)
          (PNP.BCKLS14.Atlas.embedProg (m := 2 + 1) x
            (PNP.BCKLS14.compileFormula F 0 1 2
              (by decide) (by decide) (by decide)))
          (F.eval x))) :=
  ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2⟩,
   ⟨fun _ _ hG => goiDecides_implies_inBM_L hG,
    feedbackFree_fin5_intPInj_captures_NC1,
    PNP.BCKLS14.Atlas.bckls14_four_pillar_atlas.2.2.2.2.2⟩⟩

/-! ## Section 5: Grand Unified Capstone (Isolated `Peano` Consistency Assumption) -/

open Classical in
/-- **Grand Unified GoI, Reversible `IAM`, Catalytic Space (`BCKLS`), & `NC¹` Capstone
(`goi_reversible_catalytic_nc1_grand_capstone`):**
Combines all unconditional Sections 1–4 with the `Peano`-consistent anti-collapse and
four-barrier grand syntheses of `PNP.NaturalProofsBarrier` and `PNP.GrandBarrierSynthesis`. The
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption is strictly isolated to
this single final capstone theorem. -/
theorem goi_reversible_catalytic_nc1_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Girard `EX` & nilpotent traced monoidal `Int(PInj)` + non-nilpotent counterexamples:
    ((∀ {X Y : Type _} (f : PInj (X ⊕ Empty) (Y ⊕ Empty)),
        execTrace f (isNilpotentFeedback_empty f) = stripEmpty f) ∧
      (¬ ∃ k : Nat, IsNilpotentFeedback cycle2State k) ∧
      (¬ ∃ k : Nat, IsNilpotentFeedback shiftNatCounterexample k)) ∧
    -- (2) Reversible `IAM`, clean-tape catalytic restoration, & `BCKLS '14` `NL ⊆ TC¹ ⊆ CL`:
    ((∀ (N : ProofNet), N.WellFormed → ∀ (k : Nat) (t₀ tₖ : Token N),
        iamRun N k t₀ = some tₖ → iamRunRev N k tₖ = some t₀) ∧
      cutElim4WireNet.WellFormed ∧
      (∀ n : Nat, 1 ≤ n →
        ∃ (p : Nat) (_ : Fact p.Prime), n + 2 < p ∧ p ≤ 2 * (n + 2) ∧
          ∀ (b : Nat → Bool) (τ : PNP.BCKLS14.Reg → ZMod p) (s t : Nat), s < n → t < n →
            (PNP.BCKLS14.catStep
                (PNP.BCKLS14.compileTC p (PNP.BCKLS14.stconnTC n (Nat.clog 2 n)))
                (2 * Nat.clog 2 n + 1, n * s + t, PNP.BCKLS14.Role.out)
                (fun i => PNP.BCKLS14.encB (b i)))^[
                2 * (PNP.BCKLS14.compileTC p
                  (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2] ⟨0, 0, τ⟩ =
              ⟨2 * (PNP.BCKLS14.compileTC p
                  (PNP.BCKLS14.stconnTC n (Nat.clog 2 n))).length + 2,
                PNP.BCKLS14.encB
                  (decide (PNP.BCKLS14.Reach n (fun i j => b (n * i + j) = true) s t)), τ⟩)) ∧
    -- (3) Logspace `GoI` (`L`) vs. feedback-free `Fin 5` `Int(PInj)` (`NC¹`) & open frontiers:
    ((∀ (G : LogspaceGoIMachine) (L : PNP.OracleCircuit.Word → Bool),
        GoIDecides G L → PNP.ConsFreePrograms.InBM_L L) ∧
      (∀ L : PNP.OracleCircuit.Word → Bool,
        PNP.SecondOrderBoundedArith.InNC1 L ↔ PolyFeedbackFreeFin5GoIComputes L) ∧
      (OpenProblem_NC1_eq_L ∨ OpenProblem_L_ne_NC1) ∧
      (OpenProblem_L_eq_CL ∨ ¬ OpenProblem_L_eq_CL)) ∧
    -- (4) `Peano`-consistent Natural-Proofs non-collapse & Grand Four-Barrier Synthesis:
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (PNP.StandardRoot.Heyting ⊬
        ∃¹ PNP.StandardRoot.intuitionisticReading
          PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  ⟨⟨fun {_ _} f => execTrace_vanishing_empty f,
    cycle2State_non_nilpotent,
    shiftNatCounterexample_diverges.2.1⟩,
   ⟨fun N hN k t₀ tₖ h => iamRunRev_iamRun N hN k t₀ tₖ h,
    cutElim4WireNet_wellFormed,
    fun n hn => by
      obtain ⟨p, hp, hlt, hle, hrun, -⟩ := PNP.BCKLS14.bckls14_nl_subset_tc1_subset_cl n hn
      exact ⟨p, hp, hlt, hle, hrun⟩⟩,
   ⟨logspace_goi_nc1_and_open_scope_atlas.1.1,
    logspace_goi_nc1_and_open_scope_atlas.2.1,
    logspace_goi_nc1_and_open_scope_atlas.2.2.2.2.2.2.1,
    logspace_goi_nc1_and_open_scope_atlas.2.2.2.2.2.2.2⟩,
   ⟨PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat.2.2,
    PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.1,
    PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama.2.2.1.2.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩⟩

end PNP.GoIReversibleCatalyticAndNC1Atlas
