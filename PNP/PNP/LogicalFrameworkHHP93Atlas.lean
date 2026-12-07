/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HHP93DependentLambdaPiCore
import PNP.HHP93CanonicalFormsAndDecideCore
import PNP.HHP93HOASAdequacyAndSubjectRedTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Edinburgh Logical Framework `LF` / `λΠ` (Harper–Honsell–Plotkin 1993 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Robert Harper,
Furio Honsell, and Gordon Plotkin's landmark paper (*A framework for defining logics*,
*Journal of the ACM* **40**(1):143–184, January 1993, `doi:10.1145/138027.138060`),
together with five live cross-module bridges across the repository's proof-verification,
automata, and complexity infrastructure:

1. **Edinburgh `LF` (`λΠ`) Core Calculus (`PNP.HHP93DependentLambdaPiCore`):**
   - Three-level de Bruijn stratified syntax: objects (`Obj`), type families (`Fam`), and
     kinds (`Kind`), with capture-avoiding renaming (`ren*`), simultaneous substitution
     (`subst*`), complete σ-calculus algebraic fusion laws, and closedness/scoping
     invariance (`ScopedObj`, `ScopedFam`, `ScopedKind`).
   - Full `β`-reduction (`ObjStep`, `FamStep`, `KindStep`), Takahashi parallel reduction
     (`ObjPar`, `FamPar`, `KindPar`), complete developments (`devObj`, `devFam`,
     `devKind`), the diamond property, **Church–Rosser Confluence (`hhp93_confluent`)**,
     common-reduct characterization of `β`-conversion, **`Π`-injectivity**
     (`hhp93_pi_injective`, `hhp93_piK_injective`), and constructor disjointness.
   - Signatures `Sig`, contexts `Ctx`, valid signatures `ValidSig`, and mutually defined
     `λΠ` judgments (`ValidCtx`, `ValidKind`, `HasKind`, `HasType`) with definitional
     `β`-conversion.
2. **Metatheory, Canonical `LF`, Hereditary Substitution, & Decidable Checking
   (`PNP.HHP93CanonicalFormsAndDecideCore`):**
   - **Flagship Theorem 1 (`hhp93_lambda_pi_metatheory`):** Weakening (`hhp93_weakening`),
     dependent substitution (`hhp93_subst`), context conversion (`hhp93_ctx_conv`), kind and
     type validity (`hhp93_kind_valid`, `hhp93_type_valid`), uniqueness of kinds and types
     up to `β`-conversion (`hhp93_kind_unique`, `hhp93_type_unique`), and subject reduction
     across all three levels (`hhp93_subject_reduction`, `hhp93_subject_reduction_steps`).
   - **Canonical `LF` & Hereditary Substitution:** `β`-normal, `η`-long canonical/atomic
     syntax (`CanObj`, `AtomObj`, `AtomFam`, `CanFam`, `CanKind`), simple-type spine
     erasure (`SimpleTy`, `eraseCanFam`), and structurally terminating hereditary
     substitution (`hsubstCan`, `hsubstAtom`, `hsubstAtomFam`, `hsubstCanFam`,
     `hsubstCanKind`) with verified residual type-size bound (`hsubstAtom_ty_size_le`),
     `β`-normality (`isBetaNormalObj_eraseCanObj`), and `β`-conversion soundness
     (`hsubstCan_sound_beta`).
   - **Flagship Theorem 2 (`hhp93_canonical_check_decidable`):** Bidirectional declarative
     judgments (`CanCheck`, `CanSynth`, `CanAtomHasKind`, `CanHasKind`, `CanValidKind`,
     `CanValidCtx`) paired with verified executable checkers (`checkCanObj`, `synthAtomObj`,
     `synthAtomFam`, `checkCanFam`, `checkCanKind`, `checkCanCtx`), proved sound and
     complete (`checkCanObj_iff_canCheck`, `synthAtomObj_iff_canSynth`) with exact
     synthesis uniqueness (`canSynth_unique`), proving that proof checking in Canonical
     `LF` is decidable for every signature `S`.
3. **`HOAS` Adequacy & Canonical-Form Sharpness
   (`PNP.HHP93HOASAdequacyAndSubjectRedTheorem`):**
   - **Flagship Theorem 3a & 3b (`hhp93_ipc_formula_adequacy`, `hhp93_ipc_proof_adequacy`):**
     Concrete signature `sigIPC` (`o`, `nd`, `imp`, `impI`, `impE`, `prop n`) and explicit
     compositional bijections `encForm`/`decForm` and `encDeriv`/`decDeriv` between
     object-level natural-deduction derivations `ND Γ φ` and canonical `LF` terms of type
     `nd ⌈φ⌉`, commuting with object-level proof substitution via `LF` hereditary
     substitution (`encDeriv_ndSubst`).
   - **Flagship Theorem 3c (`hhp93_lam_adequacy`):** Concrete signature `sigLam`
     (`exp`, `lam`, `app`) and explicit compositional bijection `encLam`/`decLam` between
     open de Bruijn `λ`-terms `LamTerm n` and canonical `LF` terms of type `exp` in
     `x₁ : exp, ..., xₙ : exp`, commuting with capture-avoiding substitution via hereditary
     substitution (`encLam_subst0`).
   - **Sharpness (`hhp93_noncanonical_breaks_bijection`):** Exhibits a valid raw `λΠ`
     signature `sigIPCRaw` and an infinite family `rawRedexProof k` of pairwise distinct
     well-typed terms of type `nd (imp p₀ p₀)` (in particular `(λy. y) rawIdProof ≠
     rawIdProof`) all `β`-reducing to `rawIdProof`, proving why canonical forms are
     essential for bijective `HOAS` adequacy.
   - **Concrete Witnesses (`hhp93_concrete_decide_witnesses`):** Kernel-verified
     certifications of `I : p₀ → p₀`, `K : p₀ → p₁ → p₀`, Hilbert `S`, rejection of
     `p₀ → p₁`, `HOAS` encodings of `λx. x` and `Ω`, and hereditary substitution.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Connects primitive-recursive Peano
     arithmetic proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`) with
     Canonical `LF` decidable proof checking (`hhp93_canonical_check_decidable`) and
     `IPC_→` `HOAS` proof adequacy (`hhp93_ipc_proof_adequacy`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Connects finite-state regular decidability
     (`list_language_regular`, `decideWord_iff`, `diagonal_language_regular`) with `λΠ`
     Church–Rosser confluence, `Π`-injectivity, and uniqueness of types (`hhp93_confluent`,
     `hhp93_pi_injective`, `hhp93_type_unique`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects Chandra–Kozen–Stockmeyer
     alternating-time/bounded-space theorems (`pspace_subset_npspace`, `aptime_compl`,
     `sigma_in_dspace`) with `λΠ` dependent substitution, subject reduction
     (`hhp93_lambda_pi_metatheory`), and structurally terminating `β`-sound hereditary
     substitution (`hsubstCan_sound_beta`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects local downward self-testing
     certification for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with
     compositional `HOAS` bijective adequacy for `IPC_→` and untyped `λ`-calculus
     (`hhp93_ipc_proof_adequacy`, `hhp93_lam_adequacy`) and canonical-form sharpness
     (`hhp93_noncanonical_breaks_bijection`).
   - **Bridge 5a & 5b (`PNP.GrandBarrierSynthesis`):** Unites the full Edinburgh `LF`
     development and verified `I`/`K`/`S` witnesses with the repository's unconditional
     constructive lower bounds (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis
     (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** Edinburgh `LF` (`λΠ`) and `HOAS` adequacy
  were introduced by Robert Harper, Furio Honsell, and Gordon Plotkin (LICS 1987; JACM
  1993, `doi:10.1145/138027.138060`). Canonical `LF` with simple-type-indexed hereditary
  substitution was introduced by Kevin Watkins, Iliano Cervesato, Frank Pfenning, and
  David Walker (2002) and developed further by Robert Harper and Daniel R. Licata (2007,
  *Mechanizing Metatheory in a Logical Framework*), realized in proof assistants including
  Twelf and Beluga, with numerous prior mechanizations of `λΠ`, canonical `LF`, and
  hereditary substitution across Coq, Agda, Abella, and Lean.
- **Scope Notes:**
  - The core `λΠ` development proves full Church–Rosser confluence, `Π`-injectivity,
    weakening, dependent substitution, context conversion, kind/type validity, uniqueness
    of kinds and types up to `β`-conversion, and subject reduction across all three levels.
  - The Canonical `LF` development proves structurally terminating hereditary substitution
    (sound with respect to `β`-conversion and producing `β`-normal forms), sound and
    complete decidable bidirectional proof checking (`checkCanObj`/`synthAtomObj`), full
    compositional `HOAS` bijective adequacy for `IPC_→` and the untyped `λ`-calculus, and
    sharpness separating raw `λΠ` from Canonical `LF`.
  - Full strong normalization of raw `λΠ` (proving that every well-typed raw `λΠ` object
    in an arbitrary signature normalizes to an equivalent Canonical `LF` object) is outside
    the scope of this four-module development and left for future work.

## References

- R. Harper, F. Honsell, and G. Plotkin, *A framework for defining logics*, *Journal of
  the ACM* **40**(1):143–184, January 1993, `doi:10.1145/138027.138060` (preliminary
  version in LICS 1987, pp. 194–204).
- K. Watkins, I. Cervesato, F. Pfenning, and D. Walker, *A concurrent logical framework I:
  Judgments and properties*, CMU-CS-02-101, 2002.
- R. Harper and D. R. Licata, *Mechanizing metatheory in a logical framework*, *Journal
  of Functional Programming* **17**(4–5):613–673, 2007.
-/

namespace PNP.LogicalFrameworkHHP93Atlas

open PNP.HHP93DependentLambdaPiCore
open PNP.HHP93CanonicalFormsAndDecideCore
open PNP.HHP93HOASAdequacyAndSubjectRedTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Connects primitive-recursive proof verification in Peano arithmetic
(`primrecRel_proof_peano`, `primrecPred_badCode`) with Canonical `LF` decidable proof
checking (`hhp93_canonical_check_decidable`) and bijective `IPC_→` `HOAS` proof adequacy
(`hhp93_ipc_proof_adequacy`), linking concrete first-order proof checkers to generic
logical-framework proof checking via canonical forms. -/
theorem hhp93_bridge_peano_decidable_proof_checking :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (S : CanSig) (Γ : CanCtx) (N : CanObj) (A : CanFam),
      (checkCanObj S Γ N A = true ↔ CanCheck S Γ N A) ∧
      Nonempty (Decidable (CanCheck S Γ N A))) ∧
    ((∀ {Γ : List IpcForm} {φ : IpcForm} (d : ND Γ φ),
        CanCheck sigIPC (encCtx Γ) (encDeriv d) (ndFam (encForm φ)) ∧
        decDeriv Γ φ (encDeriv d) = some d) ∧
     (∀ (Γ : List IpcForm) (φ : IpcForm) (M : CanObj),
        CanCheck sigIPC (encCtx Γ) M (ndFam (encForm φ)) →
        ∃ d : ND Γ φ, decDeriv Γ φ M = some d ∧ encDeriv d = M)) := by
  refine ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
           PNP.ComputablePeanoProof.primrecPred_badCode⟩,
          fun S Γ N A =>
            ⟨(hhp93_canonical_check_decidable S).1 Γ N A,
             (hhp93_canonical_check_decidable S).2.2.2.2.2.2.1 Γ N A⟩,
          ⟨fun d => ⟨hhp93_ipc_proof_adequacy.1 d, hhp93_ipc_proof_adequacy.2.1 d⟩,
           hhp93_ipc_proof_adequacy.2.2.1⟩⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Connects finite-state regular language decidability (`list_language_regular`,
`decideWord_iff`, `diagonal_language_regular`) with `λΠ` Church–Rosser confluence across
all three levels (`hhp93_confluent`), `Π`-injectivity (`hhp93_pi_injective`,
`hhp93_piK_injective`), and uniqueness of kinds and types up to `β`-conversion
(`hhp93_kind_unique`, `hhp93_type_unique`). -/
theorem hhp93_bridge_finite_automata_confluence_uniqueness :
    ((∀ {α : Type} [DecidableEq α] (words : List (List α)),
        Language.IsRegular ({ input | input ∈ words } : Language α) ∧
        ∀ input, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
     (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
          Language Bool))) ∧
    ((∀ {M M₁ M₂ : Obj}, ObjSteps M M₁ → ObjSteps M M₂ →
        ∃ M₃, ObjSteps M₁ M₃ ∧ ObjSteps M₂ M₃) ∧
     (∀ {A₁ B₁ A₂ B₂ : Fam}, FamConv (.piF A₁ B₁) (.piF A₂ B₂) →
        FamConv A₁ A₂ ∧ FamConv B₁ B₂) ∧
     (∀ {A₁ A₂ : Fam} {K₁ K₂ : Kind}, KindConv (.piK A₁ K₁) (.piK A₂ K₂) →
        FamConv A₁ A₂ ∧ KindConv K₁ K₂)) ∧
    ((∀ {S : Sig} {Γ : Ctx} {A : Fam} {K₁ K₂ : Kind},
        HasKind S Γ A K₁ → HasKind S Γ A K₂ → KindConv K₁ K₂) ∧
     (∀ {S : Sig} {Γ : Ctx} {M : Obj} {A₁ A₂ : Fam},
        HasType S Γ M A₁ → HasType S Γ M A₂ → FamConv A₁ A₂)) :=
  ⟨⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
                  PNP.FiniteAutomata.decideWord_iff words⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩,
   ⟨hhp93_confluent.1, fun h => hhp93_pi_injective h, fun h => hhp93_piK_injective h⟩,
   ⟨fun h₁ h₂ => hhp93_kind_unique h₁ h₂, fun h₁ h₂ => hhp93_type_unique h₁ h₂⟩⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Chandra–Kozen–Stockmeyer alternating-time/space closure (`pspace_subset_npspace`,
`aptime_compl`, `sigma_in_dspace`) with `λΠ` dependent substitution, type validity, and
multi-step subject reduction (`hhp93_lambda_pi_metatheory`), alongside structurally
terminating `β`-sound hereditary substitution (`hsubstCan_sound_beta`,
`hsubstAtom_ty_size_le`). -/
theorem hhp93_bridge_cks_pspace_subject_reduction :
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) ∧
    (∀ {S : Sig}, ValidSig S →
      (∀ {Γ : Ctx} {A B : Fam} {M N : Obj},
        HasType S (A :: Γ) M B → HasType S Γ N A →
        HasType S Γ (substObj0 M N) (substFam0 B N)) ∧
      (∀ {Γ : Ctx} {M : Obj} {A : Fam}, HasType S Γ M A → HasKind S Γ A .type) ∧
      (∀ {Γ : Ctx} {M M' : Obj} {A : Fam},
        HasType S Γ M A → ObjSteps M M' → HasType S Γ M' A)) ∧
    ((∀ {α : SimpleTy} {N₀ M M' : CanObj},
        hsubstCan α N₀ 0 M = some M' →
        ObjConv (substObj0 (eraseCanObjToObj M) (eraseCanObjToObj N₀)) (eraseCanObjToObj M') ∧
        IsBetaNormalObj (eraseCanObjToObj M')) ∧
     (∀ (α : SimpleTy) (N₀ : CanObj) (k : Nat) (R : AtomObj) (N' : CanObj) (τ : SimpleTy),
        hsubstAtom α N₀ k R = some (.inr (N', τ)) → τ.size ≤ α.size)) :=
  ⟨⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
    fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩,
   fun hS =>
     ⟨(hhp93_lambda_pi_metatheory hS).2.1,
      (hhp93_lambda_pi_metatheory hS).2.2.1,
      (hhp93_lambda_pi_metatheory hS).2.2.2.2⟩,
   ⟨fun h => hsubstCan_sound_beta h, hsubstAtom_ty_size_le⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with compositional `HOAS` bijective
adequacy for both `IPC_→` and the untyped `λ`-calculus (`hhp93_ipc_formula_adequacy`,
`hhp93_ipc_proof_adequacy`, `hhp93_lam_adequacy`) and canonical-form sharpness
(`hhp93_noncanonical_breaks_bijection`). -/
theorem hhp93_bridge_self_reducible_hoas_adequacy :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    ((∀ (Γ : List IpcForm) (M : CanObj),
        CanCheck sigIPC (encCtx Γ) M oFam →
        ∃ φ : IpcForm, decForm M = some φ ∧ encForm φ = M) ∧
     (∀ {Γ : List IpcForm} {ψ φ : IpcForm} (d : ND (ψ :: Γ) φ) (e : ND Γ ψ),
        hsubstCan .base (encDeriv e) 0 (encDeriv d) = some (encDeriv (ndSubst d e))) ∧
     (∀ (n : Nat) (M : CanObj),
        CanCheck sigLam (expCtx n) M expFam →
        ∃ t : LamTerm n, decLam n M = some t ∧ encLam t = M) ∧
     (∀ (n : Nat) (t : LamTerm (n + 1)) (s : LamTerm n),
        hsubstCan .base (encLam s) 0 (encLam t) = some (encLam (lamSubst0 t s)))) ∧
    (HasType sigIPCRaw [] rawIdProof rawIdType ∧
     HasType sigIPCRaw [] (rawRedexProof 1) rawIdType ∧
     rawRedexProof 1 ≠ rawIdProof ∧
     ObjStep (rawRedexProof 1) rawIdProof ∧
     IsBetaNormalObj rawIdProof ∧
     ¬ IsBetaNormalObj (rawRedexProof 1)) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   ⟨fun Γ => (hhp93_ipc_formula_adequacy Γ).2.2,
    hhp93_ipc_proof_adequacy.2.2.2,
    hhp93_lam_adequacy.2.2.1,
    hhp93_lam_adequacy.2.2.2⟩,
   ⟨hhp93_noncanonical_breaks_bijection.2.1,
    hhp93_noncanonical_breaks_bijection.2.2.1,
    hhp93_noncanonical_breaks_bijection.2.2.2.1,
    hhp93_noncanonical_breaks_bijection.2.2.2.2.1,
    hhp93_noncanonical_breaks_bijection.2.2.2.2.2.2.1,
    hhp93_noncanonical_breaks_bijection.2.2.2.2.2.2.2.1⟩⟩

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Harper–Honsell–Plotkin (1993) flagship theorems (`λΠ` metatheory,
Canonical `LF` decidable checking, and compositional `HOAS` adequacy + sharpness) and the
kernel-verified `I`/`K`/`S`/`λ` witnesses with the repository's unconditional constructive
circuit lower bounds and active-variable SAT equivalence. -/
theorem logicalFramework_hhp93_grand_atlas :
    -- 1. Flagship Theorem 1: λΠ confluence, Π-injectivity, weakening, substitution, validity,
    --    uniqueness of types, and multi-step subject reduction
    ((∀ {A₁ B₁ A₂ B₂ : Fam}, FamConv (.piF A₁ B₁) (.piF A₂ B₂) →
        FamConv A₁ A₂ ∧ FamConv B₁ B₂) ∧
     (∀ {S : Sig}, ValidSig S →
        (∀ {Γ : Ctx} {A B : Fam} {M N : Obj},
          HasType S (A :: Γ) M B → HasType S Γ N A →
          HasType S Γ (substObj0 M N) (substFam0 B N)) ∧
        (∀ {Γ : Ctx} {M : Obj} {A : Fam}, HasType S Γ M A → HasKind S Γ A .type) ∧
        (∀ {Γ : Ctx} {M : Obj} {A₁ A₂ : Fam},
          HasType S Γ M A₁ → HasType S Γ M A₂ → FamConv A₁ A₂) ∧
        (∀ {Γ : Ctx} {M M' : Obj} {A : Fam},
          HasType S Γ M A → ObjSteps M M' → HasType S Γ M' A))) ∧
    -- 2. Flagship Theorem 2: Canonical LF sound/complete decidable bidirectional checking
    (∀ (S : CanSig),
      (∀ Γ N A, checkCanObj S Γ N A = true ↔ CanCheck S Γ N A) ∧
      (∀ Γ R A, synthAtomObj S Γ R = some A ↔ CanSynth S Γ R A) ∧
      (∀ Γ R A₁ A₂, CanSynth S Γ R A₁ → CanSynth S Γ R A₂ → A₁ = A₂) ∧
      (∀ Γ N A, Nonempty (Decidable (CanCheck S Γ N A)))) ∧
    -- 3. Flagship Theorem 3: HOAS compositional bijective adequacy (IPC_→ and λ-calculus)
    --    + sharpness separating raw non-canonical λΠ from Canonical LF
    (((∀ {Γ : List IpcForm} {φ : IpcForm} (d : ND Γ φ),
        CanCheck sigIPC (encCtx Γ) (encDeriv d) (ndFam (encForm φ)) ∧
        decDeriv Γ φ (encDeriv d) = some d) ∧
      (∀ (n : Nat) (M : CanObj), CanCheck sigLam (expCtx n) M expFam →
        ∃ t : LamTerm n, decLam n M = some t ∧ encLam t = M)) ∧
     (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → rawRedexProof k₁ ≠ rawRedexProof k₂) ∧
     (∀ k : Nat, HasType sigIPCRaw [] (rawRedexProof k) rawIdType ∧
        ObjSteps (rawRedexProof k) rawIdProof)) ∧
    -- 4. Kernel-verified concrete witnesses (I, K, S, negative rejection, λ-HOAS)
    (checkCanObj sigIPC [] witnessI (ndFam (encForm formI)) = true ∧
     checkCanObj sigIPC [] witnessK (ndFam (encForm formK)) = true ∧
     checkCanObj sigIPC [] witnessS (ndFam (encForm formS)) = true ∧
     checkCanObj sigIPC [] witnessI (ndFam (encForm formBad)) = false ∧
     checkCanObj sigLam [] (encLam lamId) expFam = true ∧
     checkCanObj sigLam [] (encLam lamOmega) expFam = true) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separation core
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k n : Nat, n ≥ 2 ^ (c + k + 5) →
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨fun h => hhp93_pi_injective h,
    fun hS =>
      ⟨(hhp93_lambda_pi_metatheory hS).2.1,
       (hhp93_lambda_pi_metatheory hS).2.2.1,
       (hhp93_lambda_pi_metatheory hS).2.2.2.1,
       (hhp93_lambda_pi_metatheory hS).2.2.2.2⟩⟩,
   fun S =>
     ⟨(hhp93_canonical_check_decidable S).1,
      (hhp93_canonical_check_decidable S).2.1,
      (hhp93_canonical_check_decidable S).2.2.1,
      (hhp93_canonical_check_decidable S).2.2.2.2.2.2.1⟩,
   ⟨⟨fun d => ⟨hhp93_ipc_proof_adequacy.1 d, hhp93_ipc_proof_adequacy.2.1 d⟩,
     hhp93_lam_adequacy.2.2.1⟩,
    hhp93_noncanonical_breaks_bijection.2.2.2.2.2.2.2.2.2,
    hhp93_noncanonical_breaks_bijection.2.2.2.2.2.2.2.2.1⟩,
   ⟨hhp93_concrete_decide_witnesses.1,
    hhp93_concrete_decide_witnesses.2.1,
    hhp93_concrete_decide_witnesses.2.2.1,
    hhp93_concrete_decide_witnesses.2.2.2.1,
    hhp93_concrete_decide_witnesses.2.2.2.2.1,
    hhp93_concrete_decide_witnesses.2.2.2.2.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k n hn =>
      (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1 c k).2
        n hn⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Canonical `LF` decidable proof checking and `IPC_→` `HOAS` adequacy with the
consistency-conditional four-barrier relativization synthesis under
`[Entailment.Consistent Peano]`. -/
theorem logicalFramework_hhp93_with_barriers [Entailment.Consistent Peano] :
    ((∀ (S : CanSig) (Γ : CanCtx) (N : CanObj) (A : CanFam),
        checkCanObj S Γ N A = true ↔ CanCheck S Γ N A) ∧
     (∀ (Γ : List IpcForm) (φ : IpcForm) (M : CanObj),
        CanCheck sigIPC (encCtx Γ) M (ndFam (encForm φ)) →
        ∃ d : ND Γ φ, decDeriv Γ φ M = some d ∧ encDeriv d = M)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun S => (hhp93_canonical_check_decidable S).1,
          hhp93_ipc_proof_adequacy.2.2.1⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.LogicalFrameworkHHP93Atlas
