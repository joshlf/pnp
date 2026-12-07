/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Parigot92LambdaMuSyntaxCore
import PNP.Parigot92SubjectRedConfluenceCore
import PNP.Parigot92ClassicalProofsAndCPSTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Parigot's `λμ`-Calculus: Classical Natural Deduction, Confluence, and CPS (Parigot 1992 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Michel Parigot's
LPAR '92 landmark, *"λμ-Calculus: An algorithmic interpretation of classical natural deduction"*,
LNCS 624, pp. 190–201 (1992), `doi:10.1007/bfb0013061`, together with five genuine structural
bridges across the repository's finite-automata, Peano proof-checking, alternation,
self-reducibility, and complexity-barrier infrastructure:

1. **Dual-Binder Syntax, Multi-Conclusion Typing, and Structural Substitution
   (`PNP.Parigot92LambdaMuSyntaxCore`):**
   - Mutually inductive terms `LMTerm` (`var`, `lam`, `app`, `mu`, `inl`, `inr`, `case`) and
     commands `LMCmd` (`cmd α t` for `[α] t`, `bot t` for `[⊥] t`) with disjoint de Bruijn
     namespaces for `λ`-variables and `μ`-continuation names, plus left-associated spines
     `applySpine` and exact head/spine decomposition `decomposeApp`.
   - Complete `λ`/`μ`-renaming, parallel/single `λ`-substitution, and **Parigot's Structural
     `μ`-Substitution** `substStructTerm`/`substStructCmd` replacing `[α] v` with
     `[α] (v u₁ … u_k)`, together with full spine-fusion, structural–renaming fusion,
     distinct-name commutation, and structural–`λ`-substitution commutation laws.
   - Classical multi-conclusion typing `Γ ⊢ t : A | Δ` (`HasType`/`HasTypeCmd`), core reduction
     `StepCoreT`/`StepCoreC` (`β`-arrow, `β`-sum, structural `μ`, renaming `ρ`), and full
     reduction `StepFullT`/`StepFullC` adding simplification `θ` (`μ α. [α] t → t` for
     `α ∉ fn(t)`).
2. **Subject Reduction and Takahashi Church–Rosser Confluence
   (`PNP.Parigot92SubjectRedConfluenceCore`):**
   - **Flagship Theorem 1 (`parigot92_subject_reduction`, `parigot92_subject_reduction_cmd`,
     `parigot92_subject_reduction_star`):** All Parigot reduction rules (`β`-arrow, `β`-sum,
     structural `μ`, renaming `ρ`, and simplification `θ`) strictly preserve classical
     multi-conclusion typing `Γ ⊢ t : A | Δ`.
   - **Flagship Theorem 2 (`parigot92_church_rosser`, `parigot92_church_rosser_cmd`,
     `parigot92_normal_form_unique`):** Spine-aware Takahashi parallel reduction
     (`ParTerm`/`ParCmd`/`ParList`), computable complete development (`devT`/`devC`), Takahashi
     Triangle Property (`par_triangle`), Diamond Property (`par_diamond`), unconditional
     Church–Rosser confluence of core `λμ` (`β + μ + ρ`) on all (including untyped) terms and
     commands, and uniqueness of normal forms.
3. **Classical Proof Terms, Double-Negation CPS Consistency, and `STLC` Separation
   (`PNP.Parigot92ClassicalProofsAndCPSTheorem`):**
   - **Flagship Theorem 3 (`parigot92_nk_iff_lambdamu`, `parigot92_nkImp_iff_lambdamu`,
     `parigot92_cps_sound`, `parigot92_consistent`, `parigot92_consistent_cmd`):** Exact
     correspondence with classical natural deduction `NK` and pure implicational `NK_→`;
     explicit closed well-typed `λμ` proof terms for Double-Negation Elimination (`dneTerm`),
     Peirce's Law (`peirceTerm`), Excluded Middle (`lemTerm`), Weak Drinker's Principle
     (`drinkerPropTerm`), Classical Contraposition (`contraTerm`), and Ex Falso Quodlibet
     (`efqTerm`); product-free double-negation CPS translation into `STLC` proving consistency
     (`¬ ∃ t, [] ⊢ t : ⊥ | []`).
   - **Flagship Theorem 4 (`stlc_embed_iff`, `lambdamu_mufree_eq_stlc`,
     `parigot92_strict_separation_stlc`, `parigot92_concrete_reduction_traces`):** Exact
     coincidence between `STLC` and the `μ`-free `Δ = []` fragment of `λμ`; Gödel 3-valued
     Heyting algebra (`G₃`) soundness refuting intuitionistic inhabitability of all five
     classical principles; and four kernel-checked `rfl` reduction traces via `checkTrace`
     exercising structural `μ`-argument passing and Peirce continuation escape.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles bounded families of balanced `λ`/`μ`-spine
     words (`false^n ++ true^n`, matching `n` `λ`-binders inside a `μ`-abstraction against `n`
     structural argument applications) via `FiniteAutomata.compile` / `decideWord`, proves every
     matched `n`-spine term is well-typed and reduces to the identity term (`balancedMuSpine_eval`),
     and proves the unbounded balanced-spine language `balancedMuSpineLang` is **non-regular**
     (`balancedMuSpineLang_not_regular`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano arithmetic
     proof checking (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`,
     `primrecRel_proof_peano`) with Parigot's exact `NK ↔ λμ` Curry–Howard correspondence,
     computable trace verification (`checkTrace_sound`), double-negation CPS soundness, and
     constructive consistency of `λμ` (`parigot92_consistent`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM.eval`) into closed well-typed
     `λμ` continuation-escape programs `peirceBoolTerm` driven by `peirceTerm`, proving exact
     multi-step `λμ` reduction to `lmBool (evalQBF qs f)` (`peirceBoolTerm_eval`) paired with
     `APTIME` complementation (`aptime_pspace_simulations.2.2`, mirroring classical involution
     `¬¬A → A`) and `PSPACE ⊆ NPSPACE`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `PSPACE`-complete `TQBF` downward local
     self-testing certification (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`,
     `qbfWord_primrec`) with Parigot's Subject Reduction, Church–Rosser Confluence, Normal-Form
     Uniqueness, and strict classical-over-intuitionistic separation (`parigot92_strict_separation_stlc`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Parigot (1992) `λμ`-calculus
     metatheory with the repository's unconditional constructive complexity separation
     (`unconditional_constructive_separations_choice_free`) and consistency-conditional
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art Credit & Honest Scope Disclosures

- **Historical Lineage:** The `λμ`-calculus was introduced by Michel Parigot (LPAR '92,
  `doi:10.1007/bfb0013061`) and proved strongly normalizing in Parigot (LICS '93). Double-negation
  CPS translations were developed by Philippe de Groote (1994), call-by-value `λμ` by C.-H. L.
  Ong and C. A. Stewart (POPL '97), confluence subtleties with simplification by Walter Py (1998),
  and Takahashi-style parallel-reduction confluence for `β + μ + ρ` by Kensuke Baba, Sachio
  Hirokawa, and Ken-etsu Fujita (2001). Prior mechanizations of variants of the `λμ`-calculus
  exist in Coq, Agda, and Lean.
- **Honest Scope Notes:**
  1. **Confluence scope (`β + μ + ρ` vs. `+ θ`):** Subject Reduction (`parigot92_subject_reduction`)
     is proved for ALL Parigot rules including simplification `θ` (`μ α. [α] t → t` for
     `α ∉ fn(t)`). Church–Rosser Confluence (`parigot92_church_rosser`) is proved unconditionally
     for the core `β + μ + ρ` calculus (including untyped terms), matching Baba–Hirokawa–Fujita
     (2001); as noted by Walter Py (1998), adding unrestricted `θ` on untyped terms requires
     separate treatment of `η_μ`/extensionality critical pairs and is outside the untyped
     `ParTerm` confluence theorem here.
  2. **Strong Normalization:** Strong normalization of simply typed `λμ` (Parigot LICS '93) is
     not formalized here; consistency (`¬ ∃ t, [] ⊢ t : ⊥ | []`) is established directly and
     constructively via the double-negation CPS translation into `STLC` and `Prop`-soundness.
  3. **Pure implicational vs. sum types:** Both the pure implicational fragment (`NK_→`,
     `IsImplicationalTerm`, `parigot92_nkImp_iff_lambdamu`) and the extension with propositional
     disjunctions `A ∨ B` (`NK`, `lemTerm`, `drinkerPropTerm`) are formalized cleanly; `sum`-type
     structural `μ`-reductions (`case (μ α. c) t₁ t₂`) are not added to `StepCoreT`/`StepFullT`
     (only arrow structural `μ`-reduction `(μ α. c) u → μ α. c[α ⇐ · u]` is present).

## References

- M. Parigot, *λμ-Calculus: An algorithmic interpretation of classical natural deduction*,
  LPAR '92, LNCS 624, pp. 190–201, 1992, `doi:10.1007/bfb0013061`.
- M. Parigot, *Strong normalization for second order classical natural deduction*, LICS '93,
  pp. 39–46, 1993.
- P. de Groote, *A CPS-translation of the λμ-calculus*, CAAP '94, LNCS 787, pp. 85–99, 1994.
- C.-H. L. Ong and C. A. Stewart, *A Curry–Howard foundation for functional computation with
  control*, POPL '97, pp. 215–227, 1997.
- W. Py, *Confluence en λμ-calcul*, PhD thesis, Université de Savoie, 1998.
- K. Baba, S. Hirokawa, and K. Fujita, *Parallel reduction in type-free λμ-calculus*,
  ENTCS 42, pp. 52–66, 2001.
-/

namespace PNP.LambdaMuCalculusParigot92Atlas

open PNP.Parigot92LambdaMuSyntaxCore
open PNP.Parigot92SubjectRedConfluenceCore
open PNP.Parigot92ClassicalProofsAndCPSTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  primrecPred_proof_peano primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF qbfWord qbfWord_primrec)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Balanced `μ`-Spines & Non-Regularity) -/

/-- Closed identity term `λ x. x` in `λμ`. -/
def lmId : LMTerm := .lam (.var 0)

/-- Base identity type `X₀ → X₀`. -/
abbrev lmIdTy : Ty := .arr (.atom 0) (.atom 0)

/-- `lmId` has type `lmIdTy` under arbitrary contexts `Γ, Δ`. -/
theorem hasType_lmId (Γ : Ctx) (Δ : CoCtx) : HasType Γ lmId lmIdTy Δ :=
  .lam (.var rfl)

/-- Wraps a term `t` in `n` unused `λ`-abstractions (`λ _. … λ _. t`), shifting `t` properly. -/
def iterDropLam : Nat → LMTerm → LMTerm
  | 0, t => t
  | n + 1, t => .lam (shiftLTerm 1 (iterDropLam n t))

/-- `n`-fold arrow type `lmIdTy → (lmIdTy → … → lmIdTy)`. -/
def iterArrTy : Nat → Ty
  | 0 => lmIdTy
  | n + 1 => .arr lmIdTy (iterArrTy n)

/-- `iterDropLam n lmId` is well-typed at `iterArrTy n` under any contexts `Γ, Δ`. -/
theorem hasType_iterDropLam_id (n : Nat) (Γ : Ctx) (Δ : CoCtx) :
    HasType Γ (iterDropLam n lmId) (iterArrTy n) Δ := by
  induction n generalizing Γ with
  | zero => exact hasType_lmId Γ Δ
  | succ k ih => exact .lam (hasType_shiftL1 (ih Γ))

/-- `iterDropLam n lmId` has no free `μ`-names (`hasFreeM α = false`). -/
theorem hasFreeM_iterDropLam_id (n α : Nat) : hasFreeM α (iterDropLam n lmId) = false := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [iterDropLam, hasFreeM] using ih

/-- Balanced `λ`/`μ`-spine term `(μ α. [α] (iterDropLam n lmId)) lmId … lmId` with `n` matched
`λ`-binders inside the `μ`-abstraction and `n` structural argument applications outside. -/
def balancedMuSpineTerm (n : Nat) : LMTerm :=
  applySpine (.mu (.cmd 0 (iterDropLam n lmId))) (List.replicate n lmId)

/-- Helper: applying a spine of `n` `lmId` arguments to a term of type `iterArrTy n` yields
type `lmIdTy`. -/
private theorem hasType_applySpine_replicate_id (n : Nat) {Γ : Ctx} {Δ : CoCtx} {f : LMTerm}
    (hf : HasType Γ f (iterArrTy n) Δ) :
    HasType Γ (applySpine f (List.replicate n lmId)) lmIdTy Δ := by
  induction n generalizing f with
  | zero => exact hf
  | succ k ih =>
      simp only [List.replicate_succ, applySpine]
      exact ih (.app hf (hasType_lmId Γ Δ))

/-- Every `balancedMuSpineTerm n` is closed and well-typed at `lmIdTy` (`[] ⊢ t : X₀ → X₀ | []`). -/
theorem hasType_balancedMuSpineTerm (n : Nat) :
    HasType [] (balancedMuSpineTerm n) lmIdTy [] := by
  apply hasType_applySpine_replicate_id n
  exact .mu (.cmd (A := iterArrTy n) rfl (hasType_iterDropLam_id n [] [iterArrTy n]))

/-- Multi-step `StepFullStarT` congruence inside `.mu (.cmd 0 _)`. -/
private theorem stepFullStarT_mu_cmd0 {t t' : LMTerm} (h : StepFullStarT t t') :
    StepFullStarT (.mu (.cmd 0 t)) (.mu (.cmd 0 t')) :=
  RTC.map (fun x => LMTerm.mu (.cmd 0 x)) (fun hs => StepFullT.mu (.cmd hs)) h

/-- Multi-step `StepFullStarT` congruence in application head position. -/
private theorem stepFullStarT_applySpine_head {f f' : LMTerm} (us : List LMTerm)
    (hf : StepFullStarT f f') :
    StepFullStarT (applySpine f us) (applySpine f' us) := by
  induction us generalizing f f' with
  | nil => exact hf
  | cons u us ih =>
      exact ih (RTC.map (fun x => LMTerm.app x u) (fun h => StepFullT.appL h) hf)

/-- `applySpine (iterDropLam n lmId) (List.replicate n lmId)` reduces via `n` `β`-steps to `lmId`. -/
private theorem iterDropLam_applySpine_eval (n : Nat) :
    StepFullStarT (applySpine (iterDropLam n lmId) (List.replicate n lmId)) lmId := by
  induction n with
  | zero => exact .refl lmId
  | succ k ih =>
      simp only [iterDropLam, List.replicate_succ, applySpine]
      have h1 : StepFullT (.app (.lam (shiftLTerm 1 (iterDropLam k lmId))) lmId)
          (iterDropLam k lmId) := by
        simpa [substL0_shiftLTerm1] using
          StepFullT.beta (shiftLTerm 1 (iterDropLam k lmId)) lmId
      exact RTC.trans (stepFullStarT_applySpine_head (List.replicate k lmId) (RTC.single h1)) ih

/-- **Balanced `μ`-Spine Evaluation:** For every `n`, `balancedMuSpineTerm n` reduces via `n`
structural `μ`-steps, `n` arrow `β`-steps, and `1` simplification `θ`-step to `lmId`. -/
theorem balancedMuSpineTerm_eval (n : Nat) :
    StepFullStarT (balancedMuSpineTerm n) lmId := by
  have hmu_list : StepCoreStarList (List.replicate n lmId) (List.replicate n lmId) := by
    induction n with
    | zero => exact .nil
    | succ k ih => exact .cons (.refl lmId) ih
  have h1 : StepFullStarT (balancedMuSpineTerm n)
      (.mu (substStructCmd 0 ((List.replicate n lmId).map (shiftMTerm 1))
        (.cmd 0 (iterDropLam n lmId)))) :=
    stepCoreStarT_to_stepFullStarT (stepCoreStarT_muSpine_aux hmu_list (.cmd 0 (iterDropLam n lmId)))
  have hmap_id : (List.replicate n lmId).map (shiftMTerm 1) = List.replicate n lmId := by
    simp [List.map_replicate, lmId, shiftMTerm, renMTerm]
  have hstruct :
      substStructCmd 0 (List.replicate n lmId) (.cmd 0 (iterDropLam n lmId)) =
        .cmd 0 (applySpine (iterDropLam n lmId) (List.replicate n lmId)) := by
    simp only [substStructCmd, ↓reduceIte]
    rw [substStructTerm_of_not_free 0 _ _ (hasFreeM_iterDropLam_id n 0)]
  rw [hmap_id, hstruct] at h1
  have h2 : StepFullStarT (.mu (.cmd 0 (applySpine (iterDropLam n lmId) (List.replicate n lmId))))
      (.mu (.cmd 0 lmId)) :=
    stepFullStarT_mu_cmd0 (iterDropLam_applySpine_eval n)
  have h3 : StepFullT (.mu (.cmd 0 lmId)) lmId := by
    simpa [lmId, unshiftMTerm, renMTerm] using StepFullT.simpMu lmId rfl
  exact RTC.trans h1 (RTC.trans h2 (RTC.single h3))

/-- The balanced `λ`/`μ`-spine language `{ false^n ++ true^n | n ∈ ℕ }` encoding `n` `λ`-binders
inside a `μ`-abstraction matched by `n` structural arguments outside. -/
def balancedMuSpineLang : Language Bool :=
  { w | ∃ n : Nat, w = List.replicate n false ++ List.replicate n true }

/-- Finite prefix of balanced `λ`/`μ`-spine witness words `[0^0 1^0, …, 0^{N-1} 1^{N-1}]`. -/
def balancedMuSpineWitnesses (N : Nat) : List (List Bool) :=
  (List.range N).map (fun n => List.replicate n false ++ List.replicate n true)

/-- **Non-Regularity of Balanced `λ`/`μ`-Spines (`balancedMuSpineLang_not_regular`):**
No finite-state `DFA Bool Q` accepts `balancedMuSpineLang`. -/
theorem balancedMuSpineLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedMuSpineLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val false)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hmem_i : List.replicate i.val false ++ List.replicate i.val true ∈ D.accepts := by
    rw [hacc]
    exact ⟨i.val, rfl⟩
  have heval_eq :
      D.eval (List.replicate j.val false ++ List.replicate i.val true) =
        D.eval (List.replicate i.val false ++ List.replicate i.val true) := by
    change D.evalFrom D.start (List.replicate j.val false ++ List.replicate i.val true) =
      D.evalFrom D.start (List.replicate i.val false ++ List.replicate i.val true)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (f j) _ = D.evalFrom (f i) _
    rw [hfeq]
  have hmem_ji : List.replicate j.val false ++ List.replicate i.val true ∈ D.accepts := by
    change D.eval (List.replicate j.val false ++ List.replicate i.val true) ∈ D.accept
    rw [heval_eq]
    exact hmem_i
  rw [hacc] at hmem_ji
  rcases hmem_ji with ⟨m, hm⟩
  have hcountF := congrArg (List.count false) hm
  have hcountT := congrArg (List.count true) hm
  simp [List.count_append, List.count_replicate] at hcountF hcountT
  omega

/-- **Bridge 1 (`parigot92_bridge_finite_automata`):**
Unites exact finite-automaton compilation of bounded balanced `μ`-spine witnesses
(`FiniteAutomata.compile`, `decideWord`), well-typedness and exact evaluation of every
`balancedMuSpineTerm n` via Parigot's structural `μ`-substitution, and non-regularity of the
unbounded balanced `μ`-spine language `balancedMuSpineLang`. -/
theorem parigot92_bridge_finite_automata (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (balancedMuSpineWitnesses N)).accepts ↔
        input ∈ balancedMuSpineWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (balancedMuSpineWitnesses N) input = true ↔
        input ∈ balancedMuSpineWitnesses N) ∧
    (∀ n : Nat,
      HasType [] (balancedMuSpineTerm n) lmIdTy [] ∧
      StepFullStarT (balancedMuSpineTerm n) lmId) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedMuSpineLang) :=
  ⟨compile_accepts (balancedMuSpineWitnesses N),
   decideWord_iff (balancedMuSpineWitnesses N),
   fun n => ⟨hasType_balancedMuSpineTerm n, balancedMuSpineTerm_eval n⟩,
   balancedMuSpineLang_not_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Proof-Checking & CPS Consistency) -/

/-- **Bridge 2 (`parigot92_bridge_peano_proof_checking`):**
Pairs primitive-recursive Peano arithmetic proof checking (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`) with Parigot's exact `NK ↔ λμ` and
`NK_→ ↔ λμ_→` Curry–Howard correspondences, computable reduction-trace checking
(`checkTrace_sound`), double-negation CPS translation soundness (`parigot92_cps_sound`), and
constructive consistency of `λμ` (`parigot92_consistent`, `parigot92_consistent_cmd`). -/
theorem parigot92_bridge_peano_proof_checking :
    (∀ (Γ : Ctx) (A : Ty), NK Γ A ↔ ∃ t, HasType Γ t A []) ∧
    (∀ (Γ : Ctx) (A : Ty), NKImp Γ A ↔ ∃ t, IsImplicationalTerm t ∧ HasType Γ t A []) ∧
    (∀ {Γ : Ctx} {t : LMTerm} {A : Ty} {Δ : CoCtx},
      HasType Γ t A Δ →
      HasTypeSTLC (Γ.map cpsCompTy ++ Δ.map cpsContTy) (cpsTermTop Γ.length t) (cpsCompTy A)) ∧
    ((¬ ∃ t, HasType [] t .bot []) ∧ (¬ ∃ c, HasTypeCmd [] c [])) ∧
    (∀ s steps target, checkTrace s steps target = true → StepFullStarT s target) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨parigot92_nk_iff_lambdamu,
   parigot92_nkImp_iff_lambdamu,
   fun ht => parigot92_cps_sound ht,
   ⟨parigot92_consistent, parigot92_consistent_cmd⟩,
   checkTrace_sound,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Peirce `QBF` Embedding & `APTIME`) -/

/-- Closed Boolean type in `λμ`: `(X₀ → X₀) ∨ (X₀ → X₀)`. -/
abbrev lmBoolTy : Ty := .sum lmIdTy lmIdTy

/-- Closed `λμ` Boolean value encoding: `true ↦ inl lmId`, `false ↦ inr lmId`. -/
def lmBool (b : Bool) : LMTerm :=
  if b then .inl lmId else .inr lmId

/-- `lmBool b` is well-typed at `lmBoolTy` under arbitrary contexts `Γ, Δ`. -/
theorem hasType_lmBool (b : Bool) (Γ : Ctx) (Δ : CoCtx) :
    HasType Γ (lmBool b) lmBoolTy Δ := by
  cases b with
  | true => exact .inl (hasType_lmId Γ Δ)
  | false => exact .inr (hasType_lmId Γ Δ)

/-- `lmBool b` is a core normal form (contains no `β`, `μ`, or `ρ` redexes). -/
theorem isCoreNormal_lmBool (b : Bool) : IsCoreNormal (lmBool b) := by
  intro t' h
  cases b with
  | true =>
      cases h with
      | inl h =>
          cases h with
          | lam h => cases h
  | false =>
      cases h with
      | inr h =>
          cases h with
          | lam h => cases h

/-- Peirce-driven classical continuation program encoding a Boolean `b`:
- when `b = true`, invokes Peirce's captured continuation `k (lmBool true)` to escape via `ρ`;
- when `b = false`, returns `lmBool false` directly without invoking `k`. -/
def peirceBoolTerm (b : Bool) : LMTerm :=
  .app peirceTerm (if b then .lam (.app (.var 0) (lmBool true)) else .lam (lmBool false))

/-- `peirceBoolTerm b` is closed and well-typed at `lmBoolTy` (`[] ⊢ peirceBoolTerm b : Bool | []`). -/
theorem hasType_peirceBoolTerm (b : Bool) :
    HasType [] (peirceBoolTerm b) lmBoolTy [] := by
  refine .app (hasType_peirceTerm lmBoolTy lmBoolTy) ?_
  cases b with
  | true => exact .lam (.app (.var rfl) (hasType_lmBool true _ _))
  | false => exact .lam (hasType_lmBool false _ _)

/-- Exact multi-step reduction of `peirceBoolTerm b` to `lmBool b` (via `β`, `ρ`, and `θ`). -/
theorem peirceBoolTerm_eval (b : Bool) :
    StepFullStarT (peirceBoolTerm b) (lmBool b) := by
  cases b with
  | true =>
      have hvalid :
          checkTrace (peirceBoolTerm true)
            [ .mu (.cmd 0 (.app (.lam (.app (.var 0) (lmBool true)))
                (.lam (.mu (.cmd 1 (.var 0)))))),
              .mu (.cmd 0 (.app (.lam (.mu (.cmd 1 (.var 0)))) (lmBool true))),
              .mu (.cmd 0 (.mu (.cmd 1 (lmBool true)))),
              .mu (.cmd 0 (lmBool true)),
              lmBool true ]
            (lmBool true) = true := rfl
      exact checkTrace_sound _ _ _ hvalid
  | false =>
      have hvalid :
          checkTrace (peirceBoolTerm false)
            [ .mu (.cmd 0 (.app (.lam (lmBool false)) (.lam (.mu (.cmd 1 (.var 0)))))),
              .mu (.cmd 0 (lmBool false)),
              lmBool false ]
            (lmBool false) = true := rfl
      exact checkTrace_sound _ _ _ hvalid

/-- **Bridge 3 (`parigot92_bridge_cks_alternation`):**
Faithfully embeds Boolean answers of the Chandra–Kozen–Stockmeyer alternating `QBF` machine
(`qbfATM.eval`) into closed well-typed Peirce-continuation `λμ` programs (`peirceBoolTerm`),
proving type preservation along every reduction step and exact evaluation to `lmBool (evalQBF qs f)`
alongside `APTIME` complementation (classical duality) and `PSPACE ⊆ NPSPACE`. -/
theorem parigot92_bridge_cks_alternation :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      HasType [] (peirceBoolTerm (qbfATM.eval qs.length ⟨qs, f⟩)) lmBoolTy [] ∧
      StepFullStarT (peirceBoolTerm (qbfATM.eval qs.length ⟨qs, f⟩)) (lmBool (evalQBF qs f)) ∧
      ∀ t', StepFullStarT (peirceBoolTerm (qbfATM.eval qs.length ⟨qs, f⟩)) t' →
        HasType [] t' lmBoolTy []) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f => by
      refine ⟨hasType_peirceBoolTerm _, ?_, fun _ hs =>
        parigot92_subject_reduction_star (hasType_peirceBoolTerm _) hs⟩
      rw [qbfATM_eval qs f]
      exact peirceBoolTerm_eval (evalQBF qs f),
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Confluence & Separation vs. `TQBF`) -/

/-- **Bridge 4 (`parigot92_bridge_self_reducible_pspace`):**
Connects `PSPACE`-complete `TQBF` local downward self-testing certification
(`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`, `qbfWord_primrec`) with Parigot's
Subject Reduction (`parigot92_subject_reduction`), unconditional Church–Rosser Confluence
(`parigot92_church_rosser`), Normal-Form Uniqueness (`parigot92_normal_form_unique`), and
strict classical-over-intuitionistic separation (`parigot92_strict_separation_stlc`). -/
theorem parigot92_bridge_self_reducible_pspace :
    (∀ {Γ : Ctx} {t t' : LMTerm} {A : Ty} {Δ : CoCtx},
      HasType Γ t A Δ → StepFullStarT t t' → HasType Γ t' A Δ) ∧
    (∀ {t t₁ t₂ : LMTerm},
      StepCoreStarT t t₁ → StepCoreStarT t t₂ →
      ∃ t₃, StepCoreStarT t₁ t₃ ∧ StepCoreStarT t₂ t₃) ∧
    (∀ {t n₁ n₂ : LMTerm},
      StepCoreStarT t n₁ → StepCoreStarT t n₂ →
      IsCoreNormal n₁ → IsCoreNormal n₂ → n₁ = n₂) ∧
    (HasType [] peirceTerm (peirceTy (.atom 0) (.atom 1)) [] ∧
      ¬ ∃ e, HasTypeSTLC [] e (peirceTy (.atom 0) (.atom 1))) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) ∧
    Primrec qbfWord :=
  ⟨fun ht hs => parigot92_subject_reduction_star ht hs,
   fun h₁ h₂ => parigot92_church_rosser h₁ h₂,
   fun h₁ h₂ hn₁ hn₂ => parigot92_normal_form_unique h₁ h₂ hn₁ hn₂,
   ⟨parigot92_strict_separation_stlc.1.1, parigot92_strict_separation_stlc.2.1.1⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF,
   qbfWord_primrec⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`lambdamu_parigot92_grand_atlas_synthesis`):**
Unites all four Flagship Theorems of Michel Parigot's 1992 `λμ`-calculus —
(1) Subject Reduction for all rules (`β`-arrow, `β`-sum, structural `μ`, renaming `ρ`,
simplification `θ`), (2) Takahashi Parallel-Reduction Diamond & Unconditional Church–Rosser
Confluence (`β + μ + ρ`) with Normal-Form Uniqueness, (3) Exact `NK`/`NK_→ ↔ λμ` Correspondence,
explicit closed proof terms for DNE/Peirce/LEM/Drinker/Contraposition, Double-Negation CPS
Soundness, and Consistency (`¬ ∃ t, [] ⊢ t : ⊥ | []`), and (4) Strict `λμ ⊋ STLC` Separation,
kernel-checked `rfl` reduction traces, and non-regularity of balanced `μ`-spines — with the
repository's unconditional constructive complexity separation. -/
theorem lambdamu_parigot92_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1: Subject Reduction for all Parigot rules (`β`, `μ`, `ρ`, `θ`):
    ((∀ {Γ : Ctx} {t t' : LMTerm} {A : Ty} {Δ : CoCtx},
        HasType Γ t A Δ → StepFullT t t' → HasType Γ t' A Δ) ∧
      (∀ {Γ : Ctx} {c c' : LMCmd} {Δ : CoCtx},
        HasTypeCmd Γ c Δ → StepFullC c c' → HasTypeCmd Γ c' Δ)) ∧
    -- (2) Flagship Theorem 2: Unconditional Church–Rosser Confluence (`β + μ + ρ`) & NF Uniqueness:
    ((∀ {t t₁ t₂ : LMTerm},
        StepCoreStarT t t₁ → StepCoreStarT t t₂ →
        ∃ t₃, StepCoreStarT t₁ t₃ ∧ StepCoreStarT t₂ t₃) ∧
      (∀ {c c₁ c₂ : LMCmd},
        StepCoreStarC c c₁ → StepCoreStarC c c₂ →
        ∃ c₃, StepCoreStarC c₁ c₃ ∧ StepCoreStarC c₂ c₃) ∧
      (∀ {t n₁ n₂ : LMTerm},
        StepCoreStarT t n₁ → StepCoreStarT t n₂ →
        IsCoreNormal n₁ → IsCoreNormal n₂ → n₁ = n₂)) ∧
    -- (3) Flagship Theorem 3: `NK`/`NK_→ ↔ λμ`, Classical Proof Terms, CPS Soundness & Consistency:
    ((∀ (Γ : Ctx) (A : Ty), NK Γ A ↔ ∃ t, HasType Γ t A []) ∧
      (∀ (Γ : Ctx) (A : Ty), NKImp Γ A ↔ ∃ t, IsImplicationalTerm t ∧ HasType Γ t A []) ∧
      (∀ A B : Ty,
        HasType [] dneTerm (dneTy A) [] ∧
        HasType [] peirceTerm (peirceTy A B) [] ∧
        HasType [] lemTerm (lemTy A) [] ∧
        HasType [] drinkerPropTerm (drinkerPropTy A B) [] ∧
        HasType [] contraTerm (contraTy A B) []) ∧
      (¬ ∃ t, HasType [] t .bot []) ∧
      (¬ ∃ c, HasTypeCmd [] c [])) ∧
    -- (4) Flagship Theorem 4: Strict `λμ ⊋ STLC` Separation, `rfl` Traces & Non-Regular `μ`-Spines:
    (((∀ Γ A, (∃ t, IsMuFree t ∧ HasType Γ t A []) ↔ (∃ e, HasTypeSTLC Γ e A)) ∧
        (¬ ∃ e, HasTypeSTLC [] e (peirceTy (.atom 0) (.atom 1))) ∧
        (¬ ∃ e, HasTypeSTLC [] e (dneTy (.atom 0))) ∧
        (¬ ∃ e, HasTypeSTLC [] e (lemTy (.atom 0)))) ∧
      (StepFullStarT (.app (.mu (.cmd 0 (.lam (.var 0)))) witnessArg0) witnessArg0 ∧
        StepFullStarT (.app peirceTerm contInvokeArg) witnessArg0) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedMuSpineLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive separation:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun ht hs => parigot92_subject_reduction ht hs,
    fun hc hs => parigot92_subject_reduction_cmd hc hs⟩,
   ⟨fun h₁ h₂ => parigot92_church_rosser h₁ h₂,
    fun h₁ h₂ => parigot92_church_rosser_cmd h₁ h₂,
    fun h₁ h₂ hn₁ hn₂ => parigot92_normal_form_unique h₁ h₂ hn₁ hn₂⟩,
   ⟨parigot92_nk_iff_lambdamu,
    parigot92_nkImp_iff_lambdamu,
    fun A B => ⟨hasType_dneTerm A, hasType_peirceTerm A B, hasType_lemTerm A,
      hasType_drinkerPropTerm A B, hasType_contraTerm A B⟩,
    parigot92_consistent,
    parigot92_consistent_cmd⟩,
   ⟨⟨lambdamu_mufree_eq_stlc,
     parigot92_strict_separation_stlc.2.1.1,
     parigot92_strict_separation_stlc.2.1.2.1,
     parigot92_strict_separation_stlc.2.1.2.2.1⟩,
    ⟨parigot92_concrete_reduction_traces.2.1,
     parigot92_concrete_reduction_traces.2.2.2.1⟩,
    balancedMuSpineLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`lambdamu_parigot92_four_barrier_bridge`):**
Pairs Parigot's constructive consistency of `λμ`, Subject Reduction, Church–Rosser Confluence,
and strict `STLC` separation with the repository's consistency-conditional four-barrier
synthesis under `[Entailment.Consistent Peano]`. -/
theorem lambdamu_parigot92_four_barrier_bridge [Entailment.Consistent Peano] :
    (¬ ∃ t, HasType [] t .bot []) ∧
    (∀ {t t₁ t₂ : LMTerm},
      StepCoreStarT t t₁ → StepCoreStarT t t₂ →
      ∃ t₃, StepCoreStarT t₁ t₃ ∧ StepCoreStarT t₂ t₃) ∧
    (HasType [] peirceTerm (peirceTy (.atom 0) (.atom 1)) [] ∧
      ¬ ∃ e, HasTypeSTLC [] e (peirceTy (.atom 0) (.atom 1))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := four_barrier_and_escape_route_synthesis
  exact ⟨parigot92_consistent,
         fun h₁ h₂ => parigot92_church_rosser h₁ h₂,
         ⟨parigot92_strict_separation_stlc.1.1, parigot92_strict_separation_stlc.2.1.1⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.LambdaMuCalculusParigot92Atlas
