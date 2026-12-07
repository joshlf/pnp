/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Leroy94ModuleSignatureCore
import PNP.Leroy94StrengtheningSubtypingCore

/-!
# Module Type Soundness, Separate-Compilation Representation Independence, and Sharpness (Leroy 1994)

This module proves the three flagship theorems of our formalization of Xavier Leroy,
*"Manifest types, modules, and separate compilation"*, *Proceedings of the 21st ACM SIGPLAN-SIGACT
Symposium on Principles of Programming Languages (POPL '94)*, pp. 109–122 (January 1994),
`doi:10.1145/174675.176926`:

## Contents

1. **Core, Module, Structure-Item, and Program Typing (`HasCoreType`, `HasModType`,
   `HasItemsType`, `HasProgType`):**
   - Core CBV typing with manifest type-equivalence conversion (`conv`) and module value projection
     (`modVal`), plus ML module typing with Leroy's path strengthening (`path`), structure
     introduction (`structIntro`), opaque sealing (`sealIntro`), dependent functors
     (`functorIntro`), path-restricted functor application (`app`), and signature subsumption
     (`sub`).
   - Full substitution stability (`hasCoreType_substCore`, `hasCoreType_substMod`,
     `hasModType_substMod`), acyclicity preservation (`hasModType_noSelfMan`), strengthening
     compatibility (`subSig_strengthen_of_lookup`), context narrowing (`hasCoreType_narrow`,
     `hasModType_narrow`, `hasProgType_narrow`), canonical forms, and concrete-signature
     extraction for module values (`modVal_concrete_sig`).
2. **Operational Semantics & Flagship Theorem 1 — Module and Core Type Soundness
   (`leroy94_core_progress`, `leroy94_core_preservation`, `leroy94_mod_progress`,
   `leroy94_mod_preservation`, `leroy94_prog_progress`, `leroy94_prog_preservation`,
   `leroy94_module_type_soundness`):**
   - Deterministic left-to-right call-by-value small-step semantics for core expressions
     (`CoreStep`), module expressions (`ModStep`), structure items (`ItemsStep`), and top-level
     linking programs (`ProgStep`), paired with exact-typed concrete runtime module environments
     (`EnvWellTyped`) and a verified computable evaluator (`evalProgFuel`, `evalProgFuel_sound`).
   - Proves Progress, Preservation, and multi-step Type Soundness: every closed well-typed module
     program (including functors, functor applications, and sealed structures) preserves types
     and never gets stuck.
3. **Flagship Theorem 2 — Separate Compilation & Representation Independence
   (`separate_compilation_linking_sound`, `fundamental_logical_relation`,
   `representation_independence_counter`, `rep_indep_nat_vs_shifted`, `rep_indep_nat_vs_pair`,
   `rep_indep_nat_vs_bool`):**
   - Binary logical relations (`VRel`, `ERel`) indexed by core types and a representation invariant
     `R` for abstract type `X.t`, proving the Fundamental Lemma for all well-typed core clients
     against the abstract signature `counterSig = sig type t; val zero : t; val step : t → t;
     val obs : t → Nat end`.
   - Proves both separate-compilation linking soundness and exact observable `Nat` equality across
     related representations — instantiated concretely on `Nat` vs. shifted `Nat`, `Nat` vs.
     `Nat × Bool` (with parity invariant), and `Nat` vs. `Bool` parity counters.
4. **Flagship Theorem 3 — Strengthening & Sealing Sharpness + Kernel-Verified Functor Traces
   (`strengthening_boundary_sharpness`, `sealing_opacity_sharpness`,
   `leroy94_kernel_verified_traces`):**
   - **Strengthening Boundary Sharpness:** Without `S / X`, aliasing `module Y = X` loses
     `Y.t ≡ X.t` and rejects valid sharing `X.obs (X.step Y.zero)` at every type, whereas with
     `S / X` sharing typechecks and evaluates cleanly.
   - **Sealing Opacity Sharpness:** Sealing `(counterNatMod : counterSig)` strictly hides
     `t ≡ Nat`, rejecting `succ M.zero` at every type while the unsealed structure accepts it.
   - **Kernel-Verified `rfl` Witnesses:** Concrete verified `doubleCounterFunctor` and
     `makeSetFunctor` (`Set`/`Counter`) functors and separate-compilation linking traces.

## Prior Art Credit

Manifest-type module soundness, signature strengthening, and separate compilation were introduced
by Xavier Leroy (1994, `doi:10.1145/174675.176926`; 1995 POPL applicative functors), alongside
Harper and Lillibridge's translucent sums (1994), Dreyer–Crary–Harper (2003), and
Rossberg–Russo–Dreyer (*F-ing Modules*, 2014). Binary logical relations for representation
independence follow Reynolds (1983) and Mitchell (1986). Mechanized formalizations of ML module
calculi and logical relations exist across Coq/Rocq, Agda, and Lean.
-/

namespace PNP.Leroy94ModuleSoundnessAbstractionTheorem

open PNP.Leroy94ModuleSignatureCore
open PNP.Leroy94StrengtheningSubtypingCore

/-! ## Section 1: Core, Module, Structure-Item, and Program Typing Judgments -/

/-- Core CBV expression typing judgment `HasCoreType Γ Δ e τ` (`Γ ; Δ ⊢ e : τ`), incorporating
manifest type-equivalence conversion (`conv`) and module value projection (`modVal`). -/
inductive HasCoreType : ModCtx → CoreCtx → CExpr → CTy → Prop where
  -- Core variable lookup.
  | var {Γ : ModCtx} {Δ : CoreCtx} {i : Nat} {τ : CTy} :
      Δ[i]? = some τ → HasCoreType Γ Δ (.var i) τ
  -- Module value component projection `p.x`.
  | modVal {Γ : ModCtx} {Δ : CoreCtx} {p : ModPath} {x : ValName} {τ : CTy} :
      lookupVal Γ p x = some τ → HasCoreType Γ Δ (.modVal p x) τ
  -- Unit literal.
  | unitLit {Γ : ModCtx} {Δ : CoreCtx} : HasCoreType Γ Δ .unitLit .unit
  -- Natural-number literal.
  | natLit {Γ : ModCtx} {Δ : CoreCtx} (n : Nat) : HasCoreType Γ Δ (.natLit n) .nat
  -- Boolean literal.
  | boolLit {Γ : ModCtx} {Δ : CoreCtx} (b : Bool) : HasCoreType Γ Δ (.boolLit b) .bool
  -- Successor.
  | succ {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} :
      HasCoreType Γ Δ e .nat → HasCoreType Γ Δ (.succ e) .nat
  -- Predecessor.
  | pred {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} :
      HasCoreType Γ Δ e .nat → HasCoreType Γ Δ (.pred e) .nat
  -- Addition.
  | add {Γ : ModCtx} {Δ : CoreCtx} {e₁ e₂ : CExpr} :
      HasCoreType Γ Δ e₁ .nat → HasCoreType Γ Δ e₂ .nat → HasCoreType Γ Δ (.add e₁ e₂) .nat
  -- Zero test.
  | isZero {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} :
      HasCoreType Γ Δ e .nat → HasCoreType Γ Δ (.isZero e) .bool
  -- Conditional expression.
  | ifE {Γ : ModCtx} {Δ : CoreCtx} {c t f : CExpr} {τ : CTy} :
      HasCoreType Γ Δ c .bool →
      HasCoreType Γ Δ t τ →
      HasCoreType Γ Δ f τ →
      HasCoreType Γ Δ (.ifE c t f) τ
  -- Pair introduction.
  | pair {Γ : ModCtx} {Δ : CoreCtx} {e₁ e₂ : CExpr} {τ₁ τ₂ : CTy} :
      HasCoreType Γ Δ e₁ τ₁ →
      HasCoreType Γ Δ e₂ τ₂ →
      HasCoreType Γ Δ (.pair e₁ e₂) (.prod τ₁ τ₂)
  -- First projection.
  | fst {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ₁ τ₂ : CTy} :
      HasCoreType Γ Δ e (.prod τ₁ τ₂) → HasCoreType Γ Δ (.fst e) τ₁
  -- Second projection.
  | snd {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ₁ τ₂ : CTy} :
      HasCoreType Γ Δ e (.prod τ₁ τ₂) → HasCoreType Γ Δ (.snd e) τ₂
  -- Lambda abstraction.
  | lam {Γ : ModCtx} {Δ : CoreCtx} {τ₁ τ₂ : CTy} {body : CExpr} :
      HasCoreType Γ (τ₁ :: Δ) body τ₂ → HasCoreType Γ Δ (.lam τ₁ body) (.arr τ₁ τ₂)
  -- Function application.
  | app {Γ : ModCtx} {Δ : CoreCtx} {e₁ e₂ : CExpr} {τ₁ τ₂ : CTy} :
      HasCoreType Γ Δ e₁ (.arr τ₁ τ₂) →
      HasCoreType Γ Δ e₂ τ₁ →
      HasCoreType Γ Δ (.app e₁ e₂) τ₂
  -- Type conversion under manifest type equivalence `Γ ⊢ τ₁ ≡ τ₂`.
  | conv {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ₁ τ₂ : CTy} :
      HasCoreType Γ Δ e τ₁ → TyEquiv Γ τ₁ τ₂ → HasCoreType Γ Δ e τ₂

mutual
/-- ML module expression typing judgment `HasModType Γ M S` (`Γ ⊢ M : S`), incorporating
Leroy's signature strengthening on paths, opaque sealing, dependent functors, path-restricted
functor application, and signature subsumption. -/
inductive HasModType : ModCtx → ModExpr → Sig → Prop where
  -- Module path with Leroy's signature strengthening `S / p`.
  | path {Γ : ModCtx} {p : ModPath} {S : Sig} :
      lookupSig Γ p = some S →
      HasModType Γ (.path p) (strengthenSig S p)
  -- Structure introduction `struct items end`.
  | structIntro {Γ : ModCtx} {items : ModItems} {specs : SpecList} :
      HasItemsType Γ items specs →
      HasModType Γ (.structE items) (.structSig specs)
  -- Opaque signature sealing `(M : S)`.
  | sealIntro {Γ : ModCtx} {M : ModExpr} {S' S : Sig} :
      HasModType Γ M S' →
      SubSig Γ S' S →
      NoSelfManSig S →
      HasModType Γ (.seal M S) S
  -- Dependent functor introduction `functor (X : dom) => body`.
  | functorIntro {Γ : ModCtx} {dom cod : Sig} {body : ModExpr} :
      NoSelfManSig dom →
      HasModType (dom :: Γ) body cod →
      HasModType Γ (.functorE dom body) (.functorSig dom cod)
  -- Path-restricted functor application `F(arg)` with dependent result `cod[0 := arg]`.
  | app {Γ : ModCtx} {F : ModExpr} {arg : ModPath} {dom cod S_arg : Sig} :
      HasModType Γ F (.functorSig dom cod) →
      lookupSig Γ arg = some S_arg →
      SubSig Γ (strengthenSig S_arg arg) dom →
      HasModType Γ (.app F arg) (substSig0 arg cod)
  -- Signature subsumption.
  | sub {Γ : ModCtx} {M : ModExpr} {S₁ S₂ : Sig} :
      HasModType Γ M S₁ →
      SubSig Γ S₁ S₂ →
      NoSelfManSig S₂ →
      HasModType Γ M S₂

/-- Structure-item typing judgment `HasItemsType Γ items specs`. -/
inductive HasItemsType : ModCtx → ModItems → SpecList → Prop where
  -- Empty structure body.
  | nil {Γ : ModCtx} : HasItemsType Γ .nil .nil
  -- Concrete type definition `type t = τ` exposed as a manifest equation.
  | typeDef {Γ : ModCtx} {t : TyName} {τ : CTy} {rest : ModItems} {specs : SpecList} :
      HasItemsType Γ rest specs →
      HasItemsType Γ (.typeDef t τ rest) (.manType t (shiftCTy 1 τ) specs)
  -- Value definition `val x = e`.
  | valDef {Γ : ModCtx} {x : ValName} {e : CExpr} {τ : CTy}
      {rest : ModItems} {specs : SpecList} :
      HasCoreType Γ [] e τ →
      HasItemsType Γ rest specs →
      HasItemsType Γ (.valDef x e rest) (.valSpec x (shiftCTy 1 τ) specs)
  -- Submodule definition `module m = M`.
  | modDef {Γ : ModCtx} {m : ModName} {M : ModExpr} {S : Sig}
      {rest : ModItems} {specs : SpecList} :
      HasModType Γ M S →
      HasItemsType Γ rest specs →
      HasItemsType Γ (.modDef m M rest) (.modSpec m (shiftSig 1 S) specs)
end

/-- Top-level linking program typing `HasProgType Γ P τ`. -/
inductive HasProgType : ModCtx → Prog → CTy → Prop where
  -- Final core expression.
  | expr {Γ : ModCtx} {e : CExpr} {τ : CTy} :
      HasCoreType Γ [] e τ → HasProgType Γ (.expr e) τ
  -- Sequential module binding `module X = M in body`.
  | letMod {Γ : ModCtx} {M : ModExpr} {S : Sig} {body : Prog} {τ : CTy} :
      HasModType Γ M S →
      HasProgType (S :: Γ) body (shiftCTy 1 τ) →
      HasProgType Γ (.letMod M body) τ

/-! ### Core & Module Typing Metatheory -/

/-- Core-variable renaming preserves `HasCoreType`. -/
theorem hasCoreType_ren {Γ : ModCtx} {Δ₁ Δ₂ : CoreCtx} {ξ : Nat → Nat} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ₁ e τ) (hξ : ∀ i τ', Δ₁[i]? = some τ' → Δ₂[ξ i]? = some τ') :
    HasCoreType Γ Δ₂ (renCExpr ξ e) τ := by
  induction ht generalizing Δ₂ ξ with
  | var hi => exact .var (hξ _ _ hi)
  | modVal hv => exact .modVal hv
  | unitLit => exact .unitLit
  | natLit n => exact .natLit n
  | boolLit b => exact .boolLit b
  | succ _ ih => exact .succ (ih hξ)
  | pred _ ih => exact .pred (ih hξ)
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hξ) (ih₂ hξ)
  | isZero _ ih => exact .isZero (ih hξ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hξ) (iht hξ) (ihf hξ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hξ) (ih₂ hξ)
  | fst _ ih => exact .fst (ih hξ)
  | snd _ ih => exact .snd (ih hξ)
  | lam _ ih =>
    apply HasCoreType.lam
    apply ih
    intro i τ' hi
    cases i with
    | zero => exact hi
    | succ j => exact hξ j τ' hi
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hξ) (ih₂ hξ)
  | conv _ heq ih => exact .conv (ih hξ) heq

/-- Parallel core-variable substitution preserves `HasCoreType`. -/
theorem hasCoreType_substCore {Γ : ModCtx} {Δ₁ Δ₂ : CoreCtx} {γ : CoreSubst}
    {e : CExpr} {τ : CTy} (ht : HasCoreType Γ Δ₁ e τ)
    (hγ : ∀ i τ', Δ₁[i]? = some τ' → HasCoreType Γ Δ₂ (γ i) τ') :
    HasCoreType Γ Δ₂ (substCore γ e) τ := by
  induction ht generalizing Δ₂ γ with
  | var hi => exact hγ _ _ hi
  | modVal hv => exact .modVal hv
  | unitLit => exact .unitLit
  | natLit n => exact .natLit n
  | boolLit b => exact .boolLit b
  | succ _ ih => exact .succ (ih hγ)
  | pred _ ih => exact .pred (ih hγ)
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hγ) (ih₂ hγ)
  | isZero _ ih => exact .isZero (ih hγ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hγ) (iht hγ) (ihf hγ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hγ) (ih₂ hγ)
  | fst _ ih => exact .fst (ih hγ)
  | snd _ ih => exact .snd (ih hγ)
  | lam _ ih =>
    apply HasCoreType.lam
    apply ih
    intro i τ' hi
    cases i with
    | zero => exact .var hi
    | succ j => exact hasCoreType_ren (hγ j τ' hi) (fun _ _ hk => hk)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hγ) (ih₂ hγ)
  | conv _ heq ih => exact .conv (ih hγ) heq

/-- Single core-variable substitution preserves `HasCoreType`. -/
theorem hasCoreType_substCore0 {Γ : ModCtx} {Δ : CoreCtx} {τ₁ τ₂ : CTy} {body v : CExpr}
    (hb : HasCoreType Γ (τ₁ :: Δ) body τ₂) (hv : HasCoreType Γ Δ v τ₁) :
    HasCoreType Γ Δ (substCore0 v body) τ₂ := by
  apply hasCoreType_substCore hb
  intro i τ' hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hv
  | succ j => exact .var hi

/-- Exact-valid module-path substitution preserves `HasCoreType`. -/
theorem hasCoreType_substMod {Γ₁ Γ₂ : ModCtx} {σ : ModSubst} {Δ : CoreCtx}
    {e : CExpr} {τ : CTy} (ht : HasCoreType Γ₁ Δ e τ) (hσ : PathSubstValid Γ₁ Γ₂ σ) :
    HasCoreType Γ₂ (Δ.map (substCTy σ)) (substCExprMod σ e) (substCTy σ τ) := by
  induction ht generalizing Γ₂ σ with
  | var hi =>
    apply HasCoreType.var
    simp [hi]
  | modVal hv => exact .modVal (lookupVal_subst hσ hv)
  | unitLit => exact .unitLit
  | natLit n => exact .natLit n
  | boolLit b => exact .boolLit b
  | succ _ ih => exact .succ (ih hσ)
  | pred _ ih => exact .pred (ih hσ)
  | add _ _ ih₁ ih₂ => exact .add (ih₁ hσ) (ih₂ hσ)
  | isZero _ ih => exact .isZero (ih hσ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hσ) (iht hσ) (ihf hσ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hσ) (ih₂ hσ)
  | fst _ ih => exact .fst (ih hσ)
  | snd _ ih => exact .snd (ih hσ)
  | lam _ ih => exact .lam (ih hσ)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hσ) (ih₂ hσ)
  | conv _ heq ih => exact .conv (ih hσ) (tyEquiv_subst hσ heq)

/-- Context narrowing preserves `HasCoreType`. -/
theorem hasCoreType_narrow {Γ₁ Γ₂ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ₂ Δ e τ) (hctx : CtxSub Γ₁ Γ₂) : HasCoreType Γ₁ Δ e τ := by
  induction ht with
  | var hi => exact .var hi
  | modVal hv =>
    obtain ⟨τ', hv', heq⟩ := lookupVal_of_ctxSub hctx hv
    exact .conv (.modVal hv') heq
  | unitLit => exact .unitLit
  | natLit n => exact .natLit n
  | boolLit b => exact .boolLit b
  | succ _ ih => exact .succ ih
  | pred _ ih => exact .pred ih
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | isZero _ ih => exact .isZero ih
  | ifE _ _ _ ihc iht ihf => exact .ifE ihc iht ihf
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | conv _ heq ih => exact .conv ih (tyEquiv_narrow hctx heq)

/-- Looking up any path in a well-formed acyclic context yields an acyclic signature. -/
theorem lookupSig_noSelfMan {Γ : ModCtx} (hwf : WfCtx Γ) (p : ModPath) {S : Sig}
    (hl : lookupSig Γ p = some S) : NoSelfManSig S := by
  induction p generalizing S with
  | var k =>
    induction Γ generalizing k S with
    | nil => simp [lookupSig] at hl
    | cons T Γ' ihΓ =>
      rcases hwf with ⟨hT, hΓ'⟩
      cases k with
      | zero =>
        simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact noSelfManSigBelow_subst T (fun _ _ => Nat.zero_le _) hT
      | succ j =>
        simp only [lookupSig, List.getElem?_cons_succ, Option.map_eq_some_iff] at hl
        rcases hl with ⟨Sj, hget, rfl⟩
        have hSj : NoSelfManSig (shiftSig (j + 1) Sj) :=
          ihΓ hΓ' j (by simp [lookupSig, hget])
        have hshift : shiftSig (j + 1 + 1) Sj = shiftSig 1 (shiftSig (j + 1) Sj) :=
          (shiftSig_shiftSig 1 (j + 1) Sj).symm
        rw [hshift]
        exact noSelfManSigBelow_subst (shiftSig (j + 1) Sj) (fun _ _ => Nat.zero_le _) hSj
  | dot p' m ih =>
    simp only [lookupSig] at hl
    cases hp' : lookupSig Γ p' with
    | none => simp [hp'] at hl
    | some Sp =>
      rw [hp'] at hl
      cases Sp with
      | functorSig _ _ => simp at hl
      | structSig specs =>
        simp only [Option.map_eq_some_iff] at hl
        rcases hl with ⟨Sm, hfind, rfl⟩
        have hSp : NoSelfManSpecsBelow 1 specs := ih hp'
        have hSm : NoSelfManSigBelow 1 Sm := findModSpec_noSelfMan specs hSp hfind
        exact noSelfManSigBelow_subst Sm (d := 1) (d' := 0) (fun _ _ => Nat.zero_le _) hSm

-- Mutual preservation of `NoSelfManSig` across `HasModType` and `HasItemsType`.
mutual
/-- Every signature derived by `HasModType Γ M S` in a `WfCtx Γ` satisfies `NoSelfManSig S`. -/
theorem hasModType_noSelfMan : ∀ {Γ : ModCtx} {M : ModExpr} {S : Sig},
    HasModType Γ M S → WfCtx Γ → NoSelfManSig S
  | _, _, _, .path hp, hwf => noSelfManSig_strengthen (lookupSig_noSelfMan hwf _ hp) _
  | _, _, _, .structIntro hitems, hwf => hasItemsType_noSelfMan hitems hwf
  | _, _, _, .sealIntro _ _ hS, _ => hS
  | _, _, _, .functorIntro hdom hbody, hwf =>
    ⟨hdom, hasModType_noSelfMan hbody ⟨hdom, hwf⟩⟩
  | _, _, _, .app hF _ _, hwf =>
    let hfc := hasModType_noSelfMan hF hwf
    noSelfManSigBelow_subst _ (d := 0) (d' := 0) (fun _ _ => Nat.zero_le _) hfc.2
  | _, _, _, .sub _ _ hS, _ => hS

/-- Companion acyclicity theorem for `HasItemsType`. -/
theorem hasItemsType_noSelfMan : ∀ {Γ : ModCtx} {items : ModItems} {specs : SpecList},
    HasItemsType Γ items specs → WfCtx Γ → NoSelfManSpecsBelow 1 specs
  | _, _, _, .nil, _ => trivial
  | _, _, _, .typeDef hrest, hwf =>
    ⟨ctyFreeBelow_shift 1 _, hasItemsType_noSelfMan hrest hwf⟩
  | _, _, _, .valDef (specs := specs') _ hrest, hwf => by
    change NoSelfManSpecsBelow 1 specs'
    exact hasItemsType_noSelfMan hrest hwf
  | _, _, _, .modDef hM hrest, hwf =>
    ⟨noSelfManSig_shift 1 (hasModType_noSelfMan hM hwf), hasItemsType_noSelfMan hrest hwf⟩
end

-- Mutual substitution stability for `HasModType` and `HasItemsType`.
mutual
/-- Exact-valid module-path substitution preserves `HasModType`. -/
theorem hasModType_substMod : ∀ {Γ₁ : ModCtx} {M : ModExpr} {S : Sig},
    HasModType Γ₁ M S →
    ∀ {Γ₂ : ModCtx} {σ : ModSubst}, PathSubstValid Γ₁ Γ₂ σ →
      HasModType Γ₂ (substModExpr σ M) (substSig σ S)
  | _, _, _, .path hp, _, _, hσ => by
    rw [strengthenSig_subst]
    exact .path (lookupSig_subst hσ _ hp)
  | _, _, _, .structIntro hitems, _, _, hσ =>
    .structIntro (hasItemsType_substMod hitems hσ)
  | _, _, _, .sealIntro hM hsub hS, _, _, hσ =>
    .sealIntro (hasModType_substMod hM hσ) (subSig_subst hsub hσ)
      (noSelfManSigBelow_subst _ (fun _ _ => Nat.zero_le _) hS)
  | _, _, _, .functorIntro hdom hbody, _, _, hσ =>
    .functorIntro (noSelfManSigBelow_subst _ (fun _ _ => Nat.zero_le _) hdom)
      (hasModType_substMod hbody (pathSubstValid_lift hσ _))
  | _, _, _, .app hF harg hsub, _, σ, hσ => by
    rw [substSig_substSig0]
    have hF' := hasModType_substMod hF hσ
    have harg' := lookupSig_subst hσ _ harg
    have hsub' := subSig_subst hsub hσ
    rw [strengthenSig_subst] at hsub'
    exact .app hF' harg' hsub'
  | _, _, _, .sub hM hsub hS, _, _, hσ =>
    .sub (hasModType_substMod hM hσ) (subSig_subst hsub hσ)
      (noSelfManSigBelow_subst _ (fun _ _ => Nat.zero_le _) hS)

/-- Companion substitution stability for `HasItemsType`. -/
theorem hasItemsType_substMod : ∀ {Γ₁ : ModCtx} {items : ModItems} {specs : SpecList},
    HasItemsType Γ₁ items specs →
    ∀ {Γ₂ : ModCtx} {σ : ModSubst}, PathSubstValid Γ₁ Γ₂ σ →
      HasItemsType Γ₂ (substModItems σ items) (substSpecList (liftModSubst σ) specs)
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .typeDef (τ := τ) hrest, _, σ, hσ => by
    have heq : substCTy (liftModSubst σ) (shiftCTy 1 τ) = shiftCTy 1 (substCTy σ τ) := by
      unfold shiftCTy
      rw [substCTy_comp, substCTy_comp]
      exact substCTy_congr (fun _ => rfl) τ
    simp only [substModItems, substSpecList, heq]
    exact .typeDef (hasItemsType_substMod hrest hσ)
  | _, _, _, .valDef (τ := τ) he hrest, _, σ, hσ => by
    have heq : substCTy (liftModSubst σ) (shiftCTy 1 τ) = shiftCTy 1 (substCTy σ τ) := by
      unfold shiftCTy
      rw [substCTy_comp, substCTy_comp]
      exact substCTy_congr (fun _ => rfl) τ
    simp only [substModItems, substSpecList, heq]
    have he' : HasCoreType _ [] (substCExprMod σ _) (substCTy σ τ) :=
      hasCoreType_substMod he hσ
    exact .valDef he' (hasItemsType_substMod hrest hσ)
  | _, _, _, .modDef (S := S) hM hrest, _, σ, hσ => by
    have heq : substSig (liftModSubst σ) (shiftSig 1 S) = shiftSig 1 (substSig σ S) :=
      (shiftSig1_substSig σ S).symm
    simp only [substModItems, substSpecList, heq]
    exact .modDef (hasModType_substMod hM hσ) (hasItemsType_substMod hrest hσ)
end

/-- Helper: `findModSpec` strictly decreases `sizeOf` of a `SpecList`. -/
theorem findModSpec_sizeOf : ∀ (specs : SpecList) {m : ModName} {S : Sig},
    findModSpec specs m = some S → sizeOf S < sizeOf specs
  | .nil, _, _, hf => by simp [findModSpec] at hf
  | .absType _ rest, _, _, hf => by
    have h := findModSpec_sizeOf rest hf
    simp only [SpecList.absType.sizeOf_spec]
    omega
  | .manType _ _ rest, _, _, hf => by
    have h := findModSpec_sizeOf rest hf
    simp only [SpecList.manType.sizeOf_spec]
    omega
  | .valSpec _ _ rest, _, _, hf => by
    have h := findModSpec_sizeOf rest hf
    simp only [SpecList.valSpec.sizeOf_spec]
    omega
  | .modSpec m' S' rest, m, S, hf => by
    simp only [findModSpec] at hf
    by_cases heq : (m' == m) = true
    · simp [heq] at hf
      subst hf
      simp only [SpecList.modSpec.sizeOf_spec]
      omega
    · simp [heq] at hf
      have h := findModSpec_sizeOf rest hf
      simp only [SpecList.modSpec.sizeOf_spec]
      omega

/-- Helper: if `CTyFreeBelow k τ` and `σ` fixes all variables `≥ k`, then `substCTy σ τ = τ`. -/
theorem substCTy_eq_of_freeBelow {k : Nat} {σ : ModSubst} (hσ : ∀ j, k ≤ j → σ j = .var j) :
    ∀ {τ : CTy}, CTyFreeBelow k τ → substCTy σ τ = τ
  | .unit, _ => rfl
  | .nat, _ => rfl
  | .bool, _ => rfl
  | .arr τ₁ τ₂, ⟨h₁, h₂⟩ => by
    simp [substCTy, substCTy_eq_of_freeBelow hσ h₁, substCTy_eq_of_freeBelow hσ h₂]
  | .prod τ₁ τ₂, ⟨h₁, h₂⟩ => by
    simp [substCTy, substCTy_eq_of_freeBelow hσ h₁, substCTy_eq_of_freeBelow hσ h₂]
  | .proj p t, hp => by
    simp only [substCTy, CTy.proj.injEq, and_true]
    induction p with
    | var j => exact hσ j hp
    | dot p' m ih => simp [substPath, ih hp]

/-- Helper: `shiftPath d₁ (shiftPath d₂ p) = shiftPath (d₂ + d₁) p`. -/
theorem shiftPath_shiftPath (d₁ d₂ : Nat) (p : ModPath) :
    shiftPath d₁ (shiftPath d₂ p) = shiftPath (d₂ + d₁) p := by
  unfold shiftPath
  rw [substPath_comp]
  exact substPath_congr (compModSubst_shift_shift d₁ d₂) p

/-- **Strengthening Compatibility (`subSig_strengthen_of_lookup_aux`):**
If `S₁` matches `lookupSig Γ p` (at telescope extension `Δ ++ Γ`), `S₁` is acyclic, and
`Δ ++ Γ ⊢ S₁ <: S₂`, then strengthening both sides at `shiftPath Δ.length p` preserves subtyping:
`Δ ++ Γ ⊢ (S₁ / p') <: (S₂ / p')`. -/
theorem subSig_strengthen_of_lookup_aux (S₁ : Sig) :
    ∀ {Γ Δ : ModCtx} {p : ModPath} {σ : ModSubst} {S₂ : Sig},
      (∀ j, Δ.length ≤ j → σ j = .var (j - Δ.length)) →
      lookupSig Γ p = some (substSig σ S₁) →
      NoSelfManSigBelow Δ.length S₁ →
      SubSig (Δ ++ Γ) S₁ S₂ →
      SubSig (Δ ++ Γ) (strengthenSig S₁ (shiftPath Δ.length p))
        (strengthenSig S₂ (shiftPath Δ.length p)) := by
  cases S₁ with
  | functorSig A₁ B₁ =>
    intro Γ Δ p σ S₂ _ _ _ hsub
    cases hsub with
    | functorSub hdom hcod =>
      exact .functorSub hdom hcod
  | structSig specs₁ =>
    intro Γ Δ p σ S₂ hσ hl hno hsub
    cases hsub with
    | @structSub _ _ specs₂ habs hman hval hmodEx hmodSub =>
      have hstr₁ : SubSig (Δ ++ Γ)
          (.structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))))
          (.structSig specs₁) :=
        strengthenSig_sub (.structSig specs₁) (Δ ++ Γ) (shiftPath Δ.length p)
      have hctxStr : CtxSub
          (.structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))) :: (Δ ++ Γ))
          (.structSig specs₁ :: (Δ ++ Γ)) :=
        .cons (ctxSub_refl (Δ ++ Γ)) hstr₁
      simp only [strengthenSig]
      apply SubSig.structSub
      · intro t ht
        rw [findTypeSpec_strengthen] at ht
        cases hf₂ : findTypeSpec specs₂ t with
        | none => simp [hf₂] at ht
        | some o₂ => cases o₂ <;> simp [hf₂] at ht
      · intro t τ₂ ht
        rw [findTypeSpec_strengthen] at ht
        cases hf₂ : findTypeSpec specs₂ t with
        | none => simp [hf₂] at ht
        | some o₂ =>
          rw [hf₂] at ht
          cases o₂ with
          | none =>
            simp only [Option.some.injEq] at ht
            subst ht
            obtain ⟨o₁, hf₁⟩ := habs t hf₂
            rw [findTypeSpec_strengthen, hf₁]
            cases o₁ with
            | none => exact ⟨.proj (shiftPath 1 (shiftPath Δ.length p)) t, rfl, .refl _⟩
            | some τ₁ =>
              refine ⟨τ₁, rfl, ?_⟩
              -- Manifest equation from `lookupSig Γ p` equates `p'.t ≡ τ₁`!
              have hfree : CTyFreeBelow (Δ.length + 1) τ₁ := findTypeSpec_noSelfMan specs₁ hno hf₁
              have hm : lookupManifest Γ p t =
                  some (substCTy0 p (substCTy (liftModSubst σ) τ₁)) := by
                unfold lookupManifest
                rw [hl]
                simp only [substSig, findTypeSpec_subst, hf₁, Option.map_some]
              have heq₀ : TyEquiv Γ (.proj p t) (substCTy0 p (substCTy (liftModSubst σ) τ₁)) :=
                .manifest hm
              have hsh := tyEquiv_subst
                (pathSubstValid_shift_append
                  (.structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))) :: Δ) Γ)
                heq₀
              have hpath : substPath (shiftModSubst (Δ.length + 1)) p =
                  shiftPath 1 (shiftPath Δ.length p) := by
                rw [shiftPath_shiftPath]
                rfl
              have hrhs : substCTy (shiftModSubst (Δ.length + 1))
                  (substCTy0 p (substCTy (liftModSubst σ) τ₁)) = τ₁ := by
                unfold substCTy0
                rw [substCTy_comp, substCTy_comp]
                apply substCTy_eq_of_freeBelow (k := Δ.length + 1) _ hfree
                intro j hj
                cases j with
                | zero => omega
                | succ i =>
                  have hi : Δ.length ≤ i := by omega
                  simp only [compModSubst, liftModSubst, hσ i hi, shiftPath, shiftModSubst,
                    substPath, subst0ModSubst, ModPath.var.injEq]
                  omega
              exact .symm (by simpa [substCTy, hpath, hrhs] using hsh)
          | some τ₂₀ =>
            simp only [Option.some.injEq] at ht
            subst ht
            obtain ⟨τ₁, hf₁, heq⟩ := hman t τ₂₀ hf₂
            rw [findTypeSpec_strengthen, hf₁]
            exact ⟨τ₁, rfl, tyEquiv_narrow hctxStr heq⟩
      · intro x τ₂ hx
        rw [findValSpec_strengthen] at hx ⊢
        obtain ⟨τ₁, hf₁, heq⟩ := hval x τ₂ hx
        exact ⟨τ₁, hf₁, tyEquiv_narrow hctxStr heq⟩
      · intro m S₂' hm
        rw [findModSpec_strengthen] at hm ⊢
        cases hf₂ : findModSpec specs₂ m with
        | none => simp [hf₂] at hm
        | some Sm₂ =>
          have his := hmodEx m Sm₂ hf₂
          cases hf₁ : findModSpec specs₁ m with
          | none => simp [hf₁] at his
          | some _ => rfl
      · intro m S₁' S₂' hm h₁
        rw [findModSpec_strengthen] at hm h₁
        cases hf₂ : findModSpec specs₂ m with
        | none => simp [hf₂] at hm
        | some Sm₂ =>
          rw [hf₂] at hm
          simp only [Option.map_some, Option.some.injEq] at hm
          subst hm
          cases hf₁ : findModSpec specs₁ m with
          | none => simp [hf₁] at h₁
          | some Sm₁ =>
            rw [hf₁] at h₁
            simp only [Option.map_some, Option.some.injEq] at h₁
            subst h₁
            have hsubm : SubSig (.structSig specs₁ :: (Δ ++ Γ)) Sm₁ Sm₂ :=
              hmodSub m Sm₁ Sm₂ hf₂ hf₁
            have hsubm' : SubSig
                ((.structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))) :: Δ)
                  ++ Γ) Sm₁ Sm₂ :=
              subSig_narrow hsubm hctxStr
            let σ' := compModSubst (subst0ModSubst p) (liftModSubst σ)
            have hσ' : ∀ j,
                (.structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))) :: Δ).length
                  ≤ j →
                σ' j = .var (j -
                  (.structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))) :: Δ).length) := by
              intro j hj
              cases j with
              | zero => simp at hj
              | succ i =>
                have hi : Δ.length ≤ i := by simp at hj; omega
                simp only [σ', compModSubst, liftModSubst, hσ i hi, shiftPath, shiftModSubst,
                  substPath, subst0ModSubst, List.length_cons, Nat.succ_sub_succ_eq_sub]
            have hl' : lookupSig Γ (.dot p m) = some (substSig σ' Sm₁) := by
              simp only [lookupSig, hl, substSig, findModSpec_subst, hf₁, Option.map_some,
                Option.some.injEq]
              unfold substSig0
              exact substSig_comp (subst0ModSubst p) (liftModSubst σ) Sm₁
            have hSm₁no : NoSelfManSigBelow (Δ.length + 1) Sm₁ :=
              findModSpec_noSelfMan specs₁ hno hf₁
            have _hsz : sizeOf Sm₁ < sizeOf (Sig.structSig specs₁) := by
              have hlt := findModSpec_sizeOf specs₁ hf₁
              simp only [Sig.structSig.sizeOf_spec]
              omega
            have hrec := subSig_strengthen_of_lookup_aux Sm₁
              (Γ := Γ)
              (Δ := .structSig (strengthenSpecs specs₁ (shiftPath 1 (shiftPath Δ.length p))) :: Δ)
              (p := .dot p m) (σ := σ') hσ' hl' hSm₁no hsubm'
            have hpeq : shiftPath (Δ.length + 1) (.dot p m) =
                .dot (shiftPath 1 (shiftPath Δ.length p)) m := by
              change ModPath.dot (shiftPath (Δ.length + 1) p) m =
                ModPath.dot (shiftPath 1 (shiftPath Δ.length p)) m
              rw [shiftPath_shiftPath]
            simpa [List.length_cons, hpeq] using hrec
termination_by sizeOf S₁

/-- **Top-Level Strengthening Compatibility:**
If `lookupSig Γ p = some S₁`, `NoSelfManSig S₁`, and `SubSig Γ S₁ S₂`, then
`SubSig Γ (strengthenSig S₁ p) (strengthenSig S₂ p)`. -/
theorem subSig_strengthen_of_lookup {Γ : ModCtx} {p : ModPath} {S₁ S₂ : Sig}
    (hl : lookupSig Γ p = some S₁) (hno : NoSelfManSig S₁) (hsub : SubSig Γ S₁ S₂) :
    SubSig Γ (strengthenSig S₁ p) (strengthenSig S₂ p) := by
  have hl' : lookupSig Γ p = some (substSig idModSubst S₁) := by
    rw [substSig_id]
    exact hl
  have h := subSig_strengthen_of_lookup_aux S₁ (Γ := Γ) (Δ := []) (p := p) (σ := idModSubst)
    (fun j _ => by simp [idModSubst]) hl' hno hsub
  simpa using h

-- Mutual context narrowing for `HasModType` and `HasItemsType` under well-formed contexts.
mutual
/-- **Context Narrowing for Module Typing:**
If `WfCtx Γ₁`, `WfCtx Γ₂`, `CtxSub Γ₁ Γ₂`, and `HasModType Γ₂ M S`, then `HasModType Γ₁ M S`. -/
theorem hasModType_narrow : ∀ {Γ₂ : ModCtx} {M : ModExpr} {S : Sig},
    HasModType Γ₂ M S →
    ∀ {Γ₁ : ModCtx}, CtxSub Γ₁ Γ₂ → WfCtx Γ₁ → WfCtx Γ₂ → HasModType Γ₁ M S
  | _, _, _, .path (p := p) (S := S₀) hp, Γ₁, hctx, hwf₁, hwf₂ => by
    obtain ⟨S₁, hp₁, hsub₁⟩ := lookupSig_sub_of_ctxSub hctx p hp
    have hno₁ : NoSelfManSig S₁ := lookupSig_noSelfMan hwf₁ p hp₁
    have hno₀ : NoSelfManSig S₀ := lookupSig_noSelfMan hwf₂ p hp
    have hstr : SubSig Γ₁ (strengthenSig S₁ p) (strengthenSig S₀ p) :=
      subSig_strengthen_of_lookup hp₁ hno₁ hsub₁
    exact .sub (.path hp₁) hstr (noSelfManSig_strengthen hno₀ p)
  | _, _, _, .structIntro hitems, _, hctx, hwf₁, hwf₂ =>
    .structIntro (hasItemsType_narrow hitems hctx hwf₁ hwf₂)
  | _, _, _, .sealIntro hM hsub hS, _, hctx, hwf₁, hwf₂ =>
    .sealIntro (hasModType_narrow hM hctx hwf₁ hwf₂) (subSig_narrow hsub hctx) hS
  | _, _, _, .functorIntro hdom hbody, Γ₁, hctx, hwf₁, hwf₂ =>
    have hctx' : CtxSub (_ :: Γ₁) (_ :: _) := .cons hctx (subSig_refl _ Γ₁)
    .functorIntro hdom (hasModType_narrow hbody hctx' ⟨hdom, hwf₁⟩ ⟨hdom, hwf₂⟩)
  | _, _, _, .app (arg := arg) hF harg hsub, Γ₁, hctx, hwf₁, hwf₂ => by
    obtain ⟨S₁, harg₁, hsub₁⟩ := lookupSig_sub_of_ctxSub hctx arg harg
    have hno₁ : NoSelfManSig S₁ := lookupSig_noSelfMan hwf₁ arg harg₁
    have hstr : SubSig Γ₁ (strengthenSig S₁ arg) (strengthenSig _ arg) :=
      subSig_strengthen_of_lookup harg₁ hno₁ hsub₁
    exact .app (hasModType_narrow hF hctx hwf₁ hwf₂) harg₁
      (subSig_trans hstr (subSig_narrow hsub hctx))
  | _, _, _, .sub hM hsub hS, _, hctx, hwf₁, hwf₂ =>
    .sub (hasModType_narrow hM hctx hwf₁ hwf₂) (subSig_narrow hsub hctx) hS

/-- Companion context narrowing theorem for `HasItemsType`. -/
theorem hasItemsType_narrow : ∀ {Γ₂ : ModCtx} {items : ModItems} {specs : SpecList},
    HasItemsType Γ₂ items specs →
    ∀ {Γ₁ : ModCtx}, CtxSub Γ₁ Γ₂ → WfCtx Γ₁ → WfCtx Γ₂ → HasItemsType Γ₁ items specs
  | _, _, _, .nil, _, _, _, _ => .nil
  | _, _, _, .typeDef hrest, _, hctx, hwf₁, hwf₂ =>
    .typeDef (hasItemsType_narrow hrest hctx hwf₁ hwf₂)
  | _, _, _, .valDef he hrest, _, hctx, hwf₁, hwf₂ =>
    .valDef (hasCoreType_narrow he hctx) (hasItemsType_narrow hrest hctx hwf₁ hwf₂)
  | _, _, _, .modDef hM hrest, _, hctx, hwf₁, hwf₂ =>
    .modDef (hasModType_narrow hM hctx hwf₁ hwf₂)
      (hasItemsType_narrow hrest hctx hwf₁ hwf₂)
end

/-- **Context Narrowing for Linking Programs:**
If `WfCtx Γ₁`, `WfCtx Γ₂`, `CtxSub Γ₁ Γ₂`, and `HasProgType Γ₂ P τ`, then `HasProgType Γ₁ P τ`. -/
theorem hasProgType_narrow {Γ₁ Γ₂ : ModCtx} {P : Prog} {τ : CTy}
    (ht : HasProgType Γ₂ P τ) (hctx : CtxSub Γ₁ Γ₂) (hwf₁ : WfCtx Γ₁) (hwf₂ : WfCtx Γ₂) :
    HasProgType Γ₁ P τ := by
  induction ht generalizing Γ₁ with
  | expr he => exact .expr (hasCoreType_narrow he hctx)
  | @letMod Γ M S body τ hM hbody ih =>
    have hM' := hasModType_narrow hM hctx hwf₁ hwf₂
    have hnoS : NoSelfManSig S := hasModType_noSelfMan hM hwf₂
    have hctx' : CtxSub (S :: Γ₁) (S :: Γ) := .cons hctx (subSig_refl S Γ₁)
    exact .letMod hM' (ih hctx' ⟨hnoS, hwf₁⟩ ⟨hnoS, hwf₂⟩)

/-! ### Inversion Lemmas & Concrete-Signature Extraction -/

/-- Inversion for `HasCoreType` on `.natLit`. -/
theorem hasCoreType_natLit_inv {Γ : ModCtx} {Δ : CoreCtx} {n : Nat} {τ : CTy}
    (ht : HasCoreType Γ Δ (.natLit n) τ) : TyEquiv Γ .nat τ := by
  generalize he : CExpr.natLit n = e at ht
  induction ht with
  | natLit _ => exact .refl .nat
  | conv _ heq ih => exact .trans (ih he) heq
  | _ => cases he

/-- Inversion for `HasCoreType` on `.boolLit`. -/
theorem hasCoreType_boolLit_inv {Γ : ModCtx} {Δ : CoreCtx} {b : Bool} {τ : CTy}
    (ht : HasCoreType Γ Δ (.boolLit b) τ) : TyEquiv Γ .bool τ := by
  generalize he : CExpr.boolLit b = e at ht
  induction ht with
  | boolLit _ => exact .refl .bool
  | conv _ heq ih => exact .trans (ih he) heq
  | _ => cases he

/-- Inversion for `HasCoreType` on `.unitLit`. -/
theorem hasCoreType_unitLit_inv {Γ : ModCtx} {Δ : CoreCtx} {τ : CTy}
    (ht : HasCoreType Γ Δ .unitLit τ) : TyEquiv Γ .unit τ := by
  generalize he : CExpr.unitLit = e at ht
  induction ht with
  | unitLit => exact .refl .unit
  | conv _ heq ih => exact .trans (ih he) heq
  | _ => cases he

/-- Inversion for `HasCoreType` on `.pair`. -/
theorem hasCoreType_pair_inv {Γ : ModCtx} {Δ : CoreCtx} {e₁ e₂ : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.pair e₁ e₂) τ) :
    ∃ τ₁ τ₂, HasCoreType Γ Δ e₁ τ₁ ∧ HasCoreType Γ Δ e₂ τ₂ ∧ TyEquiv Γ (.prod τ₁ τ₂) τ := by
  generalize he : CExpr.pair e₁ e₂ = e at ht
  induction ht with
  | pair h₁ h₂ =>
    cases he
    exact ⟨_, _, h₁, h₂, .refl _⟩
  | conv _ heq ih =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq'⟩ := ih he
    exact ⟨τ₁, τ₂, h₁, h₂, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.lam`. -/
theorem hasCoreType_lam_inv {Γ : ModCtx} {Δ : CoreCtx} {τ₁ : CTy} {body : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.lam τ₁ body) τ) :
    ∃ τ₂, HasCoreType Γ (τ₁ :: Δ) body τ₂ ∧ TyEquiv Γ (.arr τ₁ τ₂) τ := by
  generalize he : CExpr.lam τ₁ body = e at ht
  induction ht with
  | lam hb =>
    cases he
    exact ⟨_, hb, .refl _⟩
  | conv _ heq ih =>
    obtain ⟨τ₂, hb, heq'⟩ := ih he
    exact ⟨τ₂, hb, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.modVal`. -/
theorem hasCoreType_modVal_inv {Γ : ModCtx} {Δ : CoreCtx} {p : ModPath} {x : ValName} {τ : CTy}
    (ht : HasCoreType Γ Δ (.modVal p x) τ) :
    ∃ τ₀, lookupVal Γ p x = some τ₀ ∧ TyEquiv Γ τ₀ τ := by
  generalize he : CExpr.modVal p x = e at ht
  induction ht with
  | modVal hv =>
    cases he
    exact ⟨_, hv, .refl _⟩
  | conv _ heq ih =>
    obtain ⟨τ₀, hv, heq'⟩ := ih he
    exact ⟨τ₀, hv, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.succ`. -/
theorem hasCoreType_succ_inv {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.succ e) τ) : HasCoreType Γ Δ e .nat ∧ TyEquiv Γ .nat τ := by
  generalize he : CExpr.succ e = e' at ht
  induction ht with
  | succ h => cases he; exact ⟨h, .refl .nat⟩
  | conv _ heq ih =>
    obtain ⟨h, heq'⟩ := ih he
    exact ⟨h, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.pred`. -/
theorem hasCoreType_pred_inv {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.pred e) τ) : HasCoreType Γ Δ e .nat ∧ TyEquiv Γ .nat τ := by
  generalize he : CExpr.pred e = e' at ht
  induction ht with
  | pred h => cases he; exact ⟨h, .refl .nat⟩
  | conv _ heq ih =>
    obtain ⟨h, heq'⟩ := ih he
    exact ⟨h, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.add`. -/
theorem hasCoreType_add_inv {Γ : ModCtx} {Δ : CoreCtx} {e₁ e₂ : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.add e₁ e₂) τ) :
    HasCoreType Γ Δ e₁ .nat ∧ HasCoreType Γ Δ e₂ .nat ∧ TyEquiv Γ .nat τ := by
  generalize he : CExpr.add e₁ e₂ = e' at ht
  induction ht with
  | add h₁ h₂ => cases he; exact ⟨h₁, h₂, .refl .nat⟩
  | conv _ heq ih =>
    obtain ⟨h₁, h₂, heq'⟩ := ih he
    exact ⟨h₁, h₂, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.isZero`. -/
theorem hasCoreType_isZero_inv {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.isZero e) τ) : HasCoreType Γ Δ e .nat ∧ TyEquiv Γ .bool τ := by
  generalize he : CExpr.isZero e = e' at ht
  induction ht with
  | isZero h => cases he; exact ⟨h, .refl .bool⟩
  | conv _ heq ih =>
    obtain ⟨h, heq'⟩ := ih he
    exact ⟨h, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.ifE`. -/
theorem hasCoreType_ifE_inv {Γ : ModCtx} {Δ : CoreCtx} {c t f : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.ifE c t f) τ) :
    HasCoreType Γ Δ c .bool ∧ HasCoreType Γ Δ t τ ∧ HasCoreType Γ Δ f τ := by
  generalize he : CExpr.ifE c t f = e' at ht
  induction ht with
  | ifE hc ht' hf => cases he; exact ⟨hc, ht', hf⟩
  | conv _ heq ih =>
    obtain ⟨hc, ht', hf⟩ := ih he
    exact ⟨hc, .conv ht' heq, .conv hf heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.fst`. -/
theorem hasCoreType_fst_inv {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.fst e) τ) :
    ∃ τ₁ τ₂, HasCoreType Γ Δ e (.prod τ₁ τ₂) ∧ TyEquiv Γ τ₁ τ := by
  generalize he : CExpr.fst e = e' at ht
  induction ht with
  | fst h => cases he; exact ⟨_, _, h, .refl _⟩
  | conv _ heq ih =>
    obtain ⟨τ₁, τ₂, h, heq'⟩ := ih he
    exact ⟨τ₁, τ₂, h, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.snd`. -/
theorem hasCoreType_snd_inv {Γ : ModCtx} {Δ : CoreCtx} {e : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.snd e) τ) :
    ∃ τ₁ τ₂, HasCoreType Γ Δ e (.prod τ₁ τ₂) ∧ TyEquiv Γ τ₂ τ := by
  generalize he : CExpr.snd e = e' at ht
  induction ht with
  | snd h => cases he; exact ⟨_, _, h, .refl _⟩
  | conv _ heq ih =>
    obtain ⟨τ₁, τ₂, h, heq'⟩ := ih he
    exact ⟨τ₁, τ₂, h, .trans heq' heq⟩
  | _ => cases he

/-- Inversion for `HasCoreType` on `.app`. -/
theorem hasCoreType_app_inv {Γ : ModCtx} {Δ : CoreCtx} {e₁ e₂ : CExpr} {τ : CTy}
    (ht : HasCoreType Γ Δ (.app e₁ e₂) τ) :
    ∃ τ₁ τ₂, HasCoreType Γ Δ e₁ (.arr τ₁ τ₂) ∧ HasCoreType Γ Δ e₂ τ₁ ∧ TyEquiv Γ τ₂ τ := by
  generalize he : CExpr.app e₁ e₂ = e' at ht
  induction ht with
  | app h₁ h₂ => cases he; exact ⟨_, _, h₁, h₂, .refl _⟩
  | conv _ heq ih =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq'⟩ := ih he
    exact ⟨τ₁, τ₂, h₁, h₂, .trans heq' heq⟩
  | _ => cases he

/-- Helper eliminator for non-mutual proofs over `HasModType` (ignoring `HasItemsType`). -/
theorem hasModType_ind (P : ModCtx → ModExpr → Sig → Prop)
    (hpath : ∀ {Γ p S}, lookupSig Γ p = some S → P Γ (.path p) (strengthenSig S p))
    (hstruct : ∀ {Γ items specs}, HasItemsType Γ items specs → P Γ (.structE items) (.structSig specs))
    (hseal : ∀ {Γ M S' S}, HasModType Γ M S' → SubSig Γ S' S → NoSelfManSig S →
      P Γ M S' → P Γ (.seal M S) S)
    (hfun : ∀ {Γ dom cod body}, NoSelfManSig dom → HasModType (dom :: Γ) body cod →
      P (dom :: Γ) body cod → P Γ (.functorE dom body) (.functorSig dom cod))
    (happ : ∀ {Γ F arg dom cod S_arg}, HasModType Γ F (.functorSig dom cod) →
      lookupSig Γ arg = some S_arg → SubSig Γ (strengthenSig S_arg arg) dom →
      P Γ F (.functorSig dom cod) → P Γ (.app F arg) (substSig0 arg cod))
    (hsub : ∀ {Γ M S₁ S₂}, HasModType Γ M S₁ → SubSig Γ S₁ S₂ → NoSelfManSig S₂ →
      P Γ M S₁ → P Γ M S₂)
    {Γ : ModCtx} {M : ModExpr} {S : Sig} (ht : HasModType Γ M S) : P Γ M S :=
  @HasModType.rec (fun Γ M S _ => P Γ M S) (fun _ _ _ _ => True)
    (fun hp => hpath hp)
    (fun hitems _ => hstruct hitems)
    (fun hM hs hno ih => hseal hM hs hno ih)
    (fun hdom hbody ih => hfun hdom hbody ih)
    (fun hF harg hs ih => happ hF harg hs ih)
    (fun hM hs hno ih => hsub hM hs hno ih)
    trivial
    (fun _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    Γ M S ht

/-- Inversion for `HasModType` on `.path p`. -/
theorem hasModType_path_inv {Γ : ModCtx} {p : ModPath} {S : Sig}
    (ht : HasModType Γ (.path p) S) :
    ∃ S₀, lookupSig Γ p = some S₀ ∧ SubSig Γ (strengthenSig S₀ p) S :=
  hasModType_ind
    (fun Γ M S => ∀ {p}, M = .path p →
      ∃ S₀, lookupSig Γ p = some S₀ ∧ SubSig Γ (strengthenSig S₀ p) S)
    (fun hp _ hM => by cases hM; exact ⟨_, hp, subSig_refl _ _⟩)
    (fun _ _ hM => by cases hM)
    (fun _ _ _ _ _ hM => by cases hM)
    (fun _ _ _ _ hM => by cases hM)
    (fun _ _ _ _ _ hM => by cases hM)
    (fun _ hsub _ ih _ hM =>
      let ⟨S₀, hp, hsub'⟩ := ih hM
      ⟨S₀, hp, subSig_trans hsub' hsub⟩)
    ht rfl

/-- Inversion for `HasModType` on `.structE items`. -/
theorem hasModType_struct_inv {Γ : ModCtx} {items : ModItems} {S : Sig}
    (ht : HasModType Γ (.structE items) S) :
    ∃ specs, HasItemsType Γ items specs ∧ SubSig Γ (.structSig specs) S :=
  hasModType_ind
    (fun Γ M S => ∀ {items}, M = .structE items →
      ∃ specs, HasItemsType Γ items specs ∧ SubSig Γ (.structSig specs) S)
    (fun _ _ hM => by cases hM)
    (fun hitems _ hM => by cases hM; exact ⟨_, hitems, subSig_refl _ _⟩)
    (fun _ _ _ _ _ hM => by cases hM)
    (fun _ _ _ _ hM => by cases hM)
    (fun _ _ _ _ _ hM => by cases hM)
    (fun _ hsub _ ih _ hM =>
      let ⟨specs, hitems, hsub'⟩ := ih hM
      ⟨specs, hitems, subSig_trans hsub' hsub⟩)
    ht rfl

/-- Inversion for `HasModType` on `.seal M S₀`. -/
theorem hasModType_seal_inv {Γ : ModCtx} {M : ModExpr} {S₀ S : Sig}
    (ht : HasModType Γ (.seal M S₀) S) :
    ∃ S', HasModType Γ M S' ∧ SubSig Γ S' S₀ ∧ SubSig Γ S₀ S ∧ NoSelfManSig S₀ :=
  hasModType_ind
    (fun Γ M' S => ∀ {M S₀}, M' = .seal M S₀ →
      ∃ S', HasModType Γ M S' ∧ SubSig Γ S' S₀ ∧ SubSig Γ S₀ S ∧ NoSelfManSig S₀)
    (fun _ _ _ hM => by cases hM)
    (fun _ _ _ hM => by cases hM)
    (fun hM' hs hno _ _ _ hM => by cases hM; exact ⟨_, hM', hs, subSig_refl _ _, hno⟩)
    (fun _ _ _ _ _ hM => by cases hM)
    (fun _ _ _ _ _ _ hM => by cases hM)
    (fun _ hsub _ ih _ _ hM =>
      let ⟨S', hM', hs₁, hs₂, hno⟩ := ih hM
      ⟨S', hM', hs₁, subSig_trans hs₂ hsub, hno⟩)
    ht rfl

/-- Inversion for `HasModType` on `.functorE dom body`. -/
theorem hasModType_functor_inv {Γ : ModCtx} {dom : Sig} {body : ModExpr} {S : Sig}
    (ht : HasModType Γ (.functorE dom body) S) :
    ∃ cod, NoSelfManSig dom ∧ HasModType (dom :: Γ) body cod ∧
      SubSig Γ (.functorSig dom cod) S :=
  hasModType_ind
    (fun Γ M' S => ∀ {dom body}, M' = .functorE dom body →
      ∃ cod, NoSelfManSig dom ∧ HasModType (dom :: Γ) body cod ∧
        SubSig Γ (.functorSig dom cod) S)
    (fun _ _ _ hM => by cases hM)
    (fun _ _ _ hM => by cases hM)
    (fun _ _ _ _ _ _ hM => by cases hM)
    (fun hdom hbody _ _ _ hM => by cases hM; exact ⟨_, hdom, hbody, subSig_refl _ _⟩)
    (fun _ _ _ _ _ _ hM => by cases hM)
    (fun _ hsub _ ih _ _ hM =>
      let ⟨cod, hdom, hbody, hs⟩ := ih hM
      ⟨cod, hdom, hbody, subSig_trans hs hsub⟩)
    ht rfl

/-- Inversion for `HasModType` on `.app F arg`. -/
theorem hasModType_app_inv {Γ : ModCtx} {F : ModExpr} {arg : ModPath} {S : Sig}
    (ht : HasModType Γ (.app F arg) S) :
    ∃ dom cod S_arg, HasModType Γ F (.functorSig dom cod) ∧
      lookupSig Γ arg = some S_arg ∧
      SubSig Γ (strengthenSig S_arg arg) dom ∧
      SubSig Γ (substSig0 arg cod) S :=
  hasModType_ind
    (fun Γ M' S => ∀ {F arg}, M' = .app F arg →
      ∃ dom cod S_arg, HasModType Γ F (.functorSig dom cod) ∧
        lookupSig Γ arg = some S_arg ∧
        SubSig Γ (strengthenSig S_arg arg) dom ∧
        SubSig Γ (substSig0 arg cod) S)
    (fun _ _ _ hM => by cases hM)
    (fun _ _ _ hM => by cases hM)
    (fun _ _ _ _ _ _ hM => by cases hM)
    (fun _ _ _ _ _ hM => by cases hM)
    (fun hF harg hs _ _ _ hM => by cases hM; exact ⟨_, _, _, hF, harg, hs, subSig_refl _ _⟩)
    (fun _ hsub _ ih _ _ hM =>
      let ⟨dom, cod, S_arg, hF, harg, hs₁, hs₂⟩ := ih hM
      ⟨dom, cod, S_arg, hF, harg, hs₁, subSig_trans hs₂ hsub⟩)
    ht rfl

/-! ## Section 2: Operational Semantics and Flagship Theorem 1 (Progress, Preservation & Soundness) -/

/-- Closed call-by-value core runtime values. -/
inductive IsCoreVal : CExpr → Prop where
  | unitLit : IsCoreVal .unitLit
  | natLit (n : Nat) : IsCoreVal (.natLit n)
  | boolLit (b : Bool) : IsCoreVal (.boolLit b)
  | pair {v₁ v₂ : CExpr} : IsCoreVal v₁ → IsCoreVal v₂ → IsCoreVal (.pair v₁ v₂)
  | lam (τ : CTy) (body : CExpr) : IsCoreVal (.lam τ body)

/-- Decidable check for core runtime values. -/
def isCoreValBool : CExpr → Bool
  | .unitLit => true
  | .natLit _ => true
  | .boolLit _ => true
  | .pair v₁ v₂ => isCoreValBool v₁ && isCoreValBool v₂
  | .lam _ _ => true
  | _ => false

/-- Soundness and completeness of `isCoreValBool` against `IsCoreVal`. -/
theorem isCoreValBool_eq_true_iff (e : CExpr) : isCoreValBool e = true ↔ IsCoreVal e := by
  induction e with
  | unitLit => exact ⟨fun _ => .unitLit, fun _ => rfl⟩
  | natLit n => exact ⟨fun _ => .natLit n, fun _ => rfl⟩
  | boolLit b => exact ⟨fun _ => .boolLit b, fun _ => rfl⟩
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [isCoreValBool, Bool.and_eq_true]
    exact ⟨fun ⟨h₁, h₂⟩ => .pair (ih₁.mp h₁) (ih₂.mp h₂),
           fun h => by cases h with | pair h₁ h₂ => exact ⟨ih₁.mpr h₁, ih₂.mpr h₂⟩⟩
  | lam τ body _ => exact ⟨fun _ => .lam τ body, fun _ => rfl⟩
  | _ => exact ⟨fun h => by simp [isCoreValBool] at h, fun h => by cases h⟩

/-- Module-path substitution preserves `IsCoreVal`. -/
theorem isCoreVal_substMod (σ : ModSubst) {e : CExpr} (hv : IsCoreVal e) :
    IsCoreVal (substCExprMod σ e) := by
  induction hv with
  | unitLit => exact .unitLit
  | natLit n => exact .natLit n
  | boolLit b => exact .boolLit b
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | lam τ body => exact .lam (substCTy σ τ) (substCExprMod σ body)

mutual
/-- Runtime module values: fully evaluated structures and functor closures. -/
inductive IsModVal : ModExpr → Prop where
  | structE {items : ModItems} : IsItemsVal items → IsModVal (.structE items)
  | functorE (dom : Sig) (body : ModExpr) : IsModVal (.functorE dom body)

/-- Fully evaluated structure item lists. -/
inductive IsItemsVal : ModItems → Prop where
  | nil : IsItemsVal .nil
  | typeDef (t : TyName) (τ : CTy) {rest : ModItems} :
      IsItemsVal rest → IsItemsVal (.typeDef t τ rest)
  | valDef (x : ValName) {v : CExpr} {rest : ModItems} :
      IsCoreVal v → IsItemsVal rest → IsItemsVal (.valDef x v rest)
  | modDef (m : ModName) {mv : ModExpr} {rest : ModItems} :
      IsModVal mv → IsItemsVal rest → IsItemsVal (.modDef m mv rest)
end

-- Module-path substitution preserves `IsModVal` and `IsItemsVal`.
mutual
/-- Parallel module-path substitution preserves `IsModVal`. -/
theorem isModVal_substMod (σ : ModSubst) : ∀ {M : ModExpr}, IsModVal M → IsModVal (substModExpr σ M)
  | .structE _, .structE h => .structE (isItemsVal_substMod σ h)
  | .functorE _ _, .functorE _ _ => .functorE _ _

/-- Companion lemma for `IsItemsVal`. -/
theorem isItemsVal_substMod (σ : ModSubst) :
    ∀ {items : ModItems}, IsItemsVal items → IsItemsVal (substModItems σ items)
  | .nil, .nil => .nil
  | .typeDef _ _ _, .typeDef _ _ h => .typeDef _ _ (isItemsVal_substMod σ h)
  | .valDef _ _ _, .valDef _ hv h => .valDef _ (isCoreVal_substMod σ hv) (isItemsVal_substMod σ h)
  | .modDef _ _ _, .modDef _ hM h => .modDef _ (isModVal_substMod σ hM) (isItemsVal_substMod σ h)
end

/-- Pointwise structural subtyping on `SpecList` with matching names and shifted submodule
subtyping in ambient context `Γ` (shadowing-safe). -/
inductive SpecsPointwiseSub (Γ : ModCtx) : SpecList → SpecList → Prop where
  | nil : SpecsPointwiseSub Γ .nil .nil
  | manType (t : TyName) (τ : CTy) {r₁ r₂ : SpecList} :
      SpecsPointwiseSub Γ r₁ r₂ → SpecsPointwiseSub Γ (.manType t τ r₁) (.manType t τ r₂)
  | valSpec (x : ValName) (τ : CTy) {r₁ r₂ : SpecList} :
      SpecsPointwiseSub Γ r₁ r₂ → SpecsPointwiseSub Γ (.valSpec x τ r₁) (.valSpec x τ r₂)
  | modSpec (m : ModName) {S₁ S₂ : Sig} {r₁ r₂ : SpecList} :
      SubSig Γ S₁ S₂ → SpecsPointwiseSub Γ r₁ r₂ →
      SpecsPointwiseSub Γ (.modSpec m (shiftSig 1 S₁) r₁) (.modSpec m (shiftSig 1 S₂) r₂)

/-- `SpecsPointwiseSub` preserves `findTypeSpec` identically. -/
theorem specsPointwiseSub_findType {Γ : ModCtx} {s₁ s₂ : SpecList}
    (h : SpecsPointwiseSub Γ s₁ s₂) (t : TyName) : findTypeSpec s₁ t = findTypeSpec s₂ t := by
  induction h with
  | nil => rfl
  | manType t' τ _ ih =>
    simp only [findTypeSpec]
    by_cases heq : (t' == t) = true <;> simp [heq, ih]
  | valSpec _ _ _ ih => exact ih
  | modSpec _ _ _ ih => exact ih

/-- `SpecsPointwiseSub` preserves `findValSpec` identically. -/
theorem specsPointwiseSub_findVal {Γ : ModCtx} {s₁ s₂ : SpecList}
    (h : SpecsPointwiseSub Γ s₁ s₂) (x : ValName) : findValSpec s₁ x = findValSpec s₂ x := by
  induction h with
  | nil => rfl
  | manType _ _ _ ih => exact ih
  | valSpec x' τ _ ih =>
    simp only [findValSpec]
    by_cases heq : (x' == x) = true <;> simp [heq, ih]
  | modSpec _ _ _ ih => exact ih

/-- `SpecsPointwiseSub` preserves `findModSpec` with ambient-shifted `SubSig`. -/
theorem specsPointwiseSub_findMod {Γ : ModCtx} {s₁ s₂ : SpecList}
    (h : SpecsPointwiseSub Γ s₁ s₂) (m : ModName) {Sm₂ : Sig} (hf₂ : findModSpec s₂ m = some Sm₂) :
    ∃ Sm₁, findModSpec s₁ m = some Sm₁ ∧ ∀ T : Sig, SubSig (T :: Γ) Sm₁ Sm₂ := by
  induction h with
  | nil => simp [findModSpec] at hf₂
  | manType _ _ _ ih => exact ih hf₂
  | valSpec _ _ _ ih => exact ih hf₂
  | modSpec m' hsub _ ih =>
    simp only [findModSpec] at hf₂ ⊢
    by_cases heq : (m' == m) = true
    · simp [heq] at hf₂
      subst hf₂
      exact ⟨_, by simp [heq], fun T => subSig_shift1 T hsub⟩
    · simp [heq] at hf₂ ⊢
      exact ih hf₂

/-- Pointwise `SpecsPointwiseSub Γ s₁ s₂` implies `SubSig Γ (.structSig s₁) (.structSig s₂)`. -/
theorem specsPointwiseSub_subSig {Γ : ModCtx} {s₁ s₂ : SpecList}
    (h : SpecsPointwiseSub Γ s₁ s₂) : SubSig Γ (.structSig s₁) (.structSig s₂) := by
  apply SubSig.structSub
  · intro t ht
    rw [specsPointwiseSub_findType h]
    exact ⟨none, ht⟩
  · intro t τ₂ ht
    rw [specsPointwiseSub_findType h]
    exact ⟨τ₂, ht, .refl τ₂⟩
  · intro x τ₂ hx
    rw [specsPointwiseSub_findVal h]
    exact ⟨τ₂, hx, .refl τ₂⟩
  · intro m Sm₂ hm
    obtain ⟨Sm₁, hm₁, _⟩ := specsPointwiseSub_findMod h m hm
    simp [hm₁]
  · intro m Sm₁ Sm₂ hm h₁
    obtain ⟨Sm₁', hm₁', hsub⟩ := specsPointwiseSub_findMod h m hm
    rw [hm₁'] at h₁
    cases h₁
    exact hsub (.structSig s₁)

-- Mutual exact runtime typing for evaluated module values and structure items.
mutual
/-- Exact concrete runtime typing for evaluated module values (without outer subsumption):
every structure value records its exact `HasExactItemsType` specification list, and every functor
value records its exact `functorSig dom cod`. -/
inductive HasExactValType : ModCtx → ModExpr → Sig → Prop where
  | structE {Γ : ModCtx} {items : ModItems} {specs : SpecList} :
      HasExactItemsType Γ items specs →
      HasExactValType Γ (.structE items) (.structSig specs)
  | functorE {Γ : ModCtx} {dom cod : Sig} {body : ModExpr} :
      NoSelfManSig dom →
      HasModType (dom :: Γ) body cod →
      HasExactValType Γ (.functorE dom body) (.functorSig dom cod)

/-- Companion exact runtime typing for evaluated structure items. -/
inductive HasExactItemsType : ModCtx → ModItems → SpecList → Prop where
  | nil {Γ : ModCtx} : HasExactItemsType Γ .nil .nil
  | typeDef {Γ : ModCtx} {t : TyName} {τ : CTy} {rest : ModItems} {specs : SpecList} :
      HasExactItemsType Γ rest specs →
      HasExactItemsType Γ (.typeDef t τ rest) (.manType t (shiftCTy 1 τ) specs)
  | valDef {Γ : ModCtx} {x : ValName} {v : CExpr} {τ : CTy}
      {rest : ModItems} {specs : SpecList} :
      IsCoreVal v →
      HasCoreType Γ [] v τ →
      HasExactItemsType Γ rest specs →
      HasExactItemsType Γ (.valDef x v rest) (.valSpec x (shiftCTy 1 τ) specs)
  | modDef {Γ : ModCtx} {m : ModName} {mv : ModExpr} {S : Sig}
      {rest : ModItems} {specs : SpecList} :
      HasExactValType Γ mv S →
      HasExactItemsType Γ rest specs →
      HasExactItemsType Γ (.modDef m mv rest) (.modSpec m (shiftSig 1 S) specs)
end

-- Exact runtime typing implies value, concreteness, and regular module typing.
mutual
/-- Every `HasExactValType Γ mv S` implies `IsModVal mv`, `IsConcreteSig S`, and `HasModType Γ mv S`. -/
theorem hasExactValType_sound : ∀ {Γ : ModCtx} {mv : ModExpr} {S : Sig},
    HasExactValType Γ mv S → IsModVal mv ∧ IsConcreteSig S ∧ HasModType Γ mv S
  | _, _, _, .structE h =>
    let ⟨hv, hc, ht⟩ := hasExactItemsType_sound h
    ⟨.structE hv, hc, .structIntro ht⟩
  | _, _, _, .functorE hdom hbody =>
    ⟨.functorE _ _, trivial, .functorIntro hdom hbody⟩

/-- Companion soundness lemma for `HasExactItemsType`. -/
theorem hasExactItemsType_sound : ∀ {Γ : ModCtx} {items : ModItems} {specs : SpecList},
    HasExactItemsType Γ items specs →
    IsItemsVal items ∧ IsConcreteSpecs specs ∧ HasItemsType Γ items specs
  | _, _, _, .nil => ⟨.nil, trivial, .nil⟩
  | _, _, _, .typeDef h =>
    let ⟨hv, hc, ht⟩ := hasExactItemsType_sound h
    ⟨.typeDef _ _ hv, hc, .typeDef ht⟩
  | _, _, _, .valDef hv' he h =>
    let ⟨hv, hc, ht⟩ := hasExactItemsType_sound h
    ⟨.valDef _ hv' hv, hc, .valDef he ht⟩
  | _, _, _, .modDef hm h =>
    let ⟨hvm, hcm, htm⟩ := hasExactValType_sound hm
    let ⟨hv, hc, ht⟩ := hasExactItemsType_sound h
    ⟨.modDef _ hvm hv, ⟨isConcreteSig_subst (shiftModSubst 1) _ hcm, hc⟩, .modDef htm ht⟩
end

-- Exact runtime typing is stable under exact-valid parallel module-path substitution.
mutual
/-- Parallel module-path substitution preserves `HasExactValType`. -/
theorem hasExactValType_substMod : ∀ {Γ₁ : ModCtx} {mv : ModExpr} {S : Sig},
    HasExactValType Γ₁ mv S →
    ∀ {Γ₂ : ModCtx} {σ : ModSubst}, PathSubstValid Γ₁ Γ₂ σ →
      HasExactValType Γ₂ (substModExpr σ mv) (substSig σ S)
  | _, _, _, .structE h, _, _, hσ => .structE (hasExactItemsType_substMod h hσ)
  | _, _, _, .functorE hdom hbody, _, _, hσ =>
    .functorE (noSelfManSigBelow_subst _ (fun _ _ => Nat.zero_le _) hdom)
      (hasModType_substMod hbody (pathSubstValid_lift hσ _))

/-- Companion substitution stability for `HasExactItemsType`. -/
theorem hasExactItemsType_substMod : ∀ {Γ₁ : ModCtx} {items : ModItems} {specs : SpecList},
    HasExactItemsType Γ₁ items specs →
    ∀ {Γ₂ : ModCtx} {σ : ModSubst}, PathSubstValid Γ₁ Γ₂ σ →
      HasExactItemsType Γ₂ (substModItems σ items) (substSpecList (liftModSubst σ) specs)
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, _, .typeDef (τ := τ) h, _, σ, hσ => by
    have heq : substCTy (liftModSubst σ) (shiftCTy 1 τ) = shiftCTy 1 (substCTy σ τ) := by
      unfold shiftCTy
      rw [substCTy_comp, substCTy_comp]
      exact substCTy_congr (fun _ => rfl) τ
    simp only [substModItems, substSpecList, heq]
    exact .typeDef (hasExactItemsType_substMod h hσ)
  | _, _, _, .valDef (τ := τ) hv he h, _, σ, hσ => by
    have heq : substCTy (liftModSubst σ) (shiftCTy 1 τ) = shiftCTy 1 (substCTy σ τ) := by
      unfold shiftCTy
      rw [substCTy_comp, substCTy_comp]
      exact substCTy_congr (fun _ => rfl) τ
    simp only [substModItems, substSpecList, heq]
    exact .valDef (isCoreVal_substMod σ hv) (hasCoreType_substMod he hσ)
      (hasExactItemsType_substMod h hσ)
  | _, _, _, .modDef (S := S) hm h, _, σ, hσ => by
    have heq : substSig (liftModSubst σ) (shiftSig 1 S) = shiftSig 1 (substSig σ S) :=
      (shiftSig1_substSig σ S).symm
    simp only [substModItems, substSpecList, heq]
    exact .modDef (hasExactValType_substMod hm hσ) (hasExactItemsType_substMod h hσ)
end

-- Mutual concrete/exact signature extraction for `IsModVal` and `IsItemsVal`.
mutual
/-- **Exact Concrete Signature Extraction:** Every well-typed module value `mv` (`IsModVal mv`)
admits an exact concrete signature `S_conc` with `HasExactValType Γ mv S_conc` and
`SubSig Γ S_conc S`. -/
theorem modVal_exact_sig : ∀ {mv : ModExpr}, IsModVal mv →
    ∀ {Γ : ModCtx} {S : Sig}, HasModType Γ mv S →
      ∃ S_conc, HasExactValType Γ mv S_conc ∧ SubSig Γ S_conc S
  | .structE items, .structE hitems, _, _, ht => by
    obtain ⟨specs, hty, hsub⟩ := hasModType_struct_inv ht
    obtain ⟨specs_c, hty_c, hpw⟩ := itemsVal_exact_sig hitems hty
    exact ⟨.structSig specs_c, .structE hty_c,
      subSig_trans (specsPointwiseSub_subSig hpw) hsub⟩
  | .functorE dom body, .functorE _ _, _, _, ht => by
    obtain ⟨cod, hdom, hbody, hsub⟩ := hasModType_functor_inv ht
    exact ⟨.functorSig dom cod, .functorE hdom hbody, hsub⟩

/-- Companion exact-signature extraction for evaluated `ModItems`. -/
theorem itemsVal_exact_sig : ∀ {items : ModItems}, IsItemsVal items →
    ∀ {Γ : ModCtx} {specs : SpecList}, HasItemsType Γ items specs →
      ∃ specs_c, HasExactItemsType Γ items specs_c ∧ SpecsPointwiseSub Γ specs_c specs
  | .nil, .nil, _, _, ht => by
    cases ht with
    | nil => exact ⟨.nil, .nil, .nil⟩
  | .typeDef t τ rest, .typeDef _ _ hrest, _, _, ht => by
    cases ht with
    | typeDef htrest =>
      obtain ⟨specs_c, hty_c, hpw⟩ := itemsVal_exact_sig hrest htrest
      exact ⟨.manType t (shiftCTy 1 τ) specs_c, .typeDef hty_c, .manType t _ hpw⟩
  | .valDef x v rest, .valDef _ hv' hrest, _, _, ht => by
    cases ht with
    | valDef he htrest =>
      obtain ⟨specs_c, hty_c, hpw⟩ := itemsVal_exact_sig hrest htrest
      exact ⟨.valSpec x (shiftCTy 1 _) specs_c, .valDef hv' he hty_c, .valSpec x _ hpw⟩
  | .modDef m mv rest, .modDef _ hmv hrest, _, _, ht => by
    cases ht with
    | modDef hM htrest =>
      obtain ⟨S_mc, hty_m, hsub_m⟩ := modVal_exact_sig hmv hM
      obtain ⟨specs_c, hty_c, hpw⟩ := itemsVal_exact_sig hrest htrest
      exact ⟨.modSpec m (shiftSig 1 S_mc) specs_c, .modDef hty_m hty_c, .modSpec m hsub_m hpw⟩
end

/-! ### Runtime Module Environments & Small-Step Operational Semantics -/

/-- Runtime module environment mapping each bound module index to an evaluated `ModVal`. -/
abbrev ModEnv := List ModExpr

/-- Look up a value component `x` inside a structure item list `ModItems`. -/
def findValItem : ModItems → ValName → Option CExpr
  | .nil, _ => none
  | .typeDef _ _ rest, x => findValItem rest x
  | .valDef x' e rest, x => if x' == x then some e else findValItem rest x
  | .modDef _ _ rest, x => findValItem rest x

/-- Look up a submodule component `m` inside a structure item list `ModItems`. -/
def findModItem : ModItems → ModName → Option ModExpr
  | .nil, _ => none
  | .typeDef _ _ rest, m => findModItem rest m
  | .valDef _ _ rest, m => findModItem rest m
  | .modDef m' M rest, m => if m' == m then some M else findModItem rest m

/-- Resolve a module path `p` in runtime environment `E`, lifting de Bruijn module indices into
the ambient scope of `E`. -/
def lookupModVal (E : ModEnv) : ModPath → Option ModExpr
  | .var k => (E[k]?).map (shiftModExpr (k + 1))
  | .dot p m =>
    match lookupModVal E p with
    | some (.structE items) => findModItem items m
    | _ => none

/-- Resolve a core value projection `p.x` in runtime environment `E`. -/
def lookupCoreVal (E : ModEnv) (p : ModPath) (x : ValName) : Option CExpr :=
  match lookupModVal E p with
  | some (.structE items) => findValItem items x
  | _ => none

/-- Well-typed concrete runtime module environment `EnvWellTyped Γ E`: every bound module value
`mv` in `E` satisfies exact concrete typing `HasExactValType Γ' mv S` in the preceding runtime
context. -/
inductive EnvWellTyped : ModCtx → ModEnv → Prop where
  | nil : EnvWellTyped [] []
  | cons {Γ : ModCtx} {E : ModEnv} {S : Sig} {mv : ModExpr} :
      EnvWellTyped Γ E →
      HasExactValType Γ mv S →
      EnvWellTyped (S :: Γ) (mv :: E)

/-- Every well-typed runtime environment has a well-formed acyclic context `WfCtx Γ`. -/
theorem envWellTyped_wfCtx {Γ : ModCtx} {E : ModEnv} (he : EnvWellTyped Γ E) : WfCtx Γ := by
  induction he with
  | nil => trivial
  | cons _ hex ih => exact ⟨hasModType_noSelfMan (hasExactValType_sound hex).2.2 ih, ih⟩

/-- Every well-typed runtime environment has a concrete context `ConcreteCtx Γ`. -/
theorem envWellTyped_concreteCtx {Γ : ModCtx} {E : ModEnv} (he : EnvWellTyped Γ E) :
    ConcreteCtx Γ := by
  induction he with
  | nil => trivial
  | cons _ hex ih => exact ⟨(hasExactValType_sound hex).2.1, ih⟩

/-- Looking up a value field in exact-typed structure items yields a well-typed core value. -/
theorem findValItem_of_exact : ∀ {Γ : ModCtx} {items : ModItems} {specs : SpecList},
    HasExactItemsType Γ items specs →
    ∀ (p : ModPath) {x : ValName} {τ : CTy}, findValSpec specs x = some τ →
      ∃ v, findValItem items x = some v ∧ IsCoreVal v ∧ HasCoreType Γ [] v (substCTy0 p τ)
  | _, _, _, .nil, _, _, _, hf => by simp [findValSpec] at hf
  | _, _, _, .typeDef hrest, p, _, _, hf => findValItem_of_exact hrest p hf
  | _, _, _, .valDef (x := x') (v := v') hv' he hrest, p, x, _, hf => by
    simp only [findValSpec] at hf
    by_cases heq : (x' == x) = true
    · simp [heq] at hf
      subst hf
      exact ⟨v', by simp [findValItem, heq], hv', by simpa [substCTy0_shiftCTy1] using he⟩
    · simp [heq] at hf
      simpa [findValItem, heq] using findValItem_of_exact hrest p hf
  | _, _, _, .modDef _ hrest, p, _, _, hf => findValItem_of_exact hrest p hf

/-- Looking up a submodule in exact-typed structure items yields an exact-typed module value. -/
theorem findModItem_of_exact : ∀ {Γ : ModCtx} {items : ModItems} {specs : SpecList},
    HasExactItemsType Γ items specs →
    ∀ (p : ModPath) {m : ModName} {S : Sig}, findModSpec specs m = some S →
      ∃ mv, findModItem items m = some mv ∧ HasExactValType Γ mv (substSig0 p S)
  | _, _, _, .nil, _, _, _, hf => by simp [findModSpec] at hf
  | _, _, _, .typeDef hrest, p, _, _, hf => findModItem_of_exact hrest p hf
  | _, _, _, .valDef _ _ hrest, p, _, _, hf => findModItem_of_exact hrest p hf
  | _, _, _, .modDef (m := m') (mv := mv') hm hrest, p, m, _, hf => by
    simp only [findModSpec] at hf
    by_cases heq : (m' == m) = true
    · simp [heq] at hf
      subst hf
      exact ⟨mv', by simp [findModItem, heq], by simpa [substSig0_shiftSig1] using hm⟩
    · simp [heq] at hf
      simpa [findModItem, heq] using findModItem_of_exact hrest p hf

/-- Looking up a module variable in a well-typed runtime environment yields an exact-typed `ModVal`. -/
theorem envWellTyped_lookupModVal_var {Γ : ModCtx} {E : ModEnv} (he : EnvWellTyped Γ E) :
    ∀ k S, lookupSig Γ (.var k) = some S →
      ∃ mv, lookupModVal E (.var k) = some mv ∧ HasExactValType Γ mv S := by
  induction he with
  | nil =>
    intro k S h
    simp [lookupSig] at h
  | @cons Γ' E' T mv' he' hex' ih =>
    intro k S h
    cases k with
    | zero =>
      simp only [lookupSig, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨shiftModExpr 1 mv', rfl, hasExactValType_substMod hex' (pathSubstValid_shift1 Γ' T)⟩
    | succ j =>
      simp only [lookupSig, List.getElem?_cons_succ, Option.map_eq_some_iff] at h
      rcases h with ⟨Sj, hget, rfl⟩
      obtain ⟨mvj, hl, hexj⟩ := ih j (shiftSig (j + 1) Sj) (by simp [lookupSig, hget])
      simp only [lookupModVal, Option.map_eq_some_iff] at hl
      rcases hl with ⟨mv₀, hEget, rfl⟩
      refine ⟨shiftModExpr 1 (shiftModExpr (j + 1) mv₀), ?_, ?_⟩
      · simp only [lookupModVal, List.getElem?_cons_succ, hEget, Option.map_some, Option.some.injEq]
        exact (shiftModExpr_shiftModExpr 1 (j + 1) mv₀).symm
      · have hsh := hasExactValType_substMod hexj (pathSubstValid_shift1 Γ' T)
        have hseq : shiftSig 1 (shiftSig (j + 1) Sj) = shiftSig (j + 1 + 1) Sj :=
          shiftSig_shiftSig 1 (j + 1) Sj
        change HasExactValType (T :: Γ') (shiftModExpr 1 (shiftModExpr (j + 1) mv₀))
          (shiftSig (j + 1 + 1) Sj)
        rw [← hseq]
        exact hsh

/-- Looking up any path `p` in a well-typed runtime environment yields an exact-typed `ModVal`. -/
theorem envWellTyped_lookupModVal {Γ : ModCtx} {E : ModEnv} (he : EnvWellTyped Γ E) (p : ModPath) :
    ∀ {S : Sig}, lookupSig Γ p = some S →
      ∃ mv, lookupModVal E p = some mv ∧ HasExactValType Γ mv S := by
  induction p with
  | var k => exact fun h => envWellTyped_lookupModVal_var he k _ h
  | dot p' m ih =>
    intro S h
    simp only [lookupSig] at h
    cases hp' : lookupSig Γ p' with
    | none => simp [hp'] at h
    | some Sp =>
      rw [hp'] at h
      cases Sp with
      | functorSig _ _ => simp at h
      | structSig specs =>
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨Sm, hfind, rfl⟩
        obtain ⟨mv', hlmv', hex'⟩ := ih hp'
        cases hex' with
        | structE hitems =>
          obtain ⟨mv_m, hfm, hex_m⟩ := findModItem_of_exact hitems p' hfind
          exact ⟨mv_m, by simp [lookupModVal, hlmv', hfm], hex_m⟩

/-- Looking up a core value projection `p.x` in a well-typed runtime environment yields a
well-typed core value. -/
theorem envWellTyped_lookupCoreVal {Γ : ModCtx} {E : ModEnv} (he : EnvWellTyped Γ E)
    {p : ModPath} {x : ValName} {τ : CTy} (hv : lookupVal Γ p x = some τ) :
    ∃ v, lookupCoreVal E p x = some v ∧ IsCoreVal v ∧ HasCoreType Γ [] v τ := by
  unfold lookupVal at hv
  cases hp : lookupSig Γ p with
  | none => simp [hp] at hv
  | some Sp =>
    rw [hp] at hv
    cases Sp with
    | functorSig _ _ => simp at hv
    | structSig specs =>
      dsimp only at hv
      cases hf : findValSpec specs x with
      | none => simp [hf] at hv
      | some τ₀ =>
        rw [hf] at hv
        simp only [Option.some.injEq] at hv
        subst hv
        obtain ⟨mv, hlmv, hex⟩ := envWellTyped_lookupModVal he p hp
        cases hex with
        | structE hitems =>
          obtain ⟨v, hfv, hvval, hvt⟩ := findValItem_of_exact hitems p hf
          exact ⟨v, by simp [lookupCoreVal, hlmv, hfv], hvval, hvt⟩

/-- Small-step call-by-value operational semantics for core expressions `CoreStep E e e'`. -/
inductive CoreStep (E : ModEnv) : CExpr → CExpr → Prop where
  | modVal {p : ModPath} {x : ValName} {v : CExpr} :
      lookupCoreVal E p x = some v → CoreStep E (.modVal p x) v
  | succStep {e e' : CExpr} : CoreStep E e e' → CoreStep E (.succ e) (.succ e')
  | succNat (n : Nat) : CoreStep E (.succ (.natLit n)) (.natLit (n + 1))
  | predStep {e e' : CExpr} : CoreStep E e e' → CoreStep E (.pred e) (.pred e')
  | predNat (n : Nat) : CoreStep E (.pred (.natLit n)) (.natLit (n - 1))
  | addLeft {e₁ e₁' e₂ : CExpr} : CoreStep E e₁ e₁' → CoreStep E (.add e₁ e₂) (.add e₁' e₂)
  | addRight {v₁ e₂ e₂' : CExpr} :
      IsCoreVal v₁ → CoreStep E e₂ e₂' → CoreStep E (.add v₁ e₂) (.add v₁ e₂')
  | addNat (m n : Nat) : CoreStep E (.add (.natLit m) (.natLit n)) (.natLit (m + n))
  | isZeroStep {e e' : CExpr} : CoreStep E e e' → CoreStep E (.isZero e) (.isZero e')
  | isZeroNat (n : Nat) : CoreStep E (.isZero (.natLit n)) (.boolLit (n == 0))
  | ifStep {c c' t f : CExpr} : CoreStep E c c' → CoreStep E (.ifE c t f) (.ifE c' t f)
  | ifTrue (t f : CExpr) : CoreStep E (.ifE (.boolLit true) t f) t
  | ifFalse (t f : CExpr) : CoreStep E (.ifE (.boolLit false) t f) f
  | pairLeft {e₁ e₁' e₂ : CExpr} : CoreStep E e₁ e₁' → CoreStep E (.pair e₁ e₂) (.pair e₁' e₂)
  | pairRight {v₁ e₂ e₂' : CExpr} :
      IsCoreVal v₁ → CoreStep E e₂ e₂' → CoreStep E (.pair v₁ e₂) (.pair v₁ e₂')
  | fstStep {e e' : CExpr} : CoreStep E e e' → CoreStep E (.fst e) (.fst e')
  | fstPair {v₁ v₂ : CExpr} : IsCoreVal v₁ → IsCoreVal v₂ → CoreStep E (.fst (.pair v₁ v₂)) v₁
  | sndStep {e e' : CExpr} : CoreStep E e e' → CoreStep E (.snd e) (.snd e')
  | sndPair {v₁ v₂ : CExpr} : IsCoreVal v₁ → IsCoreVal v₂ → CoreStep E (.snd (.pair v₁ v₂)) v₂
  | appLeft {e₁ e₁' e₂ : CExpr} : CoreStep E e₁ e₁' → CoreStep E (.app e₁ e₂) (.app e₁' e₂)
  | appRight {v₁ e₂ e₂' : CExpr} :
      IsCoreVal v₁ → CoreStep E e₂ e₂' → CoreStep E (.app v₁ e₂) (.app v₁ e₂')
  | appBeta {τ : CTy} {body v : CExpr} :
      IsCoreVal v → CoreStep E (.app (.lam τ body) v) (substCore0 v body)

mutual
/-- Small-step operational semantics for ML module expressions `ModStep E M M'`. -/
inductive ModStep (E : ModEnv) : ModExpr → ModExpr → Prop where
  | pathLookup {p : ModPath} {mv : ModExpr} :
      lookupModVal E p = some mv → ModStep E (.path p) mv
  | structStep {items items' : ModItems} :
      ItemsStep E items items' → ModStep E (.structE items) (.structE items')
  | sealStep {M M' : ModExpr} {S : Sig} :
      ModStep E M M' → ModStep E (.seal M S) (.seal M' S)
  | sealErase {mv : ModExpr} {S : Sig} :
      IsModVal mv → ModStep E (.seal mv S) mv
  | appFun {F F' : ModExpr} {arg : ModPath} :
      ModStep E F F' → ModStep E (.app F arg) (.app F' arg)
  | appBeta {dom : Sig} {body : ModExpr} {arg : ModPath} :
      ModStep E (.app (.functorE dom body) arg) (substModExpr0 arg body)

/-- Small-step evaluation of structure items `ItemsStep E items items'`. -/
inductive ItemsStep (E : ModEnv) : ModItems → ModItems → Prop where
  | typeRest {t : TyName} {τ : CTy} {rest rest' : ModItems} :
      ItemsStep E rest rest' → ItemsStep E (.typeDef t τ rest) (.typeDef t τ rest')
  | valHead {x : ValName} {e e' : CExpr} {rest : ModItems} :
      CoreStep E e e' → ItemsStep E (.valDef x e rest) (.valDef x e' rest)
  | valRest {x : ValName} {v : CExpr} {rest rest' : ModItems} :
      IsCoreVal v → ItemsStep E rest rest' → ItemsStep E (.valDef x v rest) (.valDef x v rest')
  | modHead {m : ModName} {M M' : ModExpr} {rest : ModItems} :
      ModStep E M M' → ItemsStep E (.modDef m M rest) (.modDef m M' rest)
  | modRest {m : ModName} {mv : ModExpr} {rest rest' : ModItems} :
      IsModVal mv → ItemsStep E rest rest' → ItemsStep E (.modDef m mv rest) (.modDef m mv rest')
end

/-- Small-step operational semantics for top-level linking programs `ProgStep`. -/
inductive ProgStep : ModEnv × Prog → ModEnv × Prog → Prop where
  | exprStep {E : ModEnv} {e e' : CExpr} :
      CoreStep E e e' → ProgStep (E, .expr e) (E, .expr e')
  | letModStep {E : ModEnv} {M M' : ModExpr} {body : Prog} :
      ModStep E M M' → ProgStep (E, .letMod M body) (E, .letMod M' body)
  | letModBind {E : ModEnv} {mv : ModExpr} {body : Prog} :
      IsModVal mv → ProgStep (E, .letMod mv body) (mv :: E, body)

/-- Reflexive-transitive closure of `CoreStep`. -/
inductive CoreStepStar (E : ModEnv) : CExpr → CExpr → Prop where
  | refl (e : CExpr) : CoreStepStar E e e
  | step {e₁ e₂ e₃ : CExpr} : CoreStep E e₁ e₂ → CoreStepStar E e₂ e₃ → CoreStepStar E e₁ e₃

/-- Transitivity of `CoreStepStar`. -/
theorem coreStepStar_trans {E : ModEnv} {e₁ e₂ e₃ : CExpr}
    (h₁ : CoreStepStar E e₁ e₂) (h₂ : CoreStepStar E e₂ e₃) : CoreStepStar E e₁ e₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Reflexive-transitive closure of `ProgStep`. -/
inductive ProgStepStar : ModEnv × Prog → ModEnv × Prog → Prop where
  | refl (c : ModEnv × Prog) : ProgStepStar c c
  | step {c₁ c₂ c₃ : ModEnv × Prog} :
      ProgStep c₁ c₂ → ProgStepStar c₂ c₃ → ProgStepStar c₁ c₃

/-- Transitivity of `ProgStepStar`. -/
theorem progStepStar_trans {c₁ c₂ c₃ : ModEnv × Prog}
    (h₁ : ProgStepStar c₁ c₂) (h₂ : ProgStepStar c₂ c₃) : ProgStepStar c₁ c₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-- Lifting a `CoreStepStar` trace into `ProgStepStar` on `.expr`. -/
theorem progStepStar_of_coreStepStar {E : ModEnv} {e₁ e₂ : CExpr}
    (h : CoreStepStar E e₁ e₂) : ProgStepStar (E, .expr e₁) (E, .expr e₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.exprStep hs) ih

/-- Predicate characterizing a finished program value (an evaluated core value). -/
def IsProgVal (P : Prog) : Prop :=
  ∃ v, P = .expr v ∧ IsCoreVal v

/-- Predicate characterizing a stuck program state (neither a value nor able to step). -/
def IsProgStuck (E : ModEnv) (P : Prog) : Prop :=
  ¬ IsProgVal P ∧ ¬ ∃ E' P', ProgStep (E, P) (E', P')

/-! ### Canonical Forms & Flagship Theorem 1 (Module and Core Type Soundness) -/

/-- Canonical form for core `Nat` values under a well-formed acyclic context. -/
theorem canonical_nat {Γ : ModCtx} (hwf : WfCtx Γ) {v : CExpr}
    (hv : IsCoreVal v) (ht : HasCoreType Γ [] v .nat) : ∃ n, v = .natLit n := by
  cases hv with
  | natLit n => exact ⟨n, rfl⟩
  | unitLit =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_unitLit_inv ht)
    simp at h
  | boolLit _ =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_boolLit_inv ht)
    simp at h
  | pair _ _ =>
    obtain ⟨_, _, _, _, heq⟩ := hasCoreType_pair_inv ht
    have h := tyEquiv_normCTy_eq hwf heq
    simp at h
  | lam _ _ =>
    obtain ⟨_, _, heq⟩ := hasCoreType_lam_inv ht
    have h := tyEquiv_normCTy_eq hwf heq
    simp at h

/-- Canonical form for core `Bool` values under a well-formed acyclic context. -/
theorem canonical_bool {Γ : ModCtx} (hwf : WfCtx Γ) {v : CExpr}
    (hv : IsCoreVal v) (ht : HasCoreType Γ [] v .bool) : ∃ b, v = .boolLit b := by
  cases hv with
  | boolLit b => exact ⟨b, rfl⟩
  | unitLit =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_unitLit_inv ht)
    simp at h
  | natLit _ =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_natLit_inv ht)
    simp at h
  | pair _ _ =>
    obtain ⟨_, _, _, _, heq⟩ := hasCoreType_pair_inv ht
    have h := tyEquiv_normCTy_eq hwf heq
    simp at h
  | lam _ _ =>
    obtain ⟨_, _, heq⟩ := hasCoreType_lam_inv ht
    have h := tyEquiv_normCTy_eq hwf heq
    simp at h

/-- Canonical form for core product values under a well-formed acyclic context. -/
theorem canonical_prod {Γ : ModCtx} (hwf : WfCtx Γ) {v : CExpr} {τ₁ τ₂ : CTy}
    (hv : IsCoreVal v) (ht : HasCoreType Γ [] v (.prod τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ IsCoreVal v₁ ∧ IsCoreVal v₂ := by
  cases hv with
  | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | unitLit =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_unitLit_inv ht)
    simp at h
  | natLit _ =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_natLit_inv ht)
    simp at h
  | boolLit _ =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_boolLit_inv ht)
    simp at h
  | lam _ _ =>
    obtain ⟨_, _, heq⟩ := hasCoreType_lam_inv ht
    have h := tyEquiv_normCTy_eq hwf heq
    simp at h

/-- Canonical form for core arrow values under a well-formed acyclic context. -/
theorem canonical_arr {Γ : ModCtx} (hwf : WfCtx Γ) {v : CExpr} {τ₁ τ₂ : CTy}
    (hv : IsCoreVal v) (ht : HasCoreType Γ [] v (.arr τ₁ τ₂)) :
    ∃ τ body, v = .lam τ body := by
  cases hv with
  | lam τ body => exact ⟨τ, body, rfl⟩
  | unitLit =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_unitLit_inv ht)
    simp at h
  | natLit _ =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_natLit_inv ht)
    simp at h
  | boolLit _ =>
    have h := tyEquiv_normCTy_eq hwf (hasCoreType_boolLit_inv ht)
    simp at h
  | pair _ _ =>
    obtain ⟨_, _, _, _, heq⟩ := hasCoreType_pair_inv ht
    have h := tyEquiv_normCTy_eq hwf heq
    simp at h

/-- **Core Progress:** Every closed well-typed core expression under a well-typed runtime module
environment is either a value or takes a `CoreStep`. -/
theorem leroy94_core_progress {Γ : ModCtx} {E : ModEnv} {e : CExpr} {τ : CTy}
    (he : EnvWellTyped Γ E) (ht : HasCoreType Γ [] e τ) :
    IsCoreVal e ∨ ∃ e', CoreStep E e e' := by
  have hwf := envWellTyped_wfCtx he
  generalize hΔ : ([] : CoreCtx) = Δ at ht
  induction ht with
  | var hi => subst hΔ; simp at hi
  | modVal hv =>
    obtain ⟨v, hfv, _, _⟩ := envWellTyped_lookupCoreVal he hv
    exact Or.inr ⟨v, .modVal hfv⟩
  | unitLit => exact Or.inl .unitLit
  | natLit n => exact Or.inl (.natLit n)
  | boolLit b => exact Or.inl (.boolLit b)
  | succ h ih =>
    rcases ih hΔ with hv | ⟨e', hs⟩
    · subst hΔ
      obtain ⟨n, rfl⟩ := canonical_nat hwf hv h
      exact Or.inr ⟨.natLit (n + 1), .succNat n⟩
    · exact Or.inr ⟨.succ e', .succStep hs⟩
  | pred h ih =>
    rcases ih hΔ with hv | ⟨e', hs⟩
    · subst hΔ
      obtain ⟨n, rfl⟩ := canonical_nat hwf hv h
      exact Or.inr ⟨.natLit (n - 1), .predNat n⟩
    · exact Or.inr ⟨.pred e', .predStep hs⟩
  | add h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ hΔ with hv₁ | ⟨e₁', hs₁⟩
    · rcases ih₂ hΔ with hv₂ | ⟨e₂', hs₂⟩
      · subst hΔ
        obtain ⟨m, rfl⟩ := canonical_nat hwf hv₁ h₁
        obtain ⟨n, rfl⟩ := canonical_nat hwf hv₂ h₂
        exact Or.inr ⟨.natLit (m + n), .addNat m n⟩
      · exact Or.inr ⟨_, .addRight hv₁ hs₂⟩
    · exact Or.inr ⟨_, .addLeft hs₁⟩
  | isZero h ih =>
    rcases ih hΔ with hv | ⟨e', hs⟩
    · subst hΔ
      obtain ⟨n, rfl⟩ := canonical_nat hwf hv h
      exact Or.inr ⟨.boolLit (n == 0), .isZeroNat n⟩
    · exact Or.inr ⟨.isZero e', .isZeroStep hs⟩
  | ifE hc _ _ ihc _ _ =>
    rcases ihc hΔ with hvc | ⟨c', hsc⟩
    · subst hΔ
      obtain ⟨b, rfl⟩ := canonical_bool hwf hvc hc
      cases b with
      | true => exact Or.inr ⟨_, .ifTrue _ _⟩
      | false => exact Or.inr ⟨_, .ifFalse _ _⟩
    · exact Or.inr ⟨_, .ifStep hsc⟩
  | pair _ _ ih₁ ih₂ =>
    rcases ih₁ hΔ with hv₁ | ⟨e₁', hs₁⟩
    · rcases ih₂ hΔ with hv₂ | ⟨e₂', hs₂⟩
      · exact Or.inl (.pair hv₁ hv₂)
      · exact Or.inr ⟨_, .pairRight hv₁ hs₂⟩
    · exact Or.inr ⟨_, .pairLeft hs₁⟩
  | fst h ih =>
    rcases ih hΔ with hv | ⟨e', hs⟩
    · subst hΔ
      obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := canonical_prod hwf hv h
      exact Or.inr ⟨v₁, .fstPair h₁ h₂⟩
    · exact Or.inr ⟨_, .fstStep hs⟩
  | snd h ih =>
    rcases ih hΔ with hv | ⟨e', hs⟩
    · subst hΔ
      obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := canonical_prod hwf hv h
      exact Or.inr ⟨v₂, .sndPair h₁ h₂⟩
    · exact Or.inr ⟨_, .sndStep hs⟩
  | lam _ _ => exact Or.inl (.lam _ _)
  | app h₁ _ ih₁ ih₂ =>
    rcases ih₁ hΔ with hv₁ | ⟨e₁', hs₁⟩
    · rcases ih₂ hΔ with hv₂ | ⟨e₂', hs₂⟩
      · subst hΔ
        obtain ⟨τ, body, rfl⟩ := canonical_arr hwf hv₁ h₁
        exact Or.inr ⟨_, .appBeta hv₂⟩
      · exact Or.inr ⟨_, .appRight hv₁ hs₂⟩
    · exact Or.inr ⟨_, .appLeft hs₁⟩
  | conv _ _ ih => exact ih hΔ

/-- **Core Subject Reduction / Preservation:** Every `CoreStep` preserves core typing under a
well-typed runtime module environment. -/
theorem leroy94_core_preservation {Γ : ModCtx} {E : ModEnv} {e e' : CExpr} {τ : CTy}
    (he : EnvWellTyped Γ E) (ht : HasCoreType Γ [] e τ) (hs : CoreStep E e e') :
    HasCoreType Γ [] e' τ := by
  have hwf := envWellTyped_wfCtx he
  induction hs generalizing τ with
  | modVal hfv =>
    obtain ⟨τ₀, hv₀, heq⟩ := hasCoreType_modVal_inv ht
    obtain ⟨v', hfv', _, hvt⟩ := envWellTyped_lookupCoreVal he hv₀
    rw [hfv'] at hfv
    cases hfv
    exact .conv hvt heq
  | succStep _ ih =>
    obtain ⟨h, heq⟩ := hasCoreType_succ_inv ht
    exact .conv (.succ (ih h)) heq
  | succNat n =>
    obtain ⟨_, heq⟩ := hasCoreType_succ_inv ht
    exact .conv (.natLit (n + 1)) heq
  | predStep _ ih =>
    obtain ⟨h, heq⟩ := hasCoreType_pred_inv ht
    exact .conv (.pred (ih h)) heq
  | predNat n =>
    obtain ⟨_, heq⟩ := hasCoreType_pred_inv ht
    exact .conv (.natLit (n - 1)) heq
  | addLeft _ ih =>
    obtain ⟨h₁, h₂, heq⟩ := hasCoreType_add_inv ht
    exact .conv (.add (ih h₁) h₂) heq
  | addRight _ _ ih =>
    obtain ⟨h₁, h₂, heq⟩ := hasCoreType_add_inv ht
    exact .conv (.add h₁ (ih h₂)) heq
  | addNat m n =>
    obtain ⟨_, _, heq⟩ := hasCoreType_add_inv ht
    exact .conv (.natLit (m + n)) heq
  | isZeroStep _ ih =>
    obtain ⟨h, heq⟩ := hasCoreType_isZero_inv ht
    exact .conv (.isZero (ih h)) heq
  | isZeroNat n =>
    obtain ⟨_, heq⟩ := hasCoreType_isZero_inv ht
    exact .conv (.boolLit (n == 0)) heq
  | ifStep _ ih =>
    obtain ⟨hc, ht', hf⟩ := hasCoreType_ifE_inv ht
    exact .ifE (ih hc) ht' hf
  | ifTrue _ _ => exact (hasCoreType_ifE_inv ht).2.1
  | ifFalse _ _ => exact (hasCoreType_ifE_inv ht).2.2
  | pairLeft _ ih =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq⟩ := hasCoreType_pair_inv ht
    exact .conv (.pair (ih h₁) h₂) heq
  | pairRight _ _ ih =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq⟩ := hasCoreType_pair_inv ht
    exact .conv (.pair h₁ (ih h₂)) heq
  | fstStep _ ih =>
    obtain ⟨τ₁, τ₂, h, heq⟩ := hasCoreType_fst_inv ht
    exact .conv (.fst (ih h)) heq
  | fstPair _ _ =>
    obtain ⟨τ₁, τ₂, hp, heq⟩ := hasCoreType_fst_inv ht
    obtain ⟨σ₁, σ₂, h₁, _, hpeq⟩ := hasCoreType_pair_inv hp
    have ⟨heq₁, _⟩ := tyEquiv_prod_inj hwf hpeq
    exact .conv h₁ (.trans heq₁ heq)
  | sndStep _ ih =>
    obtain ⟨τ₁, τ₂, h, heq⟩ := hasCoreType_snd_inv ht
    exact .conv (.snd (ih h)) heq
  | sndPair _ _ =>
    obtain ⟨τ₁, τ₂, hp, heq⟩ := hasCoreType_snd_inv ht
    obtain ⟨σ₁, σ₂, _, h₂, hpeq⟩ := hasCoreType_pair_inv hp
    have ⟨_, heq₂⟩ := tyEquiv_prod_inj hwf hpeq
    exact .conv h₂ (.trans heq₂ heq)
  | appLeft _ ih =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq⟩ := hasCoreType_app_inv ht
    exact .conv (.app (ih h₁) h₂) heq
  | appRight _ _ ih =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq⟩ := hasCoreType_app_inv ht
    exact .conv (.app h₁ (ih h₂)) heq
  | appBeta _ =>
    obtain ⟨τ₁, τ₂, h₁, h₂, heq⟩ := hasCoreType_app_inv ht
    obtain ⟨σ₂, hbody, haeq⟩ := hasCoreType_lam_inv h₁
    have ⟨hdom, hcod⟩ := tyEquiv_arr_inj hwf haeq
    have hv' : HasCoreType Γ [] _ _ := .conv h₂ (.symm hdom)
    exact .conv (hasCoreType_substCore0 hbody hv') (.trans hcod heq)

-- Mutual Progress for ML Module Expressions and Structure Items.
mutual
/-- **Module Progress:** Every well-typed module expression under a well-typed runtime environment
is either a module value (`IsModVal M`) or takes a `ModStep`. -/
theorem leroy94_mod_progress : ∀ {Γ : ModCtx} {M : ModExpr} {S : Sig},
    HasModType Γ M S → ∀ {E : ModEnv}, EnvWellTyped Γ E →
      IsModVal M ∨ ∃ M', ModStep E M M'
  | _, _, _, .path hp, _, he =>
    let ⟨mv, hlmv, _⟩ := envWellTyped_lookupModVal he _ hp
    Or.inr ⟨mv, .pathLookup hlmv⟩
  | _, _, _, .structIntro hitems, _, he =>
    match leroy94_items_progress hitems he with
    | Or.inl hv => Or.inl (.structE hv)
    | Or.inr ⟨items', hs⟩ => Or.inr ⟨.structE items', .structStep hs⟩
  | _, _, _, .sealIntro hM _ _, _, he =>
    match leroy94_mod_progress hM he with
    | Or.inl hv => Or.inr ⟨_, .sealErase hv⟩
    | Or.inr ⟨M', hs⟩ => Or.inr ⟨.seal M' _, .sealStep hs⟩
  | _, _, _, .functorIntro _ _, _, _ => Or.inl (.functorE _ _)
  | _, _, _, .app hF _ _, _, he =>
    match leroy94_mod_progress hF he with
    | Or.inl hv => by
      cases hv with
      | functorE _ _ => exact Or.inr ⟨_, .appBeta⟩
      | structE _ =>
        obtain ⟨_, _, hsub⟩ := hasModType_struct_inv hF
        cases hsub
    | Or.inr ⟨F', hs⟩ => Or.inr ⟨.app F' _, .appFun hs⟩
  | _, _, _, .sub hM _ _, _, he => leroy94_mod_progress hM he

/-- Companion Progress theorem for structure items `ModItems`. -/
theorem leroy94_items_progress : ∀ {Γ : ModCtx} {items : ModItems} {specs : SpecList},
    HasItemsType Γ items specs → ∀ {E : ModEnv}, EnvWellTyped Γ E →
      IsItemsVal items ∨ ∃ items', ItemsStep E items items'
  | _, _, _, .nil, _, _ => Or.inl .nil
  | _, _, _, .typeDef hrest, _, he =>
    match leroy94_items_progress hrest he with
    | Or.inl hv => Or.inl (.typeDef _ _ hv)
    | Or.inr ⟨rest', hs⟩ => Or.inr ⟨.typeDef _ _ rest', .typeRest hs⟩
  | _, _, _, .valDef hcore hrest, _, he =>
    match leroy94_core_progress he hcore with
    | Or.inl hv =>
      match leroy94_items_progress hrest he with
      | Or.inl hvr => Or.inl (.valDef _ hv hvr)
      | Or.inr ⟨rest', hs⟩ => Or.inr ⟨.valDef _ _ rest', .valRest hv hs⟩
    | Or.inr ⟨e', hs⟩ => Or.inr ⟨.valDef _ e' _, .valHead hs⟩
  | _, _, _, .modDef hM hrest, _, he =>
    match leroy94_mod_progress hM he with
    | Or.inl hv =>
      match leroy94_items_progress hrest he with
      | Or.inl hvr => Or.inl (.modDef _ hv hvr)
      | Or.inr ⟨rest', hs⟩ => Or.inr ⟨.modDef _ _ rest', .modRest hv hs⟩
    | Or.inr ⟨M', hs⟩ => Or.inr ⟨.modDef _ M' _, .modHead hs⟩
end

-- Mutual Preservation for ML Module Expressions and Structure Items.
mutual
/-- **Module Subject Reduction / Preservation:** Every `ModStep` preserves module typing under a
well-typed concrete runtime environment. -/
theorem leroy94_mod_preservation : ∀ {E : ModEnv} {M M' : ModExpr},
    ModStep E M M' → ∀ {Γ : ModCtx} {S : Sig}, EnvWellTyped Γ E → HasModType Γ M S →
      HasModType Γ M' S
  | _, _, _, .pathLookup (p := p) hlmv, Γ, S, he, ht => by
    obtain ⟨S₀, hp, hsub⟩ := hasModType_path_inv ht
    obtain ⟨mv', hlmv', hex⟩ := envWellTyped_lookupModVal he p hp
    rw [hlmv'] at hlmv
    cases hlmv
    have hconc : IsConcreteSig S₀ := lookupSig_concrete (envWellTyped_concreteCtx he) p hp
    rw [strengthenSig_of_concrete S₀ p hconc] at hsub
    exact .sub (hasExactValType_sound hex).2.2 hsub (hasModType_noSelfMan ht (envWellTyped_wfCtx he))
  | _, _, _, .structStep hs, Γ, S, he, ht => by
    obtain ⟨specs, hitems, hsub⟩ := hasModType_struct_inv ht
    exact .sub (.structIntro (leroy94_items_preservation hs he hitems)) hsub
      (hasModType_noSelfMan ht (envWellTyped_wfCtx he))
  | _, _, _, .sealStep hs, Γ, S, he, ht => by
    obtain ⟨S', hM', hsub₁, hsub₂, hno⟩ := hasModType_seal_inv ht
    exact .sub (.sealIntro (leroy94_mod_preservation hs he hM') hsub₁ hno) hsub₂
      (hasModType_noSelfMan ht (envWellTyped_wfCtx he))
  | _, _, _, .sealErase _, Γ, S, he, ht => by
    obtain ⟨S', hM', hsub₁, hsub₂, _⟩ := hasModType_seal_inv ht
    exact .sub hM' (subSig_trans hsub₁ hsub₂) (hasModType_noSelfMan ht (envWellTyped_wfCtx he))
  | _, _, _, .appFun hs, Γ, S, he, ht => by
    obtain ⟨dom, cod, S_arg, hF, harg, hsub₁, hsub₂⟩ := hasModType_app_inv ht
    exact .sub (.app (leroy94_mod_preservation hs he hF) harg hsub₁) hsub₂
      (hasModType_noSelfMan ht (envWellTyped_wfCtx he))
  | _, _, _, .appBeta (dom := dom₀) (body := body) (arg := arg), Γ, S, he, ht => by
    have hwf := envWellTyped_wfCtx he
    obtain ⟨dom, cod, S_arg, hF, harg, hsubArg, hsubRes⟩ := hasModType_app_inv ht
    obtain ⟨cod₀, hdom₀, hbody, hsubFun⟩ := hasModType_functor_inv hF
    cases hsubFun with
    | functorSub hdomSub hcodSub =>
      have hconcArg : IsConcreteSig S_arg :=
        lookupSig_concrete (envWellTyped_concreteCtx he) arg harg
      rw [strengthenSig_of_concrete S_arg arg hconcArg] at hsubArg
      have hargDom₀ : SubSig Γ S_arg dom₀ := subSig_trans hsubArg hdomSub
      have hnoArg : NoSelfManSig S_arg := lookupSig_noSelfMan hwf arg harg
      have hctxArg : CtxSub (S_arg :: Γ) (dom₀ :: Γ) := .cons (ctxSub_refl Γ) hargDom₀
      have hbodyNarrow : HasModType (S_arg :: Γ) body cod₀ :=
        hasModType_narrow hbody hctxArg ⟨hnoArg, hwf⟩ ⟨hdom₀, hwf⟩
      have hbodySubst : HasModType Γ (substModExpr0 arg body) (substSig0 arg cod₀) :=
        hasModType_substMod hbodyNarrow (pathSubstValid_subst0 harg)
      have hctxArgDom : CtxSub (S_arg :: Γ) (dom :: Γ) := .cons (ctxSub_refl Γ) hsubArg
      have hcodNarrow : SubSig (S_arg :: Γ) cod₀ cod := subSig_narrow hcodSub hctxArgDom
      have hcodSubst : SubSig Γ (substSig0 arg cod₀) (substSig0 arg cod) :=
        subSig_subst0 harg hcodNarrow
      exact .sub hbodySubst (subSig_trans hcodSubst hsubRes) (hasModType_noSelfMan ht hwf)

/-- Companion Preservation theorem for structure items `ModItems`. -/
theorem leroy94_items_preservation : ∀ {E : ModEnv} {items items' : ModItems},
    ItemsStep E items items' → ∀ {Γ : ModCtx} {specs : SpecList},
      EnvWellTyped Γ E → HasItemsType Γ items specs → HasItemsType Γ items' specs
  | _, _, _, .typeRest hs, _, _, he, ht => by
    cases ht with
    | typeDef hrest => exact .typeDef (leroy94_items_preservation hs he hrest)
  | _, _, _, .valHead hs, _, _, he, ht => by
    cases ht with
    | valDef hcore hrest => exact .valDef (leroy94_core_preservation he hcore hs) hrest
  | _, _, _, .valRest _ hs, _, _, he, ht => by
    cases ht with
    | valDef hcore hrest => exact .valDef hcore (leroy94_items_preservation hs he hrest)
  | _, _, _, .modHead hs, _, _, he, ht => by
    cases ht with
    | modDef hM hrest => exact .modDef (leroy94_mod_preservation hs he hM) hrest
  | _, _, _, .modRest _ hs, _, _, he, ht => by
    cases ht with
    | modDef hM hrest => exact .modDef hM (leroy94_items_preservation hs he hrest)
end

/-- **Flagship Theorem 1a — Program Progress:**
Every well-typed linking program under a well-typed runtime module environment is either a core
value (`IsProgVal P`) or takes a `ProgStep`. -/
theorem leroy94_prog_progress {Γ : ModCtx} {E : ModEnv} {P : Prog} {τ : CTy}
    (he : EnvWellTyped Γ E) (ht : HasProgType Γ P τ) :
    IsProgVal P ∨ ∃ E' P', ProgStep (E, P) (E', P') := by
  cases ht with
  | expr hcore =>
    rcases leroy94_core_progress he hcore with hv | ⟨e', hs⟩
    · exact Or.inl ⟨_, rfl, hv⟩
    · exact Or.inr ⟨E, .expr e', .exprStep hs⟩
  | letMod hM _ =>
    rcases leroy94_mod_progress hM he with hv | ⟨M', hs⟩
    · exact Or.inr ⟨_ :: E, _, .letModBind hv⟩
    · exact Or.inr ⟨E, .letMod M' _, .letModStep hs⟩

/-- **Flagship Theorem 1b — Program Preservation:**
Every `ProgStep` from a well-typed state `(E, P)` produces a well-typed state `(E', P')` under a
well-typed concrete runtime environment `Γ'` (extending `Γ` with the concrete signature of any
newly bound module value). -/
theorem leroy94_prog_preservation {Γ : ModCtx} {E E' : ModEnv} {P P' : Prog} {τ : CTy}
    (he : EnvWellTyped Γ E) (ht : HasProgType Γ P τ) (hs : ProgStep (E, P) (E', P')) :
    ∃ Γ' τ', EnvWellTyped Γ' E' ∧ HasProgType Γ' P' τ' ∧
      (E' = E ∧ Γ' = Γ ∧ τ' = τ ∨ ∃ S_conc, Γ' = S_conc :: Γ ∧ τ' = shiftCTy 1 τ) := by
  cases hs with
  | exprStep hc =>
    cases ht with
    | expr hcore =>
      exact ⟨Γ, τ, he, .expr (leroy94_core_preservation he hcore hc), Or.inl ⟨rfl, rfl, rfl⟩⟩
  | letModStep hm =>
    cases ht with
    | letMod hM hbody =>
      exact ⟨Γ, τ, he, .letMod (leroy94_mod_preservation hm he hM) hbody, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | letModBind hmv =>
    cases ht with
    | letMod hM hbody =>
      rename_i S
      have hwf := envWellTyped_wfCtx he
      obtain ⟨S_conc, hex, hsub⟩ := modVal_exact_sig hmv hM
      have hnoC : NoSelfManSig S_conc := hasModType_noSelfMan (hasExactValType_sound hex).2.2 hwf
      have hnoS : NoSelfManSig S := hasModType_noSelfMan hM hwf
      have hctx : CtxSub (S_conc :: Γ) (S :: Γ) := .cons (ctxSub_refl Γ) hsub
      have hbody' : HasProgType (S_conc :: Γ) _ (shiftCTy 1 τ) :=
        hasProgType_narrow hbody hctx ⟨hnoC, hwf⟩ ⟨hnoS, hwf⟩
      exact ⟨S_conc :: Γ, shiftCTy 1 τ, .cons he hex, hbody', Or.inr ⟨S_conc, rfl, rfl⟩⟩

/-- **Multi-Step Preservation for Module Programs:** Every reachable state from a well-typed
program remains well-typed under an extended concrete runtime module environment. -/
theorem leroy94_prog_preservation_star {Γ : ModCtx} {E E' : ModEnv} {P P' : Prog} {τ : CTy}
    (he : EnvWellTyped Γ E) (ht : HasProgType Γ P τ) (hs : ProgStepStar (E, P) (E', P')) :
    ∃ Γ' τ', EnvWellTyped Γ' E' ∧ HasProgType Γ' P' τ' := by
  generalize hc₁ : (E, P) = c₁ at hs
  generalize hc₂ : (E', P') = c₂ at hs
  induction hs generalizing Γ E P τ with
  | refl _ =>
    rw [← hc₁] at hc₂
    cases hc₂
    exact ⟨Γ, τ, he, ht⟩
  | @step _ cmid _ hstep _ ih =>
    subst hc₁
    obtain ⟨Eₘ, Pₘ⟩ := cmid
    obtain ⟨Γₘ, τₘ, heₘ, htₘ, _⟩ := leroy94_prog_preservation he ht hstep
    exact ih heₘ htₘ rfl hc₂

/-- **Flagship Theorem 1 — Leroy (1994) Module & Core Type Soundness:**
Every closed well-typed module program (including functors, functor applications, path aliases,
and sealed structures) never reaches a stuck state across arbitrary multi-step execution. -/
theorem leroy94_module_type_soundness {P : Prog} {τ : CTy}
    (ht : HasProgType [] P τ) {E' : ModEnv} {P' : Prog}
    (hs : ProgStepStar ([], P) (E', P')) : ¬ IsProgStuck E' P' := by
  obtain ⟨Γ', τ', he', ht'⟩ := leroy94_prog_preservation_star .nil ht hs
  rintro ⟨hnotval, hnostep⟩
  rcases leroy94_prog_progress he' ht' with hv | hstep
  · exact hnotval hv
  · exact hnostep hstep

/-! ### Computable Deterministic Evaluator & Soundness for Kernel-Verified Traces -/

/-- Computable one-step CBV core evaluator `stepCore?`. -/
def stepCore? (E : ModEnv) : CExpr → Option CExpr
  | .modVal p x => lookupCoreVal E p x
  | .succ e =>
    match e with
    | .natLit n => some (.natLit (n + 1))
    | _ => (stepCore? E e).map .succ
  | .pred e =>
    match e with
    | .natLit n => some (.natLit (n - 1))
    | _ => (stepCore? E e).map .pred
  | .add e₁ e₂ =>
    if isCoreValBool e₁ then
      if isCoreValBool e₂ then
        match e₁, e₂ with
        | .natLit m, .natLit n => some (.natLit (m + n))
        | _, _ => none
      else (stepCore? E e₂).map (.add e₁)
    else (stepCore? E e₁).map (fun e₁' => .add e₁' e₂)
  | .isZero e =>
    match e with
    | .natLit n => some (.boolLit (n == 0))
    | _ => (stepCore? E e).map .isZero
  | .ifE c t f =>
    match c with
    | .boolLit true => some t
    | .boolLit false => some f
    | _ => (stepCore? E c).map (fun c' => .ifE c' t f)
  | .pair e₁ e₂ =>
    if isCoreValBool e₁ then
      if isCoreValBool e₂ then none
      else (stepCore? E e₂).map (.pair e₁)
    else (stepCore? E e₁).map (fun e₁' => .pair e₁' e₂)
  | .fst e =>
    if isCoreValBool e then
      match e with
      | .pair v₁ _ => some v₁
      | _ => none
    else (stepCore? E e).map .fst
  | .snd e =>
    if isCoreValBool e then
      match e with
      | .pair _ v₂ => some v₂
      | _ => none
    else (stepCore? E e).map .snd
  | .app e₁ e₂ =>
    if isCoreValBool e₁ then
      if isCoreValBool e₂ then
        match e₁ with
        | .lam _ body => some (substCore0 e₂ body)
        | _ => none
      else (stepCore? E e₂).map (.app e₁)
    else (stepCore? E e₁).map (fun e₁' => .app e₁' e₂)
  | _ => none

mutual
/-- Computable check for `IsModVal`. -/
def isModValBool : ModExpr → Bool
  | .structE items => isItemsValBool items
  | .functorE _ _ => true
  | _ => false

/-- Computable check for `IsItemsVal`. -/
def isItemsValBool : ModItems → Bool
  | .nil => true
  | .typeDef _ _ rest => isItemsValBool rest
  | .valDef _ e rest => isCoreValBool e && isItemsValBool rest
  | .modDef _ M rest => isModValBool M && isItemsValBool rest
end

-- Soundness of `isModValBool` and `isItemsValBool`.
mutual
/-- Soundness of `isModValBool`. -/
theorem isModValBool_sound : ∀ {M : ModExpr}, isModValBool M = true → IsModVal M
  | .structE _, h => .structE (isItemsValBool_sound h)
  | .functorE _ _, _ => .functorE _ _

/-- Soundness of `isItemsValBool`. -/
theorem isItemsValBool_sound : ∀ {items : ModItems}, isItemsValBool items = true → IsItemsVal items
  | .nil, _ => .nil
  | .typeDef _ _ _, h => .typeDef _ _ (isItemsValBool_sound h)
  | .valDef _ _ _, h => by
    simp only [isItemsValBool, Bool.and_eq_true] at h
    exact .valDef _ ((isCoreValBool_eq_true_iff _).mp h.1) (isItemsValBool_sound h.2)
  | .modDef _ _ _, h => by
    simp only [isItemsValBool, Bool.and_eq_true] at h
    exact .modDef _ (isModValBool_sound h.1) (isItemsValBool_sound h.2)
end

mutual
/-- Computable one-step module evaluator `stepMod?`. -/
def stepMod? (E : ModEnv) : ModExpr → Option ModExpr
  | .path p => lookupModVal E p
  | .structE items => (stepItems? E items).map .structE
  | .seal M S =>
    if isModValBool M then some M
    else (stepMod? E M).map (fun M' => .seal M' S)
  | .functorE _ _ => none
  | .app F arg =>
    if isModValBool F then
      match F with
      | .functorE _ body => some (substModExpr0 arg body)
      | _ => none
    else (stepMod? E F).map (fun F' => .app F' arg)

/-- Computable one-step structure-item evaluator `stepItems?`. -/
def stepItems? (E : ModEnv) : ModItems → Option ModItems
  | .nil => none
  | .typeDef t τ rest => (stepItems? E rest).map (.typeDef t τ)
  | .valDef x e rest =>
    if isCoreValBool e then (stepItems? E rest).map (.valDef x e)
    else (stepCore? E e).map (fun e' => .valDef x e' rest)
  | .modDef m M rest =>
    if isModValBool M then (stepItems? E rest).map (.modDef m M)
    else (stepMod? E M).map (fun M' => .modDef m M' rest)
end

/-- Computable one-step program evaluator `stepProg?`. -/
def stepProg? (E : ModEnv) : Prog → Option (ModEnv × Prog)
  | .expr e => (stepCore? E e).map (fun e' => (E, .expr e'))
  | .letMod M body =>
    if isModValBool M then some (M :: E, body)
    else (stepMod? E M).map (fun M' => (E, .letMod M' body))

/-- Bounded-fuel computable program evaluator `evalProgFuel`. -/
def evalProgFuel : Nat → ModEnv × Prog → ModEnv × Prog
  | 0, c => c
  | fuel + 1, (E, P) =>
    match stepProg? E P with
    | some c' => evalProgFuel fuel c'
    | none => (E, P)

/-- Soundness of `stepCore?` against `CoreStep`. -/
theorem stepCore?_sound {E : ModEnv} {e e' : CExpr} (h : stepCore? E e = some e') :
    CoreStep E e e' := by
  induction e generalizing e' with
  | var _ => simp [stepCore?] at h
  | modVal p x => exact .modVal h
  | unitLit => simp [stepCore?] at h
  | natLit _ => simp [stepCore?] at h
  | boolLit _ => simp [stepCore?] at h
  | succ e ih =>
    cases e with
    | natLit n => simp [stepCore?] at h; subst h; exact .succNat n
    | _ =>
      simp only [stepCore?, Option.map_eq_some_iff] at h
      rcases h with ⟨e₁', hs, rfl⟩
      exact .succStep (ih hs)
  | pred e ih =>
    cases e with
    | natLit n => simp [stepCore?] at h; subst h; exact .predNat n
    | _ =>
      simp only [stepCore?, Option.map_eq_some_iff] at h
      rcases h with ⟨e₁', hs, rfl⟩
      exact .predStep (ih hs)
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [stepCore?] at h
    split at h
    · rename_i hv₁
      split at h
      · cases e₁ <;> cases e₂ <;> simp at h
        subst h
        exact .addNat _ _
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨e₂', hs, rfl⟩
        exact .addRight ((isCoreValBool_eq_true_iff _).mp hv₁) (ih₂ hs)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e₁', hs, rfl⟩
      exact .addLeft (ih₁ hs)
  | isZero e ih =>
    cases e with
    | natLit n => simp [stepCore?] at h; subst h; exact .isZeroNat n
    | _ =>
      simp only [stepCore?, Option.map_eq_some_iff] at h
      rcases h with ⟨e₁', hs, rfl⟩
      exact .isZeroStep (ih hs)
  | ifE c t f ihc _ _ =>
    cases c with
    | boolLit b =>
      cases b <;> simp [stepCore?] at h <;> subst h
      · exact .ifFalse t f
      · exact .ifTrue t f
    | _ =>
      simp only [stepCore?, Option.map_eq_some_iff] at h
      rcases h with ⟨c', hs, rfl⟩
      exact .ifStep (ihc hs)
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [stepCore?] at h
    split at h
    · rename_i hv₁
      split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨e₂', hs, rfl⟩
        exact .pairRight ((isCoreValBool_eq_true_iff _).mp hv₁) (ih₂ hs)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e₁', hs, rfl⟩
      exact .pairLeft (ih₁ hs)
  | fst e ih =>
    simp only [stepCore?] at h
    split at h
    · rename_i hv
      cases e with
      | pair v₁ v₂ =>
        simp only [Option.some.injEq] at h
        subst h
        have hvp := (isCoreValBool_eq_true_iff _).mp hv
        cases hvp with
        | pair h₁ h₂ => exact .fstPair h₁ h₂
      | _ => simp at h
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e', hs, rfl⟩
      exact .fstStep (ih hs)
  | snd e ih =>
    simp only [stepCore?] at h
    split at h
    · rename_i hv
      cases e with
      | pair v₁ v₂ =>
        simp only [Option.some.injEq] at h
        subst h
        have hvp := (isCoreValBool_eq_true_iff _).mp hv
        cases hvp with
        | pair h₁ h₂ => exact .sndPair h₁ h₂
      | _ => simp at h
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e', hs, rfl⟩
      exact .sndStep (ih hs)
  | lam _ _ _ => simp [stepCore?] at h
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [stepCore?] at h
    split at h
    · rename_i hv₁
      split at h
      · rename_i hv₂
        cases e₁ with
        | lam τ body =>
          simp only [Option.some.injEq] at h
          subst h
          exact .appBeta ((isCoreValBool_eq_true_iff _).mp hv₂)
        | _ => simp at h
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨e₂', hs, rfl⟩
        exact .appRight ((isCoreValBool_eq_true_iff _).mp hv₁) (ih₂ hs)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e₁', hs, rfl⟩
      exact .appLeft (ih₁ hs)

-- Soundness of `stepMod?` and `stepItems?`.
mutual
/-- Soundness of `stepMod?` against `ModStep`. -/
theorem stepMod?_sound {E : ModEnv} : ∀ {M M' : ModExpr}, stepMod? E M = some M' → ModStep E M M'
  | .path _, _, h => .pathLookup h
  | .structE items, _, h => by
    simp only [stepMod?, Option.map_eq_some_iff] at h
    rcases h with ⟨items', hs, rfl⟩
    exact .structStep (stepItems?_sound hs)
  | .seal M S, _, h => by
    simp only [stepMod?] at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h
      subst h
      exact .sealErase (isModValBool_sound hv)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨M', hs, rfl⟩
      exact .sealStep (stepMod?_sound hs)
  | .functorE _ _, _, h => by simp [stepMod?] at h
  | .app F arg, _, h => by
    simp only [stepMod?] at h
    split at h
    · cases F with
      | functorE _ _ =>
        simp only [Option.some.injEq] at h
        subst h
        exact .appBeta
      | _ => simp at h
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨F', hs, rfl⟩
      exact .appFun (stepMod?_sound hs)

/-- Soundness of `stepItems?` against `ItemsStep`. -/
theorem stepItems?_sound {E : ModEnv} :
    ∀ {items items' : ModItems}, stepItems? E items = some items' → ItemsStep E items items'
  | .nil, _, h => by simp [stepItems?] at h
  | .typeDef _ _ _, _, h => by
    simp only [stepItems?, Option.map_eq_some_iff] at h
    rcases h with ⟨rest', hs, rfl⟩
    exact .typeRest (stepItems?_sound hs)
  | .valDef _ _ _, _, h => by
    simp only [stepItems?] at h
    split at h
    · rename_i hv
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨rest', hs, rfl⟩
      exact .valRest ((isCoreValBool_eq_true_iff _).mp hv) (stepItems?_sound hs)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨e', hs, rfl⟩
      exact .valHead (stepCore?_sound hs)
  | .modDef _ _ _, _, h => by
    simp only [stepItems?] at h
    split at h
    · rename_i hv
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨rest', hs, rfl⟩
      exact .modRest (isModValBool_sound hv) (stepItems?_sound hs)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨M', hs, rfl⟩
      exact .modHead (stepMod?_sound hs)
end

/-- Soundness of `stepProg?` against `ProgStep`. -/
theorem stepProg?_sound {E : ModEnv} {P : Prog} {c' : ModEnv × Prog}
    (h : stepProg? E P = some c') : ProgStep (E, P) c' := by
  cases P with
  | expr e =>
    simp only [stepProg?, Option.map_eq_some_iff] at h
    rcases h with ⟨e', hs, rfl⟩
    exact .exprStep (stepCore?_sound hs)
  | letMod M body =>
    simp only [stepProg?] at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h
      subst h
      exact .letModBind (isModValBool_sound hv)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨M', hs, rfl⟩
      exact .letModStep (stepMod?_sound hs)

/-- Soundness of `evalProgFuel` against `ProgStepStar`. -/
theorem evalProgFuel_sound (fuel : Nat) (c : ModEnv × Prog) :
    ProgStepStar c (evalProgFuel fuel c) := by
  induction fuel generalizing c with
  | zero => exact .refl c
  | succ k ih =>
    rcases c with ⟨E, P⟩
    simp only [evalProgFuel]
    cases hs : stepProg? E P with
    | none => exact .refl (E, P)
    | some c' => exact .step (stepProg?_sound hs) (ih c')

/-! ## Section 3: Flagship Theorem 2 — Separate Compilation & Representation Independence -/

/-- Canonical abstract Counter signature:
`sig type t; val zero : t; val step : t → t; val obs : t → Nat end`. -/
def counterSig : Sig :=
  .structSig
    (.absType "t"
      (.valSpec "zero" (.proj (.var 0) "t")
        (.valSpec "step" (.arr (.proj (.var 0) "t") (.proj (.var 0) "t"))
          (.valSpec "obs" (.arr (.proj (.var 0) "t") .nat)
            .nil))))

/-- `counterSig` satisfies `NoSelfManSig`. -/
theorem noSelfManSig_counterSig : NoSelfManSig counterSig := by
  trivial

/-- **Separate-Compilation Linking Type Safety:**
If a client `C` typechecks against an abstract module signature `S` (`[S] ; [] ⊢ C : τ` with
non-escaping result type `shiftCTy 1 τ = τ`, e.g., `τ = .nat`), then substituting ANY module
implementation `M` satisfying `[] ⊢ M : S` produces a closed well-typed linked program
`module X = M in C` that never gets stuck. -/
theorem separate_compilation_linking_sound {S : Sig} {M : ModExpr} {C : CExpr} {τ : CTy}
    (hclosed : shiftCTy 1 τ = τ) (hM : HasModType [] M S) (hC : HasCoreType [S] [] C τ) :
    HasProgType [] (.letMod M (.expr C)) τ ∧
    ∀ E' P', ProgStepStar ([], .letMod M (.expr C)) (E', P') → ¬ IsProgStuck E' P' := by
  have hprog : HasProgType [] (.letMod M (.expr C)) τ :=
    .letMod hM (.expr (by simpa [hclosed] using hC))
  exact ⟨hprog, fun _ _ hs => leroy94_module_type_soundness hprog hs⟩

/-! ### CoreStepStar Congruence Lemmas & Binary Logical Relations -/

/-- Big-step core evaluation `CoreEval E e v`: `e` reduces in `≥ 0` core steps to a value `v`. -/
def CoreEval (E : ModEnv) (e v : CExpr) : Prop :=
  CoreStepStar E e v ∧ IsCoreVal v

/-- Congruence of `CoreStepStar` under `succ`. -/
theorem coreStepStar_succ {E : ModEnv} {e e' : CExpr} (h : CoreStepStar E e e') :
    CoreStepStar E (.succ e) (.succ e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.succStep hs) ih

/-- Congruence of `CoreStepStar` under `pred`. -/
theorem coreStepStar_pred {E : ModEnv} {e e' : CExpr} (h : CoreStepStar E e e') :
    CoreStepStar E (.pred e) (.pred e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.predStep hs) ih

/-- Left congruence of `CoreStepStar` under `add`. -/
theorem coreStepStar_addLeft {E : ModEnv} {e₁ e₁' e₂ : CExpr} (h : CoreStepStar E e₁ e₁') :
    CoreStepStar E (.add e₁ e₂) (.add e₁' e₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.addLeft hs) ih

/-- Right congruence of `CoreStepStar` under `add` (with value on the left). -/
theorem coreStepStar_addRight {E : ModEnv} {v₁ e₂ e₂' : CExpr} (hv₁ : IsCoreVal v₁)
    (h : CoreStepStar E e₂ e₂') : CoreStepStar E (.add v₁ e₂) (.add v₁ e₂') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.addRight hv₁ hs) ih

/-- Congruence of `CoreStepStar` under `isZero`. -/
theorem coreStepStar_isZero {E : ModEnv} {e e' : CExpr} (h : CoreStepStar E e e') :
    CoreStepStar E (.isZero e) (.isZero e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.isZeroStep hs) ih

/-- Condition congruence of `CoreStepStar` under `ifE`. -/
theorem coreStepStar_ifE {E : ModEnv} {c c' t f : CExpr} (h : CoreStepStar E c c') :
    CoreStepStar E (.ifE c t f) (.ifE c' t f) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.ifStep hs) ih

/-- Left congruence of `CoreStepStar` under `pair`. -/
theorem coreStepStar_pairLeft {E : ModEnv} {e₁ e₁' e₂ : CExpr} (h : CoreStepStar E e₁ e₁') :
    CoreStepStar E (.pair e₁ e₂) (.pair e₁' e₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.pairLeft hs) ih

/-- Right congruence of `CoreStepStar` under `pair` (with value on the left). -/
theorem coreStepStar_pairRight {E : ModEnv} {v₁ e₂ e₂' : CExpr} (hv₁ : IsCoreVal v₁)
    (h : CoreStepStar E e₂ e₂') : CoreStepStar E (.pair v₁ e₂) (.pair v₁ e₂') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.pairRight hv₁ hs) ih

/-- Congruence of `CoreStepStar` under `fst`. -/
theorem coreStepStar_fst {E : ModEnv} {e e' : CExpr} (h : CoreStepStar E e e') :
    CoreStepStar E (.fst e) (.fst e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.fstStep hs) ih

/-- Congruence of `CoreStepStar` under `snd`. -/
theorem coreStepStar_snd {E : ModEnv} {e e' : CExpr} (h : CoreStepStar E e e') :
    CoreStepStar E (.snd e) (.snd e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.sndStep hs) ih

/-- Left congruence of `CoreStepStar` under `app`. -/
theorem coreStepStar_appLeft {E : ModEnv} {e₁ e₁' e₂ : CExpr} (h : CoreStepStar E e₁ e₁') :
    CoreStepStar E (.app e₁ e₂) (.app e₁' e₂) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appLeft hs) ih

/-- Right congruence of `CoreStepStar` under `app` (with value on the left). -/
theorem coreStepStar_appRight {E : ModEnv} {v₁ e₂ e₂' : CExpr} (hv₁ : IsCoreVal v₁)
    (h : CoreStepStar E e₂ e₂') : CoreStepStar E (.app v₁ e₂) (.app v₁ e₂') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appRight hv₁ hs) ih

/-- Semantic type-projection relation assignment `RelEnv` mapping each abstract projection `p.t`
to a binary relation on runtime core values. -/
abbrev RelEnv := ModPath → TyName → CExpr → CExpr → Prop

/-- Binary logical value relation `VRel E₁ E₂ ρ τ v₁ v₂` indexed by core type `τ`. -/
def VRel (E₁ E₂ : ModEnv) (ρ : RelEnv) : CTy → CExpr → CExpr → Prop
  | .unit, v₁, v₂ => v₁ = .unitLit ∧ v₂ = .unitLit
  | .nat, v₁, v₂ => ∃ n : Nat, v₁ = .natLit n ∧ v₂ = .natLit n
  | .bool, v₁, v₂ => ∃ b : Bool, v₁ = .boolLit b ∧ v₂ = .boolLit b
  | .prod τ₁ τ₂, v₁, v₂ =>
      ∃ a₁ b₁ a₂ b₂, v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧
        VRel E₁ E₂ ρ τ₁ a₁ a₂ ∧ VRel E₁ E₂ ρ τ₂ b₁ b₂
  | .arr τ₁ τ₂, v₁, v₂ =>
      IsCoreVal v₁ ∧ IsCoreVal v₂ ∧
      ∀ a₁ a₂, VRel E₁ E₂ ρ τ₁ a₁ a₂ →
        ∃ r₁ r₂, CoreEval E₁ (.app v₁ a₁) r₁ ∧ CoreEval E₂ (.app v₂ a₂) r₂ ∧
          VRel E₁ E₂ ρ τ₂ r₁ r₂
  | .proj p t, v₁, v₂ => IsCoreVal v₁ ∧ IsCoreVal v₂ ∧ ρ p t v₁ v₂

/-- Binary logical expression relation `ERel E₁ E₂ ρ τ e₁ e₂`: both expressions terminate at
values related by `VRel E₁ E₂ ρ τ`. -/
def ERel (E₁ E₂ : ModEnv) (ρ : RelEnv) (τ : CTy) (e₁ e₂ : CExpr) : Prop :=
  ∃ v₁ v₂, CoreEval E₁ e₁ v₁ ∧ CoreEval E₂ e₂ v₂ ∧ VRel E₁ E₂ ρ τ v₁ v₂

/-- Every pair related by `VRel` consists of runtime core values. -/
theorem vrel_isCoreVal {E₁ E₂ : ModEnv} {ρ : RelEnv} :
    ∀ {τ : CTy} {v₁ v₂ : CExpr}, VRel E₁ E₂ ρ τ v₁ v₂ → IsCoreVal v₁ ∧ IsCoreVal v₂
  | .unit, _, _, ⟨h₁, h₂⟩ => ⟨h₁ ▸ .unitLit, h₂ ▸ .unitLit⟩
  | .nat, _, _, ⟨_, h₁, h₂⟩ => ⟨h₁ ▸ .natLit _, h₂ ▸ .natLit _⟩
  | .bool, _, _, ⟨_, h₁, h₂⟩ => ⟨h₁ ▸ .boolLit _, h₂ ▸ .boolLit _⟩
  | .prod _ _, _, _, ⟨_, _, _, _, h₁, h₂, ha, hb⟩ =>
    let ⟨ha₁, ha₂⟩ := vrel_isCoreVal ha
    let ⟨hb₁, hb₂⟩ := vrel_isCoreVal hb
    ⟨h₁ ▸ .pair ha₁ hb₁, h₂ ▸ .pair ha₂ hb₂⟩
  | .arr _ _, _, _, ⟨hv₁, hv₂, _⟩ => ⟨hv₁, hv₂⟩
  | .proj _ _, _, _, ⟨hv₁, hv₂, _⟩ => ⟨hv₁, hv₂⟩

/-- Consistency of a relation environment `ρ` with all manifest type equations in `Γ`. -/
def RelRespectsCtx (E₁ E₂ : ModEnv) (Γ : ModCtx) (ρ : RelEnv) : Prop :=
  ∀ p t τ, lookupManifest Γ p t = some τ →
    ∀ v₁ v₂, VRel E₁ E₂ ρ (.proj p t) v₁ v₂ ↔ VRel E₁ E₂ ρ τ v₁ v₂

/-- Compatibility of `VRel` with manifest type equivalence `TyEquiv Γ τ₁ τ₂`. -/
theorem tyEquiv_vrel_iff {E₁ E₂ : ModEnv} {Γ : ModCtx} {ρ : RelEnv}
    (hρ : RelRespectsCtx E₁ E₂ Γ ρ) {τ₁ τ₂ : CTy} (heq : TyEquiv Γ τ₁ τ₂) :
    ∀ v₁ v₂, VRel E₁ E₂ ρ τ₁ v₁ v₂ ↔ VRel E₁ E₂ ρ τ₂ v₁ v₂ := by
  induction heq with
  | refl _ => intro _ _; exact Iff.rfl
  | symm _ ih => intro v₁ v₂; exact (ih v₁ v₂).symm
  | trans _ _ ih₁ ih₂ => intro v₁ v₂; exact (ih₁ v₁ v₂).trans (ih₂ v₁ v₂)
  | arrCong _ _ ihA ihB =>
    intro v₁ v₂
    simp only [VRel]
    constructor
    · rintro ⟨hv₁, hv₂, happ⟩
      refine ⟨hv₁, hv₂, fun a₁ a₂ ha => ?_⟩
      obtain ⟨r₁, r₂, he₁, he₂, hr⟩ := happ a₁ a₂ ((ihA a₁ a₂).mpr ha)
      exact ⟨r₁, r₂, he₁, he₂, (ihB r₁ r₂).mp hr⟩
    · rintro ⟨hv₁, hv₂, happ⟩
      refine ⟨hv₁, hv₂, fun a₁ a₂ ha => ?_⟩
      obtain ⟨r₁, r₂, he₁, he₂, hr⟩ := happ a₁ a₂ ((ihA a₁ a₂).mp ha)
      exact ⟨r₁, r₂, he₁, he₂, (ihB r₁ r₂).mpr hr⟩
  | prodCong _ _ ihA ihB =>
    intro v₁ v₂
    simp only [VRel]
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, h₁, h₂, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, h₁, h₂, (ihA a₁ a₂).mp ha, (ihB b₁ b₂).mp hb⟩
    · rintro ⟨a₁, b₁, a₂, b₂, h₁, h₂, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, h₁, h₂, (ihA a₁ a₂).mpr ha, (ihB b₁ b₂).mpr hb⟩
  | manifest hm => exact hρ _ _ _ hm

/-- Module-environment relational compatibility `ModEnvRel Γ E₁ E₂ ρ`: every value exported by `Γ`
resolves in `E₁` and `E₂` to `VRel`-related runtime values. -/
def ModEnvRel (Γ : ModCtx) (E₁ E₂ : ModEnv) (ρ : RelEnv) : Prop :=
  ∀ p x τ, lookupVal Γ p x = some τ →
    ∃ v₁ v₂, lookupCoreVal E₁ p x = some v₁ ∧ lookupCoreVal E₂ p x = some v₂ ∧
      VRel E₁ E₂ ρ τ v₁ v₂

/-- Relational compatibility of two core-variable value lists `γ₁, γ₂` with `Δ`. -/
def SubstRel (E₁ E₂ : ModEnv) (ρ : RelEnv) (Δ : CoreCtx) (γ₁ γ₂ : List CExpr) : Prop :=
  ∀ (i : Nat) (τ : CTy), Δ[i]? = some τ →
    ∃ v₁ v₂, γ₁[i]? = some v₁ ∧ γ₂[i]? = some v₂ ∧ VRel E₁ E₂ ρ τ v₁ v₂

/-- **Fundamental Lemma of Binary Logical Relations:**
Every well-typed core expression `Γ ; Δ ⊢ e : τ` maps any `SubstRel`-related substitutions under
`ModEnvRel`-related module implementations to `ERel`-related evaluations. -/
theorem fundamental_logical_relation {Γ : ModCtx} {E₁ E₂ : ModEnv} {ρ : RelEnv}
    (hρ : RelRespectsCtx E₁ E₂ Γ ρ) (hE : ModEnvRel Γ E₁ E₂ ρ)
    {Δ : CoreCtx} {e : CExpr} {τ : CTy} (ht : HasCoreType Γ Δ e τ)
    {γ₁ γ₂ : List CExpr} (hγ : SubstRel E₁ E₂ ρ Δ γ₁ γ₂) :
    ERel E₁ E₂ ρ τ (substCore (listCoreSubst γ₁) e) (substCore (listCoreSubst γ₂) e) := by
  induction ht generalizing γ₁ γ₂ with
  | var hi =>
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := hγ _ _ hi
    have ⟨hv₁, hv₂⟩ := vrel_isCoreVal hv
    simp only [ERel, substCore, listCoreSubst, h₁, h₂]
    exact ⟨v₁, v₂, ⟨.refl _, hv₁⟩, ⟨.refl _, hv₂⟩, hv⟩
  | modVal hval =>
    obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := hE _ _ _ hval
    have ⟨hv₁, hv₂⟩ := vrel_isCoreVal hv
    exact ⟨v₁, v₂, ⟨.step (.modVal h₁) (.refl _), hv₁⟩,
      ⟨.step (.modVal h₂) (.refl _), hv₂⟩, hv⟩
  | unitLit => exact ⟨.unitLit, .unitLit, ⟨.refl _, .unitLit⟩, ⟨.refl _, .unitLit⟩, ⟨rfl, rfl⟩⟩
  | natLit n =>
    exact ⟨.natLit n, .natLit n, ⟨.refl _, .natLit n⟩, ⟨.refl _, .natLit n⟩, ⟨n, rfl, rfl⟩⟩
  | boolLit b =>
    exact ⟨.boolLit b, .boolLit b, ⟨.refl _, .boolLit b⟩, ⟨.refl _, .boolLit b⟩, ⟨b, rfl, rfl⟩⟩
  | succ _ ih =>
    obtain ⟨v₁, v₂, ⟨hs₁, _⟩, ⟨hs₂, _⟩, ⟨n, rfl, rfl⟩⟩ := ih hγ
    exact ⟨.natLit (n + 1), .natLit (n + 1),
      ⟨coreStepStar_trans (coreStepStar_succ hs₁) (.step (.succNat n) (.refl _)), .natLit _⟩,
      ⟨coreStepStar_trans (coreStepStar_succ hs₂) (.step (.succNat n) (.refl _)), .natLit _⟩,
      ⟨n + 1, rfl, rfl⟩⟩
  | pred _ ih =>
    obtain ⟨v₁, v₂, ⟨hs₁, _⟩, ⟨hs₂, _⟩, ⟨n, rfl, rfl⟩⟩ := ih hγ
    exact ⟨.natLit (n - 1), .natLit (n - 1),
      ⟨coreStepStar_trans (coreStepStar_pred hs₁) (.step (.predNat n) (.refl _)), .natLit _⟩,
      ⟨coreStepStar_trans (coreStepStar_pred hs₂) (.step (.predNat n) (.refl _)), .natLit _⟩,
      ⟨n - 1, rfl, rfl⟩⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨v₁, v₂, ⟨hs₁, _⟩, ⟨hs₂, _⟩, ⟨m, rfl, rfl⟩⟩ := ih₁ hγ
    obtain ⟨w₁, w₂, ⟨ht₁, _⟩, ⟨ht₂, _⟩, ⟨n, rfl, rfl⟩⟩ := ih₂ hγ
    exact ⟨.natLit (m + n), .natLit (m + n),
      ⟨coreStepStar_trans (coreStepStar_addLeft hs₁)
        (coreStepStar_trans (coreStepStar_addRight (.natLit m) ht₁)
          (.step (.addNat m n) (.refl _))), .natLit _⟩,
      ⟨coreStepStar_trans (coreStepStar_addLeft hs₂)
        (coreStepStar_trans (coreStepStar_addRight (.natLit m) ht₂)
          (.step (.addNat m n) (.refl _))), .natLit _⟩,
      ⟨m + n, rfl, rfl⟩⟩
  | isZero _ ih =>
    obtain ⟨v₁, v₂, ⟨hs₁, _⟩, ⟨hs₂, _⟩, ⟨n, rfl, rfl⟩⟩ := ih hγ
    exact ⟨.boolLit (n == 0), .boolLit (n == 0),
      ⟨coreStepStar_trans (coreStepStar_isZero hs₁) (.step (.isZeroNat n) (.refl _)), .boolLit _⟩,
      ⟨coreStepStar_trans (coreStepStar_isZero hs₂) (.step (.isZeroNat n) (.refl _)), .boolLit _⟩,
      ⟨n == 0, rfl, rfl⟩⟩
  | ifE _ _ _ ihc iht ihf =>
    obtain ⟨vc₁, vc₂, ⟨hsc₁, _⟩, ⟨hsc₂, _⟩, ⟨b, rfl, rfl⟩⟩ := ihc hγ
    cases b with
    | true =>
      obtain ⟨vt₁, vt₂, ⟨hst₁, hvt₁⟩, ⟨hst₂, hvt₂⟩, hrel⟩ := iht hγ
      exact ⟨vt₁, vt₂,
        ⟨coreStepStar_trans (coreStepStar_ifE hsc₁) (.step (.ifTrue _ _) hst₁), hvt₁⟩,
        ⟨coreStepStar_trans (coreStepStar_ifE hsc₂) (.step (.ifTrue _ _) hst₂), hvt₂⟩, hrel⟩
    | false =>
      obtain ⟨vf₁, vf₂, ⟨hsf₁, hvf₁⟩, ⟨hsf₂, hvf₂⟩, hrel⟩ := ihf hγ
      exact ⟨vf₁, vf₂,
        ⟨coreStepStar_trans (coreStepStar_ifE hsc₁) (.step (.ifFalse _ _) hsf₁), hvf₁⟩,
        ⟨coreStepStar_trans (coreStepStar_ifE hsc₂) (.step (.ifFalse _ _) hsf₂), hvf₂⟩, hrel⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨v₁, v₂, ⟨hs₁, hv₁⟩, ⟨hs₂, hv₂⟩, hrel₁⟩ := ih₁ hγ
    obtain ⟨w₁, w₂, ⟨ht₁, hw₁⟩, ⟨ht₂, hw₂⟩, hrel₂⟩ := ih₂ hγ
    exact ⟨.pair v₁ w₁, .pair v₂ w₂,
      ⟨coreStepStar_trans (coreStepStar_pairLeft hs₁) (coreStepStar_pairRight hv₁ ht₁),
        .pair hv₁ hw₁⟩,
      ⟨coreStepStar_trans (coreStepStar_pairLeft hs₂) (coreStepStar_pairRight hv₂ ht₂),
        .pair hv₂ hw₂⟩,
      ⟨v₁, w₁, v₂, w₂, rfl, rfl, hrel₁, hrel₂⟩⟩
  | fst _ ih =>
    obtain ⟨v₁, v₂, ⟨hs₁, _⟩, ⟨hs₂, _⟩, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩ := ih hγ
    have ⟨ha₁, ha₂⟩ := vrel_isCoreVal ha
    have ⟨hb₁, hb₂⟩ := vrel_isCoreVal hb
    exact ⟨a₁, a₂,
      ⟨coreStepStar_trans (coreStepStar_fst hs₁) (.step (.fstPair ha₁ hb₁) (.refl _)), ha₁⟩,
      ⟨coreStepStar_trans (coreStepStar_fst hs₂) (.step (.fstPair ha₂ hb₂) (.refl _)), ha₂⟩, ha⟩
  | snd _ ih =>
    obtain ⟨v₁, v₂, ⟨hs₁, _⟩, ⟨hs₂, _⟩, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩ := ih hγ
    have ⟨ha₁, ha₂⟩ := vrel_isCoreVal ha
    have ⟨hb₁, hb₂⟩ := vrel_isCoreVal hb
    exact ⟨b₁, b₂,
      ⟨coreStepStar_trans (coreStepStar_snd hs₁) (.step (.sndPair ha₁ hb₁) (.refl _)), hb₁⟩,
      ⟨coreStepStar_trans (coreStepStar_snd hs₂) (.step (.sndPair ha₂ hb₂) (.refl _)), hb₂⟩, hb⟩
  | lam _ ih =>
    refine ⟨_, _, ⟨.refl _, .lam _ _⟩, ⟨.refl _, .lam _ _⟩, .lam _ _, .lam _ _, fun a₁ a₂ ha => ?_⟩
    have ⟨ha₁, ha₂⟩ := vrel_isCoreVal ha
    obtain ⟨r₁, r₂, ⟨hs₁, hr₁⟩, ⟨hs₂, hr₂⟩, hrel⟩ := ih (γ₁ := a₁ :: γ₁) (γ₂ := a₂ :: γ₂) (by
      intro i τ' hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨a₁, a₂, rfl, rfl, ha⟩
      | succ j => exact hγ j τ' hi)
    rw [← substCore0_lift_listCoreSubst a₁ γ₁] at hs₁
    rw [← substCore0_lift_listCoreSubst a₂ γ₂] at hs₂
    exact ⟨r₁, r₂, ⟨.step (.appBeta ha₁) hs₁, hr₁⟩, ⟨.step (.appBeta ha₂) hs₂, hr₂⟩, hrel⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨f₁, f₂, ⟨hsf₁, hvf₁⟩, ⟨hsf₂, hvf₂⟩, _, _, happ⟩ := ih₁ hγ
    obtain ⟨a₁, a₂, ⟨hsa₁, hva₁⟩, ⟨hsa₂, hva₂⟩, ha⟩ := ih₂ hγ
    obtain ⟨r₁, r₂, ⟨hsr₁, hr₁⟩, ⟨hsr₂, hr₂⟩, hrel⟩ := happ a₁ a₂ ha
    exact ⟨r₁, r₂,
      ⟨coreStepStar_trans (coreStepStar_appLeft hsf₁)
        (coreStepStar_trans (coreStepStar_appRight hvf₁ hsa₁) hsr₁), hr₁⟩,
      ⟨coreStepStar_trans (coreStepStar_appLeft hsf₂)
        (coreStepStar_trans (coreStepStar_appRight hvf₂ hsa₂) hsr₂), hr₂⟩,
      hrel⟩
  | conv _ heq ih =>
    obtain ⟨v₁, v₂, he₁, he₂, hv⟩ := ih hγ
    exact ⟨v₁, v₂, he₁, he₂, (tyEquiv_vrel_iff hρ heq v₁ v₂).mp hv⟩

/-- Representation-invariant bisimulation between two `counterSig` implementations `M₁, M₂`
mediated by a binary relation `R : CExpr → CExpr → Prop` on abstract `t` values. -/
structure CounterRepInvariant (M₁ M₂ : ModExpr) (R : CExpr → CExpr → Prop) : Prop where
  -- Both implementations are evaluated module values.
  val₁ : IsModVal M₁
  val₂ : IsModVal M₂
  -- `R` relates only runtime core values.
  rel_vals : ∀ v₁ v₂, R v₁ v₂ → IsCoreVal v₁ ∧ IsCoreVal v₂
  -- Initial `zero` values exist and satisfy `R`.
  zero_rel : ∃ z₁ z₂, lookupCoreVal [M₁] (.var 0) "zero" = some z₁ ∧
    lookupCoreVal [M₂] (.var 0) "zero" = some z₂ ∧ R z₁ z₂
  -- `step` functions exist and preserve `R`.
  step_rel : ∃ s₁ s₂, lookupCoreVal [M₁] (.var 0) "step" = some s₁ ∧
    lookupCoreVal [M₂] (.var 0) "step" = some s₂ ∧ IsCoreVal s₁ ∧ IsCoreVal s₂ ∧
    ∀ a₁ a₂, R a₁ a₂ → ∃ b₁ b₂, CoreEval [M₁] (.app s₁ a₁) b₁ ∧
      CoreEval [M₂] (.app s₂ a₂) b₂ ∧ R b₁ b₂
  -- `obs` functions exist and map `R`-related values to the exact same `Nat` literal.
  obs_rel : ∃ o₁ o₂, lookupCoreVal [M₁] (.var 0) "obs" = some o₁ ∧
    lookupCoreVal [M₂] (.var 0) "obs" = some o₂ ∧ IsCoreVal o₁ ∧ IsCoreVal o₂ ∧
    ∀ a₁ a₂, R a₁ a₂ → ∃ n : Nat, CoreEval [M₁] (.app o₁ a₁) (.natLit n) ∧
      CoreEval [M₂] (.app o₂ a₂) (.natLit n)

/-- **Flagship Theorem 2 — Separate Compilation / Representation Independence (Abstraction Safety):**
If ANY client `C` typechecks against the abstract signature `counterSig` (`[counterSig] ; [] ⊢ C : Nat`),
and `M₁, M₂` are ANY two implementations related by ANY representation invariant `R`, then linking
`C` with `M₁` or `M₂` (sealed or unsealed) produces the **exact same observable `Nat` result**! -/
theorem representation_independence_counter {M₁ M₂ : ModExpr} {R : CExpr → CExpr → Prop}
    (hinv : CounterRepInvariant M₁ M₂ R) {C : CExpr} (hC : HasCoreType [counterSig] [] C .nat) :
    ∃ n : Nat,
      ProgStepStar ([], .letMod M₁ (.expr C)) ([M₁], .expr (.natLit n)) ∧
      ProgStepStar ([], .letMod M₂ (.expr C)) ([M₂], .expr (.natLit n)) ∧
      ProgStepStar ([], .letMod (.seal M₁ counterSig) (.expr C)) ([M₁], .expr (.natLit n)) ∧
      ProgStepStar ([], .letMod (.seal M₂ counterSig) (.expr C)) ([M₂], .expr (.natLit n)) := by
  let ρ : RelEnv := fun _ _ v₁ v₂ => R v₁ v₂
  have hρ : RelRespectsCtx [M₁] [M₂] [counterSig] ρ := by
    intro p t τ hm
    have hnone : lookupManifest [counterSig] p t = none := by
      cases p with
      | var k =>
        cases k with
        | zero =>
          simp only [lookupManifest, lookupSig, List.getElem?_cons_zero, Option.map_some,
            counterSig, shiftSig, substSig, substSpecList, findTypeSpec]
          by_cases ht : ("t" == t) = true <;> simp [ht]
        | succ j => simp [lookupManifest, lookupSig]
      | dot p' m =>
        have hdot : ∀ q m', lookupSig [counterSig] (.dot q m') = none := by
          intro q
          induction q with
          | var k =>
            intro m'
            cases k with
            | zero => simp [lookupSig, counterSig, shiftSig, substSig, substSpecList, findModSpec]
            | succ j => simp [lookupSig]
          | dot q' m'' ih =>
            intro m'
            change (match lookupSig [counterSig] (.dot q' m'') with
              | some (.structSig specs) => (findModSpec specs m').map (substSig0 (.dot q' m''))
              | _ => none) = none
            rw [ih m'']
        simp [lookupManifest, hdot]
    rw [hnone] at hm
    cases hm
  have hE : ModEnvRel [counterSig] [M₁] [M₂] ρ := by
    intro p x τ hv
    cases p with
    | dot p' m =>
      have hdot : ∀ q m', lookupSig [counterSig] (.dot q m') = none := by
        intro q
        induction q with
        | var k =>
          intro m'
          cases k with
          | zero => simp [lookupSig, counterSig, shiftSig, substSig, substSpecList, findModSpec]
          | succ j => simp [lookupSig]
        | dot q' m'' ih =>
          intro m'
          change (match lookupSig [counterSig] (.dot q' m'') with
            | some (.structSig specs) => (findModSpec specs m').map (substSig0 (.dot q' m''))
            | _ => none) = none
          rw [ih m'']
      simp [lookupVal, hdot] at hv
    | var k =>
      cases k with
      | succ j => simp [lookupVal, lookupSig] at hv
      | zero =>
        simp only [lookupVal, lookupSig, List.getElem?_cons_zero, Option.map_some, counterSig,
          shiftSig, substSig, substSpecList, findValSpec] at hv
        by_cases hz : ("zero" == x) = true
        · simp only [hz, ↓reduceIte, Option.some.injEq] at hv
          have hx : x = "zero" := (beq_iff_eq.mp hz).symm
          subst hx; subst hv
          obtain ⟨z₁, z₂, hz₁, hz₂, hrz⟩ := hinv.zero_rel
          have ⟨hv₁, hv₂⟩ := hinv.rel_vals z₁ z₂ hrz
          exact ⟨z₁, z₂, hz₁, hz₂, hv₁, hv₂, hrz⟩
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hv
          by_cases hs : ("step" == x) = true
          · simp only [hs, ↓reduceIte, Option.some.injEq] at hv
            have hx : x = "step" := (beq_iff_eq.mp hs).symm
            subst hx; subst hv
            obtain ⟨s₁, s₂, hs₁, hs₂, hvs₁, hvs₂, hstep⟩ := hinv.step_rel
            refine ⟨s₁, s₂, hs₁, hs₂, hvs₁, hvs₂, fun a₁ a₂ ⟨_, _, ha⟩ => ?_⟩
            obtain ⟨b₁, b₂, he₁, he₂, hrb⟩ := hstep a₁ a₂ ha
            have ⟨hvb₁, hvb₂⟩ := hinv.rel_vals b₁ b₂ hrb
            exact ⟨b₁, b₂, he₁, he₂, hvb₁, hvb₂, hrb⟩
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv
            by_cases ho : ("obs" == x) = true
            · simp only [ho, ↓reduceIte, Option.some.injEq] at hv
              have hx : x = "obs" := (beq_iff_eq.mp ho).symm
              subst hx; subst hv
              obtain ⟨o₁, o₂, ho₁, ho₂, hvo₁, hvo₂, hobs⟩ := hinv.obs_rel
              refine ⟨o₁, o₂, ho₁, ho₂, hvo₁, hvo₂, fun a₁ a₂ ⟨_, _, ha⟩ => ?_⟩
              obtain ⟨n, he₁, he₂⟩ := hobs a₁ a₂ ha
              exact ⟨.natLit n, .natLit n, he₁, he₂, ⟨n, rfl, rfl⟩⟩
            · simp [ho] at hv
  have hfund := fundamental_logical_relation hρ hE hC (γ₁ := []) (γ₂ := []) (by intro i τ hi; simp at hi)
  simp only [substCore_nil] at hfund
  obtain ⟨v₁, v₂, ⟨hc₁, _⟩, ⟨hc₂, _⟩, ⟨n, rfl, rfl⟩⟩ := hfund
  refine ⟨n,
    .step (.letModBind hinv.val₁) (progStepStar_of_coreStepStar hc₁),
    .step (.letModBind hinv.val₂) (progStepStar_of_coreStepStar hc₂),
    .step (.letModStep (.sealErase hinv.val₁))
      (.step (.letModBind hinv.val₁) (progStepStar_of_coreStepStar hc₁)),
    .step (.letModStep (.sealErase hinv.val₂))
      (.step (.letModBind hinv.val₂) (progStepStar_of_coreStepStar hc₂))⟩

/-! ### Five Concrete Implementations of `counterSig` and Three Representation-Independence Corollaries -/

/-- Implementation 1 (`Nat`): `type t = Nat; zero = 0; step = λx. succ x; obs = λx. x`. -/
def counterNatMod : ModExpr :=
  .structE
    (.typeDef "t" .nat
      (.valDef "zero" (.natLit 0)
        (.valDef "step" (.lam .nat (.succ (.var 0)))
          (.valDef "obs" (.lam .nat (.var 0))
            .nil))))

/-- Concrete manifest signature of `counterNatMod`. -/
def counterNatSig : Sig :=
  .structSig
    (.manType "t" .nat
      (.valSpec "zero" .nat
        (.valSpec "step" (.arr .nat .nat)
          (.valSpec "obs" (.arr .nat .nat)
            .nil))))

/-- Implementation 2 (shifted `Nat`): `type t = Nat; zero = 1; step = λx. succ x; obs = λx. pred x`. -/
def counterShiftedMod : ModExpr :=
  .structE
    (.typeDef "t" .nat
      (.valDef "zero" (.natLit 1)
        (.valDef "step" (.lam .nat (.succ (.var 0)))
          (.valDef "obs" (.lam .nat (.pred (.var 0)))
            .nil))))

/-- Implementation 3 (`Nat × Bool`): `type t = Nat × Bool; zero = (0, false);
step = λp. (succ (fst p), ¬(snd p)); obs = λp. fst p`. -/
def counterPairMod : ModExpr :=
  .structE
    (.typeDef "t" (.prod .nat .bool)
      (.valDef "zero" (.pair (.natLit 0) (.boolLit false))
        (.valDef "step" (.lam (.prod .nat .bool)
            (.pair (.succ (.fst (.var 0)))
              (.ifE (.snd (.var 0)) (.boolLit false) (.boolLit true))))
          (.valDef "obs" (.lam (.prod .nat .bool) (.fst (.var 0)))
            .nil))))

/-- Implementation 4 (parity toggle in `Nat`): `type t = Nat; zero = 0;
step = λx. if isZero x then 1 else 0; obs = λx. x`. -/
def toggleNatMod : ModExpr :=
  .structE
    (.typeDef "t" .nat
      (.valDef "zero" (.natLit 0)
        (.valDef "step" (.lam .nat (.ifE (.isZero (.var 0)) (.natLit 1) (.natLit 0)))
          (.valDef "obs" (.lam .nat (.var 0))
            .nil))))

/-- Implementation 5 (parity toggle in `Bool`): `type t = Bool; zero = false;
step = λb. if b then false else true; obs = λb. if b then 1 else 0`. -/
def toggleBoolMod : ModExpr :=
  .structE
    (.typeDef "t" .bool
      (.valDef "zero" (.boolLit false)
        (.valDef "step" (.lam .bool (.ifE (.var 0) (.boolLit false) (.boolLit true)))
          (.valDef "obs" (.lam .bool (.ifE (.var 0) (.natLit 1) (.natLit 0)))
            .nil))))

/-- Helper: any concrete `structSig [manType "t" τ, valSpec "zero" τ, valSpec "step" (τ → τ),
valSpec "obs" (τ → nat)]` (with closed `τ`) is a subtype of `counterSig`. -/
theorem subSig_concrete_counter (τ : CTy) (hclosed : substCTy0 (.var 0) τ = τ) :
    SubSig []
      (.structSig
        (.manType "t" τ
          (.valSpec "zero" τ
            (.valSpec "step" (.arr τ τ)
              (.valSpec "obs" (.arr τ .nat) .nil)))))
      counterSig := by
  have heq_t : TyEquiv
      [.structSig (.manType "t" τ (.valSpec "zero" τ
        (.valSpec "step" (.arr τ τ) (.valSpec "obs" (.arr τ .nat) .nil))))]
      (.proj (.var 0) "t") τ := by
    apply TyEquiv.manifest
    simp [lookupManifest, lookupSig, shiftSig, substSig, substSpecList, findTypeSpec, substCTy0,
      substCTy_comp]
    have hid : ∀ k, compModSubst (subst0ModSubst (.var 0)) (liftModSubst (shiftModSubst 1)) k =
        idModSubst k := compModSubst_subst0_var0_lift_shift1
    rw [substCTy_congr hid τ, substCTy_id]
  have heq_sym : TyEquiv _ τ (.proj (.var 0) "t") := .symm heq_t
  -- Note: `hclosed` is preserved for external clarity; `heq_sym` already uses `idModSubst`.
  let _ := hclosed
  apply SubSig.structSub
  · intro t ht
    simp only [findTypeSpec] at ht
    by_cases h : ("t" == t) = true
    · exact ⟨some τ, by simp [findTypeSpec, h]⟩
    · simp [h] at ht
  · intro t τ₂ ht
    simp only [findTypeSpec] at ht
    by_cases h : ("t" == t) = true <;> simp [h] at ht
  · intro x τ₂ hx
    simp only [findValSpec] at hx
    by_cases hz : ("zero" == x) = true
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      exact ⟨τ, by simp [findValSpec, hz], heq_sym⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases hs : ("step" == x) = true
      · simp only [hs, ↓reduceIte, Option.some.injEq] at hx
        subst hx
        exact ⟨.arr τ τ, by simp [findValSpec, hz, hs], .arrCong heq_sym heq_sym⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases ho : ("obs" == x) = true
        · simp only [ho, ↓reduceIte, Option.some.injEq] at hx
          subst hx
          exact ⟨.arr τ .nat, by simp [findValSpec, hz, hs, ho], .arrCong heq_sym (.refl .nat)⟩
        · simp [ho] at hx
  · intro m Sm hm
    simp [findModSpec] at hm
  · intro m S₁ Sm hm _
    simp [findModSpec] at hm

/-- `counterNatMod` satisfies its concrete manifest signature `counterNatSig`. -/
theorem hasModType_counterNatMod_concrete : HasModType [] counterNatMod counterNatSig := by
  exact .structIntro (.typeDef (.valDef (.natLit 0) (.valDef (.lam (.succ (.var rfl)))
    (.valDef (.lam (τ₁ := .nat) (τ₂ := .nat) (.var rfl)) .nil))))

/-- `counterNatMod` implements abstract `counterSig`. -/
theorem hasModType_counterNatMod : HasModType [] counterNatMod counterSig :=
  .sub hasModType_counterNatMod_concrete (subSig_concrete_counter .nat rfl) noSelfManSig_counterSig

/-- `counterShiftedMod` implements abstract `counterSig`. -/
theorem hasModType_counterShiftedMod : HasModType [] counterShiftedMod counterSig :=
  .sub (.structIntro (.typeDef (.valDef (.natLit 1) (.valDef (.lam (.succ (.var rfl)))
    (.valDef (.lam (.pred (.var rfl))) .nil)))))
    (subSig_concrete_counter .nat rfl) noSelfManSig_counterSig

/-- `counterPairMod` implements abstract `counterSig` with `type t = Nat × Bool`. -/
theorem hasModType_counterPairMod : HasModType [] counterPairMod counterSig :=
  .sub (.structIntro (.typeDef (.valDef (.pair (.natLit 0) (.boolLit false))
    (.valDef (.lam (.pair (.succ (.fst (.var rfl)))
      (.ifE (.snd (.var rfl)) (.boolLit false) (.boolLit true))))
      (.valDef (.lam (τ₁ := .prod .nat .bool) (τ₂ := .nat) (.fst (.var rfl))) .nil)))))
    (subSig_concrete_counter (.prod .nat .bool) rfl) noSelfManSig_counterSig

/-- `toggleNatMod` implements abstract `counterSig` with `type t = Nat`. -/
theorem hasModType_toggleNatMod : HasModType [] toggleNatMod counterSig :=
  .sub (.structIntro (.typeDef (.valDef (.natLit 0)
    (.valDef (.lam (.ifE (.isZero (.var rfl)) (.natLit 1) (.natLit 0)))
      (.valDef (.lam (τ₁ := .nat) (τ₂ := .nat) (.var rfl)) .nil)))))
    (subSig_concrete_counter .nat rfl) noSelfManSig_counterSig

/-- `toggleBoolMod` implements abstract `counterSig` with `type t = Bool`. -/
theorem hasModType_toggleBoolMod : HasModType [] toggleBoolMod counterSig :=
  .sub (.structIntro (.typeDef (.valDef (.boolLit false)
    (.valDef (.lam (.ifE (.var rfl) (.boolLit false) (.boolLit true)))
      (.valDef (.lam (.ifE (.var rfl) (.natLit 1) (.natLit 0))) .nil)))))
    (subSig_concrete_counter .bool rfl) noSelfManSig_counterSig

/-- **Representation Independence Corollary 1 (`Nat` vs. Shifted `Nat`):**
Every client typed against `counterSig` yields the exact same `Nat` result when linked against
`counterNatMod` (`0, +1, id`) or `counterShiftedMod` (`1, +1, pred`). -/
theorem rep_indep_nat_vs_shifted {C : CExpr} (hC : HasCoreType [counterSig] [] C .nat) :
    ∃ n : Nat,
      ProgStepStar ([], .letMod counterNatMod (.expr C)) ([counterNatMod], .expr (.natLit n)) ∧
      ProgStepStar ([], .letMod counterShiftedMod (.expr C))
        ([counterShiftedMod], .expr (.natLit n)) := by
  have hinv : CounterRepInvariant counterNatMod counterShiftedMod
      (fun v₁ v₂ => ∃ k : Nat, v₁ = .natLit k ∧ v₂ = .natLit (k + 1)) := by
    refine ⟨.structE (.typeDef _ _ (.valDef _ (.natLit 0) (.valDef _ (.lam _ _)
              (.valDef _ (.lam _ _) .nil)))),
            .structE (.typeDef _ _ (.valDef _ (.natLit 1) (.valDef _ (.lam _ _)
              (.valDef _ (.lam _ _) .nil)))),
            ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨k, rfl, rfl⟩; exact ⟨.natLit k, .natLit (k + 1)⟩
    · exact ⟨.natLit 0, .natLit 1, rfl, rfl, ⟨0, rfl, rfl⟩⟩
    · refine ⟨_, _, rfl, rfl, .lam _ _, .lam _ _, ?_⟩
      rintro _ _ ⟨k, rfl, rfl⟩
      exact ⟨.natLit (k + 1), .natLit (k + 2),
        ⟨.step (.appBeta (.natLit k)) (.step (.succNat k) (.refl _)), .natLit _⟩,
        ⟨.step (.appBeta (.natLit (k + 1))) (.step (.succNat (k + 1)) (.refl _)), .natLit _⟩,
        ⟨k + 1, rfl, rfl⟩⟩
    · refine ⟨_, _, rfl, rfl, .lam _ _, .lam _ _, ?_⟩
      rintro _ _ ⟨k, rfl, rfl⟩
      exact ⟨k,
        ⟨.step (.appBeta (.natLit k)) (.refl _), .natLit k⟩,
        ⟨.step (.appBeta (.natLit (k + 1))) (.step (.predNat (k + 1)) (.refl _)), .natLit k⟩⟩
  obtain ⟨n, h₁, h₂, _, _⟩ := representation_independence_counter hinv hC
  exact ⟨n, h₁, h₂⟩

/-- **Representation Independence Corollary 2 (`Nat` vs. `Nat × Bool`):**
Every client typed against `counterSig` yields the exact same `Nat` result when linked against
`counterNatMod` (`type t = Nat`) or `counterPairMod` (`type t = Nat × Bool`). -/
theorem rep_indep_nat_vs_pair {C : CExpr} (hC : HasCoreType [counterSig] [] C .nat) :
    ∃ n : Nat,
      ProgStepStar ([], .letMod counterNatMod (.expr C)) ([counterNatMod], .expr (.natLit n)) ∧
      ProgStepStar ([], .letMod counterPairMod (.expr C)) ([counterPairMod], .expr (.natLit n)) := by
  have hinv : CounterRepInvariant counterNatMod counterPairMod
      (fun v₁ v₂ => ∃ (k : Nat) (b : Bool), v₁ = .natLit k ∧ v₂ = .pair (.natLit k) (.boolLit b)) := by
    refine ⟨.structE (.typeDef _ _ (.valDef _ (.natLit 0) (.valDef _ (.lam _ _)
              (.valDef _ (.lam _ _) .nil)))),
            .structE (.typeDef _ _ (.valDef _ (.pair (.natLit 0) (.boolLit false))
              (.valDef _ (.lam _ _) (.valDef _ (.lam _ _) .nil)))),
            ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨k, b, rfl, rfl⟩; exact ⟨.natLit k, .pair (.natLit k) (.boolLit b)⟩
    · exact ⟨.natLit 0, .pair (.natLit 0) (.boolLit false), rfl, rfl, ⟨0, false, rfl, rfl⟩⟩
    · refine ⟨_, _, rfl, rfl, .lam _ _, .lam _ _, ?_⟩
      rintro _ _ ⟨k, b, rfl, rfl⟩
      refine ⟨.natLit (k + 1), .pair (.natLit (k + 1)) (.boolLit (!b)),
        ⟨.step (.appBeta (.natLit k)) (.step (.succNat k) (.refl _)), .natLit _⟩,
        ⟨?_, .pair (.natLit _) (.boolLit _)⟩, ⟨k + 1, !b, rfl, rfl⟩⟩
      have hvpair : IsCoreVal (.pair (.natLit k) (.boolLit b)) := .pair (.natLit k) (.boolLit b)
      apply CoreStepStar.step (.appBeta hvpair)
      apply CoreStepStar.step (.pairLeft (.succStep (.fstPair (.natLit k) (.boolLit b))))
      apply CoreStepStar.step (.pairLeft (.succNat k))
      apply CoreStepStar.step (.pairRight (.natLit (k + 1))
        (.ifStep (.sndPair (.natLit k) (.boolLit b))))
      cases b with
      | true => exact .step (.pairRight (.natLit (k + 1)) (.ifTrue _ _)) (.refl _)
      | false => exact .step (.pairRight (.natLit (k + 1)) (.ifFalse _ _)) (.refl _)
    · refine ⟨_, _, rfl, rfl, .lam _ _, .lam _ _, ?_⟩
      rintro _ _ ⟨k, b, rfl, rfl⟩
      exact ⟨k,
        ⟨.step (.appBeta (.natLit k)) (.refl _), .natLit k⟩,
        ⟨.step (.appBeta (.pair (.natLit k) (.boolLit b)))
          (.step (.fstPair (.natLit k) (.boolLit b)) (.refl _)), .natLit k⟩⟩
  obtain ⟨n, h₁, h₂, _, _⟩ := representation_independence_counter hinv hC
  exact ⟨n, h₁, h₂⟩

/-- **Representation Independence Corollary 3 (`Nat` vs. `Bool`):**
Every client typed against `counterSig` yields the exact same `Nat` result when linked against
`toggleNatMod` (`type t = Nat`) or `toggleBoolMod` (`type t = Bool`). -/
theorem rep_indep_nat_vs_bool {C : CExpr} (hC : HasCoreType [counterSig] [] C .nat) :
    ∃ n : Nat,
      ProgStepStar ([], .letMod toggleNatMod (.expr C)) ([toggleNatMod], .expr (.natLit n)) ∧
      ProgStepStar ([], .letMod toggleBoolMod (.expr C)) ([toggleBoolMod], .expr (.natLit n)) := by
  have hinv : CounterRepInvariant toggleNatMod toggleBoolMod
      (fun v₁ v₂ => (v₁ = .natLit 0 ∧ v₂ = .boolLit false) ∨
                    (v₁ = .natLit 1 ∧ v₂ = .boolLit true)) := by
    refine ⟨.structE (.typeDef _ _ (.valDef _ (.natLit 0) (.valDef _ (.lam _ _)
              (.valDef _ (.lam _ _) .nil)))),
            .structE (.typeDef _ _ (.valDef _ (.boolLit false) (.valDef _ (.lam _ _)
              (.valDef _ (.lam _ _) .nil)))),
            ?_, ?_, ?_, ?_⟩
    · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.natLit 0, .boolLit false⟩
      · exact ⟨.natLit 1, .boolLit true⟩
    · exact ⟨.natLit 0, .boolLit false, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨_, _, rfl, rfl, .lam _ _, .lam _ _, ?_⟩
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.natLit 1, .boolLit true,
          ⟨.step (.appBeta (.natLit 0)) (.step (.ifStep (.isZeroNat 0))
            (.step (.ifTrue _ _) (.refl _))), .natLit 1⟩,
          ⟨.step (.appBeta (.boolLit false)) (.step (.ifFalse _ _) (.refl _)), .boolLit true⟩,
          Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨.natLit 0, .boolLit false,
          ⟨.step (.appBeta (.natLit 1)) (.step (.ifStep (.isZeroNat 1))
            (.step (.ifFalse _ _) (.refl _))), .natLit 0⟩,
          ⟨.step (.appBeta (.boolLit true)) (.step (.ifTrue _ _) (.refl _)), .boolLit false⟩,
          Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨_, _, rfl, rfl, .lam _ _, .lam _ _, ?_⟩
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0,
          ⟨.step (.appBeta (.natLit 0)) (.refl _), .natLit 0⟩,
          ⟨.step (.appBeta (.boolLit false)) (.step (.ifFalse _ _) (.refl _)), .natLit 0⟩⟩
      · exact ⟨1,
          ⟨.step (.appBeta (.natLit 1)) (.refl _), .natLit 1⟩,
          ⟨.step (.appBeta (.boolLit true)) (.step (.ifTrue _ _) (.refl _)), .natLit 1⟩⟩
  obtain ⟨n, h₁, h₂, _, _⟩ := representation_independence_counter hinv hC
  exact ⟨n, h₁, h₂⟩

/-! ## Section 4: Flagship Theorem 3 — Strengthening & Sealing Sharpness + Kernel Traces -/

/-- Module typing WITHOUT Leroy's signature strengthening on paths (`HasModTypeNoStr`):
`.path p` receives only its un-strengthened signature `S` instead of `strengthenSig S p`. -/
inductive HasModTypeNoStr : ModCtx → ModExpr → Sig → Prop where
  | path {Γ : ModCtx} {p : ModPath} {S : Sig} :
      lookupSig Γ p = some S → HasModTypeNoStr Γ (.path p) S
  | sub {Γ : ModCtx} {M : ModExpr} {S₁ S₂ : Sig} :
      HasModTypeNoStr Γ M S₁ → SubSig Γ S₁ S₂ → HasModTypeNoStr Γ M S₂

/-- Program typing WITHOUT signature strengthening on module aliases (`HasProgTypeNoStr`). -/
inductive HasProgTypeNoStr : ModCtx → Prog → CTy → Prop where
  | expr {Γ : ModCtx} {e : CExpr} {τ : CTy} :
      HasCoreType Γ [] e τ → HasProgTypeNoStr Γ (.expr e) τ
  | letMod {Γ : ModCtx} {M : ModExpr} {S : Sig} {body : Prog} {τ : CTy} :
      HasModTypeNoStr Γ M S →
      HasProgTypeNoStr (S :: Γ) body (shiftCTy 1 τ) →
      HasProgTypeNoStr Γ (.letMod M body) τ

/-- Alias-sharing core expression `X.step Y.zero` (with `Y = var 0`, `X = var 1`). -/
def aliasSharingStep : CExpr :=
  .app (.modVal (.var 1) "step") (.modVal (.var 0) "zero")

/-- Alias-sharing program `module Y = X in X.obs (X.step Y.zero)` under `[counterSig]`. -/
def aliasSharingProg : Prog :=
  .letMod (.path (.var 0)) (.expr (.app (.modVal (.var 1) "obs") aliasSharingStep))

/-- **Flagship Theorem 3a — Strengthening Boundary Sharpness:**
1. **With Strengthening (`S / X`):** binding `module Y = X` gives `Y : counterSig / X`, exposing
   `Y.t ≡ X.t`, so `aliasSharingProg` (`module Y = X in X.obs (X.step Y.zero)`) **TYPECHECKS** at `Nat`.
2. **Without Strengthening:** in `[counterSig, counterSig]`, `Y.t ≢ X.t`, `X.step Y.zero` is
   **REJECTED AT EVERY TYPE**, and `HasProgTypeNoStr [counterSig] aliasSharingProg τ` fails for
   **EVERY `τ`**! -/
theorem strengthening_boundary_sharpness :
    HasProgType [counterSig] aliasSharingProg .nat ∧
    (¬ TyEquiv [counterSig, counterSig] (.proj (.var 0) "t") (.proj (.var 1) "t")) ∧
    (∀ τ : CTy, ¬ HasCoreType [counterSig, counterSig] [] aliasSharingStep τ) ∧
    (∀ τ : CTy, ¬ HasProgTypeNoStr [counterSig] aliasSharingProg τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) With strengthening, `aliasSharingProg` typechecks at `.nat`.
    have hpath : HasModType [counterSig] (.path (.var 0)) (strengthenSig counterSig (.var 0)) :=
      .path rfl
    apply HasProgType.letMod hpath
    apply HasProgType.expr
    have hshare : TyEquiv [strengthenSig counterSig (.var 0), counterSig]
        (.proj (.var 0) "t") (.proj (.var 1) "t") :=
      strengthenSig_alias_sharing (Γ := [counterSig]) (p := .var 0) (t := "t") rfl
    have hzero : HasCoreType [strengthenSig counterSig (.var 0), counterSig] []
        (.modVal (.var 0) "zero") (.proj (.var 1) "t") :=
      .conv (.modVal rfl) hshare
    have hstep : HasCoreType [strengthenSig counterSig (.var 0), counterSig] []
        (.modVal (.var 1) "step") (.arr (.proj (.var 1) "t") (.proj (.var 1) "t")) :=
      .modVal rfl
    have hobs : HasCoreType [strengthenSig counterSig (.var 0), counterSig] []
        (.modVal (.var 1) "obs") (.arr (.proj (.var 1) "t") .nat) :=
      .modVal rfl
    exact .app hobs (.app hstep hzero)
  · -- (2) Without strengthening, `Y.t ≢ X.t` in `[counterSig, counterSig]`.
    intro heq
    have hwf : WfCtx [counterSig, counterSig] := ⟨noSelfManSig_counterSig, noSelfManSig_counterSig, trivial⟩
    have hnorm := tyEquiv_normCTy_eq hwf heq
    have hneq : normCTy [counterSig, counterSig] (.proj (.var 0) "t") ≠
        normCTy [counterSig, counterSig] (.proj (.var 1) "t") := by decide
    exact hneq hnorm
  · -- (3) Without strengthening, `X.step Y.zero` is rejected at every type.
    intro τ ht
    obtain ⟨τ₁, τ₂, hstep, hzero, _⟩ := hasCoreType_app_inv ht
    obtain ⟨τs, hls, heqs⟩ := hasCoreType_modVal_inv hstep
    obtain ⟨τz, hlz, heqz⟩ := hasCoreType_modVal_inv hzero
    have hτs : τs = .arr (.proj (.var 1) "t") (.proj (.var 1) "t") := by
      simpa [lookupVal, lookupSig, counterSig, shiftSig, substSig, substSpecList, findValSpec,
        substCTy0, substCTy, substPath, subst0ModSubst, shiftModSubst, liftModSubst] using hls.symm
    have hτz : τz = .proj (.var 0) "t" := by
      simpa [lookupVal, lookupSig, counterSig, shiftSig, substSig, substSpecList, findValSpec,
        substCTy0, substCTy, substPath, subst0ModSubst, shiftModSubst, liftModSubst] using hlz.symm
    subst hτs; subst hτz
    have hwf : WfCtx [counterSig, counterSig] := ⟨noSelfManSig_counterSig, noSelfManSig_counterSig, trivial⟩
    have ⟨hdom, _⟩ := tyEquiv_arr_inj hwf heqs
    have hshare : TyEquiv [counterSig, counterSig] (.proj (.var 0) "t") (.proj (.var 1) "t") :=
      .trans heqz (.symm hdom)
    have hnorm := tyEquiv_normCTy_eq hwf hshare
    have hneq : normCTy [counterSig, counterSig] (.proj (.var 0) "t") ≠
        normCTy [counterSig, counterSig] (.proj (.var 1) "t") := by decide
    exact hneq hnorm
  · -- (4) No `HasProgTypeNoStr` derivation exists for `aliasSharingProg` at any `τ`.
    intro τ ht
    cases ht with
    | letMod hM hbody =>
      rename_i S_alias
      cases hbody with
      | expr he =>
        have hsub : SubSig [counterSig] counterSig S_alias := by
          clear he
          generalize hM_eq : ModExpr.path (.var 0) = M at hM
          induction hM with
          | path hp =>
            cases hM_eq
            rename_i S_p
            have hseq : S_p = counterSig := by
              cases hp
              rfl
            subst hseq
            exact subSig_refl counterSig [counterSig]
          | sub _ hs ih => exact subSig_trans (ih hM_eq) hs
        have hctx : CtxSub [counterSig, counterSig] [S_alias, counterSig] :=
          .cons (ctxSub_refl [counterSig]) hsub
        have he' := hasCoreType_narrow he hctx
        obtain ⟨_, _, _, hstepArg, _⟩ := hasCoreType_app_inv he'
        -- Contradicts part (3): `aliasSharingStep` is untypable in `[counterSig, counterSig]`.
        obtain ⟨τ₁, τ₂, hstep, hzero, _⟩ := hasCoreType_app_inv hstepArg
        obtain ⟨τs, hls, heqs⟩ := hasCoreType_modVal_inv hstep
        obtain ⟨τz, hlz, heqz⟩ := hasCoreType_modVal_inv hzero
        have hτs : τs = .arr (.proj (.var 1) "t") (.proj (.var 1) "t") := by
          simpa [lookupVal, lookupSig, counterSig, shiftSig, substSig, substSpecList, findValSpec,
            substCTy0, substCTy, substPath, subst0ModSubst, shiftModSubst, liftModSubst] using hls.symm
        have hτz : τz = .proj (.var 0) "t" := by
          simpa [lookupVal, lookupSig, counterSig, shiftSig, substSig, substSpecList, findValSpec,
            substCTy0, substCTy, substPath, subst0ModSubst, shiftModSubst, liftModSubst] using hlz.symm
        subst hτs; subst hτz
        have hwf : WfCtx [counterSig, counterSig] :=
          ⟨noSelfManSig_counterSig, noSelfManSig_counterSig, trivial⟩
        have ⟨hdom, _⟩ := tyEquiv_arr_inj hwf heqs
        have hshare : TyEquiv [counterSig, counterSig] (.proj (.var 0) "t") (.proj (.var 1) "t") :=
          .trans heqz (.symm hdom)
        have hnorm := tyEquiv_normCTy_eq hwf hshare
        have hneq : normCTy [counterSig, counterSig] (.proj (.var 0) "t") ≠
            normCTy [counterSig, counterSig] (.proj (.var 1) "t") := by decide
        exact hneq hnorm

/-- **Flagship Theorem 3b — Sealing Opacity Sharpness:**
Sealing `(counterNatMod : counterSig)` succeeds, strictly hides `t ≡ Nat`, blocks reverse
subtyping `counterSig <: counterNatSig`, and rejects `succ (M.zero)` at every type — whereas
unsealed `counterNatSig` accepts `succ (M.zero) : Nat`. -/
theorem sealing_opacity_sharpness :
    HasModType [] (.seal counterNatMod counterSig) counterSig ∧
    (¬ SubSig [] counterSig counterNatSig) ∧
    (¬ TyEquiv [counterSig] (.proj (.var 0) "t") .nat) ∧
    (∀ τ : CTy, ¬ HasCoreType [counterSig] [] (.succ (.modVal (.var 0) "zero")) τ) ∧
    HasCoreType [counterNatSig] [] (.succ (.modVal (.var 0) "zero")) .nat := by
  refine ⟨.sealIntro hasModType_counterNatMod_concrete (subSig_concrete_counter .nat rfl)
            noSelfManSig_counterSig, ?_, ?_, ?_, ?_⟩
  · intro hsub
    cases hsub with
    | structSub _ hman _ _ _ =>
      obtain ⟨τ₁, hf₁, _⟩ := hman "t" .nat rfl
      simp [findTypeSpec] at hf₁
  · intro heq
    have hwf : WfCtx [counterSig] := ⟨noSelfManSig_counterSig, trivial⟩
    have hnorm := tyEquiv_normCTy_eq hwf heq
    have hneq : normCTy [counterSig] (.proj (.var 0) "t") ≠ normCTy [counterSig] .nat := by decide
    exact hneq hnorm
  · intro τ ht
    obtain ⟨hzero, _⟩ := hasCoreType_succ_inv ht
    obtain ⟨τ₀, hlv, heq⟩ := hasCoreType_modVal_inv hzero
    have hτ₀ : τ₀ = .proj (.var 0) "t" := by
      simpa [lookupVal, lookupSig, counterSig, shiftSig, substSig, substSpecList, findValSpec,
        substCTy0, substCTy, substPath, subst0ModSubst, shiftModSubst, liftModSubst] using hlv.symm
    subst hτ₀
    have hwf : WfCtx [counterSig] := ⟨noSelfManSig_counterSig, trivial⟩
    have hnorm := tyEquiv_normCTy_eq hwf heq
    have hneq : normCTy [counterSig] (.proj (.var 0) "t") ≠ normCTy [counterSig] .nat := by decide
    exact hneq hnorm
  · exact .succ (.modVal rfl)

/-! ### Concrete `DoubleCounter` & `MakeSet` Functors and Kernel-Verified `rfl` Traces -/

/-- Counter-doubler functor: `functor (X : counterSig) => struct type t = X.t; val zero = X.zero;
val step = λx:X.t. X.step (X.step x); val obs = X.obs end`. -/
def doubleCounterFunctor : ModExpr :=
  .functorE counterSig
    (.structE
      (.typeDef "t" (.proj (.var 0) "t")
        (.valDef "zero" (.modVal (.var 0) "zero")
          (.valDef "step" (.lam (.proj (.var 0) "t")
              (.app (.modVal (.var 0) "step") (.app (.modVal (.var 0) "step") (.var 0))))
            (.valDef "obs" (.modVal (.var 0) "obs")
              .nil)))))

/-- Dependent signature of `doubleCounterFunctor`: exposes `type t = X.t` manifestly! -/
def doubleCounterSig : Sig :=
  .functorSig counterSig
    (.structSig
      (.manType "t" (.proj (.var 1) "t")
        (.valSpec "zero" (.proj (.var 1) "t")
          (.valSpec "step" (.arr (.proj (.var 1) "t") (.proj (.var 1) "t"))
            (.valSpec "obs" (.arr (.proj (.var 1) "t") .nat)
              .nil)))))

/-- `doubleCounterFunctor` is well-typed at `doubleCounterSig`. -/
theorem hasModType_doubleCounterFunctor : HasModType [] doubleCounterFunctor doubleCounterSig := by
  apply HasModType.functorIntro noSelfManSig_counterSig
  apply HasModType.structIntro
  apply HasItemsType.typeDef
  apply HasItemsType.valDef (τ := .proj (.var 0) "t") (.modVal rfl)
  apply HasItemsType.valDef (τ := .arr (.proj (.var 0) "t") (.proj (.var 0) "t"))
    (.lam (.app (.modVal rfl) (.app (.modVal rfl) (.var rfl))))
  apply HasItemsType.valDef (τ := .arr (.proj (.var 0) "t") .nat) (.modVal rfl)
  exact .nil

/-- Ordered-element signature `ordSig = sig type t; val eq : t → t → Bool end`. -/
def ordSig : Sig :=
  .structSig
    (.absType "t"
      (.valSpec "eq" (.arr (.proj (.var 0) "t") (.arr (.proj (.var 0) "t") .bool))
        .nil))

/-- Concrete `Nat` equality module `natOrdMod` using `isZero` on `0` for `Nat` keys (`eq 0 0 = true`). -/
def natOrdMod : ModExpr :=
  .structE
    (.typeDef "t" .nat
      (.valDef "eq" (.lam .nat (.lam .nat
          (.ifE (.isZero (.var 1)) (.isZero (.var 0))
            (.ifE (.isZero (.var 0)) (.boolLit false)
              (.isZero (.pred (.var 1)))))))
        .nil))

/-- Classic ML `MakeSet` functor: `functor (Ord : ordSig) => struct type elem = Ord.t;
type set = Ord.t → Bool; val empty = λ_. false; val singleton = λx. λy. Ord.eq x y;
val mem = λx. λs. s x end`. -/
def makeSetFunctor : ModExpr :=
  .functorE ordSig
    (.structE
      (.typeDef "elem" (.proj (.var 0) "t")
        (.typeDef "set" (.arr (.proj (.var 0) "t") .bool)
          (.valDef "empty" (.lam (.proj (.var 0) "t") (.boolLit false))
            (.valDef "singleton" (.lam (.proj (.var 0) "t") (.lam (.proj (.var 0) "t")
                (.app (.app (.modVal (.var 0) "eq") (.var 1)) (.var 0))))
              (.valDef "mem" (.lam (.proj (.var 0) "t") (.lam (.arr (.proj (.var 0) "t") .bool)
                  (.app (.var 0) (.var 1))))
                .nil))))))

/-- Dependent signature of `makeSetFunctor`: exposes `type elem = Ord.t` manifestly! -/
def makeSetSig : Sig :=
  .functorSig ordSig
    (.structSig
      (.manType "elem" (.proj (.var 1) "t")
        (.manType "set" (.arr (.proj (.var 1) "t") .bool)
          (.valSpec "empty" (.arr (.proj (.var 1) "t") .bool)
            (.valSpec "singleton" (.arr (.proj (.var 1) "t") (.arr (.proj (.var 1) "t") .bool))
              (.valSpec "mem" (.arr (.proj (.var 1) "t")
                (.arr (.arr (.proj (.var 1) "t") .bool) .bool))
                .nil))))))

/-- `makeSetFunctor` is well-typed at `makeSetSig`. -/
theorem hasModType_makeSetFunctor : HasModType [] makeSetFunctor makeSetSig := by
  have hnoOrd : NoSelfManSig ordSig := trivial
  apply HasModType.functorIntro hnoOrd
  apply HasModType.structIntro
  apply HasItemsType.typeDef
  apply HasItemsType.typeDef
  apply HasItemsType.valDef (τ := .arr (.proj (.var 0) "t") .bool) (.lam (.boolLit false))
  apply HasItemsType.valDef (τ := .arr (.proj (.var 0) "t") (.arr (.proj (.var 0) "t") .bool))
    (.lam (.lam (.app (.app (.modVal rfl) (.var rfl)) (.var rfl))))
  apply HasItemsType.valDef
    (τ := .arr (.proj (.var 0) "t") (.arr (.arr (.proj (.var 0) "t") .bool) .bool))
    (.lam (.lam (.app (.var rfl) (.var rfl))))
  exact .nil

/-- Linked program applying `doubleCounterFunctor` to a sealed counter `M` and stepping twice. -/
def doubleCounterProg (M : ModExpr) : Prog :=
  .letMod (.seal M counterSig)
    (.letMod doubleCounterFunctor
      (.letMod (.app (.path (.var 0)) (.var 1))
        (.expr (.app (.modVal (.var 0) "obs")
          (.app (.modVal (.var 0) "step")
            (.app (.modVal (.var 0) "step") (.modVal (.var 0) "zero")))))))

/-- Linked program binding a sealed toggle counter `M` and stepping 3 times. -/
def toggleThreeProg (M : ModExpr) : Prog :=
  .letMod (.seal M counterSig)
    (.expr (.app (.modVal (.var 0) "obs")
      (.app (.modVal (.var 0) "step")
        (.app (.modVal (.var 0) "step")
          (.app (.modVal (.var 0) "step") (.modVal (.var 0) "zero"))))))

/-- Linked `MakeSet(natOrdMod)` program testing `mem 0 (singleton 0)` and `mem 1 (singleton 0)`. -/
def makeSetQueryProg (q : Nat) : Prog :=
  .letMod natOrdMod
    (.letMod makeSetFunctor
      (.letMod (.app (.path (.var 0)) (.var 1))
        (.expr (.app (.app (.modVal (.var 0) "mem") (.natLit q))
          (.app (.modVal (.var 0) "singleton") (.natLit 0))))))

/-- **Flagship Theorem 3c — Kernel-Verified `rfl` Functor & Separate-Compilation Traces:**
Six concrete kernel-checked execution traces covering:
1. `DoubleCounter(counterNatMod)` observing `4`;
2. `DoubleCounter(counterShiftedMod)` observing `4`;
3. `DoubleCounter(counterPairMod)` observing `4`;
4. `toggleThreeProg(toggleNatMod)` and `toggleThreeProg(toggleBoolMod)` both observing `1`;
5. `MakeSet(natOrdMod)` membership `mem 0 (singleton 0) = true` and `mem 1 (singleton 0) = false`;
6. Alias sharing `module Y = counterNatMod in X.obs (X.step Y.zero) = 1`. -/
theorem leroy94_kernel_verified_traces :
    (evalProgFuel 60 ([], doubleCounterProg counterNatMod)).2 = .expr (.natLit 4) ∧
    (evalProgFuel 60 ([], doubleCounterProg counterShiftedMod)).2 = .expr (.natLit 4) ∧
    (evalProgFuel 80 ([], doubleCounterProg counterPairMod)).2 = .expr (.natLit 4) ∧
    (evalProgFuel 60 ([], toggleThreeProg toggleNatMod)).2 = .expr (.natLit 1) ∧
    (evalProgFuel 60 ([], toggleThreeProg toggleBoolMod)).2 = .expr (.natLit 1) ∧
    (evalProgFuel 60 ([], makeSetQueryProg 0)).2 = .expr (.boolLit true) ∧
    (evalProgFuel 60 ([], makeSetQueryProg 1)).2 = .expr (.boolLit false) ∧
    (evalProgFuel 40 ([], .letMod (.seal counterNatMod counterSig) aliasSharingProg)).2 =
      .expr (.natLit 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PNP.Leroy94ModuleSoundnessAbstractionTheorem
