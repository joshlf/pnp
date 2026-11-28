import PNP.CookUrquhartPVOmegaCore
import PNP.PV1BoundedArithmetic
import PNP.KPTStudentTeacherCore
import PNP.HeytingFPBinaryBridge
import PNP.TextbookHAEquivalence

/-!
# Cook–Urquhart Modified Realizability, Dialectica `D`-Interpretation, & Feasible Witnessing for `IPV^ω`

Mechanizes the three main functional-interpretation and feasible-witnessing theorems of Cook and
Urquhart (1993, *Functional Interpretations of Feasibly Constructive Arithmetic*, Annals of Pure
and Applied Logic 63(2), pp. 103–200) for higher-type intuitionistic bounded arithmetic `IPV^ω`,
and unifies them with `PNP.TextbookHAEquivalence` and `PNP.HeytingFPBinaryBridge`.

## Contents

1. **Section 1 — Modified Realizability & `q`-Realizability for `IPV^ω` (Cook–Urquhart Thm. 6.3):**
   - Defines the realizing simple type `mrType φ`, modified realizability `mrRealizes`, and
     truth-carrying `q`-realizability `qRealizes` (`qRealizes_implies_sat`).
   - Extracts an explicit `PV^ω` realizer term `extractRealizer π` from every pure `IPV^ω`
     derivation `π : IPVProof false Γ Δ φ`, realizing higher-type `NP`-`PIND` via Cobham's
     bounded recursion on binary notation (`lrnTerm`), and proves both
     `ipvOmega_modified_realizability` and `ipvOmega_q_realizability` constructively
     (`[propext, Quot.sound]`, choice-free).
2. **Section 2 — Gödel Dialectica `D`-Interpretation for `IPV^ω + MP + IP_ef + AC-FT`:**
   - Defines Dialectica witness/challenge types `dialPosType φ`, `dialNegType φ`, the
     quantifier-free Dialectica matrix `dialMatrix`, and its explicit `PV^ω` Boolean decision
     term `dialDec` (`evalPVOmega_dialDec_iff`).
   - Extracts explicit `PV^ω` Dialectica realizers `extractDialRealizer π` for every derivation
     in `IPV^ω + MP + IP_ef + AC-FT` (`IPVProof ext Γ Δ φ`), using `dialDec` for contraction and
     a bounded binary-search `lrnTerm` failure locator for `NP`-`PIND` under arbitrary contexts
     `Δ`, and proves `ipvOmega_dialectica_interpretation` constructively (`[propext, Quot.sound]`).
3. **Section 3 — Feasible Disjunction Property, Feasible Existence Property, & `PV₁` Conservativity:**
   - **Corollary 3A (`ipvOmega_feasible_disjunction_property`):** Every `IPV^ω` theorem
     `∀x : nat, A(x) ∨ B(x)` (arbitrary higher-type `A, B`) yields a pure Cobham `PV₁` function
     and clocked `BinaryMachine` `BMPolyTimeFn` decider choosing a true disjunct.
   - **Corollary 3B (`ipvOmega_feasible_existence_property`, `ipvOmega_ext_dialectica_existence_property`):**
     Every `IPV^ω` theorem `∀x : nat, ∃y : nat, A(x, y)` (arbitrary higher-type `A`), and every
     `IPV^ω + MP + IP_ef + AC-FT` theorem `∀x : nat, ∃y : nat, s(y, x) = t(y, x)`, yields a pure
     `PV₁` witness function and clocked `BinaryMachine` `BMPolyTimeFn`.
   - **Corollary 3C (`ipvOmega_conservative_over_pv1`):** `IPV^ω + MP + IP_ef + AC-FT` is
     conservative over `PV₁` for all universal quantifier-free and `∀Σ^b_1` sentences.
4. **Section 4 — Unified Constructive Spectrum (`cook_urquhart_ipvOmega_and_ha_unification_synthesis`):**
   - Unifies `IPV^ω` feasible realizability (`BMPolyTimeFn` witnesses) with unbounded Heyting
     Arithmetic (`TextbookHAEquivalence`) and the physical `BinaryMachine` Heyting refutation
     lattice (`HeytingFPBinaryBridge`).
-/

namespace PNP.CookUrquhartIPVOmegaRealizability

open PNP.CookUrquhartPVOmega
open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice (Word pairWord diagSearch)
open PNP.TextbookHAEquivalence
open scoped FFL.FirstOrder.Arithmetic

/-! ## Section 0: Generic Dependent-Transport & Environment Helpers -/

/-- Heterogeneous equality of first projections of typed pairs. -/
theorem heq_prod_fst {σ₁ σ₂ τ₁ τ₂ : SimpleType} (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {p : Denote (.prod σ₁ τ₁)} {q : Denote (.prod σ₂ τ₂)} (h : HEq p q) :
    HEq p.1 q.1 := by
  cases hσ; cases hτ; cases h; exact HEq.rfl

/-- Heterogeneous equality of second projections of typed pairs. -/
theorem heq_prod_snd {σ₁ σ₂ τ₁ τ₂ : SimpleType} (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {p : Denote (.prod σ₁ τ₁)} {q : Denote (.prod σ₂ τ₂)} (h : HEq p q) :
    HEq p.2 q.2 := by
  cases hσ; cases hτ; cases h; exact HEq.rfl

/-- Heterogeneous equality of applications of typed functions. -/
theorem heq_arrow_app {σ₁ σ₂ τ₁ τ₂ : SimpleType} (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {f : Denote (.arrow σ₁ τ₁)} {g : Denote (.arrow σ₂ τ₂)} (hf : HEq f g)
    {a : Denote σ₁} {b : Denote σ₂} (ha : HEq a b) :
    HEq (f a) (g b) := by
  cases hσ; cases hτ; cases hf; cases ha; exact HEq.rfl

/-- Heterogeneous equality of pairs from heterogeneous equalities of components. -/
theorem heq_pair_of_heq {σ₁ σ₂ τ₁ τ₂ : SimpleType} (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {a₁ : Denote σ₁} {a₂ : Denote σ₂} {b₁ : Denote τ₁} {b₂ : Denote τ₂}
    (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq ((a₁, b₁) : Denote (.prod σ₁ τ₁)) ((a₂, b₂) : Denote (.prod σ₂ τ₂)) := by
  cases hσ; cases hτ; cases ha; cases hb; exact HEq.rfl

/-- Transport a `Denote σ` along an equality `σ = τ`. -/
def castDenote {σ τ : SimpleType} (h : σ = τ) (x : Denote σ) : Denote τ :=
  h ▸ x

/-- Transport a `Denote σ` along an equality `σ = τ` preserves heterogeneous equality. -/
theorem heq_cast_denote {σ τ : SimpleType} (h : σ = τ) (x : Denote σ) :
    HEq (castDenote h x) x := by
  cases h; exact HEq.rfl

/-- Evaluating a type-cast `PV^ω` term equals `castDenote h (evalPVOmega ρ t)`. -/
theorem evalPVOmega_castTy_eq {Γ : TyCtx} {σ τ : SimpleType} (h : σ = τ)
    (ρ : TyEnv Γ) (t : PVOmegaTerm Γ σ) :
    evalPVOmega ρ (t.castTy h) = castDenote h (evalPVOmega ρ t) := by
  cases h; rfl

/-- Evaluating a type-cast `PV^ω` term is heterogeneously equal to evaluating the original term. -/
theorem evalPVOmega_castTy_heq {Γ : TyCtx} {σ τ : SimpleType} (h : σ = τ)
    (ρ : TyEnv Γ) (t : PVOmegaTerm Γ σ) :
    HEq (evalPVOmega ρ (t.castTy h)) (evalPVOmega ρ t) := by
  cases h; exact HEq.rfl

/-- Transport a `TyEnv Γ₁` along a context equality `Γ₁ = Γ₂`. -/
def castEnv {Γ₁ Γ₂ : TyCtx} (h : Γ₁ = Γ₂) (ρ : TyEnv Γ₁) : TyEnv Γ₂ :=
  h ▸ ρ

/-- Evaluating a context-cast `PV^ω` term equals evaluating in the inversely transported environment. -/
theorem evalPVOmega_castCtx {Γ₁ Γ₂ : TyCtx} {σ : SimpleType} (h : Γ₁ = Γ₂)
    (ρ : TyEnv Γ₂) (t : PVOmegaTerm Γ₁ σ) :
    evalPVOmega ρ (t.castCtx h) = evalPVOmega (castEnv h.symm ρ) t := by
  cases h; rfl

/-- Evaluating a context-cast `PV^ω` term when the environment is directly transported by `h`. -/
theorem evalPVOmega_castCtx_direct {Γ₁ Γ₂ : TyCtx} {σ : SimpleType} (h : Γ₁ = Γ₂)
    (ρ : TyEnv Γ₁) (t : PVOmegaTerm Γ₁ σ) :
    evalPVOmega (castEnv h ρ) (t.castCtx h) = evalPVOmega ρ t := by
  cases h; rfl

/-- Appending a cast prefix environment equals casting the appended environment. -/
theorem castEnv_append {L₁ L₂ Γ : TyCtx} (h : L₁ = L₂) (ws : TyEnv L₁) (ρ : TyEnv Γ) :
    (castEnv h ws).append ρ = castEnv (congrArg (· ++ Γ) h) (ws.append ρ) := by
  cases h; rfl

/-- Prepending a head value to a cast environment equals casting the prepended environment. -/
theorem cons_castEnv {Γ₁ Γ₂ : TyCtx} {σ : SimpleType} (h : Γ₁ = Γ₂)
    (x : Denote σ) (ρ : TyEnv Γ₁) :
    TyEnv.cons x (castEnv h ρ) = castEnv (congrArg (σ :: ·) h) (TyEnv.cons x ρ) := by
  cases h; rfl

/-- Casting a `TyEnv.cons` along a componentwise equality casts head and tail independently. -/
theorem castEnv_cons {σ₁ σ₂ : SimpleType} {L₁ L₂ : TyCtx}
    (hσ : σ₁ = σ₂) (hL : L₁ = L₂) (htot : σ₁ :: L₁ = σ₂ :: L₂)
    (w : Denote σ₁) (ws : TyEnv L₁) :
    castEnv htot (.cons w ws) = .cons (hσ ▸ w) (castEnv hL ws) := by
  cases hσ; cases hL; rfl

/-- Substitution unpacking a `npForm` witness `(prev, ((), ()))` from `(cur, prev)` for `lrnTerm`. -/
def npStepSubst (Γ : TyCtx) :
    TySubst (.prod .nat (.prod .unit .unit) :: .nat :: Γ) (.nat :: .nat :: Γ) :=
  fun {_} v =>
    match v with
    | .vz => .pair (.var (.vs .vz)) (.pair .tt .tt)
    | .vs v =>
        match v with
        | .vz => .var .vz
        | .vs u => .var (.vs (.vs u))

/-- Evaluating `npStepSubst Ω` in `.cons cur (.cons prev ρ)` packs `(prev, ((), ()))` above `cur`. -/
theorem evalSubst_npStepSubst {Ω : TyCtx} (cur prev : Nat) (ρ : TyEnv Ω) :
    evalSubst (npStepSubst Ω) (.cons cur (.cons prev ρ)) =
      .cons (prev, (PUnit.unit, PUnit.unit)) (.cons cur ρ) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v =>
        cases v with
        | vz => rfl
        | vs _ => rw [lookup_evalSubst]; rfl

/-- Look up the `Denote (f x)` entry in a mapped environment `TyEnv (xs.map f)` via `MemIdx`. -/
def lookupMapped {α : Type} (f : α → SimpleType) :
    ∀ {x : α} {xs : List α}, TyEnv (xs.map f) → MemIdx x xs → Denote (f x)
  | _, _ :: _, .cons w _, .here => w
  | _, _ :: _, .cons _ ws, .there h => lookupMapped f ws h

/-- Looking up `memIdxToTyVar f h` in `ws.append ρ` recovers `lookupMapped f ws h`. -/
theorem lookup_append_memIdx {α : Type} (f : α → SimpleType) :
    ∀ {x : α} {xs : List α} {Γ : TyCtx} (ws : TyEnv (xs.map f)) (ρ : TyEnv Γ) (h : MemIdx x xs),
      (ws.append ρ).lookup (memIdxToTyVar f h) = lookupMapped f ws h
  | _, _ :: _, _, .cons _ _, _, .here => rfl
  | _, _ :: _, _, .cons _ ws, ρ, .there h => lookup_append_memIdx f ws ρ h

/-- Weakening renaming from `Γ` into `L ++ Γ` skipping prefix `L`. -/
def dropPrefixRen : ∀ (L : TyCtx) (Γ : TyCtx), TyRen Γ (L ++ Γ)
  | [], _, _, v => v
  | _ :: L, Γ, _, v => .vs (dropPrefixRen L Γ v)

/-- Looking up `dropPrefixRen L Γ v` in `ws.append ρ` ignores the prefix `ws`. -/
@[simp] theorem lookup_append_dropPrefix :
    ∀ {L Γ : TyCtx} {σ : SimpleType} (ws : TyEnv L) (ρ : TyEnv Γ) (v : TyVar Γ σ),
      (ws.append ρ).lookup (dropPrefixRen L Γ v) = ρ.lookup v
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, _, .cons _ ws, ρ, v => lookup_append_dropPrefix ws ρ v

/-- Evaluating a `dropPrefixRen`-renamed term in `ws.append ρ` equals evaluating in `ρ`. -/
theorem evalPVOmega_dropPrefix {L Γ : TyCtx} {σ : SimpleType}
    (ws : TyEnv L) (ρ : TyEnv Γ) (t : PVOmegaTerm Γ σ) :
    evalPVOmega (ws.append ρ) (t.rename (dropPrefixRen L Γ)) = evalPVOmega ρ t := by
  rw [evalPVOmega_rename]
  congr 1
  exact TyEnv.ext fun v => by rw [lookup_pullback, lookup_append_dropPrefix]

/-- Map a `MemIdx ψ (Δ.map g)` back to its original formula `χ` and index `MemIdx χ Δ`. -/
def memIdxOfMap {α β : Type} (g : α → β) :
    ∀ {y : β} {xs : List α}, MemIdx y (xs.map g) → Σ' x : α, PProd (g x = y) (MemIdx x xs)
  | _, [], h => nomatch h
  | _, x :: _, .here => ⟨x, ⟨rfl, .here⟩⟩
  | _, _ :: _, .there h =>
      let ⟨x, ⟨hgx, hm⟩⟩ := memIdxOfMap g h
      ⟨x, ⟨hgx, .there hm⟩⟩

/-! ## Section 1: Cook–Urquhart Modified Realizability & `q`-Realizability for `IPV^ω` -/

/-- The simple finite type of a modified realizer for an `IPV^ω` formula. -/
@[reducible] def mrType : {Γ : TyCtx} → IPVForm Γ → SimpleType
  | _, .eq _ _ => .unit
  | _, .bot => .unit
  | _, .and φ ψ => .prod (mrType φ) (mrType ψ)
  | _, .or φ ψ => .prod .nat (.prod (mrType φ) (mrType ψ))
  | _, .impl φ ψ => .arrow (mrType φ) (mrType ψ)
  | _, .ex σ φ => .prod σ (mrType φ)
  | _, .all σ φ => .arrow σ (mrType φ)

/-- `mrType` is invariant under variable renaming. -/
theorem mrType_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : IPVForm Γ, mrType (φ.rename r) = mrType φ
  | .eq _ _ => rfl
  | .bot => rfl
  | .and φ ψ => congrArg₂ SimpleType.prod (mrType_rename r φ) (mrType_rename r ψ)
  | .or φ ψ => congrArg (SimpleType.prod .nat)
      (congrArg₂ SimpleType.prod (mrType_rename r φ) (mrType_rename r ψ))
  | .impl φ ψ => congrArg₂ SimpleType.arrow (mrType_rename r φ) (mrType_rename r ψ)
  | .ex σ φ => congrArg (SimpleType.prod σ) (mrType_rename (TyRen.lift r) φ)
  | .all σ φ => congrArg (SimpleType.arrow σ) (mrType_rename (TyRen.lift r) φ)

/-- `mrType` is invariant under weakening. -/
theorem mrType_weaken {Γ : TyCtx} {τ : SimpleType} (φ : IPVForm Γ) :
    mrType (φ.weaken (τ := τ)) = mrType φ :=
  mrType_rename TyRen.wk φ

/-- `mrType` is invariant under simultaneous substitution. -/
theorem mrType_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ φ : IPVForm Γ, mrType (φ.subst θ) = mrType φ
  | .eq _ _ => rfl
  | .bot => rfl
  | .and φ ψ => congrArg₂ SimpleType.prod (mrType_subst θ φ) (mrType_subst θ ψ)
  | .or φ ψ => congrArg (SimpleType.prod .nat)
      (congrArg₂ SimpleType.prod (mrType_subst θ φ) (mrType_subst θ ψ))
  | .impl φ ψ => congrArg₂ SimpleType.arrow (mrType_subst θ φ) (mrType_subst θ ψ)
  | .ex σ φ => congrArg (SimpleType.prod σ) (mrType_subst (TySubst.lift θ) φ)
  | .all σ φ => congrArg (SimpleType.arrow σ) (mrType_subst (TySubst.lift θ) φ)

/-- `mrType` is invariant under single-variable substitution. -/
theorem mrType_substOne {Γ : TyCtx} {α : SimpleType} (φ : IPVForm (α :: Γ)) (s : PVOmegaTerm Γ α) :
    mrType (φ.substOne s) = mrType φ :=
  mrType_subst (TySubst.one s) φ

/-- `mrType` of an `npForm` formula is `.prod .nat (.prod .unit .unit)`. -/
theorem mrType_npForm {Γ : TyCtx} (b : PVOmegaTerm (.nat :: Γ) .nat)
    (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat) :
    mrType (npForm b r₁ r₂) = .prod .nat (.prod .unit .unit) := rfl

/-- Mapping `mrType` over weakened hypotheses yields the identical list of realizer types. -/
theorem mrTypes_map_weaken {Γ : TyCtx} {τ : SimpleType} (Δ : List (IPVForm Γ)) :
    (Δ.map (IPVForm.weaken (τ := τ))).map mrType = Δ.map mrType := by
  induction Δ with
  | nil => rfl
  | cons φ Δ' ih =>
      simp only [List.map_cons, mrType_weaken, ih]

/-- Typing context `(Δ.map mrType) ++ Γ` of realizer variables followed by object variables. -/
abbrev mrCtx {Γ : TyCtx} (Δ : List (IPVForm Γ)) : TyCtx :=
  Δ.map mrType ++ Γ

/-- Cook–Urquhart modified realizability relation `w mr φ` in standard environment `ρ`. -/
def mrRealizes : ∀ {Γ : TyCtx}, TyEnv Γ → (φ : IPVForm Γ) → Denote (mrType φ) → Prop
  | _, ρ, .eq s t, _ => evalPVOmega ρ s = evalPVOmega ρ t
  | _, _, .bot, _ => False
  | _, ρ, .and φ ψ, w => mrRealizes ρ φ w.1 ∧ mrRealizes ρ ψ w.2
  | _, ρ, .or φ ψ, w =>
      (w.1 = 0 → mrRealizes ρ φ w.2.1) ∧ (w.1 ≠ 0 → mrRealizes ρ ψ w.2.2)
  | _, ρ, .impl φ ψ, f => ∀ a, mrRealizes ρ φ a → mrRealizes ρ ψ (f a)
  | _, ρ, .ex _ φ, w => mrRealizes (.cons w.1 ρ) φ w.2
  | _, ρ, .all _ φ, f => ∀ x, mrRealizes (.cons x ρ) φ (f x)

/-- Truth-carrying `q`-realizability relation `w q φ` (Kreisel/Cook–Urquhart), pairing
modified realizability with standard-model truth `Sat`. -/
def qRealizes : ∀ {Γ : TyCtx}, TyEnv Γ → (φ : IPVForm Γ) → Denote (mrType φ) → Prop
  | _, ρ, .eq s t, _ => evalPVOmega ρ s = evalPVOmega ρ t
  | _, _, .bot, _ => False
  | _, ρ, .and φ ψ, w => qRealizes ρ φ w.1 ∧ qRealizes ρ ψ w.2
  | _, ρ, .or φ ψ, w =>
      (w.1 = 0 → qRealizes ρ φ w.2.1 ∧ Sat ρ φ) ∧ (w.1 ≠ 0 → qRealizes ρ ψ w.2.2 ∧ Sat ρ ψ)
  | _, ρ, .impl φ ψ, f =>
      (Sat ρ φ → Sat ρ ψ) ∧ ∀ a, qRealizes ρ φ a → Sat ρ φ → qRealizes ρ ψ (f a)
  | _, ρ, .ex _ φ, w => qRealizes (.cons w.1 ρ) φ w.2 ∧ Sat (.cons w.1 ρ) φ
  | _, ρ, .all _ φ, f => ∀ x, qRealizes (.cons x ρ) φ (f x)

/-- Every `q`-realized `IPV^ω` formula holds in the standard model `Sat` (for arbitrary higher-type
formulas, proved constructively without `Classical.choice`). -/
theorem qRealizes_implies_sat : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) (φ : IPVForm Γ)
    (w : Denote (mrType φ)), qRealizes ρ φ w → Sat ρ φ
  | _, _, .eq _ _, _, h => h
  | _, _, .bot, _, h => h
  | _, ρ, .and φ ψ, w, h => ⟨qRealizes_implies_sat ρ φ w.1 h.1, qRealizes_implies_sat ρ ψ w.2 h.2⟩
  | _, _, .or _ _, w, h =>
      if h0 : w.1 = 0 then Or.inl (h.1 h0).2 else Or.inr (h.2 h0).2
  | _, _, .impl _ _, _, h => h.1
  | _, _, .ex _ _, w, h => ⟨w.1, h.2⟩
  | _, ρ, .all _ φ, f, h => fun x => qRealizes_implies_sat (.cons x ρ) φ (f x) (h x)

/-- `mrRealizes` is invariant under renaming along heterogeneously equal realizers. -/
theorem mrRealizes_rename_heq {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : IPVForm Γ) {w₁ : Denote (mrType (φ.rename r))} {w₂ : Denote (mrType φ)},
      HEq w₁ w₂ → (mrRealizes ρ (φ.rename r) w₁ ↔ mrRealizes (ρ.pullback r) φ w₂)
  | .eq s t, _, _, _ => by simp only [IPVForm.rename, mrRealizes, evalPVOmega_rename]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, hw =>
      and_congr
        (mrRealizes_rename_heq r ρ φ (heq_prod_fst (mrType_rename r φ) (mrType_rename r ψ) hw))
        (mrRealizes_rename_heq r ρ ψ (heq_prod_snd (mrType_rename r φ) (mrType_rename r ψ) hw))
  | .or φ ψ, w₁, w₂, hw => by
      have htag : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl
        (congrArg₂ SimpleType.prod (mrType_rename r φ) (mrType_rename r ψ)) hw)
      have hpair := heq_prod_snd rfl
        (congrArg₂ SimpleType.prod (mrType_rename r φ) (mrType_rename r ψ)) hw
      have hL := mrRealizes_rename_heq r ρ φ (heq_prod_fst (mrType_rename r φ) (mrType_rename r ψ) hpair)
      have hR := mrRealizes_rename_heq r ρ ψ (heq_prod_snd (mrType_rename r φ) (mrType_rename r ψ) hpair)
      simp only [IPVForm.rename, mrRealizes, htag]
      exact and_congr (imp_congr_right fun _ => hL) (imp_congr_right fun _ => hR)
  | .impl φ ψ, w₁, w₂, hw => by
      have hφ := mrType_rename r φ
      have hψ := mrType_rename r ψ
      constructor
      · intro h a ha
        let a' : Denote (mrType (φ.rename r)) := hφ.symm ▸ a
        have ha_heq : HEq a' a := heq_cast_denote hφ.symm a
        have ha' : mrRealizes ρ (φ.rename r) a' := (mrRealizes_rename_heq r ρ φ ha_heq).mpr ha
        exact (mrRealizes_rename_heq r ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mp (h a' ha')
      · intro h a ha
        let a' : Denote (mrType φ) := hφ ▸ a
        have ha_heq : HEq a a' := (heq_cast_denote hφ a).symm
        have ha' : mrRealizes (ρ.pullback r) φ a' := (mrRealizes_rename_heq r ρ φ ha_heq).mp ha
        exact (mrRealizes_rename_heq r ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mpr (h a' ha')
  | .ex σ φ, w₁, w₂, hw => by
      have hx : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl (mrType_rename (TyRen.lift r) φ) hw)
      have h2 := heq_prod_snd rfl (mrType_rename (TyRen.lift r) φ) hw
      simp only [IPVForm.rename, mrRealizes, hx]
      simpa only [pullback_lift] using mrRealizes_rename_heq (TyRen.lift r) (.cons w₂.1 ρ) φ h2
  | .all σ φ, w₁, w₂, hw =>
      forall_congr' fun x => by
        have hfx := heq_arrow_app rfl (mrType_rename (TyRen.lift r) φ) hw HEq.rfl (a := x) (b := x)
        simpa only [pullback_lift] using mrRealizes_rename_heq (TyRen.lift r) (.cons x ρ) φ hfx

/-- `mrRealizes` is invariant under simultaneous substitution along heterogeneously equal realizers. -/
theorem mrRealizes_subst_heq {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : IPVForm Γ) {w₁ : Denote (mrType (φ.subst θ))} {w₂ : Denote (mrType φ)},
      HEq w₁ w₂ → (mrRealizes ρ (φ.subst θ) w₁ ↔ mrRealizes (evalSubst θ ρ) φ w₂)
  | .eq s t, _, _, _ => by simp only [IPVForm.subst, mrRealizes, evalPVOmega_subst]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, hw =>
      and_congr
        (mrRealizes_subst_heq θ ρ φ (heq_prod_fst (mrType_subst θ φ) (mrType_subst θ ψ) hw))
        (mrRealizes_subst_heq θ ρ ψ (heq_prod_snd (mrType_subst θ φ) (mrType_subst θ ψ) hw))
  | .or φ ψ, w₁, w₂, hw => by
      have htag : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl
        (congrArg₂ SimpleType.prod (mrType_subst θ φ) (mrType_subst θ ψ)) hw)
      have hpair := heq_prod_snd rfl
        (congrArg₂ SimpleType.prod (mrType_subst θ φ) (mrType_subst θ ψ)) hw
      have hL := mrRealizes_subst_heq θ ρ φ (heq_prod_fst (mrType_subst θ φ) (mrType_subst θ ψ) hpair)
      have hR := mrRealizes_subst_heq θ ρ ψ (heq_prod_snd (mrType_subst θ φ) (mrType_subst θ ψ) hpair)
      simp only [IPVForm.subst, mrRealizes, htag]
      exact and_congr (imp_congr_right fun _ => hL) (imp_congr_right fun _ => hR)
  | .impl φ ψ, w₁, w₂, hw => by
      have hφ := mrType_subst θ φ
      have hψ := mrType_subst θ ψ
      constructor
      · intro h a ha
        let a' : Denote (mrType (φ.subst θ)) := hφ.symm ▸ a
        have ha_heq : HEq a' a := heq_cast_denote hφ.symm a
        have ha' : mrRealizes ρ (φ.subst θ) a' := (mrRealizes_subst_heq θ ρ φ ha_heq).mpr ha
        exact (mrRealizes_subst_heq θ ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mp (h a' ha')
      · intro h a ha
        let a' : Denote (mrType φ) := hφ ▸ a
        have ha_heq : HEq a a' := (heq_cast_denote hφ a).symm
        have ha' : mrRealizes (evalSubst θ ρ) φ a' := (mrRealizes_subst_heq θ ρ φ ha_heq).mp ha
        exact (mrRealizes_subst_heq θ ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mpr (h a' ha')
  | .ex σ φ, w₁, w₂, hw => by
      have hx : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl (mrType_subst (TySubst.lift θ) φ) hw)
      have h2 := heq_prod_snd rfl (mrType_subst (TySubst.lift θ) φ) hw
      simp only [IPVForm.subst, mrRealizes, hx]
      simpa only [evalSubst_lift] using mrRealizes_subst_heq (TySubst.lift θ) (.cons w₂.1 ρ) φ h2
  | .all σ φ, w₁, w₂, hw =>
      forall_congr' fun x => by
        have hfx := heq_arrow_app rfl (mrType_subst (TySubst.lift θ) φ) hw HEq.rfl (a := x) (b := x)
        simpa only [evalSubst_lift] using mrRealizes_subst_heq (TySubst.lift θ) (.cons x ρ) φ hfx

/-- `qRealizes` is invariant under renaming along heterogeneously equal realizers. -/
theorem qRealizes_rename_heq {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : IPVForm Γ) {w₁ : Denote (mrType (φ.rename r))} {w₂ : Denote (mrType φ)},
      HEq w₁ w₂ → (qRealizes ρ (φ.rename r) w₁ ↔ qRealizes (ρ.pullback r) φ w₂)
  | .eq s t, _, _, _ => by simp only [IPVForm.rename, qRealizes, evalPVOmega_rename]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, hw =>
      and_congr
        (qRealizes_rename_heq r ρ φ (heq_prod_fst (mrType_rename r φ) (mrType_rename r ψ) hw))
        (qRealizes_rename_heq r ρ ψ (heq_prod_snd (mrType_rename r φ) (mrType_rename r ψ) hw))
  | .or φ ψ, w₁, w₂, hw => by
      have htag : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl
        (congrArg₂ SimpleType.prod (mrType_rename r φ) (mrType_rename r ψ)) hw)
      have hpair := heq_prod_snd rfl
        (congrArg₂ SimpleType.prod (mrType_rename r φ) (mrType_rename r ψ)) hw
      have hL := qRealizes_rename_heq r ρ φ (heq_prod_fst (mrType_rename r φ) (mrType_rename r ψ) hpair)
      have hR := qRealizes_rename_heq r ρ ψ (heq_prod_snd (mrType_rename r φ) (mrType_rename r ψ) hpair)
      simp only [IPVForm.rename, qRealizes, htag]
      exact and_congr
        (imp_congr_right fun _ => and_congr hL (sat_rename r ρ φ))
        (imp_congr_right fun _ => and_congr hR (sat_rename r ρ ψ))
  | .impl φ ψ, w₁, w₂, hw => by
      have hφ := mrType_rename r φ
      have hψ := mrType_rename r ψ
      refine and_congr (imp_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)) ?_
      constructor
      · intro h a ha hsa
        let a' : Denote (mrType (φ.rename r)) := hφ.symm ▸ a
        have ha_heq : HEq a' a := heq_cast_denote hφ.symm a
        have ha' : qRealizes ρ (φ.rename r) a' := (qRealizes_rename_heq r ρ φ ha_heq).mpr ha
        have hsa' : Sat ρ (φ.rename r) := (sat_rename r ρ φ).mpr hsa
        exact (qRealizes_rename_heq r ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mp (h a' ha' hsa')
      · intro h a ha hsa
        let a' : Denote (mrType φ) := hφ ▸ a
        have ha_heq : HEq a a' := (heq_cast_denote hφ a).symm
        have ha' : qRealizes (ρ.pullback r) φ a' := (qRealizes_rename_heq r ρ φ ha_heq).mp ha
        have hsa' : Sat (ρ.pullback r) φ := (sat_rename r ρ φ).mp hsa
        exact (qRealizes_rename_heq r ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mpr (h a' ha' hsa')
  | .ex σ φ, w₁, w₂, hw => by
      have hx : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl (mrType_rename (TyRen.lift r) φ) hw)
      have h2 := heq_prod_snd rfl (mrType_rename (TyRen.lift r) φ) hw
      simp only [IPVForm.rename, qRealizes, hx]
      exact and_congr
        (by simpa only [pullback_lift] using qRealizes_rename_heq (TyRen.lift r) (.cons w₂.1 ρ) φ h2)
        (by simpa only [pullback_lift] using sat_rename (TyRen.lift r) (.cons w₂.1 ρ) φ)
  | .all σ φ, w₁, w₂, hw =>
      forall_congr' fun x => by
        have hfx := heq_arrow_app rfl (mrType_rename (TyRen.lift r) φ) hw HEq.rfl (a := x) (b := x)
        simpa only [pullback_lift] using qRealizes_rename_heq (TyRen.lift r) (.cons x ρ) φ hfx

/-- `qRealizes` is invariant under simultaneous substitution along heterogeneously equal realizers. -/
theorem qRealizes_subst_heq {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : IPVForm Γ) {w₁ : Denote (mrType (φ.subst θ))} {w₂ : Denote (mrType φ)},
      HEq w₁ w₂ → (qRealizes ρ (φ.subst θ) w₁ ↔ qRealizes (evalSubst θ ρ) φ w₂)
  | .eq s t, _, _, _ => by simp only [IPVForm.subst, qRealizes, evalPVOmega_subst]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, hw =>
      and_congr
        (qRealizes_subst_heq θ ρ φ (heq_prod_fst (mrType_subst θ φ) (mrType_subst θ ψ) hw))
        (qRealizes_subst_heq θ ρ ψ (heq_prod_snd (mrType_subst θ φ) (mrType_subst θ ψ) hw))
  | .or φ ψ, w₁, w₂, hw => by
      have htag : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl
        (congrArg₂ SimpleType.prod (mrType_subst θ φ) (mrType_subst θ ψ)) hw)
      have hpair := heq_prod_snd rfl
        (congrArg₂ SimpleType.prod (mrType_subst θ φ) (mrType_subst θ ψ)) hw
      have hL := qRealizes_subst_heq θ ρ φ (heq_prod_fst (mrType_subst θ φ) (mrType_subst θ ψ) hpair)
      have hR := qRealizes_subst_heq θ ρ ψ (heq_prod_snd (mrType_subst θ φ) (mrType_subst θ ψ) hpair)
      simp only [IPVForm.subst, qRealizes, htag]
      exact and_congr
        (imp_congr_right fun _ => and_congr hL (sat_subst θ ρ φ))
        (imp_congr_right fun _ => and_congr hR (sat_subst θ ρ ψ))
  | .impl φ ψ, w₁, w₂, hw => by
      have hφ := mrType_subst θ φ
      have hψ := mrType_subst θ ψ
      refine and_congr (imp_congr (sat_subst θ ρ φ) (sat_subst θ ρ ψ)) ?_
      constructor
      · intro h a ha hsa
        let a' : Denote (mrType (φ.subst θ)) := hφ.symm ▸ a
        have ha_heq : HEq a' a := heq_cast_denote hφ.symm a
        have ha' : qRealizes ρ (φ.subst θ) a' := (qRealizes_subst_heq θ ρ φ ha_heq).mpr ha
        have hsa' : Sat ρ (φ.subst θ) := (sat_subst θ ρ φ).mpr hsa
        exact (qRealizes_subst_heq θ ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mp (h a' ha' hsa')
      · intro h a ha hsa
        let a' : Denote (mrType φ) := hφ ▸ a
        have ha_heq : HEq a a' := (heq_cast_denote hφ a).symm
        have ha' : qRealizes (evalSubst θ ρ) φ a' := (qRealizes_subst_heq θ ρ φ ha_heq).mp ha
        have hsa' : Sat (evalSubst θ ρ) φ := (sat_subst θ ρ φ).mp hsa
        exact (qRealizes_subst_heq θ ρ ψ (heq_arrow_app hφ hψ hw ha_heq)).mpr (h a' ha' hsa')
  | .ex σ φ, w₁, w₂, hw => by
      have hx : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl (mrType_subst (TySubst.lift θ) φ) hw)
      have h2 := heq_prod_snd rfl (mrType_subst (TySubst.lift θ) φ) hw
      simp only [IPVForm.subst, qRealizes, hx]
      exact and_congr
        (by simpa only [evalSubst_lift] using qRealizes_subst_heq (TySubst.lift θ) (.cons w₂.1 ρ) φ h2)
        (by simpa only [evalSubst_lift] using sat_subst (TySubst.lift θ) (.cons w₂.1 ρ) φ)
  | .all σ φ, w₁, w₂, hw =>
      forall_congr' fun x => by
        have hfx := heq_arrow_app rfl (mrType_subst (TySubst.lift θ) φ) hw HEq.rfl (a := x) (b := x)
        simpa only [evalSubst_lift] using qRealizes_subst_heq (TySubst.lift θ) (.cons x ρ) φ hfx

/-- Constructive realizer term for every `PV1ArithAx` axiom (all unit/constant terms). -/
def extractArithAxRealizer {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (ax : PV1ArithAx φ) : PVOmegaTerm (mrCtx Δ) (mrType φ) :=
  match ax with
  | .zero_ne_one => .lam .tt
  | .eqB_of_eq _ _ => .lam .tt
  | .eq_of_eqB_one _ _ => .lam .tt
  | .ne_of_eqB_zero _ _ => .lam (.lam .tt)
  | .le_zero _ => .tt
  | .le_refl _ => .tt
  | .le_trans _ _ _ => .lam (.lam .tt)
  | .le_antisymm _ _ => .lam (.lam .tt)
  | .le_half _ => .tt
  | .le_min_left _ _ => .tt
  | .le_min_right _ _ => .tt

/-- Constructive `PV^ω` realizer extraction from any pure `IPV^ω` derivation
`d : IPVProof false Γ Δ φ`, used simultaneously for Modified Realizability and `q`-Realizability.
Higher-type `NP`-`PIND` is realized directly by Cobham bounded recursion `lrnTerm`. -/
def extractRealizer : ∀ {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ},
    IPVProof false Γ Δ φ → PVOmegaTerm (mrCtx Δ) (mrType φ)
  | _, _, _, .hyp h => .var (memIdxToTyVar mrType h)
  | _, _, φ, .botE _ => defaultTerm (mrType φ)
  | _, _, _, .andI d₁ d₂ => .pair (extractRealizer d₁) (extractRealizer d₂)
  | _, _, _, .andEL d => .fst (extractRealizer d)
  | _, _, _, .andER d => .snd (extractRealizer d)
  | _, _, .or _ ψ, .orIL d => .pair zeroT (.pair (extractRealizer d) (defaultTerm (mrType ψ)))
  | _, _, .or φ _, .orIR d => .pair oneT (.pair (defaultTerm (mrType φ)) (extractRealizer d))
  | _, _, _, .orE d d₁ d₂ =>
      let w := extractRealizer d
      .condTy (.fst w)
        ((extractRealizer d₂).substOne (.snd (.snd w)))
        ((extractRealizer d₁).substOne (.fst (.snd w)))
  | _, _, _, .impI d => .lam (extractRealizer d)
  | _, _, _, .impE d₁ d₂ => .app (extractRealizer d₁) (extractRealizer d₂)
  | Γ, Δ, .all σ _, .allI d =>
      let hctx : mrCtx (Δ.map IPVForm.weaken) = Δ.map mrType ++ (σ :: Γ) :=
        congrArg (· ++ (σ :: Γ)) (mrTypes_map_weaken Δ)
      .lam (((extractRealizer d).castCtx hctx).rename (swapToFront (Δ.map mrType) σ Γ))
  | _, Δ, _, .allE (φ := φ) d t =>
      (PVOmegaTerm.app (extractRealizer d) (t.rename (dropPrefixRen (Δ.map mrType) _))).castTy
        (mrType_substOne φ t).symm
  | _, Δ, _, .exI (φ := φ) t d =>
      .pair (t.rename (dropPrefixRen (Δ.map mrType) _))
        ((extractRealizer d).castTy (mrType_substOne φ t))
  | Γ, Δ, χ, .exE (σ := σ) (φ := φ) d₁ d₂ =>
      let w := extractRealizer d₁
      let hctx : mrCtx (φ :: Δ.map IPVForm.weaken) = mrType φ :: (Δ.map mrType ++ σ :: Γ) :=
        congrArg (fun L => mrType φ :: (L ++ (σ :: Γ))) (mrTypes_map_weaken Δ)
      let body := ((extractRealizer d₂).castCtx hctx).castTy (mrType_weaken χ)
      let body' : PVOmegaTerm (mrType φ :: σ :: mrCtx Δ) (mrType χ) :=
        body.rename (TyRen.lift (swapToFront (Δ.map mrType) σ Γ))
      body'.subst (TySubst.two (.snd w) (.fst w))
  | _, _, _, .eqConv _ => .tt
  | _, _, _, .eqSubst φ s t _ hφ =>
      ((extractRealizer hφ).castTy (mrType_substOne φ s)).castTy (mrType_substOne φ t).symm
  | _, Δ, _, .eqDec s t =>
      let s' := s.rename (dropPrefixRen (Δ.map mrType) _)
      let t' := t.rename (dropPrefixRen (Δ.map mrType) _)
      .pair (condT (eqBT s' t') zeroT oneT) (.pair .tt (.lam .tt))
  | _, _, _, .arithAx ax => extractArithAxRealizer ax
  | Γ, Δ, _, .np_pind b r₁ r₂ hbase hstep =>
      let wBase : PVOmegaTerm (mrCtx Δ) (.prod .nat (.prod .unit .unit)) :=
        (extractRealizer hbase).castTy (mrType_substOne (npForm b r₁ r₂) zeroT)
      let baseNat : PVOmegaTerm (mrCtx Δ) .nat := .fst wBase
      let hctx : mrCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
          .prod .nat (.prod .unit .unit) :: (Δ.map mrType ++ .nat :: Γ) :=
        congrArg₂ List.cons
          ((mrType_subst (substHalf Γ) (npForm b r₁ r₂)).trans (mrType_npForm b r₁ r₂))
          (congrArg (· ++ (.nat :: Γ)) (mrTypes_map_weaken (τ := .nat) Δ))
      let wStep0 : PVOmegaTerm (.prod .nat (.prod .unit .unit) :: .nat :: mrCtx Δ)
          (.prod .nat (.prod .unit .unit)) :=
        ((extractRealizer hstep).castCtx hctx).rename
          (TyRen.lift (swapToFront (Δ.map mrType) .nat Γ))
      let stepNat : PVOmegaTerm (.nat :: .nat :: mrCtx Δ) .nat :=
        .fst (wStep0.subst (npStepSubst (mrCtx Δ)))
      let bNat : PVOmegaTerm (.nat :: mrCtx Δ) .nat :=
        b.rename (TyRen.lift (dropPrefixRen (Δ.map mrType) Γ))
      let lrnW : PVOmegaTerm (.nat :: mrCtx Δ) .nat :=
        .lrnTerm baseNat.weaken (stepNat.rename (TyRen.lift2 TyRen.wk))
          (stepNat.rename (TyRen.lift2 TyRen.wk)) (bNat.rename (TyRen.lift TyRen.wk)) (.var .vz)
      .lam (.pair lrnW (.pair .tt .tt))
  | _, _, _, .mp_ax h _ _ _ => by cases h
  | _, _, _, .ip_ef_ax h _ _ _ => by cases h
  | _, _, _, .ac_ft_ax h _ _ _ => by cases h

/-- Context modified-realizability assumption: every hypothesis `ψ ∈ Δ` is realized by its
entry in `ws : TyEnv (Δ.map mrType)`. -/
def MRCtx {Γ : TyCtx} (ρ : TyEnv Γ) (Δ : List (IPVForm Γ)) (ws : TyEnv (Δ.map mrType)) : Prop :=
  ∀ {ψ : IPVForm Γ} (h : MemIdx ψ Δ), mrRealizes ρ ψ (lookupMapped mrType ws h)

/-- Context `q`-realizability assumption: every hypothesis `ψ ∈ Δ` is `q`-realized by its entry
in `ws : TyEnv (Δ.map mrType)`. -/
def QRCtx {Γ : TyCtx} (ρ : TyEnv Γ) (Δ : List (IPVForm Γ)) (ws : TyEnv (Δ.map mrType)) : Prop :=
  ∀ {ψ : IPVForm Γ} (h : MemIdx ψ Δ), qRealizes ρ ψ (lookupMapped mrType ws h)

/-- Weakening preserves `MRCtx` along the cast realizer environment. -/
theorem mrCtx_map_weaken {Γ : TyCtx} {τ : SimpleType} {Δ : List (IPVForm Γ)}
    {ρ : TyEnv Γ} {ws : TyEnv (Δ.map mrType)} (x : Denote τ) (hws : MRCtx ρ Δ ws) :
    MRCtx (.cons x ρ) (Δ.map IPVForm.weaken) (castEnv (mrTypes_map_weaken (τ := τ) Δ).symm ws) := by
  intro ψ hψ
  induction Δ with
  | nil => cases hψ
  | cons χ Δ' ih =>
      cases ws with
      | cons w ws' =>
          have hcons := castEnv_cons (mrType_weaken (τ := τ) χ).symm
            (mrTypes_map_weaken (τ := τ) Δ').symm
            (mrTypes_map_weaken (τ := τ) (χ :: Δ')).symm w ws'
          cases hψ with
          | here =>
              rw [hcons]
              have hweq : HEq ((mrType_weaken (τ := τ) χ).symm ▸ w) w :=
                heq_cast_denote (mrType_weaken (τ := τ) χ).symm w
              exact (mrRealizes_rename_heq TyRen.wk (.cons x ρ) χ hweq).mpr
                (by rw [pullback_wk]; exact hws .here)
          | there hm =>
              rw [hcons]
              exact ih (fun h => hws (.there h)) hm

/-- Weakening preserves `QRCtx` along the cast realizer environment. -/
theorem qrCtx_map_weaken {Γ : TyCtx} {τ : SimpleType} {Δ : List (IPVForm Γ)}
    {ρ : TyEnv Γ} {ws : TyEnv (Δ.map mrType)} (x : Denote τ) (hws : QRCtx ρ Δ ws) :
    QRCtx (.cons x ρ) (Δ.map IPVForm.weaken) (castEnv (mrTypes_map_weaken (τ := τ) Δ).symm ws) := by
  intro ψ hψ
  induction Δ with
  | nil => cases hψ
  | cons χ Δ' ih =>
      cases ws with
      | cons w ws' =>
          have hcons := castEnv_cons (mrType_weaken (τ := τ) χ).symm
            (mrTypes_map_weaken (τ := τ) Δ').symm
            (mrTypes_map_weaken (τ := τ) (χ :: Δ')).symm w ws'
          cases hψ with
          | here =>
              rw [hcons]
              have hweq : HEq ((mrType_weaken (τ := τ) χ).symm ▸ w) w :=
                heq_cast_denote (mrType_weaken (τ := τ) χ).symm w
              exact (qRealizes_rename_heq TyRen.wk (.cons x ρ) χ hweq).mpr
                (by rw [pullback_wk]; exact hws .here)
          | there hm =>
              rw [hcons]
              exact ih (fun h => hws (.there h)) hm

/-- Every `PV1ArithAx` realizer satisfies both `mrRealizes` and `qRealizes`. -/
theorem arithAx_realizes {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (ax : PV1ArithAx φ) (ρ : TyEnv Γ) (ws : TyEnv (Δ.map mrType)) :
    mrRealizes ρ φ (evalPVOmega (ws.append ρ) (extractArithAxRealizer ax)) ∧
    qRealizes ρ φ (evalPVOmega (ws.append ρ) (extractArithAxRealizer ax)) := by
  have hsat := sat_pv1ArithAx ax ρ
  cases ax with
  | zero_ne_one =>
      exact ⟨fun _ h => hsat h, ⟨hsat, fun _ h _ => hsat h⟩⟩
  | eqB_of_eq s t =>
      exact ⟨fun _ h => hsat h, ⟨hsat, fun _ h _ => hsat h⟩⟩
  | eq_of_eqB_one s t =>
      exact ⟨fun _ h => hsat h, ⟨hsat, fun _ h _ => hsat h⟩⟩
  | ne_of_eqB_zero s t =>
      exact ⟨fun _ h _ heq => hsat h heq, ⟨hsat, fun _ h _ => ⟨hsat h, fun _ heq _ => hsat h heq⟩⟩⟩
  | le_zero _ => exact ⟨hsat, hsat⟩
  | le_refl _ => exact ⟨hsat, hsat⟩
  | le_trans _ _ _ =>
      exact ⟨fun _ h1 _ h2 => hsat h1 h2, ⟨hsat, fun _ h1 _ => ⟨hsat h1, fun _ h2 _ => hsat h1 h2⟩⟩⟩
  | le_antisymm _ _ =>
      exact ⟨fun _ h1 _ h2 => hsat h1 h2, ⟨hsat, fun _ h1 _ => ⟨hsat h1, fun _ h2 _ => hsat h1 h2⟩⟩⟩
  | le_half _ => exact ⟨hsat, hsat⟩
  | le_min_left _ _ => exact ⟨hsat, hsat⟩
  | le_min_right _ _ => exact ⟨hsat, hsat⟩

/-- Pullback of `swapToFront` moves the head value `x` behind prefix `ws`. -/
theorem pullback_swapToFront {L Γ : TyCtx} {σ : SimpleType}
    (ws : TyEnv L) (x : Denote σ) (ρ : TyEnv Γ) :
    (TyEnv.cons x (ws.append ρ)).pullback (swapToFront L σ Γ) = ws.append (TyEnv.cons x ρ) :=
  TyEnv.ext fun v => by rw [lookup_pullback, lookup_swapToFront]

/-- Characterization of `mrRealizes` on a bounded existential `npForm` formula. -/
theorem mrRealizes_npForm_iff {Γ : TyCtx} (ρ : TyEnv Γ) (x : Nat)
    (b : PVOmegaTerm (.nat :: Γ) .nat) (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
    (w : Nat × (PUnit × PUnit)) :
    mrRealizes (.cons x ρ) (npForm b r₁ r₂) w ↔
      w.1 ≤ evalPVOmega (.cons x ρ) b ∧
        evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂ := by
  change (evalPVOmega (.cons w.1 (.cons x ρ)) (leBT (.var .vz) b.weaken) = 1 ∧
      evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂) ↔ _
  rw [evalPVOmega_leBT, evalPVOmega_weaken]
  change ((if w.1 ≤ evalPVOmega (.cons x ρ) b then 1 else 0) = 1 ∧
      evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂) ↔ _
  constructor
  · rintro ⟨hle, heq⟩
    by_cases h : w.1 ≤ evalPVOmega (.cons x ρ) b
    · exact ⟨h, heq⟩
    · simp only [h, ↓reduceIte] at hle; exact absurd hle Nat.zero_ne_one
  · rintro ⟨hle, heq⟩
    simp only [hle, ↓reduceIte]
    exact ⟨trivial, heq⟩

/-- Characterization of `qRealizes` on a bounded existential `npForm` formula. -/
theorem qRealizes_npForm_iff {Γ : TyCtx} (ρ : TyEnv Γ) (x : Nat)
    (b : PVOmegaTerm (.nat :: Γ) .nat) (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
    (w : Nat × (PUnit × PUnit)) :
    qRealizes (.cons x ρ) (npForm b r₁ r₂) w ↔
      w.1 ≤ evalPVOmega (.cons x ρ) b ∧
        evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂ := by
  change ((evalPVOmega (.cons w.1 (.cons x ρ)) (leBT (.var .vz) b.weaken) = 1 ∧
      evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂) ∧
      (evalPVOmega (.cons w.1 (.cons x ρ)) (leBT (.var .vz) b.weaken) = 1 ∧
      evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂)) ↔ _
  rw [evalPVOmega_leBT, evalPVOmega_weaken]
  change (((if w.1 ≤ evalPVOmega (.cons x ρ) b then 1 else 0) = 1 ∧
      evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂) ∧
      ((if w.1 ≤ evalPVOmega (.cons x ρ) b then 1 else 0) = 1 ∧
      evalPVOmega (.cons w.1 (.cons x ρ)) r₁ = evalPVOmega (.cons w.1 (.cons x ρ)) r₂)) ↔ _
  constructor
  · rintro ⟨⟨hle, heq⟩, _⟩
    by_cases h : w.1 ≤ evalPVOmega (.cons x ρ) b
    · exact ⟨h, heq⟩
    · simp only [h, ↓reduceIte] at hle; exact absurd hle Nat.zero_ne_one
  · rintro ⟨hle, heq⟩
    simp only [hle, ↓reduceIte]
    exact ⟨⟨trivial, heq⟩, ⟨trivial, heq⟩⟩

/-- Shared evaluation helper for `np_pind` recursion step terms. -/
theorem eval_npPind_lrn {Γ : TyCtx} {Δ : List (IPVForm Γ)}
    (ρ : TyEnv Γ) (ws : TyEnv (Δ.map mrType))
    (b : PVOmegaTerm (.nat :: Γ) .nat) (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
    (baseNat : PVOmegaTerm (mrCtx Δ) .nat)
    (stepNat : PVOmegaTerm (.nat :: .nat :: mrCtx Δ) .nat)
    (hbase : evalPVOmega (ws.append ρ) baseNat ≤ evalPVOmega (.cons 0 ρ) b ∧
      evalPVOmega (.cons (evalPVOmega (ws.append ρ) baseNat) (.cons 0 ρ)) r₁ =
        evalPVOmega (.cons (evalPVOmega (ws.append ρ) baseNat) (.cons 0 ρ)) r₂)
    (hstep : ∀ (cur prev : Nat),
      prev ≤ evalPVOmega (.cons (cur / 2) ρ) b →
      evalPVOmega (.cons prev (.cons (cur / 2) ρ)) r₁ =
        evalPVOmega (.cons prev (.cons (cur / 2) ρ)) r₂ →
      let y := evalPVOmega (.cons cur (.cons prev (ws.append ρ))) stepNat
      y ≤ evalPVOmega (.cons cur ρ) b ∧
        evalPVOmega (.cons y (.cons cur ρ)) r₁ = evalPVOmega (.cons y (.cons cur ρ)) r₂) :
    ∀ x : Nat,
      let bNat : PVOmegaTerm (.nat :: mrCtx Δ) .nat :=
        b.rename (TyRen.lift (dropPrefixRen (Δ.map mrType) Γ))
      let y := evalPVOmega (.cons x (ws.append ρ))
        (.lrnTerm baseNat.weaken (stepNat.rename (TyRen.lift2 TyRen.wk))
          (stepNat.rename (TyRen.lift2 TyRen.wk)) (bNat.rename (TyRen.lift TyRen.wk)) (.var .vz))
      y ≤ evalPVOmega (.cons x ρ) b ∧
        evalPVOmega (.cons y (.cons x ρ)) r₁ = evalPVOmega (.cons y (.cons x ρ)) r₂ := by
  intro x
  let bNat : PVOmegaTerm (.nat :: mrCtx Δ) .nat :=
    b.rename (TyRen.lift (dropPrefixRen (Δ.map mrType) Γ))
  have hb_eq : ∀ cur : Nat,
      evalPVOmega (.cons cur (.cons (σ := .nat) x (ws.append ρ))) (bNat.rename (TyRen.lift TyRen.wk)) =
        evalPVOmega (.cons cur ρ) b := by
    intro cur
    rw [evalPVOmega_rename, pullback_lift, pullback_wk]
    dsimp only [bNat]
    rw [evalPVOmega_rename, pullback_lift]
    congr 2
    exact TyEnv.ext fun v => by rw [lookup_pullback, lookup_append_dropPrefix]
  have hs_eq : ∀ cur prev : Nat,
      evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) x (ws.append ρ))))
        (stepNat.rename (TyRen.lift2 TyRen.wk)) =
        evalPVOmega (.cons cur (.cons prev (ws.append ρ))) stepNat := by
    intro cur prev
    rw [evalPVOmega_rename]
    dsimp only [TyRen.lift2]
    rw [pullback_lift, pullback_lift, pullback_wk]
  have hgen : ∀ n : Nat,
      let y := evalLRN
        (evalPVOmega (.cons (σ := .nat) x (ws.append ρ)) baseNat.weaken)
        (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) x (ws.append ρ))))
          (stepNat.rename (TyRen.lift2 TyRen.wk)))
        (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) x (ws.append ρ))))
          (stepNat.rename (TyRen.lift2 TyRen.wk)))
        (fun cur => evalPVOmega (.cons cur (.cons (σ := .nat) x (ws.append ρ))) (bNat.rename (TyRen.lift TyRen.wk)))
        n
      y ≤ evalPVOmega (.cons n ρ) b ∧
        evalPVOmega (.cons y (.cons n ρ)) r₁ = evalPVOmega (.cons y (.cons n ρ)) r₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        cases n with
        | zero =>
            dsimp only
            rw [evalLRN.eq_def]
            simpa only [evalPVOmega_weaken] using hbase
        | succ m =>
            dsimp only
            rw [evalLRN_succ]
            let prevVal : Nat := evalLRN
              (evalPVOmega (.cons (σ := .nat) x (ws.append ρ)) baseNat.weaken)
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) x (ws.append ρ))))
                (stepNat.rename (TyRen.lift2 TyRen.wk)))
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) x (ws.append ρ))))
                (stepNat.rename (TyRen.lift2 TyRen.wk)))
              (fun cur => evalPVOmega (.cons cur (.cons (σ := .nat) x (ws.append ρ)))
                (bNat.rename (TyRen.lift TyRen.wk)))
              ((m + 1) / 2)
            have hih : prevVal ≤ evalPVOmega (.cons ((m + 1) / 2) ρ) b ∧
                evalPVOmega (.cons prevVal (.cons ((m + 1) / 2) ρ)) r₁ =
                  evalPVOmega (.cons prevVal (.cons ((m + 1) / 2) ρ)) r₂ :=
              ih ((m + 1) / 2) (by omega)
            have hite : (if (m + 1) % 2 = 0 then
                evalPVOmega (.cons (m + 1) (.cons prevVal (.cons (σ := .nat) x (ws.append ρ))))
                  (stepNat.rename (TyRen.lift2 TyRen.wk))
              else
                evalPVOmega (.cons (m + 1) (.cons prevVal (.cons (σ := .nat) x (ws.append ρ))))
                  (stepNat.rename (TyRen.lift2 TyRen.wk))) =
                evalPVOmega (.cons (m + 1) (.cons prevVal (ws.append ρ))) stepNat := by
              rw [hs_eq]; split_ifs <;> rfl
            change Nat.min (if (m + 1) % 2 = 0 then
                evalPVOmega (.cons (m + 1) (.cons prevVal (.cons (σ := .nat) x (ws.append ρ))))
                  (stepNat.rename (TyRen.lift2 TyRen.wk))
              else
                evalPVOmega (.cons (m + 1) (.cons prevVal (.cons (σ := .nat) x (ws.append ρ))))
                  (stepNat.rename (TyRen.lift2 TyRen.wk)))
              (evalPVOmega (.cons (m + 1) (.cons (σ := .nat) x (ws.append ρ)))
                (bNat.rename (TyRen.lift TyRen.wk))) ≤ _ ∧ _
            rw [hite, hb_eq (m + 1)]
            have hst := hstep (m + 1) prevVal hih.1 hih.2
            rw [nat_min_eq_left hst.1]
            exact hst
  exact hgen x

/-- **Cook–Urquhart Theorem 6.3A — Modified Realizability Soundness
(`ipvOmega_modified_realizability`, `[propext, Quot.sound]`):**
For every derivation `d : IPVProof false Γ Δ φ`, the extracted `PV^ω` term `extractRealizer d`
constructively realizes `φ` whenever all hypotheses in `Δ` are realized. -/
theorem ipvOmega_modified_realizability {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (d : IPVProof false Γ Δ φ) :
    ∀ (ρ : TyEnv Γ) (ws : TyEnv (Δ.map mrType)),
      MRCtx ρ Δ ws → mrRealizes ρ φ (evalPVOmega (ws.append ρ) (extractRealizer d)) := by
  induction d with
  | hyp h =>
      intro ρ ws hws
      simpa only [extractRealizer, evalPVOmega, lookup_append_memIdx] using hws h
  | botE _ ih =>
      intro ρ ws hws
      exact False.elim (ih ρ ws hws)
  | andI _ _ ih1 ih2 =>
      intro ρ ws hws
      exact ⟨ih1 ρ ws hws, ih2 ρ ws hws⟩
  | andEL _ ih =>
      intro ρ ws hws
      exact (ih ρ ws hws).1
  | andER _ ih =>
      intro ρ ws hws
      exact (ih ρ ws hws).2
  | orIL _ ih =>
      intro ρ ws hws
      exact ⟨fun _ => ih ρ ws hws, fun hne => absurd rfl hne⟩
  | orIR _ ih =>
      intro ρ ws hws
      exact ⟨fun h0 => absurd h0 Nat.one_ne_zero, fun _ => ih ρ ws hws⟩
  | orE d d₁ d₂ ih ih1 ih2 =>
      intro ρ ws hws
      have hor := ih ρ ws hws
      simp only [extractRealizer, evalPVOmega]
      by_cases htag : (evalPVOmega (ws.append ρ) (extractRealizer d)).1 = 0
      · rw [htag, condVal_zero, evalPVOmega_substOne]
        exact ih1 ρ (.cons (evalPVOmega (ws.append ρ) (extractRealizer d)).2.1 ws) fun hm => by
          cases hm with
          | here => exact hor.1 htag
          | there h => exact hws h
      · rw [condVal_ne_zero _ htag, evalPVOmega_substOne]
        exact ih2 ρ (.cons (evalPVOmega (ws.append ρ) (extractRealizer d)).2.2 ws) fun hm => by
          cases hm with
          | here => exact hor.2 htag
          | there h => exact hws h
  | impI _ ih =>
      intro ρ ws hws a ha
      exact ih ρ (.cons a ws) fun hm => by
        cases hm with
        | here => exact ha
        | there h => exact hws h
  | impE _ _ ih1 ih2 =>
      intro ρ ws hws
      exact ih1 ρ ws hws _ (ih2 ρ ws hws)
  | @allI Γ Δ σ _ d ih =>
      intro ρ ws hws x
      simp only [extractRealizer, evalPVOmega]
      rw [evalPVOmega_swapToFront, evalPVOmega_castCtx]
      have hcast : castEnv (congrArg (· ++ (σ :: Γ)) (mrTypes_map_weaken (τ := σ) Δ)).symm
          (ws.append (.cons x ρ)) =
          (castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws).append (.cons x ρ) := by
        rw [castEnv_append]
      rw [hcast]
      exact ih (.cons x ρ) _ (mrCtx_map_weaken x hws)
  | @allE _ _ _ φ d t ih =>
      intro ρ ws hws
      have hall := ih ρ ws hws (evalPVOmega ρ t)
      have harg : evalPVOmega (ws.append ρ) (t.rename (dropPrefixRen _ _)) = evalPVOmega ρ t :=
        evalPVOmega_dropPrefix ws ρ t
      have hheq : HEq (evalPVOmega (ws.append ρ) (extractRealizer (.allE d t)))
          (evalPVOmega (ws.append ρ) (extractRealizer d) (evalPVOmega ρ t)) := by
        simp only [extractRealizer]
        refine (evalPVOmega_castTy_heq _ _ _).trans ?_
        simp only [evalPVOmega, harg]
        exact HEq.rfl
      have hsub := mrRealizes_subst_heq (TySubst.one t) ρ φ hheq
      rw [evalSubst_one] at hsub
      exact hsub.mpr hall
  | @exI _ _ _ φ t d ih =>
      intro ρ ws hws
      have harg : evalPVOmega (ws.append ρ) (t.rename (dropPrefixRen _ _)) = evalPVOmega ρ t :=
        evalPVOmega_dropPrefix ws ρ t
      have hheq : HEq (evalPVOmega (ws.append ρ) (extractRealizer d))
          (evalPVOmega (ws.append ρ) ((extractRealizer d).castTy (mrType_substOne φ t))) :=
        (evalPVOmega_castTy_heq _ _ _).symm
      have hsub := mrRealizes_subst_heq (TySubst.one t) ρ φ hheq
      rw [evalSubst_one] at hsub
      simp only [extractRealizer, mrRealizes, evalPVOmega, harg]
      exact hsub.mp (ih ρ ws hws)
  | @exE Γ Δ σ φ χ d₁ d₂ ih1 ih2 =>
      intro ρ ws hws
      have hex := ih1 ρ ws hws
      let w := evalPVOmega (ws.append ρ) (extractRealizer d₁)
      have h2 := ih2 (.cons w.1 ρ) (.cons w.2 (castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws)) fun hm => by
        cases hm with
        | here => exact hex
        | there h => exact mrCtx_map_weaken w.1 hws h
      have hheq : HEq (evalPVOmega (ws.append ρ) (extractRealizer (.exE d₁ d₂)))
          (evalPVOmega (.cons w.2 ((castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws).append (.cons w.1 ρ)))
            (extractRealizer d₂)) := by
        simp only [extractRealizer, evalPVOmega_subst, evalSubst_two, evalPVOmega,
          evalPVOmega_rename, pullback_lift, pullback_swapToFront]
        refine (evalPVOmega_castTy_heq (mrType_weaken χ) _ _).trans ?_
        rw [evalPVOmega_castCtx]
        have hcast :
            castEnv (congrArg (fun L => mrType φ :: (L ++ (σ :: Γ))) (mrTypes_map_weaken (τ := σ) Δ)).symm
              (.cons w.2 (ws.append (.cons w.1 ρ))) =
            .cons w.2 ((castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws).append (.cons w.1 ρ)) := by
          rw [castEnv_append, cons_castEnv]
        rw [hcast]
      have hren := mrRealizes_rename_heq TyRen.wk (.cons w.1 ρ) χ hheq.symm
      rw [pullback_wk] at hren
      exact hren.mp h2
  | eqConv h => intro ρ _ _; exact evalPVOmega_conv h ρ
  | eqSubst φ s t heq hφ iheq ihφ =>
      intro ρ ws hws
      have hst : evalPVOmega ρ s = evalPVOmega ρ t := iheq ρ ws hws
      have hsub1 : mrRealizes (.cons (evalPVOmega ρ s) ρ) φ
          (evalPVOmega (ws.append ρ) ((extractRealizer hφ).castTy (mrType_substOne φ s))) := by
        have hheq := (evalPVOmega_castTy_heq (mrType_substOne φ s) (ws.append ρ) (extractRealizer hφ)).symm
        have h := mrRealizes_subst_heq (TySubst.one s) ρ φ hheq
        rw [evalSubst_one] at h
        exact h.mp (ihφ ρ ws hws)
      rw [hst] at hsub1
      have hheq2 := evalPVOmega_castTy_heq (mrType_substOne φ t).symm (ws.append ρ)
        ((extractRealizer hφ).castTy (mrType_substOne φ s))
      have h2 := mrRealizes_subst_heq (TySubst.one t) ρ φ hheq2
      rw [evalSubst_one] at h2
      exact h2.mpr hsub1
  | eqDec s t =>
      intro ρ ws _
      simp only [extractRealizer, mrRealizes, evalPVOmega, evalPVOmega_condT, evalPVOmega_eqBT,
        evalPVOmega_zeroT, evalPVOmega_oneT, evalPVOmega_dropPrefix]
      by_cases h : evalPVOmega ρ s = evalPVOmega ρ t
      · simp only [h, ↓reduceIte, Nat.one_ne_zero]
        exact ⟨fun _ => trivial, fun hne => absurd rfl hne⟩
      · simp only [h, ↓reduceIte]
        exact ⟨fun h0 => absurd h0 Nat.one_ne_zero, fun _ _ heq => heq⟩
  | arithAx ax =>
      intro ρ ws _
      exact (arithAx_realizes ax ρ ws).1
  | @np_pind Γ Δ b r₁ r₂ hbase hstep ihb ihs =>
      intro ρ ws hws x
      apply (mrRealizes_npForm_iff ρ x b r₁ r₂ _).mpr
      apply eval_npPind_lrn ρ ws b r₁ r₂
      · have hb := ihb ρ ws hws
        have hheq := (evalPVOmega_castTy_heq (mrType_substOne (npForm b r₁ r₂) zeroT)
          (ws.append ρ) (extractRealizer hbase)).symm
        have hsub := mrRealizes_subst_heq (TySubst.one zeroT) ρ (npForm b r₁ r₂) hheq
        rw [evalSubst_one, evalPVOmega_zeroT] at hsub
        exact (mrRealizes_npForm_iff ρ 0 b r₁ r₂ _).mp (hsub.mp hb)
      · intro cur prev hprev_le hprev_eq
        let wPrev : Denote (mrType ((npForm b r₁ r₂).subst (substHalf Γ))) :=
          (mrType_subst (substHalf Γ) (npForm b r₁ r₂)).symm ▸ (prev, (PUnit.unit, PUnit.unit))
        have hwPrev_heq : HEq wPrev (prev, (PUnit.unit, PUnit.unit)) :=
          heq_cast_denote (mrType_subst (substHalf Γ) (npForm b r₁ r₂)).symm _
        have hprev_mr : mrRealizes (.cons cur ρ) ((npForm b r₁ r₂).subst (substHalf Γ)) wPrev := by
          have hsub := mrRealizes_subst_heq (substHalf Γ) (.cons cur ρ) (npForm b r₁ r₂) hwPrev_heq
          have henv : evalSubst (substHalf Γ) (.cons cur ρ) = .cons (cur / 2) ρ := by
            apply TyEnv.ext
            intro σ v; cases v with | vz => rfl | vs w => rw [lookup_evalSubst]; rfl
          rw [henv] at hsub
          exact hsub.mpr ((mrRealizes_npForm_iff ρ (cur / 2) b r₁ r₂ _).mpr ⟨hprev_le, hprev_eq⟩)
        have hs := ihs (.cons cur ρ) (.cons wPrev (castEnv (mrTypes_map_weaken Δ).symm ws)) fun hm => by
          cases hm with
          | here => exact hprev_mr
          | there h => exact mrCtx_map_weaken cur hws h
        let hctx : mrCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
            .prod .nat (.prod .unit .unit) :: (Δ.map mrType ++ .nat :: Γ) :=
          congrArg₂ List.cons
            ((mrType_subst (substHalf Γ) (npForm b r₁ r₂)).trans (mrType_npForm b r₁ r₂))
            (congrArg (· ++ (.nat :: Γ)) (mrTypes_map_weaken (τ := .nat) Δ))
        have h_inner :
            evalPVOmega (.cons cur (.cons prev (ws.append ρ)))
              (((extractRealizer hstep).castCtx hctx).rename
                (TyRen.lift (swapToFront (Δ.map mrType) .nat Γ)) |>.subst (npStepSubst (mrCtx Δ))) =
              evalPVOmega (.cons wPrev ((castEnv (mrTypes_map_weaken (τ := .nat) Δ).symm ws).append (.cons cur ρ)))
                (extractRealizer hstep) := by
          rw [evalPVOmega_subst, evalSubst_npStepSubst, evalPVOmega_rename, pullback_lift,
            pullback_swapToFront, evalPVOmega_castCtx]
          congr 1
          have hcons := castEnv_cons
            ((mrType_subst (substHalf Γ) (npForm b r₁ r₂)).trans (mrType_npForm b r₁ r₂)).symm
            (congrArg (· ++ (.nat :: Γ)) (mrTypes_map_weaken (τ := .nat) Δ).symm) hctx.symm
            (prev, (PUnit.unit, PUnit.unit)) (ws.append (.cons cur ρ))
          rw [hcons, ← castEnv_append]
          rfl
        have hs_eval :
            (evalPVOmega (.cons cur (.cons prev (ws.append ρ)))
              (((extractRealizer hstep).castCtx hctx).rename
                (TyRen.lift (swapToFront (Δ.map mrType) .nat Γ)) |>.subst (npStepSubst (mrCtx Δ)))).1 =
              (evalPVOmega
                ((TyEnv.cons wPrev (castEnv (mrTypes_map_weaken (τ := .nat) Δ).symm ws)).append (.cons cur ρ))
                (extractRealizer hstep)).1 :=
          congrArg Prod.fst h_inner
        have hst := (mrRealizes_npForm_iff ρ cur b r₁ r₂ _).mp hs
        rw [← hs_eval] at hst
        exact hst
  | mp_ax h _ _ _ => cases h
  | ip_ef_ax h _ _ _ => cases h
  | ac_ft_ax h _ _ _ => cases h

/-- **Cook–Urquhart Theorem 6.3B — `q`-Realizability Soundness
(`ipvOmega_q_realizability`, `[propext, Quot.sound]`):**
For every derivation `d : IPVProof false Γ Δ φ`, the exact same extracted `PV^ω` term
`extractRealizer d` constructively `q`-realizes `φ` (simultaneously certifying realizability and
standard-model truth `Sat`) for arbitrary higher-type formulas `φ`. -/
theorem ipvOmega_q_realizability {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (d : IPVProof false Γ Δ φ) :
    ∀ (ρ : TyEnv Γ) (ws : TyEnv (Δ.map mrType)),
      QRCtx ρ Δ ws → SatCtx ρ Δ →
      qRealizes ρ φ (evalPVOmega (ws.append ρ) (extractRealizer d)) := by
  induction d with
  | hyp h =>
      intro ρ ws hws _
      simpa only [extractRealizer, evalPVOmega, lookup_append_memIdx] using hws h
  | botE _ ih =>
      intro ρ ws hws hsat
      exact False.elim (ih ρ ws hws hsat)
  | andI _ _ ih1 ih2 =>
      intro ρ ws hws hsat
      exact ⟨ih1 ρ ws hws hsat, ih2 ρ ws hws hsat⟩
  | andEL _ ih =>
      intro ρ ws hws hsat
      exact (ih ρ ws hws hsat).1
  | andER _ ih =>
      intro ρ ws hws hsat
      exact (ih ρ ws hws hsat).2
  | orIL _ ih =>
      intro ρ ws hws hsat
      have hq := ih ρ ws hws hsat
      exact ⟨fun _ => ⟨hq, qRealizes_implies_sat ρ _ _ hq⟩, fun hne => absurd rfl hne⟩
  | orIR _ ih =>
      intro ρ ws hws hsat
      have hq := ih ρ ws hws hsat
      exact ⟨fun h0 => absurd h0 Nat.one_ne_zero, fun _ => ⟨hq, qRealizes_implies_sat ρ _ _ hq⟩⟩
  | orE d d₁ d₂ ih ih1 ih2 =>
      intro ρ ws hws hsat
      have hor := ih ρ ws hws hsat
      simp only [extractRealizer, evalPVOmega]
      by_cases htag : (evalPVOmega (ws.append ρ) (extractRealizer d)).1 = 0
      · rw [htag, condVal_zero, evalPVOmega_substOne]
        have ⟨hqL, hsL⟩ := hor.1 htag
        exact ih1 ρ (.cons (evalPVOmega (ws.append ρ) (extractRealizer d)).2.1 ws)
          (fun hm => by cases hm with | here => exact hqL | there h => exact hws h)
          (fun hm => by cases hm with | here => exact hsL | there h => exact hsat h)
      · rw [condVal_ne_zero _ htag, evalPVOmega_substOne]
        have ⟨hqR, hsR⟩ := hor.2 htag
        exact ih2 ρ (.cons (evalPVOmega (ws.append ρ) (extractRealizer d)).2.2 ws)
          (fun hm => by cases hm with | here => exact hqR | there h => exact hws h)
          (fun hm => by cases hm with | here => exact hsR | there h => exact hsat h)
  | impI d ih =>
      intro ρ ws hws hsat
      refine ⟨fun hφ => ipvOmega_sound d ρ (fun hm => by
        cases hm with | here => exact hφ | there h => exact hsat h), fun a ha hφ => ?_⟩
      exact ih ρ (.cons a ws)
        (fun hm => by cases hm with | here => exact ha | there h => exact hws h)
        (fun hm => by cases hm with | here => exact hφ | there h => exact hsat h)
  | impE _ _ ih1 ih2 =>
      intro ρ ws hws hsat
      have h2 := ih2 ρ ws hws hsat
      exact (ih1 ρ ws hws hsat).2 _ h2 (qRealizes_implies_sat ρ _ _ h2)
  | @allI Γ Δ σ _ d ih =>
      intro ρ ws hws hsat x
      simp only [extractRealizer, evalPVOmega]
      rw [evalPVOmega_swapToFront, evalPVOmega_castCtx]
      have hcast : castEnv (congrArg (· ++ (σ :: Γ)) (mrTypes_map_weaken (τ := σ) Δ)).symm
          (ws.append (.cons x ρ)) =
          (castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws).append (.cons x ρ) := by
        rw [castEnv_append]
      rw [hcast]
      exact ih (.cons x ρ) _ (qrCtx_map_weaken x hws) (satCtx_map_weaken x hsat)
  | @allE _ _ _ φ d t ih =>
      intro ρ ws hws hsat
      have hall := ih ρ ws hws hsat (evalPVOmega ρ t)
      have harg : evalPVOmega (ws.append ρ) (t.rename (dropPrefixRen _ _)) = evalPVOmega ρ t :=
        evalPVOmega_dropPrefix ws ρ t
      have hheq : HEq (evalPVOmega (ws.append ρ) (extractRealizer (.allE d t)))
          (evalPVOmega (ws.append ρ) (extractRealizer d) (evalPVOmega ρ t)) := by
        simp only [extractRealizer]
        refine (evalPVOmega_castTy_heq _ _ _).trans ?_
        simp only [evalPVOmega, harg]
        exact HEq.rfl
      have hsub := qRealizes_subst_heq (TySubst.one t) ρ φ hheq
      rw [evalSubst_one] at hsub
      exact hsub.mpr hall
  | @exI _ _ _ φ t d ih =>
      intro ρ ws hws hsat
      have harg : evalPVOmega (ws.append ρ) (t.rename (dropPrefixRen _ _)) = evalPVOmega ρ t :=
        evalPVOmega_dropPrefix ws ρ t
      have hheq : HEq (evalPVOmega (ws.append ρ) (extractRealizer d))
          (evalPVOmega (ws.append ρ) ((extractRealizer d).castTy (mrType_substOne φ t))) :=
        (evalPVOmega_castTy_heq _ _ _).symm
      have hsub := qRealizes_subst_heq (TySubst.one t) ρ φ hheq
      rw [evalSubst_one] at hsub
      have hq := hsub.mp (ih ρ ws hws hsat)
      simp only [extractRealizer, qRealizes, evalPVOmega, harg]
      exact ⟨hq, qRealizes_implies_sat _ _ _ hq⟩
  | @exE Γ Δ σ φ χ d₁ d₂ ih1 ih2 =>
      intro ρ ws hws hsat
      have ⟨hq1, hs1⟩ := ih1 ρ ws hws hsat
      let w := evalPVOmega (ws.append ρ) (extractRealizer d₁)
      have h2 := ih2 (.cons w.1 ρ) (.cons w.2 (castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws))
        (fun hm => by cases hm with | here => exact hq1 | there h => exact qrCtx_map_weaken w.1 hws h)
        (fun hm => by cases hm with | here => exact hs1 | there h => exact satCtx_map_weaken w.1 hsat h)
      have hheq : HEq (evalPVOmega (ws.append ρ) (extractRealizer (.exE d₁ d₂)))
          (evalPVOmega (.cons w.2 ((castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws).append (.cons w.1 ρ)))
            (extractRealizer d₂)) := by
        simp only [extractRealizer, evalPVOmega_subst, evalSubst_two, evalPVOmega,
          evalPVOmega_rename, pullback_lift, pullback_swapToFront]
        refine (evalPVOmega_castTy_heq (mrType_weaken χ) _ _).trans ?_
        rw [evalPVOmega_castCtx]
        have hcast :
            castEnv (congrArg (fun L => mrType φ :: (L ++ (σ :: Γ))) (mrTypes_map_weaken (τ := σ) Δ)).symm
              (.cons w.2 (ws.append (.cons w.1 ρ))) =
            .cons w.2 ((castEnv (mrTypes_map_weaken (τ := σ) Δ).symm ws).append (.cons w.1 ρ)) := by
          rw [castEnv_append, cons_castEnv]
        rw [hcast]
      have hren := qRealizes_rename_heq TyRen.wk (.cons w.1 ρ) χ hheq.symm
      rw [pullback_wk] at hren
      exact hren.mp h2
  | eqConv h => intro ρ _ _ _; exact evalPVOmega_conv h ρ
  | eqSubst φ s t heq hφ iheq ihφ =>
      intro ρ ws hws hsat
      have hst : evalPVOmega ρ s = evalPVOmega ρ t := iheq ρ ws hws hsat
      have hsub1 : qRealizes (.cons (evalPVOmega ρ s) ρ) φ
          (evalPVOmega (ws.append ρ) ((extractRealizer hφ).castTy (mrType_substOne φ s))) := by
        have hheq := (evalPVOmega_castTy_heq (mrType_substOne φ s) (ws.append ρ) (extractRealizer hφ)).symm
        have h := qRealizes_subst_heq (TySubst.one s) ρ φ hheq
        rw [evalSubst_one] at h
        exact h.mp (ihφ ρ ws hws hsat)
      rw [hst] at hsub1
      have hheq2 := evalPVOmega_castTy_heq (mrType_substOne φ t).symm (ws.append ρ)
        ((extractRealizer hφ).castTy (mrType_substOne φ s))
      have h2 := qRealizes_subst_heq (TySubst.one t) ρ φ hheq2
      rw [evalSubst_one] at h2
      exact h2.mpr hsub1
  | eqDec s t =>
      intro ρ ws _ _
      simp only [extractRealizer, qRealizes, Sat, evalPVOmega, evalPVOmega_condT, evalPVOmega_eqBT,
        evalPVOmega_zeroT, evalPVOmega_oneT, evalPVOmega_dropPrefix]
      by_cases h : evalPVOmega ρ s = evalPVOmega ρ t
      · simp only [h, ↓reduceIte, Nat.one_ne_zero]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun hne => absurd rfl hne⟩
      · simp only [h, ↓reduceIte]
        exact ⟨fun h0 => absurd h0 Nat.one_ne_zero,
          fun _ => ⟨⟨fun hf => hf, fun _ heq _ => heq⟩, fun hf => hf⟩⟩
  | arithAx ax =>
      intro ρ ws _ _
      exact (arithAx_realizes ax ρ ws).2
  | @np_pind Γ Δ b r₁ r₂ hbase hstep ihb ihs =>
      intro ρ ws hws hsat x
      apply (qRealizes_npForm_iff ρ x b r₁ r₂ _).mpr
      apply eval_npPind_lrn ρ ws b r₁ r₂
      · have hb := ihb ρ ws hws hsat
        have hheq := (evalPVOmega_castTy_heq (mrType_substOne (npForm b r₁ r₂) zeroT)
          (ws.append ρ) (extractRealizer hbase)).symm
        have hsub := qRealizes_subst_heq (TySubst.one zeroT) ρ (npForm b r₁ r₂) hheq
        rw [evalSubst_one, evalPVOmega_zeroT] at hsub
        exact (qRealizes_npForm_iff ρ 0 b r₁ r₂ _).mp (hsub.mp hb)
      · intro cur prev hprev_le hprev_eq
        let wPrev : Denote (mrType ((npForm b r₁ r₂).subst (substHalf Γ))) :=
          (mrType_subst (substHalf Γ) (npForm b r₁ r₂)).symm ▸ (prev, (PUnit.unit, PUnit.unit))
        have hwPrev_heq : HEq wPrev (prev, (PUnit.unit, PUnit.unit)) :=
          heq_cast_denote (mrType_subst (substHalf Γ) (npForm b r₁ r₂)).symm _
        have hprev_qr : qRealizes (.cons cur ρ) ((npForm b r₁ r₂).subst (substHalf Γ)) wPrev := by
          have hsub := qRealizes_subst_heq (substHalf Γ) (.cons cur ρ) (npForm b r₁ r₂) hwPrev_heq
          have henv : evalSubst (substHalf Γ) (.cons cur ρ) = .cons (cur / 2) ρ := by
            apply TyEnv.ext
            intro σ v; cases v with | vz => rfl | vs w => rw [lookup_evalSubst]; rfl
          rw [henv] at hsub
          exact hsub.mpr ((qRealizes_npForm_iff ρ (cur / 2) b r₁ r₂ _).mpr ⟨hprev_le, hprev_eq⟩)
        have hprev_sat : Sat (.cons cur ρ) ((npForm b r₁ r₂).subst (substHalf Γ)) :=
          qRealizes_implies_sat _ _ _ hprev_qr
        have hs := ihs (.cons cur ρ) (.cons wPrev (castEnv (mrTypes_map_weaken Δ).symm ws))
          (fun hm => by cases hm with | here => exact hprev_qr | there h => exact qrCtx_map_weaken cur hws h)
          (fun hm => by cases hm with | here => exact hprev_sat | there h => exact satCtx_map_weaken cur hsat h)
        let hctx : mrCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
            .prod .nat (.prod .unit .unit) :: (Δ.map mrType ++ .nat :: Γ) :=
          congrArg₂ List.cons
            ((mrType_subst (substHalf Γ) (npForm b r₁ r₂)).trans (mrType_npForm b r₁ r₂))
            (congrArg (· ++ (.nat :: Γ)) (mrTypes_map_weaken (τ := .nat) Δ))
        have h_inner :
            evalPVOmega (.cons cur (.cons prev (ws.append ρ)))
              (((extractRealizer hstep).castCtx hctx).rename
                (TyRen.lift (swapToFront (Δ.map mrType) .nat Γ)) |>.subst (npStepSubst (mrCtx Δ))) =
              evalPVOmega (.cons wPrev ((castEnv (mrTypes_map_weaken (τ := .nat) Δ).symm ws).append (.cons cur ρ)))
                (extractRealizer hstep) := by
          rw [evalPVOmega_subst, evalSubst_npStepSubst, evalPVOmega_rename, pullback_lift,
            pullback_swapToFront, evalPVOmega_castCtx]
          congr 1
          have hcons := castEnv_cons
            ((mrType_subst (substHalf Γ) (npForm b r₁ r₂)).trans (mrType_npForm b r₁ r₂)).symm
            (congrArg (· ++ (.nat :: Γ)) (mrTypes_map_weaken (τ := .nat) Δ).symm) hctx.symm
            (prev, (PUnit.unit, PUnit.unit)) (ws.append (.cons cur ρ))
          rw [hcons, ← castEnv_append]
          rfl
        have hs_eval :
            (evalPVOmega (.cons cur (.cons prev (ws.append ρ)))
              (((extractRealizer hstep).castCtx hctx).rename
                (TyRen.lift (swapToFront (Δ.map mrType) .nat Γ)) |>.subst (npStepSubst (mrCtx Δ)))).1 =
              (evalPVOmega
                ((TyEnv.cons wPrev (castEnv (mrTypes_map_weaken (τ := .nat) Δ).symm ws)).append (.cons cur ρ))
                (extractRealizer hstep)).1 :=
          congrArg Prod.fst h_inner
        have hst := (qRealizes_npForm_iff ρ cur b r₁ r₂ _).mp hs
        rw [← hs_eval] at hst
        exact hst
  | mp_ax h _ _ _ => cases h
  | ip_ef_ax h _ _ _ => cases h
  | ac_ft_ax h _ _ _ => cases h

/-! ## Section 2: Cook–Urquhart Gödel Dialectica `D`-Interpretation for `IPV^ω + MP + IP_ef + AC-FT` -/

/-- Paired positive (existential witness) and negative (universal challenge) simple finite types
`(σ(φ), τ(φ))` of the Dialectica translation `φ^D := ∃u^{σ(φ)} ∀v^{τ(φ)}, φ_D(u, v)`. -/
@[reducible] def dialTypes : {Γ : TyCtx} → IPVForm Γ → SimpleType × SimpleType
  | _, .eq _ _ => (.unit, .unit)
  | _, .bot => (.unit, .unit)
  | _, .and φ ψ =>
      let p₁ := dialTypes φ
      let p₂ := dialTypes ψ
      (.prod p₁.1 p₂.1, .prod p₁.2 p₂.2)
  | _, .or φ ψ =>
      let p₁ := dialTypes φ
      let p₂ := dialTypes ψ
      (.prod .nat (.prod p₁.1 p₂.1), .prod p₁.2 p₂.2)
  | _, .impl φ ψ =>
      let p₁ := dialTypes φ
      let p₂ := dialTypes ψ
      (.prod (.arrow p₁.1 p₂.1) (.arrow (.prod p₁.1 p₂.2) p₁.2), .prod p₁.1 p₂.2)
  | _, .ex σ φ =>
      let p := dialTypes φ
      (.prod σ p.1, p.2)
  | _, .all σ φ =>
      let p := dialTypes φ
      (.arrow σ p.1, .prod σ p.2)

/-- Positive (existential witness) simple finite type `σ(φ)` of the Dialectica translation. -/
abbrev dialPosType {Γ : TyCtx} (φ : IPVForm Γ) : SimpleType :=
  (dialTypes φ).1

/-- Negative (universal challenge) simple finite type `τ(φ)` of the Dialectica translation. -/
abbrev dialNegType {Γ : TyCtx} (φ : IPVForm Γ) : SimpleType :=
  (dialTypes φ).2

/-- Both `dialPosType` and `dialNegType` are invariant under variable renaming. -/
theorem dialTypes_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : IPVForm Γ,
      dialPosType (φ.rename r) = dialPosType φ ∧ dialNegType (φ.rename r) = dialNegType φ
  | .eq _ _ => ⟨rfl, rfl⟩
  | .bot => ⟨rfl, rfl⟩
  | .and φ ψ =>
      let ⟨hp1, hn1⟩ := dialTypes_rename r φ
      let ⟨hp2, hn2⟩ := dialTypes_rename r ψ
      ⟨congrArg₂ SimpleType.prod hp1 hp2, congrArg₂ SimpleType.prod hn1 hn2⟩
  | .or φ ψ =>
      let ⟨hp1, hn1⟩ := dialTypes_rename r φ
      let ⟨hp2, hn2⟩ := dialTypes_rename r ψ
      ⟨congrArg (SimpleType.prod .nat) (congrArg₂ SimpleType.prod hp1 hp2),
       congrArg₂ SimpleType.prod hn1 hn2⟩
  | .impl φ ψ =>
      let ⟨hp1, hn1⟩ := dialTypes_rename r φ
      let ⟨hp2, hn2⟩ := dialTypes_rename r ψ
      ⟨congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hp1 hn2) hn1),
       congrArg₂ SimpleType.prod hp1 hn2⟩
  | .ex σ φ =>
      let ⟨hp, hn⟩ := dialTypes_rename (TyRen.lift r) φ
      ⟨congrArg (SimpleType.prod σ) hp, hn⟩
  | .all σ φ =>
      let ⟨hp, hn⟩ := dialTypes_rename (TyRen.lift r) φ
      ⟨congrArg (SimpleType.arrow σ) hp, congrArg (SimpleType.prod σ) hn⟩

/-- `dialPosType` is invariant under weakening. -/
theorem dialPosType_weaken {Γ : TyCtx} {τ : SimpleType} (φ : IPVForm Γ) :
    dialPosType (φ.weaken (τ := τ)) = dialPosType φ :=
  (dialTypes_rename TyRen.wk φ).1

/-- `dialNegType` is invariant under weakening. -/
theorem dialNegType_weaken {Γ : TyCtx} {τ : SimpleType} (φ : IPVForm Γ) :
    dialNegType (φ.weaken (τ := τ)) = dialNegType φ :=
  (dialTypes_rename TyRen.wk φ).2

/-- Both `dialPosType` and `dialNegType` are invariant under simultaneous substitution. -/
theorem dialTypes_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ φ : IPVForm Γ,
      dialPosType (φ.subst θ) = dialPosType φ ∧ dialNegType (φ.subst θ) = dialNegType φ
  | .eq _ _ => ⟨rfl, rfl⟩
  | .bot => ⟨rfl, rfl⟩
  | .and φ ψ =>
      let ⟨hp1, hn1⟩ := dialTypes_subst θ φ
      let ⟨hp2, hn2⟩ := dialTypes_subst θ ψ
      ⟨congrArg₂ SimpleType.prod hp1 hp2, congrArg₂ SimpleType.prod hn1 hn2⟩
  | .or φ ψ =>
      let ⟨hp1, hn1⟩ := dialTypes_subst θ φ
      let ⟨hp2, hn2⟩ := dialTypes_subst θ ψ
      ⟨congrArg (SimpleType.prod .nat) (congrArg₂ SimpleType.prod hp1 hp2),
       congrArg₂ SimpleType.prod hn1 hn2⟩
  | .impl φ ψ =>
      let ⟨hp1, hn1⟩ := dialTypes_subst θ φ
      let ⟨hp2, hn2⟩ := dialTypes_subst θ ψ
      ⟨congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hp1 hn2) hn1),
       congrArg₂ SimpleType.prod hp1 hn2⟩
  | .ex σ φ =>
      let ⟨hp, hn⟩ := dialTypes_subst (TySubst.lift θ) φ
      ⟨congrArg (SimpleType.prod σ) hp, hn⟩
  | .all σ φ =>
      let ⟨hp, hn⟩ := dialTypes_subst (TySubst.lift θ) φ
      ⟨congrArg (SimpleType.arrow σ) hp, congrArg (SimpleType.prod σ) hn⟩

/-- `dialPosType` is invariant under single-variable substitution. -/
theorem dialPosType_substOne {Γ : TyCtx} {α : SimpleType} (φ : IPVForm (α :: Γ)) (s : PVOmegaTerm Γ α) :
    dialPosType (φ.substOne s) = dialPosType φ :=
  (dialTypes_subst (TySubst.one s) φ).1

/-- `dialNegType` is invariant under single-variable substitution. -/
theorem dialNegType_substOne {Γ : TyCtx} {α : SimpleType} (φ : IPVForm (α :: Γ)) (s : PVOmegaTerm Γ α) :
    dialNegType (φ.substOne s) = dialNegType φ :=
  (dialTypes_subst (TySubst.one s) φ).2

/-- `dialPosType` of an `npForm` formula is `.prod .nat (.prod .unit .unit)`. -/
theorem dialPosType_npForm {Γ : TyCtx} (b : PVOmegaTerm (.nat :: Γ) .nat)
    (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat) :
    dialPosType (npForm b r₁ r₂) = .prod .nat (.prod .unit .unit) := rfl

/-- Mapping `dialPosType` over weakened hypotheses preserves the list of positive witness types. -/
theorem dialPosTypes_map_weaken {Γ : TyCtx} {τ : SimpleType} (Δ : List (IPVForm Γ)) :
    (Δ.map (IPVForm.weaken (τ := τ))).map dialPosType = Δ.map dialPosType := by
  induction Δ with
  | nil => rfl
  | cons φ Δ' ih => simp only [List.map_cons, dialPosType_weaken, ih]

/-- Quantifier-free Dialectica matrix `φ_D(u, v)` evaluated in standard environment `ρ`. -/
def dialMatrix : ∀ {Γ : TyCtx}, TyEnv Γ → (φ : IPVForm Γ) →
    Denote (dialPosType φ) → Denote (dialNegType φ) → Prop
  | _, ρ, .eq s t, _, _ => evalPVOmega ρ s = evalPVOmega ρ t
  | _, _, .bot, _, _ => False
  | _, ρ, .and φ ψ, u, v => dialMatrix ρ φ u.1 v.1 ∧ dialMatrix ρ ψ u.2 v.2
  | _, ρ, .or φ ψ, u, v =>
      (u.1 = 0 → dialMatrix ρ φ u.2.1 v.1) ∧ (u.1 ≠ 0 → dialMatrix ρ ψ u.2.2 v.2)
  | _, ρ, .impl φ ψ, u, v =>
      dialMatrix ρ φ v.1 (u.2 v) → dialMatrix ρ ψ (u.1 v.1) v.2
  | _, ρ, .ex _ φ, u, v => dialMatrix (.cons u.1 ρ) φ u.2 v
  | _, ρ, .all _ φ, u, v => dialMatrix (.cons v.1 ρ) φ (u v.1) v.2

/-- `dialMatrix` is invariant under renaming along heterogeneously equal witnesses and challenges. -/
theorem dialMatrix_rename_heq {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : IPVForm Γ)
      {u₁ : Denote (dialPosType (φ.rename r))} {u₂ : Denote (dialPosType φ)}
      {v₁ : Denote (dialNegType (φ.rename r))} {v₂ : Denote (dialNegType φ)},
      HEq u₁ u₂ → HEq v₁ v₂ →
      (dialMatrix ρ (φ.rename r) u₁ v₁ ↔ dialMatrix (ρ.pullback r) φ u₂ v₂)
  | .eq s t, _, _, _, _, _, _ => by simp only [IPVForm.rename, dialMatrix, evalPVOmega_rename]
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, _, _, hu, hv =>
      let ⟨hp1, hn1⟩ := dialTypes_rename r φ
      let ⟨hp2, hn2⟩ := dialTypes_rename r ψ
      and_congr
        (dialMatrix_rename_heq r ρ φ (heq_prod_fst hp1 hp2 hu) (heq_prod_fst hn1 hn2 hv))
        (dialMatrix_rename_heq r ρ ψ (heq_prod_snd hp1 hp2 hu) (heq_prod_snd hn1 hn2 hv))
  | .or φ ψ, u₁, u₂, _, _, hu, hv => by
      let ⟨hp1, hn1⟩ := dialTypes_rename r φ
      let ⟨hp2, hn2⟩ := dialTypes_rename r ψ
      have htag : u₁.1 = u₂.1 := eq_of_heq (heq_prod_fst rfl (congrArg₂ SimpleType.prod hp1 hp2) hu)
      have hpair := heq_prod_snd rfl (congrArg₂ SimpleType.prod hp1 hp2) hu
      have hL := dialMatrix_rename_heq r ρ φ (heq_prod_fst hp1 hp2 hpair) (heq_prod_fst hn1 hn2 hv)
      have hR := dialMatrix_rename_heq r ρ ψ (heq_prod_snd hp1 hp2 hpair) (heq_prod_snd hn1 hn2 hv)
      simp only [IPVForm.rename, dialMatrix, htag]
      exact and_congr (imp_congr_right fun _ => hL) (imp_congr_right fun _ => hR)
  | .impl φ ψ, _, _, _, _, hu, hv => by
      let ⟨hp1, hn1⟩ := dialTypes_rename r φ
      let ⟨hp2, hn2⟩ := dialTypes_rename r ψ
      have hF := heq_prod_fst (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hp1 hn2) hn1) hu
      have hG := heq_prod_snd (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hp1 hn2) hn1) hu
      have hv1 := heq_prod_fst hp1 hn2 hv
      have hv2 := heq_prod_snd hp1 hn2 hv
      have hGv := heq_arrow_app (congrArg₂ SimpleType.prod hp1 hn2) hn1 hG hv
      have hFv := heq_arrow_app hp1 hp2 hF hv1
      exact imp_congr (dialMatrix_rename_heq r ρ φ hv1 hGv) (dialMatrix_rename_heq r ρ ψ hFv hv2)
  | .ex σ φ, u₁, u₂, _, _, hu, hv => by
      let ⟨hp, _⟩ := dialTypes_rename (TyRen.lift r) φ
      have hx : u₁.1 = u₂.1 := eq_of_heq (heq_prod_fst rfl hp hu)
      have h2 := heq_prod_snd rfl hp hu
      simp only [IPVForm.rename, dialMatrix, hx]
      simpa only [pullback_lift] using dialMatrix_rename_heq (TyRen.lift r) (.cons u₂.1 ρ) φ h2 hv
  | .all σ φ, _, _, v₁, v₂, hu, hv => by
      let ⟨hp, hn⟩ := dialTypes_rename (TyRen.lift r) φ
      rcases v₁ with ⟨x₁, v₁'⟩
      rcases v₂ with ⟨x₂, v₂'⟩
      have hx : x₁ = x₂ := eq_of_heq (heq_prod_fst rfl hn hv)
      subst hx
      have h2 := heq_prod_snd rfl hn hv
      have hfx := heq_arrow_app rfl hp hu (HEq.rfl (a := x₁))
      simp only [IPVForm.rename, dialMatrix]
      simpa only [pullback_lift] using dialMatrix_rename_heq (TyRen.lift r) (.cons x₁ ρ) φ hfx h2

/-- `dialMatrix` is invariant under simultaneous substitution along heterogeneously equal data. -/
theorem dialMatrix_subst_heq {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : IPVForm Γ)
      {u₁ : Denote (dialPosType (φ.subst θ))} {u₂ : Denote (dialPosType φ)}
      {v₁ : Denote (dialNegType (φ.subst θ))} {v₂ : Denote (dialNegType φ)},
      HEq u₁ u₂ → HEq v₁ v₂ →
      (dialMatrix ρ (φ.subst θ) u₁ v₁ ↔ dialMatrix (evalSubst θ ρ) φ u₂ v₂)
  | .eq s t, _, _, _, _, _, _ => by simp only [IPVForm.subst, dialMatrix, evalPVOmega_subst]
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, _, _, hu, hv =>
      let ⟨hp1, hn1⟩ := dialTypes_subst θ φ
      let ⟨hp2, hn2⟩ := dialTypes_subst θ ψ
      and_congr
        (dialMatrix_subst_heq θ ρ φ (heq_prod_fst hp1 hp2 hu) (heq_prod_fst hn1 hn2 hv))
        (dialMatrix_subst_heq θ ρ ψ (heq_prod_snd hp1 hp2 hu) (heq_prod_snd hn1 hn2 hv))
  | .or φ ψ, u₁, u₂, _, _, hu, hv => by
      let ⟨hp1, hn1⟩ := dialTypes_subst θ φ
      let ⟨hp2, hn2⟩ := dialTypes_subst θ ψ
      have htag : u₁.1 = u₂.1 := eq_of_heq (heq_prod_fst rfl (congrArg₂ SimpleType.prod hp1 hp2) hu)
      have hpair := heq_prod_snd rfl (congrArg₂ SimpleType.prod hp1 hp2) hu
      have hL := dialMatrix_subst_heq θ ρ φ (heq_prod_fst hp1 hp2 hpair) (heq_prod_fst hn1 hn2 hv)
      have hR := dialMatrix_subst_heq θ ρ ψ (heq_prod_snd hp1 hp2 hpair) (heq_prod_snd hn1 hn2 hv)
      simp only [IPVForm.subst, dialMatrix, htag]
      exact and_congr (imp_congr_right fun _ => hL) (imp_congr_right fun _ => hR)
  | .impl φ ψ, _, _, _, _, hu, hv => by
      let ⟨hp1, hn1⟩ := dialTypes_subst θ φ
      let ⟨hp2, hn2⟩ := dialTypes_subst θ ψ
      have hF := heq_prod_fst (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hp1 hn2) hn1) hu
      have hG := heq_prod_snd (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hp1 hn2) hn1) hu
      have hv1 := heq_prod_fst hp1 hn2 hv
      have hv2 := heq_prod_snd hp1 hn2 hv
      have hGv := heq_arrow_app (congrArg₂ SimpleType.prod hp1 hn2) hn1 hG hv
      have hFv := heq_arrow_app hp1 hp2 hF hv1
      exact imp_congr (dialMatrix_subst_heq θ ρ φ hv1 hGv) (dialMatrix_subst_heq θ ρ ψ hFv hv2)
  | .ex σ φ, u₁, u₂, _, _, hu, hv => by
      let ⟨hp, _⟩ := dialTypes_subst (TySubst.lift θ) φ
      have hx : u₁.1 = u₂.1 := eq_of_heq (heq_prod_fst rfl hp hu)
      have h2 := heq_prod_snd rfl hp hu
      simp only [IPVForm.subst, dialMatrix, hx]
      simpa only [evalSubst_lift] using dialMatrix_subst_heq (TySubst.lift θ) (.cons u₂.1 ρ) φ h2 hv
  | .all σ φ, _, _, v₁, v₂, hu, hv => by
      let ⟨hp, hn⟩ := dialTypes_subst (TySubst.lift θ) φ
      rcases v₁ with ⟨x₁, v₁'⟩
      rcases v₂ with ⟨x₂, v₂'⟩
      have hx : x₁ = x₂ := eq_of_heq (heq_prod_fst rfl hn hv)
      subst hx
      have h2 := heq_prod_snd rfl hn hv
      have hfx := heq_arrow_app rfl hp hu (HEq.rfl (a := x₁))
      simp only [IPVForm.subst, dialMatrix]
      simpa only [evalSubst_lift] using dialMatrix_subst_heq (TySubst.lift θ) (.cons x₁ ρ) φ hfx h2

/-- Existential-free (`IsEF`) formulas have Dialectica matrices completely independent of their
positive witness argument `u`. -/
theorem dialMatrix_isEF_irrel {Γ : TyCtx} {A : IPVForm Γ} (hEF : IsEF A) :
    ∀ (ρ : TyEnv Γ) (u₁ u₂ : Denote (dialPosType A)) (v : Denote (dialNegType A)),
      dialMatrix ρ A u₁ v ↔ dialMatrix ρ A u₂ v := by
  induction hEF with
  | eq _ _ => intro _ _ _ _; exact Iff.rfl
  | bot => intro _ _ _ _; exact Iff.rfl
  | and _ _ ih1 ih2 =>
      intro ρ u₁ u₂ v
      exact and_congr (ih1 ρ u₁.1 u₂.1 v.1) (ih2 ρ u₁.2 u₂.2 v.2)
  | implEq _ _ _ ih =>
      intro ρ u₁ u₂ v
      exact imp_congr_right fun _ => ih ρ (u₁.1 v.1) (u₂.1 v.1) v.2
  | all _ ih =>
      intro ρ u₁ u₂ v
      exact ih (.cons v.1 ρ) (u₁ v.1) (u₂ v.1) v.2

/-- Substitution projecting the first components of `(v, u)` for `dialDec (.and φ ψ)`. -/
def dialSubFst (σ₁ σ₂ τ₁ τ₂ : SimpleType) (Γ : TyCtx) :
    TySubst (τ₁ :: σ₁ :: Γ) (.prod τ₁ τ₂ :: .prod σ₁ σ₂ :: Γ)
  | _, .vz => .fst (.var .vz)
  | _, .vs .vz => .fst (.var (.vs .vz))
  | _, .vs (.vs w) => .var (.vs (.vs w))

/-- Substitution projecting the second components of `(v, u)` for `dialDec (.and φ ψ)`. -/
def dialSubSnd (σ₁ σ₂ τ₁ τ₂ : SimpleType) (Γ : TyCtx) :
    TySubst (τ₂ :: σ₂ :: Γ) (.prod τ₁ τ₂ :: .prod σ₁ σ₂ :: Γ)
  | _, .vz => .snd (.var .vz)
  | _, .vs .vz => .snd (.var (.vs .vz))
  | _, .vs (.vs w) => .var (.vs (.vs w))

/-- Substitution projecting left disjunct components for `dialDec (.or φ ψ)`. -/
def dialSubOrL (σ₁ σ₂ τ₁ τ₂ : SimpleType) (Γ : TyCtx) :
    TySubst (τ₁ :: σ₁ :: Γ) (.prod τ₁ τ₂ :: .prod .nat (.prod σ₁ σ₂) :: Γ)
  | _, .vz => .fst (.var .vz)
  | _, .vs .vz => .fst (.snd (.var (.vs .vz)))
  | _, .vs (.vs w) => .var (.vs (.vs w))

/-- Substitution projecting right disjunct components for `dialDec (.or φ ψ)`. -/
def dialSubOrR (σ₁ σ₂ τ₁ τ₂ : SimpleType) (Γ : TyCtx) :
    TySubst (τ₂ :: σ₂ :: Γ) (.prod τ₁ τ₂ :: .prod .nat (.prod σ₁ σ₂) :: Γ)
  | _, .vz => .snd (.var .vz)
  | _, .vs .vz => .snd (.snd (.var (.vs .vz)))
  | _, .vs (.vs w) => .var (.vs (.vs w))

/-- Substitution wiring the antecedent challenge `G(v)` and witness `v.1` for `dialDec (.impl φ ψ)`. -/
def dialSubImpA (σ₁ σ₂ τ₁ τ₂ : SimpleType) (Γ : TyCtx) :
    TySubst (τ₁ :: σ₁ :: Γ)
      (.prod σ₁ τ₂ :: .prod (.arrow σ₁ σ₂) (.arrow (.prod σ₁ τ₂) τ₁) :: Γ)
  | _, .vz => .app (.snd (.var (.vs .vz))) (.var .vz)
  | _, .vs .vz => .fst (.var .vz)
  | _, .vs (.vs w) => .var (.vs (.vs w))

/-- Substitution wiring the consequent witness `F(v.1)` and challenge `v.2` for `dialDec (.impl φ ψ)`. -/
def dialSubImpB (σ₁ σ₂ τ₁ τ₂ : SimpleType) (Γ : TyCtx) :
    TySubst (τ₂ :: σ₂ :: Γ)
      (.prod σ₁ τ₂ :: .prod (.arrow σ₁ σ₂) (.arrow (.prod σ₁ τ₂) τ₁) :: Γ)
  | _, .vz => .snd (.var .vz)
  | _, .vs .vz => .app (.fst (.var (.vs .vz))) (.fst (.var .vz))
  | _, .vs (.vs w) => .var (.vs (.vs w))

/-- Substitution unpacking an existential witness `(x, u_φ)` for `dialDec (.ex α φ)`. -/
def dialSubEx (α σ τ : SimpleType) (Γ : TyCtx) :
    TySubst (τ :: σ :: α :: Γ) (τ :: .prod α σ :: Γ)
  | _, .vz => .var .vz
  | _, .vs .vz => .snd (.var (.vs .vz))
  | _, .vs (.vs .vz) => .fst (.var (.vs .vz))
  | _, .vs (.vs (.vs w)) => .var (.vs (.vs w))

/-- Substitution unpacking a universal challenge `(x, v_φ)` and applying `u x` for `dialDec (.all α φ)`. -/
def dialSubAll (α σ τ : SimpleType) (Γ : TyCtx) :
    TySubst (τ :: σ :: α :: Γ) (.prod α τ :: .arrow α σ :: Γ)
  | _, .vz => .snd (.var .vz)
  | _, .vs .vz => .app (.var (.vs .vz)) (.fst (.var .vz))
  | _, .vs (.vs .vz) => .fst (.var .vz)
  | _, .vs (.vs (.vs w)) => .var (.vs (.vs w))

/-- Explicit `PV^ω` Boolean decision term `dialDec φ` deciding the quantifier-free Dialectica
matrix `dialMatrix ρ φ u v` inside `PV^ω` (nonzero iff `dialMatrix ρ φ u v` holds). -/
def dialDec : ∀ {Γ : TyCtx} (φ : IPVForm Γ),
    PVOmegaTerm (dialNegType φ :: dialPosType φ :: Γ) .nat
  | _, .eq s t => eqBT s.weaken.weaken t.weaken.weaken
  | _, .bot => zeroT
  | Γ, .and φ ψ =>
      andBT
        ((dialDec φ).subst (dialSubFst (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ))
        ((dialDec ψ).subst (dialSubSnd (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ))
  | Γ, .or φ ψ =>
      condT (.fst (.var (.vs .vz)))
        ((dialDec ψ).subst (dialSubOrR (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ))
        ((dialDec φ).subst (dialSubOrL (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ))
  | Γ, .impl φ ψ =>
      implBT
        ((dialDec φ).subst (dialSubImpA (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ))
        ((dialDec ψ).subst (dialSubImpB (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ))
  | Γ, .ex α φ =>
      (dialDec φ).subst (dialSubEx α (dialPosType φ) (dialNegType φ) Γ)
  | Γ, .all α φ =>
      (dialDec φ).subst (dialSubAll α (dialPosType φ) (dialNegType φ) Γ)

/-- **Constructive Decidability of the Dialectica Matrix (`evalPVOmega_dialDec_iff`):**
For every `IPV^ω` formula `φ`, `dialDec φ` evaluates to a nonzero natural number iff
`dialMatrix ρ φ u v` holds. -/
theorem evalPVOmega_dialDec_iff :
    ∀ {Γ : TyCtx} (φ : IPVForm Γ) (ρ : TyEnv Γ)
      (u : Denote (dialPosType φ)) (v : Denote (dialNegType φ)),
      evalPVOmega (.cons v (.cons u ρ)) (dialDec φ) ≠ 0 ↔ dialMatrix ρ φ u v
  | _, .eq s t, ρ, _, _ => by
      simp only [dialDec, dialMatrix, evalPVOmega_eqBT, evalPVOmega_weaken]
      by_cases h : evalPVOmega ρ s = evalPVOmega ρ t <;> simp [h]
  | _, .bot, _, _, _ => by
      simp only [dialDec, dialMatrix, evalPVOmega_zeroT, ne_eq, not_true_eq_false]
  | Γ, .and φ ψ, ρ, u, v => by
      simp only [dialDec, dialMatrix, evalPVOmega_andBT, evalPVOmega_subst]
      have h1 : evalSubst (dialSubFst (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ)
          (.cons v (.cons u ρ)) = .cons v.1 (.cons u.1 ρ) :=
        TyEnv.ext fun w => by
          cases w with | vz => rfl | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      have h2 : evalSubst (dialSubSnd (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ)
          (.cons v (.cons u ρ)) = .cons v.2 (.cons u.2 ρ) :=
        TyEnv.ext fun w => by
          cases w with | vz => rfl | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      rw [h1, h2]
      have ih1 := evalPVOmega_dialDec_iff φ ρ u.1 v.1
      have ih2 := evalPVOmega_dialDec_iff ψ ρ u.2 v.2
      by_cases ha : evalPVOmega (.cons v.1 (.cons u.1 ρ)) (dialDec φ) = 0
      · simp only [ha, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
        intro ⟨hφ, _⟩; exact (ih1.mpr hφ) ha
      · simp only [ha, ↓reduceIte]
        exact ⟨fun hb => ⟨ih1.mp ha, ih2.mp hb⟩, fun ⟨_, hψ⟩ => ih2.mpr hψ⟩
  | Γ, .or φ ψ, ρ, u, v => by
      simp only [dialDec, dialMatrix, evalPVOmega_condT, evalPVOmega_subst, evalPVOmega, TyEnv.lookup]
      have h1 : evalSubst (dialSubOrL (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ)
          (.cons v (.cons u ρ)) = .cons v.1 (.cons u.2.1 ρ) :=
        TyEnv.ext fun w => by
          cases w with | vz => rfl | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      have h2 : evalSubst (dialSubOrR (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ)
          (.cons v (.cons u ρ)) = .cons v.2 (.cons u.2.2 ρ) :=
        TyEnv.ext fun w => by
          cases w with | vz => rfl | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      rw [h1, h2]
      have ih1 := evalPVOmega_dialDec_iff φ ρ u.2.1 v.1
      have ih2 := evalPVOmega_dialDec_iff ψ ρ u.2.2 v.2
      by_cases htag : u.1 = 0
      · simp only [htag, ↓reduceIte]
        exact ⟨fun h => ⟨fun _ => ih1.mp h, fun hne => absurd rfl hne⟩, fun ⟨hL, _⟩ => ih1.mpr (hL trivial)⟩
      · simp only [htag, ↓reduceIte]
        exact ⟨fun h => ⟨fun h0 => False.elim h0, fun _ => ih2.mp h⟩, fun ⟨_, hR⟩ => ih2.mpr (hR htag)⟩
  | Γ, .impl φ ψ, ρ, u, v => by
      simp only [dialDec, dialMatrix, evalPVOmega_implBT, evalPVOmega_subst]
      have h1 : evalSubst (dialSubImpA (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ)
          (.cons v (.cons u ρ)) = .cons (u.2 v) (.cons v.1 ρ) :=
        TyEnv.ext fun w => by
          cases w with | vz => rfl | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      have h2 : evalSubst (dialSubImpB (dialPosType φ) (dialPosType ψ) (dialNegType φ) (dialNegType ψ) Γ)
          (.cons v (.cons u ρ)) = .cons v.2 (.cons (u.1 v.1) ρ) :=
        TyEnv.ext fun w => by
          cases w with | vz => rfl | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      rw [h1, h2]
      have ih1 := evalPVOmega_dialDec_iff φ ρ v.1 (u.2 v)
      have ih2 := evalPVOmega_dialDec_iff ψ ρ (u.1 v.1) v.2
      by_cases ha : evalPVOmega (.cons (u.2 v) (.cons v.1 ρ)) (dialDec φ) = 0
      · simp only [ha, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_iff]
        intro hφ; exact absurd ha (ih1.mpr hφ)
      · simp only [ha, ↓reduceIte]
        exact ⟨fun hb _ => ih2.mp hb, fun himp => ih2.mpr (himp (ih1.mp ha))⟩
  | Γ, .ex α φ, ρ, u, v => by
      simp only [dialDec, dialMatrix, evalPVOmega_subst]
      have h1 : evalSubst (dialSubEx α (dialPosType φ) (dialNegType φ) Γ) (.cons v (.cons u ρ)) =
          .cons v (.cons u.2 (.cons u.1 ρ)) :=
        TyEnv.ext fun w => by
          cases w with
          | vz => rfl
          | vs w =>
              cases w with
              | vz => rfl
              | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      rw [h1]
      exact evalPVOmega_dialDec_iff φ (.cons u.1 ρ) u.2 v
  | Γ, .all α φ, ρ, u, v => by
      simp only [dialDec, dialMatrix, evalPVOmega_subst]
      have h1 : evalSubst (dialSubAll α (dialPosType φ) (dialNegType φ) Γ) (.cons v (.cons u ρ)) =
          .cons v.2 (.cons (u v.1) (.cons v.1 ρ)) :=
        TyEnv.ext fun w => by
          cases w with
          | vz => rfl
          | vs w =>
              cases w with
              | vz => rfl
              | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      rw [h1]
      exact evalPVOmega_dialDec_iff φ (.cons v.1 ρ) (u v.1) v.2

/-- Apply `dialDec φ` in an extended context `Δ` via renaming `r : TyRen Γ Δ` and witness/challenge
terms `u, v`. -/
def dialDecApp {Γ Δ : TyCtx} (φ : IPVForm Γ) (r : TyRen Γ Δ)
    (u : PVOmegaTerm Δ (dialPosType φ)) (v : PVOmegaTerm Δ (dialNegType φ)) :
    PVOmegaTerm Δ .nat :=
  ((dialDec φ).rename (TyRen.lift2 r)).subst (TySubst.two v u)

/-- Evaluating `dialDecApp φ r u v` is nonzero iff `dialMatrix (ρ.pullback r) φ (eval u) (eval v)`. -/
theorem evalPVOmega_dialDecApp_iff {Γ Δ : TyCtx} (φ : IPVForm Γ) (r : TyRen Γ Δ)
    (ρ : TyEnv Δ) (u : PVOmegaTerm Δ (dialPosType φ)) (v : PVOmegaTerm Δ (dialNegType φ)) :
    evalPVOmega ρ (dialDecApp φ r u v) ≠ 0 ↔
      dialMatrix (ρ.pullback r) φ (evalPVOmega ρ u) (evalPVOmega ρ v) := by
  unfold dialDecApp
  rw [evalPVOmega_subst, evalSubst_two, evalPVOmega_rename]
  dsimp only [TyRen.lift2]
  rw [pullback_lift, pullback_lift]
  exact evalPVOmega_dialDec_iff φ (ρ.pullback r) (evalPVOmega ρ u) (evalPVOmega ρ v)

/-- Typing context `(Δ.map dialPosType) ++ Γ` of Dialectica positive hypothesis witnesses followed
by object variables. -/
abbrev dialCtx {Γ : TyCtx} (Δ : List (IPVForm Γ)) : TyCtx :=
  Δ.map dialPosType ++ Γ

/-- Constructive Dialectica realizer bundle for a sequent `Γ; Δ ⊢ φ`:
- `pos` computes a positive witness `u : dialPosType φ` from the positive witnesses of `Δ` and `Γ`;
- `neg h` computes, for each hypothesis `h : MemIdx ψ Δ`, a negative challenge `v_ψ : dialNegType ψ`
  from a challenge `v : dialNegType φ`, the positive witnesses of `Δ`, and `Γ`. -/
structure DialRealizer {Γ : TyCtx} (Δ : List (IPVForm Γ)) (φ : IPVForm Γ) where
  pos : PVOmegaTerm (dialCtx Δ) (dialPosType φ)
  neg : ∀ {ψ : IPVForm Γ}, MemIdx ψ Δ → PVOmegaTerm (dialNegType φ :: dialCtx Δ) (dialNegType ψ)

/-- Soundness predicate for a `DialRealizer Δ φ`: for every `ρ`, `us`, and challenge `v`, if all
hypotheses in `Δ` survive their computed challenges `R.neg h`, then `φ_D(R.pos, v)` holds. -/
def DialSound {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (R : DialRealizer Δ φ) : Prop :=
  ∀ (ρ : TyEnv Γ) (us : TyEnv (Δ.map dialPosType)) (v : Denote (dialNegType φ)),
    (∀ {ψ : IPVForm Γ} (h : MemIdx ψ Δ),
      dialMatrix ρ ψ (lookupMapped dialPosType us h)
        (evalPVOmega (.cons v (us.append ρ)) (R.neg h))) →
    dialMatrix ρ φ (evalPVOmega (us.append ρ) R.pos) v

/-- Substitution feeding `(v_res, u_head)` into a term in `τ_res :: σ_head :: Ω`. -/
def subHeadTwo {Ω : TyCtx} {α β γ : SimpleType}
    (s₀ : PVOmegaTerm (γ :: Ω) α) (s₁ : PVOmegaTerm (γ :: Ω) β) :
    TySubst (α :: β :: Ω) (γ :: Ω)
  | _, .vz => s₀
  | _, .vs .vz => s₁
  | _, .vs (.vs u) => .var (.vs u)

/-- Evaluating `subHeadTwo s₀ s₁` in `.cons c ρ` gives `.cons (eval s₀) (.cons (eval s₁) ρ)`. -/
theorem evalSubst_subHeadTwo {Ω : TyCtx} {α β γ : SimpleType}
    (s₀ : PVOmegaTerm (γ :: Ω) α) (s₁ : PVOmegaTerm (γ :: Ω) β)
    (c : Denote γ) (ρ : TyEnv Ω) :
    evalSubst (subHeadTwo s₀ s₁) (.cons c ρ) =
      .cons (evalPVOmega (.cons c ρ) s₀) (.cons (evalPVOmega (.cons c ρ) s₁) ρ) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- Substitution feeding `(v_res, u_head, x)` into `τ_res :: σ_head :: σ :: Ω` from `γ :: Ω`. -/
def subHeadThree {Ω : TyCtx} {α β δ γ : SimpleType}
    (s₀ : PVOmegaTerm (γ :: Ω) α) (s₁ : PVOmegaTerm (γ :: Ω) β) (s₂ : PVOmegaTerm (γ :: Ω) δ) :
    TySubst (α :: β :: δ :: Ω) (γ :: Ω)
  | _, .vz => s₀
  | _, .vs .vz => s₁
  | _, .vs (.vs .vz) => s₂
  | _, .vs (.vs (.vs u)) => .var (.vs u)

/-- Evaluating `subHeadThree s₀ s₁ s₂` in `.cons c ρ`. -/
theorem evalSubst_subHeadThree {Ω : TyCtx} {α β δ γ : SimpleType}
    (s₀ : PVOmegaTerm (γ :: Ω) α) (s₁ : PVOmegaTerm (γ :: Ω) β) (s₂ : PVOmegaTerm (γ :: Ω) δ)
    (c : Denote γ) (ρ : TyEnv Ω) :
    evalSubst (subHeadThree s₀ s₁ s₂) (.cons c ρ) =
      .cons (evalPVOmega (.cons c ρ) s₀)
        (.cons (evalPVOmega (.cons c ρ) s₁) (.cons (evalPVOmega (.cons c ρ) s₂) ρ)) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v =>
        cases v with
        | vz => rfl
        | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- Substitution replacing the head variable of `α :: Ω` with a term in `γ :: Ω`. -/
def subHeadOne {Ω : TyCtx} {α γ : SimpleType} (s : PVOmegaTerm (γ :: Ω) α) :
    TySubst (α :: Ω) (γ :: Ω)
  | _, .vz => s
  | _, .vs u => .var (.vs u)

/-- Evaluating `subHeadOne s` in `.cons c ρ` gives `.cons (eval s) ρ`. -/
theorem evalSubst_subHeadOne {Ω : TyCtx} {α γ : SimpleType}
    (s : PVOmegaTerm (γ :: Ω) α) (c : Denote γ) (ρ : TyEnv Ω) :
    evalSubst (subHeadOne s) (.cons c ρ) = .cons (evalPVOmega (.cons c ρ) s) ρ :=
  TyEnv.ext fun v => by cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- Substitution instantiating `r₁, r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat` at `(y, cur)` in
`.nat :: dialCtx Δ`. -/
def npRelSub {Γ : TyCtx} (Δ : List (IPVForm Γ)) (y : PVOmegaTerm (.nat :: dialCtx Δ) .nat) :
    TySubst (.nat :: .nat :: Γ) (.nat :: dialCtx Δ) :=
  fun {_} v =>
    match v with
    | .vz => y
    | .vs v =>
        match v with
        | .vz => .var .vz
        | .vs u => .var (.vs (dropPrefixRen (Δ.map dialPosType) Γ u))

/-- Evaluating `npRelSub Δ y` in `.cons cur (us.append ρ)`. -/
theorem evalSubst_npRelSub {Γ : TyCtx} (Δ : List (IPVForm Γ))
    (y : PVOmegaTerm (.nat :: dialCtx Δ) .nat)
    (cur : Nat) (us : TyEnv (Δ.map dialPosType)) (ρ : TyEnv Γ) :
    evalSubst (npRelSub Δ y) (.cons cur (us.append ρ)) =
      .cons (evalPVOmega (.cons cur (us.append ρ)) y) (.cons cur ρ) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v =>
        cases v with
        | vz => rfl
        | vs u =>
            rw [lookup_evalSubst]
            exact lookup_append_dropPrefix us ρ u

/-- Substitution instantiating `isValidTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat` at `prevFail`
(variable `1`) inside `.nat :: .nat :: .nat :: dialCtx Δ` for the Dialectica failure-locator
`lrnTerm`. -/
def failStepSub (Ω : TyCtx) : TySubst (.nat :: Ω) (.nat :: .nat :: .nat :: Ω)
  | _, .vz => .var (.vs .vz)
  | _, .vs u => .var (.vs (.vs (.vs u)))

/-- Evaluating `failStepSub Ω` in `.cons cur (.cons prev (.cons x ρ))` gives `.cons prev ρ`. -/
theorem evalSubst_failStepSub {Ω : TyCtx} (cur prev x : Nat) (ρ : TyEnv Ω) :
    evalSubst (failStepSub Ω) (.cons cur (.cons prev (.cons x ρ))) = .cons prev ρ :=
  TyEnv.ext fun v => by cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- Dialectica realizer for every `PV1ArithAx` axiom (positive witness + trivial unit challenge). -/
def extractArithAxDial {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (_ax : PV1ArithAx φ) : DialRealizer Δ φ where
  pos := defaultTerm (dialPosType φ)
  neg _ := defaultTerm _

/-- Every `PV1ArithAx` Dialectica realizer is constructively sound. -/
theorem arithAx_dialSound {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (ax : PV1ArithAx φ) : DialSound (extractArithAxDial (Δ := Δ) ax) := by
  intro ρ us v _
  have hsat := sat_pv1ArithAx ax ρ
  cases ax with
  | zero_ne_one => intro h; exact hsat h
  | eqB_of_eq _ _ => intro h; exact hsat h
  | eq_of_eqB_one _ _ => intro h; exact hsat h
  | ne_of_eqB_zero _ _ => intro h heq; exact hsat h heq
  | le_zero _ => exact hsat
  | le_refl _ => exact hsat
  | le_trans _ _ _ => intro h1 h2; exact hsat h1 h2
  | le_antisymm _ _ => intro h1 h2; exact hsat h1 h2
  | le_half _ => exact hsat
  | le_min_left _ _ => exact hsat
  | le_min_right _ _ => exact hsat

/-- Substitution evaluating `dialDec φ` in `exE` without inline dependent matching inside a
recursive definition. -/
def exEDialDecSub {Γ : TyCtx} {Δ : List (IPVForm Γ)} {σ : SimpleType}
    (φ : IPVForm (σ :: Γ)) (χ : IPVForm Γ)
    (vA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) (dialNegType φ))
    (uA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) (dialPosType φ))
    (xT : PVOmegaTerm (dialNegType χ :: dialCtx Δ) σ) :
    TySubst (dialNegType φ :: dialPosType φ :: σ :: Γ) (dialNegType χ :: dialCtx Δ)
  | _, .vz => vA
  | _, .vs .vz => uA
  | _, .vs (.vs .vz) => xT
  | _, .vs (.vs (.vs u)) => .var (.vs (dropPrefixRen (Δ.map dialPosType) Γ u))

/-- Evaluating `exEDialDecSub` gives `.cons (eval vA) (.cons (eval uA) (.cons (eval xT) ρ))`. -/
theorem evalSubst_exEDialDecSub {Γ : TyCtx} {Δ : List (IPVForm Γ)} {σ : SimpleType}
    (φ : IPVForm (σ :: Γ)) (χ : IPVForm Γ)
    (vA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) (dialNegType φ))
    (uA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) (dialPosType φ))
    (xT : PVOmegaTerm (dialNegType χ :: dialCtx Δ) σ)
    (v : Denote (dialNegType χ)) (us : TyEnv (Δ.map dialPosType)) (ρ : TyEnv Γ) :
    evalSubst (exEDialDecSub φ χ vA uA xT) (.cons v (us.append ρ)) =
      .cons (evalPVOmega (.cons v (us.append ρ)) vA)
        (.cons (evalPVOmega (.cons v (us.append ρ)) uA)
          (.cons (evalPVOmega (.cons v (us.append ρ)) xT) ρ)) :=
  TyEnv.ext fun w => by
    cases w with
    | vz => rfl
    | vs w =>
        cases w with
        | vz => rfl
        | vs w =>
            cases w with
            | vz => rfl
            | vs u => rw [lookup_evalSubst]; simp [exEDialDecSub, evalPVOmega, TyEnv.lookup]

/-- Every `MemIdx y (xs.map g)` is the image of some `MemIdx x xs` under `MemIdx.map g`. -/
theorem memIdx_of_map_eq {α β : Type} (g : α → β) :
    ∀ {y : β} {xs : List α} (h : MemIdx y (xs.map g)),
      ∃ (x : α) (hx : g x = y) (hm : MemIdx x xs), hx ▸ hm.map g = h
  | _, [], h => nomatch h
  | _, x :: _, .here => ⟨x, rfl, .here, rfl⟩
  | _, _ :: _, .there h =>
      let ⟨x, hx, hm, heq⟩ := memIdx_of_map_eq g h
      ⟨x, hx, .there hm, by cases hx; exact congrArg MemIdx.there heq⟩

/-- Constructive `PV^ω` Dialectica `D`-realizer extraction from ANY derivation
`d : IPVProof ext Γ Δ φ` (supporting BOTH pure `IPV^ω` and `IPV^ω + MP + IP_ef + AC-FT`). -/
def extractDialRealizer {ext : Bool} :
    ∀ {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ},
      IPVProof ext Γ Δ φ → DialRealizer Δ φ
  | _, _, _, .hyp h =>
      { pos := .var (memIdxToTyVar dialPosType h)
        neg := fun h' =>
          if hsame : h.samePos h' = true then
            (PVOmegaTerm.var .vz).castTy (congrArg dialNegType (MemIdx.eq_of_samePos h h' hsame))
          else
            defaultTerm _ }
  | _, _, φ, .botE d =>
      let R := extractDialRealizer d
      { pos := defaultTerm (dialPosType φ)
        neg := fun h => (R.neg h).subst (subHeadOne .tt) }
  | Γ, Δ, .and φ ψ, .andI d₁ d₂ =>
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let dec1 := dialDecApp φ (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
        R₁.pos.weaken (.fst (.var .vz))
      { pos := .pair R₁.pos R₂.pos
        neg := fun h =>
          .condTy dec1
            ((R₂.neg h).subst (subHeadOne (.snd (.var .vz))))
            ((R₁.neg h).subst (subHeadOne (.fst (.var .vz)))) }
  | _, _, _, .andEL d =>
      let R := extractDialRealizer d
      { pos := .fst R.pos
        neg := fun h => (R.neg h).subst (subHeadOne (.pair (.var .vz) (defaultTerm _))) }
  | _, _, _, .andER d =>
      let R := extractDialRealizer d
      { pos := .snd R.pos
        neg := fun h => (R.neg h).subst (subHeadOne (.pair (defaultTerm _) (.var .vz))) }
  | _, _, .or _ ψ, .orIL d =>
      let R := extractDialRealizer d
      { pos := .pair zeroT (.pair R.pos (defaultTerm (dialPosType ψ)))
        neg := fun h => (R.neg h).subst (subHeadOne (.fst (.var .vz))) }
  | _, _, .or φ _, .orIR d =>
      let R := extractDialRealizer d
      { pos := .pair oneT (.pair (defaultTerm (dialPosType φ)) R.pos)
        neg := fun h => (R.neg h).subst (subHeadOne (.snd (.var .vz))) }
  | Γ, Δ, _, .orE (φ := φ) (ψ := ψ) d d₁ d₂ =>
      let R := extractDialRealizer d
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let tag := PVOmegaTerm.fst R.pos
      let uA := PVOmegaTerm.fst (PVOmegaTerm.snd R.pos)
      let uB := PVOmegaTerm.snd (PVOmegaTerm.snd R.pos)
      let vA := (R₁.neg .here).subst (subHeadTwo (.var .vz) uA.weaken)
      let vB := (R₂.neg .here).subst (subHeadTwo (.var .vz) uB.weaken)
      let decOr := dialDecApp (.or φ ψ)
        (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
        R.pos.weaken (.pair vA vB)
      { pos := .condTy tag (R₂.pos.substOne uB) (R₁.pos.substOne uA)
        neg := fun h =>
          .condTy decOr
            (.condTy tag.weaken
              ((R₂.neg (.there h)).subst (subHeadTwo (.var .vz) uB.weaken))
              ((R₁.neg (.there h)).subst (subHeadTwo (.var .vz) uA.weaken)))
            ((R.neg h).subst (subHeadOne (.pair vA vB))) }
  | _, _, .impl _ _, .impI d =>
      let R := extractDialRealizer d
      { pos := .pair (.lam R.pos)
          (.lam ((R.neg .here).subst (subHeadTwo (.snd (.var .vz)) (.fst (.var .vz)))))
        neg := fun h =>
          (R.neg (.there h)).subst (subHeadTwo (.snd (.var .vz)) (.fst (.var .vz))) }
  | Γ, Δ, _, .impE (φ := φ) d₁ d₂ =>
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let uA := R₂.pos
      let vA := PVOmegaTerm.app (PVOmegaTerm.snd R₁.pos.weaken) (.pair uA.weaken (.var .vz))
      let decA := dialDecApp φ (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
        uA.weaken vA
      { pos := .app (.fst R₁.pos) uA
        neg := fun h =>
          .condTy decA
            ((R₁.neg h).subst (subHeadOne (.pair uA.weaken (.var .vz))))
            ((R₂.neg h).subst (subHeadOne vA)) }
  | Γ, Δ, .all σ _, .allI d =>
      let R := extractDialRealizer d
      let hctx : dialCtx (Δ.map IPVForm.weaken) = Δ.map dialPosType ++ (σ :: Γ) :=
        congrArg (· ++ (σ :: Γ)) (dialPosTypes_map_weaken (τ := σ) Δ)
      let posTerm : PVOmegaTerm (σ :: dialCtx Δ) _ :=
        (R.pos.castCtx hctx).rename (swapToFront (Δ.map dialPosType) σ Γ)
      { pos := .lam posTerm
        neg := fun h =>
          let hctxN : dialNegType _ :: dialCtx (Δ.map IPVForm.weaken) =
              dialNegType _ :: (Δ.map dialPosType ++ (σ :: Γ)) :=
            congrArg (dialNegType _ :: ·) hctx
          let neg0 := ((R.neg (h.map (IPVForm.weaken (τ := σ)))).castCtx hctxN).castTy
            (dialNegType_weaken (τ := σ) _)
          let neg1 := neg0.rename (TyRen.lift (swapToFront (Δ.map dialPosType) σ Γ))
          neg1.subst (subHeadTwo (.snd (.var .vz)) (.fst (.var .vz))) }
  | _, Δ, _, .allE (φ := φ) d t =>
      let R := extractDialRealizer d
      let t' := t.rename (dropPrefixRen (Δ.map dialPosType) _)
      { pos := (PVOmegaTerm.app R.pos t').castTy (dialPosType_substOne φ t).symm
        neg := fun h =>
          (R.neg h).subst (subHeadOne (.pair t'.weaken ((PVOmegaTerm.var .vz).castTy (dialNegType_substOne φ t)))) }
  | _, Δ, _, .exI (φ := φ) t d =>
      let R := extractDialRealizer d
      let t' := t.rename (dropPrefixRen (Δ.map dialPosType) _)
      { pos := .pair t' (R.pos.castTy (dialPosType_substOne φ t))
        neg := fun h => (R.neg h).subst (subHeadOne ((PVOmegaTerm.var .vz).castTy (dialNegType_substOne φ t).symm)) }
  | Γ, Δ, χ, .exE (σ := σ) (φ := φ) d₁ d₂ =>
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let xT := PVOmegaTerm.fst R₁.pos
      let uA := PVOmegaTerm.snd R₁.pos
      let hctx : dialCtx (φ :: Δ.map IPVForm.weaken) = dialPosType φ :: (Δ.map dialPosType ++ σ :: Γ) :=
        congrArg (fun L => dialPosType φ :: (L ++ (σ :: Γ))) (dialPosTypes_map_weaken (τ := σ) Δ)
      let pos2 := ((R₂.pos.castCtx hctx).castTy (dialPosType_weaken (τ := σ) χ)).rename
        (TyRen.lift (swapToFront (Δ.map dialPosType) σ Γ))
      let hctxN : dialNegType (χ.weaken (τ := σ)) :: dialCtx (φ :: Δ.map IPVForm.weaken) =
          dialNegType (χ.weaken (τ := σ)) :: dialPosType φ :: (Δ.map dialPosType ++ σ :: Γ) :=
        congrArg (dialNegType (χ.weaken (τ := σ)) :: ·) hctx
      let vA0 := ((R₂.neg .here).castCtx hctxN).rename
        (TyRen.lift (TyRen.lift (swapToFront (Δ.map dialPosType) σ Γ)))
      let vA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) (dialNegType φ) :=
        vA0.subst (subHeadThree ((PVOmegaTerm.var .vz).castTy (dialNegType_weaken (τ := σ) χ).symm)
          uA.weaken xT.weaken)
      let decA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) .nat :=
        (dialDec φ).subst (exEDialDecSub φ χ vA uA.weaken xT.weaken)
      { pos := pos2.subst (TySubst.two uA xT)
        neg := fun h =>
          let n20 := ((R₂.neg (.there (h.map (IPVForm.weaken (τ := σ))))).castCtx hctxN).castTy
            (dialNegType_weaken (τ := σ) _)
          let n21 := n20.rename (TyRen.lift (TyRen.lift (swapToFront (Δ.map dialPosType) σ Γ)))
          let n2 := n21.subst (subHeadThree ((PVOmegaTerm.var .vz).castTy (dialNegType_weaken (τ := σ) χ).symm)
            uA.weaken xT.weaken)
          .condTy decA n2 ((R₁.neg h).subst (subHeadOne vA)) }
  | _, _, _, .eqConv _ =>
      { pos := .tt, neg := fun _ => defaultTerm _ }
  | Γ, Δ, _, .eqSubst φ s t heq hφ =>
      let R_eq := extractDialRealizer heq
      let R_φ := extractDialRealizer hφ
      let s' := s.rename (dropPrefixRen (Δ.map dialPosType) Γ)
      let t' := t.rename (dropPrefixRen (Δ.map dialPosType) Γ)
      { pos := (R_φ.pos.castTy (dialPosType_substOne φ s)).castTy (dialPosType_substOne φ t).symm
        neg := fun h =>
          .condTy (eqBT s'.weaken t'.weaken)
            ((R_φ.neg h).subst (subHeadOne
              (((PVOmegaTerm.var .vz).castTy (dialNegType_substOne φ t)).castTy (dialNegType_substOne φ s).symm)))
            ((R_eq.neg h).subst (subHeadOne .tt)) }
  | _, Δ, _, .eqDec s t =>
      let s' := s.rename (dropPrefixRen (Δ.map dialPosType) _)
      let t' := t.rename (dropPrefixRen (Δ.map dialPosType) _)
      { pos := .pair (condT (eqBT s' t') zeroT oneT) (.pair .tt (defaultTerm _))
        neg := fun _ => defaultTerm _ }
  | _, _, _, .arithAx ax => extractArithAxDial ax
  | Γ, Δ, _, .np_pind b r₁ r₂ hbase hstep =>
      let R_b := extractDialRealizer hbase
      let R_s := extractDialRealizer hstep
      let baseNat : PVOmegaTerm (dialCtx Δ) .nat :=
        .fst (R_b.pos.castTy (dialPosType_substOne (npForm b r₁ r₂) zeroT))
      let hctx : dialCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
          .prod .nat (.prod .unit .unit) :: (Δ.map dialPosType ++ .nat :: Γ) :=
        congrArg₂ List.cons
          ((dialTypes_subst (substHalf Γ) (npForm b r₁ r₂)).1.trans (dialPosType_npForm b r₁ r₂))
          (congrArg (· ++ (.nat :: Γ)) (dialPosTypes_map_weaken (τ := .nat) Δ))
      let wStep0 : PVOmegaTerm (.prod .nat (.prod .unit .unit) :: .nat :: dialCtx Δ)
          (.prod .nat (.prod .unit .unit)) :=
        (R_s.pos.castCtx hctx).rename (TyRen.lift (swapToFront (Δ.map dialPosType) .nat Γ))
      let stepNat : PVOmegaTerm (.nat :: .nat :: dialCtx Δ) .nat :=
        .fst (wStep0.subst (npStepSubst (dialCtx Δ)))
      let bNat : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        b.rename (TyRen.lift (dropPrefixRen (Δ.map dialPosType) Γ))
      let yTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        .lrnTerm baseNat.weaken (stepNat.rename (TyRen.lift2 TyRen.wk))
          (stepNat.rename (TyRen.lift2 TyRen.wk)) (bNat.rename (TyRen.lift TyRen.wk)) (.var .vz)
      let isValidTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        andBT (leBT yTerm bNat) (eqBT (r₁.subst (npRelSub Δ yTerm)) (r₂.subst (npRelSub Δ yTerm)))
      let failStep : PVOmegaTerm (.nat :: .nat :: .nat :: dialCtx Δ) .nat :=
        condT (isValidTerm.subst (failStepSub (dialCtx Δ))) (.var .vz) (.var (.vs .vz))
      let failNodeTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        .lrnTerm zeroT failStep failStep (.var .vz) (.var .vz)
      { pos := .lam (.pair yTerm (.pair .tt .tt))
        neg := fun h =>
          let fn : PVOmegaTerm (.prod .nat (.prod .unit .unit) :: dialCtx Δ) .nat :=
            failNodeTerm.subst (subHeadOne (.fst (.var .vz)))
          let prevY : PVOmegaTerm (.prod .nat (.prod .unit .unit) :: dialCtx Δ) .nat :=
            yTerm.subst (subHeadOne (halfT fn))
          let hctxN : .prod .unit .unit :: dialCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
              .prod .unit .unit :: .prod .nat (.prod .unit .unit) :: (Δ.map dialPosType ++ .nat :: Γ) :=
            congrArg (.prod .unit .unit :: ·) hctx
          let negS0 := ((R_s.neg (.there (h.map (IPVForm.weaken (τ := .nat))))).castCtx hctxN).castTy
            (dialNegType_weaken (τ := .nat) _)
          let negS1 := negS0.rename (TyRen.lift (TyRen.lift (swapToFront (Δ.map dialPosType) .nat Γ)))
          let negS := negS1.subst (subHeadThree (.pair .tt .tt) (.pair prevY (.pair .tt .tt)) fn)
          let negB := (R_b.neg h).subst (subHeadOne ((PVOmegaTerm.pair .tt .tt).castTy
            (dialNegType_substOne (npForm b r₁ r₂) zeroT).symm))
          .condTy fn negS negB }
  | Γ, _, _, .mp_ax _ α _ _ =>
      let σ₁ := dialPosType (.impl (.ex α (.eq (zeroT (Γ := α :: Γ)) zeroT)) .bot)
      { pos := .pair
          (.lam (.fst (.app (.snd (.var .vz)) (.pair (defaultTerm σ₁) .tt))))
          (.lam (.pair (defaultTerm σ₁) .tt))
        neg := fun _ => defaultTerm _ }
  | _, _, _, .ip_ef_ax (A := A) _ _ α B =>
      let σA := dialPosType A
      let τA := dialNegType A
      let σB := dialPosType B
      let τB := dialNegType B
      let u0 : PVOmegaTerm _ σA := defaultTerm σA
      -- Input `p : (σA → α × σB) × (σA × τB → τA)` at var 0
      let F := PVOmegaTerm.fst (.var .vz)
      let G := PVOmegaTerm.snd (.var .vz)
      let xOut := PVOmegaTerm.fst (.app F u0)
      let uBOut := PVOmegaTerm.snd (.app F u0)
      let F' : PVOmegaTerm _ (.arrow σA σB) := .lam uBOut.weaken
      let G' : PVOmegaTerm _ (.arrow (.prod σA τB) τA) :=
        .lam (.app G.weaken (.pair (defaultTerm σA) (.snd (.var .vz))))
      let posF : PVOmegaTerm _
          (.arrow (.prod (.arrow σA (.prod α σB)) (.arrow (.prod σA τB) τA))
            (.prod α (.prod (.arrow σA σB) (.arrow (.prod σA τB) τA)))) :=
        .lam (.pair xOut (.pair F' G'))
      let posG : PVOmegaTerm _
          (.arrow (.prod (.prod (.arrow σA (.prod α σB)) (.arrow (.prod σA τB) τA)) (.prod σA τB))
            (.prod σA τB)) :=
        .lam (.pair (defaultTerm σA) (.snd (.snd (.var .vz))))
      { pos := (PVOmegaTerm.pair posF posG).castTy (by
          have hw : dialTypes (A.weaken (τ := α)) = dialTypes A :=
            Prod.ext (dialTypes_rename TyRen.wk A).1 (dialTypes_rename TyRen.wk A).2
          dsimp only [σA, τA, σB, τB, dialPosType, dialNegType]
          rw [hw])
        neg := fun _ => defaultTerm _ }
  | Γ, _, _, .ac_ft_ax _ σ τ A =>
      let σA := dialPosType A
      let τA := dialNegType A
      let posF : PVOmegaTerm _ (.arrow (.arrow σ (.prod τ σA)) (.prod (.arrow σ τ) (.arrow σ σA))) :=
        .lam (.pair (.lam (.fst (.app (.var (.vs .vz)) (.var .vz))))
          (.lam (.snd (.app (.var (.vs .vz)) (.var .vz)))))
      let posG : PVOmegaTerm _ (.arrow (.prod (.arrow σ (.prod τ σA)) (.prod σ τA)) (.prod σ τA)) :=
        .lam (.snd (.var .vz))
      { pos := (PVOmegaTerm.pair posF posG).castTy (by
          have hs : dialTypes (A.subst (acSubst Γ σ τ)) = dialTypes A :=
            Prod.ext (dialTypes_subst (acSubst Γ σ τ) A).1 (dialTypes_subst (acSubst Γ σ τ) A).2
          dsimp only [σA, τA, dialPosType, dialNegType]
          rw [hs])
        neg := fun _ => defaultTerm _ }

/-- Looking up a weakened hypothesis index in a cast Dialectica witness environment is
heterogeneously equal to looking up the original index. -/
theorem lookupMapped_dial_weaken_heq {Γ : TyCtx} {τ : SimpleType} :
    ∀ {Δ : List (IPVForm Γ)} {ψ : IPVForm Γ}
      (us : TyEnv (Δ.map dialPosType)) (h : MemIdx ψ Δ),
      HEq (lookupMapped dialPosType (castEnv (dialPosTypes_map_weaken (τ := τ) Δ).symm us)
            (h.map (IPVForm.weaken (τ := τ))))
          (lookupMapped dialPosType us h)
  | _ :: _, _, .cons w ws', .here => by
      have hcons := castEnv_cons (dialPosType_weaken (τ := τ) _).symm
        (dialPosTypes_map_weaken (τ := τ) _).symm
        (dialPosTypes_map_weaken (τ := τ) (_ :: _)).symm w ws'
      rw [hcons]
      exact heq_cast_denote (dialPosType_weaken (τ := τ) _).symm w
  | _ :: _, _, .cons w ws', .there h => by
      have hcons := castEnv_cons (dialPosType_weaken (τ := τ) _).symm
        (dialPosTypes_map_weaken (τ := τ) _).symm
        (dialPosTypes_map_weaken (τ := τ) (_ :: _)).symm w ws'
      rw [hcons]
      exact lookupMapped_dial_weaken_heq ws' h

/-- Characterization of `dialMatrix` on a bounded existential `npForm` formula. -/
theorem dialMatrix_npForm_iff {Γ : TyCtx} (ρ : TyEnv Γ) (x : Nat)
    (b : PVOmegaTerm (.nat :: Γ) .nat) (r₁ r₂ : PVOmegaTerm (.nat :: .nat :: Γ) .nat)
    (u : Nat × (PUnit × PUnit)) (v : PUnit × PUnit) :
    dialMatrix (.cons x ρ) (npForm b r₁ r₂) u v ↔
      u.1 ≤ evalPVOmega (.cons x ρ) b ∧
        evalPVOmega (.cons u.1 (.cons x ρ)) r₁ = evalPVOmega (.cons u.1 (.cons x ρ)) r₂ := by
  change (evalPVOmega (.cons u.1 (.cons x ρ)) (leBT (.var .vz) b.weaken) = 1 ∧
      evalPVOmega (.cons u.1 (.cons x ρ)) r₁ = evalPVOmega (.cons u.1 (.cons x ρ)) r₂) ↔ _
  rw [evalPVOmega_leBT, evalPVOmega_weaken]
  change ((if u.1 ≤ evalPVOmega (.cons x ρ) b then 1 else 0) = 1 ∧
      evalPVOmega (.cons u.1 (.cons x ρ)) r₁ = evalPVOmega (.cons u.1 (.cons x ρ)) r₂) ↔ _
  constructor
  · rintro ⟨hle, heq⟩
    by_cases h : u.1 ≤ evalPVOmega (.cons x ρ) b
    · exact ⟨h, heq⟩
    · simp only [h, ↓reduceIte] at hle; exact absurd hle Nat.zero_ne_one
  · rintro ⟨hle, heq⟩
    simp only [hle, ↓reduceIte]
    exact ⟨trivial, heq⟩

/-- **Cook–Urquhart Theorem 7.1 — Gödel Dialectica `D`-Interpretation Soundness
(`ipvOmega_dialectica_interpretation`, `[propext, Quot.sound]`):**
Every derivation `d : IPVProof ext Γ Δ φ` in `IPV^ω` (`ext = false`) or `IPV^ω + MP + IP_ef + AC-FT`
(`ext = true`) yields a constructively sound `PV^ω` Dialectica realizer `extractDialRealizer d`. -/
theorem ipvOmega_dialectica_interpretation {ext : Bool}
    {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
    (d : IPVProof ext Γ Δ φ) :
    DialSound (extractDialRealizer d) := by
  induction d with
  | hyp h =>
      intro ρ us v hΔ
      have hself := hΔ h
      dsimp only [extractDialRealizer] at hself ⊢
      simp only [MemIdx.samePos_refl, ↓reduceDIte, evalPVOmega, lookup_append_memIdx,
        evalPVOmega_castTy_eq] at hself ⊢
      exact hself
  | botE d ih =>
      intro ρ us v hΔ
      have hbot : dialMatrix ρ .bot (evalPVOmega (us.append ρ) (extractDialRealizer d).pos) PUnit.unit := by
        apply ih ρ us PUnit.unit
        intro ψ h
        have h' := hΔ h
        dsimp only [extractDialRealizer] at h'
        rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
        exact h'
      exact False.elim hbot
  | @andI Γ Δ φ ψ d₁ d₂ ih1 ih2 =>
      intro ρ us v hΔ
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let dec1 : PVOmegaTerm (dialNegType (.and φ ψ) :: dialCtx Δ) .nat :=
        dialDecApp φ (TyRen.comp (TyRen.wk (τ := dialNegType (.and φ ψ))) (dropPrefixRen (Δ.map dialPosType) Γ))
          R₁.pos.weaken (.fst (.var .vz))
      have hdec : evalPVOmega (.cons v (us.append ρ)) dec1 ≠ 0 ↔
          dialMatrix ρ φ (evalPVOmega (us.append ρ) R₁.pos) v.1 := by
        have h := evalPVOmega_dialDecApp_iff φ
          (TyRen.comp (TyRen.wk (τ := dialNegType (.and φ ψ))) (dropPrefixRen (Δ.map dialPosType) Γ))
          (.cons v (us.append ρ)) R₁.pos.weaken (.fst (.var .vz))
        have hpull : (TyEnv.cons v (us.append ρ)).pullback
            (TyRen.comp (TyRen.wk (τ := dialNegType (.and φ ψ))) (dropPrefixRen (Δ.map dialPosType) Γ)) = ρ :=
          TyEnv.ext fun w => by
            rw [lookup_pullback]; simp [TyRen.comp, TyRen.wk, TyEnv.lookup]
        rw [hpull, evalPVOmega_weaken] at h
        exact h
      by_cases h0 : evalPVOmega (.cons v (us.append ρ)) dec1 = 0
      · exfalso
        have hφ : dialMatrix ρ φ (evalPVOmega (us.append ρ) R₁.pos) v.1 := by
          apply ih1 ρ us v.1
          intro θ h
          have h' := hΔ h
          dsimp only [extractDialRealizer] at h'
          change dialMatrix ρ θ (lookupMapped dialPosType us h)
            (condVal _ (evalPVOmega (.cons v (us.append ρ)) dec1) _ _) at h'
          rw [h0, condVal_zero, evalPVOmega_subst, evalSubst_subHeadOne] at h'
          exact h'
        exact (hdec.mpr hφ) h0
      · simp only [extractDialRealizer, evalPVOmega, dialMatrix]
        refine ⟨hdec.mp h0, ?_⟩
        apply ih2 ρ us v.2
        intro θ h
        have h' := hΔ h
        dsimp only [extractDialRealizer] at h'
        change dialMatrix ρ θ (lookupMapped dialPosType us h)
          (condVal _ (evalPVOmega (.cons v (us.append ρ)) dec1) _ _) at h'
        rw [condVal_ne_zero _ h0, evalPVOmega_subst, evalSubst_subHeadOne] at h'
        exact h'
  | andEL d ih =>
      intro ρ us v hΔ
      simp only [extractDialRealizer, evalPVOmega]
      have hand := ih ρ us (v, defaultVal _) fun h => by
        have h' := hΔ h
        dsimp only [extractDialRealizer] at h'
        rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
        simpa only [evalPVOmega, evalPVOmega_defaultTerm, TyEnv.lookup] using h'
      exact hand.1
  | andER d ih =>
      intro ρ us v hΔ
      simp only [extractDialRealizer, evalPVOmega]
      have hand := ih ρ us (defaultVal _, v) fun h => by
        have h' := hΔ h
        dsimp only [extractDialRealizer] at h'
        rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
        simpa only [evalPVOmega, evalPVOmega_defaultTerm, TyEnv.lookup] using h'
      exact hand.2
  | orIL d ih =>
      intro ρ us v hΔ
      simp only [extractDialRealizer, evalPVOmega, evalPVOmega_zeroT, dialMatrix]
      refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      apply ih ρ us v.1
      intro θ h
      have h' := hΔ h
      dsimp only [extractDialRealizer] at h'
      rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
      exact h'
  | orIR d ih =>
      intro ρ us v hΔ
      simp only [extractDialRealizer, evalPVOmega, evalPVOmega_oneT, dialMatrix]
      refine ⟨fun h0 => absurd h0 Nat.one_ne_zero, fun _ => ?_⟩
      apply ih ρ us v.2
      intro θ h
      have h' := hΔ h
      dsimp only [extractDialRealizer] at h'
      rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
      exact h'
  | @orE Γ Δ φ ψ χ d d₁ d₂ ih ih1 ih2 =>
      intro ρ us v hΔ
      let R := extractDialRealizer d
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let w := evalPVOmega (us.append ρ) R.pos
      let vAVal := evalPVOmega (.cons v (.cons w.2.1 (us.append ρ))) (R₁.neg .here)
      let vBVal := evalPVOmega (.cons v (.cons w.2.2 (us.append ρ))) (R₂.neg .here)
      let decOr := dialDecApp (.or φ ψ)
        (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
        R.pos.weaken
          (.pair ((R₁.neg .here).subst (subHeadTwo (.var .vz) (PVOmegaTerm.fst (PVOmegaTerm.snd R.pos)).weaken))
            ((R₂.neg .here).subst (subHeadTwo (.var .vz) (PVOmegaTerm.snd (PVOmegaTerm.snd R.pos)).weaken)))
      have hdec : evalPVOmega (.cons v (us.append ρ)) decOr ≠ 0 ↔
          dialMatrix ρ (.or φ ψ) w (vAVal, vBVal) := by
        have h := evalPVOmega_dialDecApp_iff (.or φ ψ)
          (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
          (.cons v (us.append ρ)) R.pos.weaken
          (.pair ((R₁.neg .here).subst (subHeadTwo (.var .vz) (PVOmegaTerm.fst (PVOmegaTerm.snd R.pos)).weaken))
            ((R₂.neg .here).subst (subHeadTwo (.var .vz) (PVOmegaTerm.snd (PVOmegaTerm.snd R.pos)).weaken)))
        have hpull : (TyEnv.cons v (us.append ρ)).pullback
            (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ)) = ρ :=
          TyEnv.ext fun z => by
            rw [lookup_pullback]; simp [TyRen.comp, TyRen.wk, TyEnv.lookup]
        rw [hpull, evalPVOmega_weaken] at h
        simpa only [evalPVOmega, evalPVOmega_subst, evalSubst_subHeadTwo, evalPVOmega_weaken,
          TyEnv.lookup, w, vAVal, vBVal] using h
      have hor : dialMatrix ρ (.or φ ψ) w (vAVal, vBVal) := by
        by_cases h0 : evalPVOmega (.cons v (us.append ρ)) decOr = 0
        · apply ih ρ us (vAVal, vBVal)
          intro θ h
          have h' := hΔ h
          dsimp only [extractDialRealizer] at h'
          change dialMatrix ρ θ (lookupMapped dialPosType us h)
            (condVal _ (evalPVOmega (.cons v (us.append ρ)) decOr) _ _) at h'
          rw [h0, condVal_zero, evalPVOmega_subst, evalSubst_subHeadOne] at h'
          simpa only [evalPVOmega, evalPVOmega_subst, evalSubst_subHeadTwo, evalPVOmega_weaken,
            TyEnv.lookup, w, vAVal, vBVal] using h'
        · exact hdec.mp h0
      have hdec_ne : evalPVOmega (.cons v (us.append ρ)) decOr ≠ 0 := hdec.mpr hor
      simp only [extractDialRealizer, evalPVOmega]
      by_cases htag : w.1 = 0
      · rw [show (evalPVOmega (us.append ρ) R.pos).1 = 0 from htag, condVal_zero, evalPVOmega_substOne]
        apply ih1 ρ (.cons w.2.1 us) v
        intro θ hm
        cases hm with
        | here => exact hor.1 htag
        | there h =>
            have h' := hΔ h
            dsimp only [extractDialRealizer] at h'
            change dialMatrix ρ θ (lookupMapped dialPosType us h)
              (condVal _ (evalPVOmega (.cons v (us.append ρ)) decOr)
                (condVal _ (evalPVOmega (.cons v (us.append ρ)) (PVOmegaTerm.fst R.pos).weaken) _ _) _) at h'
            rw [condVal_ne_zero _ hdec_ne, evalPVOmega_weaken] at h'
            dsimp only [evalPVOmega] at h'
            rw [show (evalPVOmega (us.append ρ) R.pos).1 = 0 from htag, condVal_zero,
              evalPVOmega_subst, evalSubst_subHeadTwo, evalPVOmega_weaken] at h'
            exact h'
      · rw [condVal_ne_zero _ (show (evalPVOmega (us.append ρ) R.pos).1 ≠ 0 from htag),
          evalPVOmega_substOne]
        apply ih2 ρ (.cons w.2.2 us) v
        intro θ hm
        cases hm with
        | here => exact hor.2 htag
        | there h =>
            have h' := hΔ h
            dsimp only [extractDialRealizer] at h'
            change dialMatrix ρ θ (lookupMapped dialPosType us h)
              (condVal _ (evalPVOmega (.cons v (us.append ρ)) decOr)
                (condVal _ (evalPVOmega (.cons v (us.append ρ)) (PVOmegaTerm.fst R.pos).weaken) _ _) _) at h'
            rw [condVal_ne_zero _ hdec_ne, evalPVOmega_weaken] at h'
            dsimp only [evalPVOmega] at h'
            rw [condVal_ne_zero _ (show (evalPVOmega (us.append ρ) R.pos).1 ≠ 0 from htag),
              evalPVOmega_subst, evalSubst_subHeadTwo, evalPVOmega_weaken] at h'
            exact h'
  | impI d ih =>
      intro ρ us v hΔ hprem
      simp only [extractDialRealizer, evalPVOmega]
      apply ih ρ (.cons v.1 us) v.2
      intro θ hm
      cases hm with
      | here =>
          simp only [extractDialRealizer, evalPVOmega, evalPVOmega_subst, evalSubst_subHeadTwo,
            TyEnv.lookup] at hprem
          exact hprem
      | there h =>
          have h' := hΔ h
          simp only [extractDialRealizer, evalPVOmega_subst, evalSubst_subHeadTwo,
            evalPVOmega, TyEnv.lookup] at h'
          exact h'
  | @impE Γ Δ φ ψ d₁ d₂ ih1 ih2 =>
      intro ρ us v hΔ
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let uAVal := evalPVOmega (us.append ρ) R₂.pos
      let vAVal := (evalPVOmega (us.append ρ) R₁.pos).2 (uAVal, v)
      let decA := dialDecApp φ (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
        R₂.pos.weaken (PVOmegaTerm.app (PVOmegaTerm.snd R₁.pos.weaken) (.pair R₂.pos.weaken (.var .vz)))
      have hdec : evalPVOmega (.cons v (us.append ρ)) decA ≠ 0 ↔
          dialMatrix ρ φ uAVal vAVal := by
        have h := evalPVOmega_dialDecApp_iff φ
          (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ))
          (.cons v (us.append ρ)) R₂.pos.weaken
          (PVOmegaTerm.app (PVOmegaTerm.snd R₁.pos.weaken) (.pair R₂.pos.weaken (.var .vz)))
        have hpull : (TyEnv.cons v (us.append ρ)).pullback
            (TyRen.comp TyRen.wk (dropPrefixRen (Δ.map dialPosType) Γ)) = ρ :=
          TyEnv.ext fun z => by
            rw [lookup_pullback]; simp [TyRen.comp, TyRen.wk, TyEnv.lookup]
        rw [hpull] at h
        simpa only [evalPVOmega, evalPVOmega_weaken, TyEnv.lookup, uAVal, vAVal] using h
      have hA : dialMatrix ρ φ uAVal vAVal := by
        by_cases h0 : evalPVOmega (.cons v (us.append ρ)) decA = 0
        · apply ih2 ρ us vAVal
          intro θ h
          have h' := hΔ h
          dsimp only [extractDialRealizer] at h'
          change dialMatrix ρ θ (lookupMapped dialPosType us h)
            (condVal _ (evalPVOmega (.cons v (us.append ρ)) decA) _ _) at h'
          rw [h0, condVal_zero, evalPVOmega_subst, evalSubst_subHeadOne] at h'
          simpa only [evalPVOmega, evalPVOmega_weaken, TyEnv.lookup, uAVal, vAVal] using h'
        · exact hdec.mp h0
      have hdec_ne : evalPVOmega (.cons v (us.append ρ)) decA ≠ 0 := hdec.mpr hA
      have himp := ih1 ρ us (uAVal, v) fun h => by
        have h' := hΔ h
        dsimp only [extractDialRealizer] at h'
        change dialMatrix ρ _ (lookupMapped dialPosType us h)
          (condVal _ (evalPVOmega (.cons v (us.append ρ)) decA) _ _) at h'
        rw [condVal_ne_zero _ hdec_ne, evalPVOmega_subst, evalSubst_subHeadOne] at h'
        simpa only [evalPVOmega, evalPVOmega_weaken, TyEnv.lookup, uAVal] using h'
      simp only [extractDialRealizer, evalPVOmega]
      exact himp hA
  | @allI Γ Δ σ φ d ih =>
      intro ρ us v hΔ
      simp only [extractDialRealizer, evalPVOmega, dialMatrix]
      rw [evalPVOmega_rename, pullback_swapToFront, evalPVOmega_castCtx]
      have hcast : castEnv (congrArg (· ++ (σ :: Γ)) (dialPosTypes_map_weaken (τ := σ) Δ)).symm
          (us.append (.cons v.1 ρ)) =
          (castEnv (dialPosTypes_map_weaken (τ := σ) Δ).symm us).append (.cons v.1 ρ) := by
        rw [castEnv_append]
      rw [hcast]
      apply ih (.cons v.1 ρ) (castEnv (dialPosTypes_map_weaken (τ := σ) Δ).symm us) v.2
      intro ψ hψ
      rcases memIdx_of_map_eq (IPVForm.weaken (τ := σ)) hψ with ⟨χ, rfl, hχ, rfl⟩
      have horig := hΔ hχ
      have hu_heq := lookupMapped_dial_weaken_heq (τ := σ) us hχ
      have hv_heq :
          HEq (evalPVOmega (.cons v.2 ((castEnv (dialPosTypes_map_weaken (τ := σ) Δ).symm us).append (.cons v.1 ρ)))
                ((extractDialRealizer d).neg (hχ.map (IPVForm.weaken (τ := σ)))))
              (evalPVOmega (.cons v (us.append ρ)) ((extractDialRealizer (.allI d)).neg hχ)) := by
        simp only [extractDialRealizer, evalPVOmega_subst, evalSubst_subHeadTwo, evalPVOmega,
          TyEnv.lookup, evalPVOmega_rename, pullback_lift, pullback_swapToFront]
        refine HEq.trans ?_ (evalPVOmega_castTy_heq (dialNegType_weaken (τ := σ) χ) _ _).symm
        rw [evalPVOmega_castCtx]
        have hcastN :
            castEnv (congrArg (dialNegType φ :: ·) (congrArg (· ++ (σ :: Γ))
              (dialPosTypes_map_weaken (τ := σ) Δ))).symm (.cons v.2 (us.append (.cons v.1 ρ))) =
            .cons v.2 ((castEnv (dialPosTypes_map_weaken (τ := σ) Δ).symm us).append (.cons v.1 ρ)) := by
          rw [castEnv_append, cons_castEnv]
        rw [hcastN]
      have hren := dialMatrix_rename_heq TyRen.wk (.cons v.1 ρ) χ hu_heq hv_heq
      rw [pullback_wk] at hren
      exact hren.mpr horig
  | @allE Γ Δ σ φ d t ih =>
      intro ρ us v hΔ
      have hall := ih ρ us (evalPVOmega ρ t, castDenote (dialNegType_substOne φ t) v) fun h => by
        have h' := hΔ h
        simp only [extractDialRealizer, evalPVOmega_subst, evalSubst_subHeadOne, evalPVOmega,
          evalPVOmega_weaken, evalPVOmega_dropPrefix, evalPVOmega_castTy_eq, TyEnv.lookup] at h'
        exact h'
      have hpos : HEq (evalPVOmega (us.append ρ) (extractDialRealizer (.allE d t)).pos)
          (evalPVOmega (us.append ρ) (extractDialRealizer d).pos (evalPVOmega ρ t)) := by
        simp only [extractDialRealizer]
        refine (evalPVOmega_castTy_heq _ _ _).trans ?_
        simp only [evalPVOmega, evalPVOmega_dropPrefix]
        exact HEq.rfl
      have hneg : HEq v (castDenote (dialNegType_substOne φ t) v) :=
        (heq_cast_denote (dialNegType_substOne φ t) v).symm
      have hsub := dialMatrix_subst_heq (TySubst.one t) ρ φ hpos hneg
      rw [evalSubst_one] at hsub
      exact hsub.mpr hall
  | @exI Γ Δ σ φ t d ih =>
      intro ρ us v hΔ
      have hd := ih ρ us (castDenote (dialNegType_substOne φ t).symm v) fun h => by
        have h' := hΔ h
        simp only [extractDialRealizer, evalPVOmega_subst, evalSubst_subHeadOne,
          evalPVOmega_castTy_eq, evalPVOmega, TyEnv.lookup] at h'
        exact h'
      have hpos : HEq (evalPVOmega (us.append ρ) (extractDialRealizer d).pos)
          (evalPVOmega (us.append ρ) ((extractDialRealizer d).pos.castTy (dialPosType_substOne φ t))) :=
        (evalPVOmega_castTy_heq _ _ _).symm
      have hneg : HEq (castDenote (dialNegType_substOne φ t).symm v) v :=
        heq_cast_denote (dialNegType_substOne φ t).symm v
      have hsub := dialMatrix_subst_heq (TySubst.one t) ρ φ hpos hneg
      rw [evalSubst_one] at hsub
      simp only [extractDialRealizer, dialMatrix, evalPVOmega, evalPVOmega_dropPrefix]
      exact hsub.mp hd
  | @exE Γ Δ σ φ χ d₁ d₂ ih1 ih2 =>
      intro ρ us v hΔ
      let R₁ := extractDialRealizer d₁
      let R₂ := extractDialRealizer d₂
      let w := evalPVOmega (us.append ρ) R₁.pos
      let usW := castEnv (dialPosTypes_map_weaken (τ := σ) Δ).symm us
      let hctx : dialCtx (φ :: Δ.map IPVForm.weaken) = dialPosType φ :: (Δ.map dialPosType ++ σ :: Γ) :=
        congrArg (fun L => dialPosType φ :: (L ++ (σ :: Γ))) (dialPosTypes_map_weaken (τ := σ) Δ)
      let hctxN : dialNegType (χ.weaken (τ := σ)) :: dialCtx (φ :: Δ.map IPVForm.weaken) =
          dialNegType (χ.weaken (τ := σ)) :: dialPosType φ :: (Δ.map dialPosType ++ σ :: Γ) :=
        congrArg (dialNegType (χ.weaken (τ := σ)) :: ·) hctx
      let vW : Denote (dialNegType χ.weaken) := (dialNegType_weaken (τ := σ) χ).symm ▸ v
      have hvW_heq : HEq vW v := heq_cast_denote (dialNegType_weaken (τ := σ) χ).symm v
      let vA0 := ((R₂.neg .here).castCtx hctxN).rename
        (TyRen.lift (TyRen.lift (swapToFront (Δ.map dialPosType) σ Γ)))
      let vATerm : PVOmegaTerm (dialNegType χ :: dialCtx Δ) (dialNegType φ) :=
        vA0.subst (subHeadThree ((PVOmegaTerm.var .vz).castTy (dialNegType_weaken (τ := σ) χ).symm)
          (PVOmegaTerm.snd R₁.pos).weaken (PVOmegaTerm.fst R₁.pos).weaken)
      let decA : PVOmegaTerm (dialNegType χ :: dialCtx Δ) .nat :=
        (dialDec φ).subst (exEDialDecSub φ χ vATerm (PVOmegaTerm.snd R₁.pos).weaken (PVOmegaTerm.fst R₁.pos).weaken)
      have hvA_eq : evalPVOmega (.cons v (us.append ρ)) vATerm =
          evalPVOmega (.cons vW (.cons w.2 (usW.append (.cons w.1 ρ)))) (R₂.neg .here) := by
        dsimp only [vATerm, vA0]
        rw [evalPVOmega_subst, evalSubst_subHeadThree, evalPVOmega_rename, pullback_lift,
          pullback_lift, evalPVOmega_weaken, evalPVOmega_weaken]
        have hvv : evalPVOmega (.cons v (us.append ρ))
            ((PVOmegaTerm.var .vz).castTy (dialNegType_weaken (τ := σ) χ).symm) = vW := by
          rw [evalPVOmega_castTy_eq]; rfl
        rw [hvv, pullback_swapToFront, evalPVOmega_castCtx]
        congr 1
        dsimp only [usW, hctxN, hctx]
        rw [castEnv_append, cons_castEnv, cons_castEnv]
        rfl
      have hdec : evalPVOmega (.cons v (us.append ρ)) decA ≠ 0 ↔
          dialMatrix (.cons w.1 ρ) φ w.2 (evalPVOmega (.cons v (us.append ρ)) vATerm) := by
        dsimp only [decA]
        rw [evalPVOmega_subst, evalSubst_exEDialDecSub, evalPVOmega_weaken, evalPVOmega_weaken]
        exact evalPVOmega_dialDec_iff φ (.cons w.1 ρ) w.2 (evalPVOmega (.cons v (us.append ρ)) vATerm)
      have hφ : dialMatrix (.cons w.1 ρ) φ w.2 (evalPVOmega (.cons v (us.append ρ)) vATerm) := by
        by_cases h0 : evalPVOmega (.cons v (us.append ρ)) decA = 0
        · apply ih1 ρ us (evalPVOmega (.cons v (us.append ρ)) vATerm)
          intro θ h
          have h' := hΔ h
          change dialMatrix ρ θ (lookupMapped dialPosType us h)
            (condVal _ (evalPVOmega (.cons v (us.append ρ)) decA) _ _) at h'
          rw [h0, condVal_zero, evalPVOmega_subst, evalSubst_subHeadOne] at h'
          exact h'
        · exact hdec.mp h0
      have hdec_ne : evalPVOmega (.cons v (us.append ρ)) decA ≠ 0 := hdec.mpr hφ
      have h2 : dialMatrix (.cons w.1 ρ) χ.weaken
          (evalPVOmega (.cons w.2 (usW.append (.cons w.1 ρ))) R₂.pos) vW := by
        apply ih2 (.cons w.1 ρ) (.cons w.2 usW) vW
        intro ψ hψ
        cases hψ with
        | here =>
            change dialMatrix (.cons w.1 ρ) φ w.2
              (evalPVOmega (.cons vW (.cons w.2 (usW.append (.cons w.1 ρ)))) (R₂.neg .here))
            rw [← hvA_eq]
            exact hφ
        | there hm =>
            rcases memIdx_of_map_eq (IPVForm.weaken (τ := σ)) hm with ⟨θ, rfl, hθ, rfl⟩
            have h' := hΔ hθ
            change dialMatrix ρ θ (lookupMapped dialPosType us hθ)
              (condVal _ (evalPVOmega (.cons v (us.append ρ)) decA) _ _) at h'
            rw [condVal_ne_zero _ hdec_ne] at h'
            have hu_heq := lookupMapped_dial_weaken_heq (τ := σ) us hθ
            have hv_heq :
                HEq (evalPVOmega (.cons vW (.cons w.2 (usW.append (.cons w.1 ρ))))
                      (R₂.neg (.there (hθ.map (IPVForm.weaken (τ := σ))))))
                    (evalPVOmega (.cons v (us.append ρ))
                      ((((R₂.neg (.there (hθ.map (IPVForm.weaken (τ := σ))))).castCtx hctxN).castTy
                          (dialNegType_weaken (τ := σ) θ)).rename
                          (TyRen.lift (TyRen.lift (swapToFront (Δ.map dialPosType) σ Γ)))
                        |>.subst (subHeadThree ((PVOmegaTerm.var .vz).castTy (dialNegType_weaken (τ := σ) χ).symm)
                          (PVOmegaTerm.snd R₁.pos).weaken (PVOmegaTerm.fst R₁.pos).weaken))) := by
              rw [evalPVOmega_subst, evalSubst_subHeadThree, evalPVOmega_rename, pullback_lift,
                pullback_lift, evalPVOmega_weaken, evalPVOmega_weaken]
              have hvv : evalPVOmega (.cons v (us.append ρ))
                  ((PVOmegaTerm.var .vz).castTy (dialNegType_weaken (τ := σ) χ).symm) = vW := by
                rw [evalPVOmega_castTy_eq]; rfl
              rw [hvv, pullback_swapToFront]
              refine HEq.trans ?_ (evalPVOmega_castTy_heq (dialNegType_weaken (τ := σ) θ) _ _).symm
              rw [evalPVOmega_castCtx]
              have hcastN :
                  castEnv hctxN.symm (.cons vW (.cons w.2 (us.append (.cons w.1 ρ)))) =
                  .cons vW (.cons w.2 (usW.append (.cons w.1 ρ))) := by
                dsimp only [usW, hctxN, hctx]; rw [castEnv_append, cons_castEnv, cons_castEnv]
              dsimp only [evalPVOmega]
              rw [hcastN]
            have hren := dialMatrix_rename_heq TyRen.wk (.cons w.1 ρ) θ hu_heq hv_heq
            rw [pullback_wk] at hren
            exact hren.mpr h'
      have hpos_heq : HEq (evalPVOmega (.cons w.2 (usW.append (.cons w.1 ρ))) R₂.pos)
          (evalPVOmega (us.append ρ) (extractDialRealizer (.exE d₁ d₂)).pos) := by
        simp only [extractDialRealizer, evalPVOmega_subst, evalSubst_two, evalPVOmega,
          evalPVOmega_rename, pullback_lift, pullback_swapToFront]
        refine HEq.trans ?_ (evalPVOmega_castTy_heq (dialPosType_weaken (τ := σ) χ) _ _).symm
        rw [evalPVOmega_castCtx]
        have hcastP :
            castEnv hctx.symm (.cons w.2 (us.append (.cons w.1 ρ))) =
            .cons w.2 (usW.append (.cons w.1 ρ)) := by
          dsimp only [usW, hctx]; rw [castEnv_append, cons_castEnv]
        rw [hcastP]
      have hren := dialMatrix_rename_heq TyRen.wk (.cons w.1 ρ) χ hpos_heq hvW_heq
      rw [pullback_wk] at hren
      exact hren.mp h2
  | eqConv h => intro ρ _ _ _; exact evalPVOmega_conv h ρ
  | @eqSubst Γ Δ φ s t heq hφ iheq ihφ =>
      intro ρ us v hΔ
      by_cases hst : evalPVOmega ρ s = evalPVOmega ρ t
      · have hφs := ihφ ρ us
          (castDenote (dialNegType_substOne φ s).symm (castDenote (dialNegType_substOne φ t) v)) fun h => by
          have h' := hΔ h
          simp only [extractDialRealizer, evalPVOmega, evalPVOmega_eqBT, evalPVOmega_weaken,
            evalPVOmega_dropPrefix, hst, ↓reduceIte] at h'
          rw [condVal_ne_zero _ Nat.one_ne_zero, evalPVOmega_subst, evalSubst_subHeadOne] at h'
          simp only [evalPVOmega_castTy_eq, evalPVOmega, TyEnv.lookup] at h'
          exact h'
        have hpos1 := (evalPVOmega_castTy_heq (dialPosType_substOne φ s) (us.append ρ)
          (extractDialRealizer hφ).pos).symm
        have hneg1 : HEq (castDenote (dialNegType_substOne φ s).symm (castDenote (dialNegType_substOne φ t) v))
            (castDenote (dialNegType_substOne φ t) v) := heq_cast_denote _ _
        have h1 := (dialMatrix_subst_heq (TySubst.one s) ρ φ hpos1 hneg1).mp hφs
        rw [evalSubst_one, hst] at h1
        have hpos2 := evalPVOmega_castTy_heq (dialPosType_substOne φ t).symm (us.append ρ)
          ((extractDialRealizer hφ).pos.castTy (dialPosType_substOne φ s))
        have hneg2 : HEq v (castDenote (dialNegType_substOne φ t) v) := (heq_cast_denote _ _).symm
        have h2 := dialMatrix_subst_heq (TySubst.one t) ρ φ hpos2 hneg2
        rw [evalSubst_one] at h2
        simp only [extractDialRealizer]
        exact h2.mpr h1
      · exfalso
        apply hst
        apply iheq ρ us PUnit.unit
        intro θ h
        have h' := hΔ h
        simp only [extractDialRealizer, evalPVOmega, evalPVOmega_eqBT, evalPVOmega_weaken,
          evalPVOmega_dropPrefix, hst, ↓reduceIte, condVal_zero, evalPVOmega_subst,
          evalSubst_subHeadOne] at h'
        exact h'
  | eqDec s t =>
      intro ρ us _ _
      simp only [extractDialRealizer, dialMatrix, evalPVOmega, evalPVOmega_condT, evalPVOmega_eqBT,
        evalPVOmega_zeroT, evalPVOmega_oneT, evalPVOmega_dropPrefix]
      by_cases h : evalPVOmega ρ s = evalPVOmega ρ t
      · simp only [h, ↓reduceIte, Nat.one_ne_zero]
        exact ⟨fun _ => trivial, fun hne => absurd rfl hne⟩
      · simp only [h, ↓reduceIte]
        exact ⟨fun h0 => absurd h0 Nat.one_ne_zero, fun _ heq => heq⟩
  | arithAx ax => dsimp only [extractDialRealizer]; exact arithAx_dialSound ax
  | @np_pind Γ Δ b r₁ r₂ hbase hstep ihb ihs =>
      intro ρ us v hΔ
      let R_b := extractDialRealizer hbase
      let R_s := extractDialRealizer hstep
      let baseNat : PVOmegaTerm (dialCtx Δ) .nat :=
        .fst (R_b.pos.castTy (dialPosType_substOne (npForm b r₁ r₂) zeroT))
      let hctx : dialCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
          .prod .nat (.prod .unit .unit) :: (Δ.map dialPosType ++ .nat :: Γ) :=
        congrArg₂ List.cons
          ((dialTypes_subst (substHalf Γ) (npForm b r₁ r₂)).1.trans (dialPosType_npForm b r₁ r₂))
          (congrArg (· ++ (.nat :: Γ)) (dialPosTypes_map_weaken (τ := .nat) Δ))
      let wStep0 : PVOmegaTerm (.prod .nat (.prod .unit .unit) :: .nat :: dialCtx Δ)
          (.prod .nat (.prod .unit .unit)) :=
        (R_s.pos.castCtx hctx).rename (TyRen.lift (swapToFront (Δ.map dialPosType) .nat Γ))
      let stepNat : PVOmegaTerm (.nat :: .nat :: dialCtx Δ) .nat :=
        .fst (wStep0.subst (npStepSubst (dialCtx Δ)))
      let bNat : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        b.rename (TyRen.lift (dropPrefixRen (Δ.map dialPosType) Γ))
      let yTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        .lrnTerm baseNat.weaken (stepNat.rename (TyRen.lift2 TyRen.wk))
          (stepNat.rename (TyRen.lift2 TyRen.wk)) (bNat.rename (TyRen.lift TyRen.wk)) (.var .vz)
      let isValidTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        andBT (leBT yTerm bNat) (eqBT (r₁.subst (npRelSub Δ yTerm)) (r₂.subst (npRelSub Δ yTerm)))
      let failStep : PVOmegaTerm (.nat :: .nat :: .nat :: dialCtx Δ) .nat :=
        condT (isValidTerm.subst (failStepSub (dialCtx Δ))) (.var .vz) (.var (.vs .vz))
      let failNodeTerm : PVOmegaTerm (.nat :: dialCtx Δ) .nat :=
        .lrnTerm zeroT failStep failStep (.var .vz) (.var .vz)
      let yVal : Nat → Nat := fun n => evalPVOmega (.cons n (us.append ρ)) yTerm
      let fnVal : Nat → Nat := fun n => evalPVOmega (.cons n (us.append ρ)) failNodeTerm
      let IsValid : Nat → Prop := fun n =>
        yVal n ≤ evalPVOmega (.cons n ρ) b ∧
          evalPVOmega (.cons (yVal n) (.cons n ρ)) r₁ = evalPVOmega (.cons (yVal n) (.cons n ρ)) r₂
      have hb_eval : ∀ cur : Nat, evalPVOmega (.cons cur (us.append ρ)) bNat = evalPVOmega (.cons cur ρ) b := by
        intro cur
        dsimp only [bNat]
        rw [evalPVOmega_rename, pullback_lift]
        congr 2
        exact TyEnv.ext fun w => by rw [lookup_pullback, lookup_append_dropPrefix]
      have hy_zero : yVal 0 = evalPVOmega (us.append ρ) baseNat := by
        dsimp only [yVal, yTerm]
        simp only [evalPVOmega]
        change evalLRN _ _ _ _ 0 = _
        rw [evalLRN.eq_def]
        exact evalPVOmega_weaken (τ := .nat) (0 : Nat) (us.append ρ) baseNat
      have hy_succ : ∀ m : Nat,
          yVal (m + 1) = Nat.min (evalPVOmega (.cons (m + 1) (.cons (yVal ((m + 1) / 2)) (us.append ρ))) stepNat)
            (evalPVOmega (.cons (m + 1) ρ) b) := by
        intro m
        have hy_indep : ∀ (a k : Nat),
            evalLRN (evalPVOmega (.cons (σ := .nat) a (us.append ρ)) baseNat.weaken)
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) a (us.append ρ))))
                (stepNat.rename (TyRen.lift2 TyRen.wk)))
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) a (us.append ρ))))
                (stepNat.rename (TyRen.lift2 TyRen.wk)))
              (fun cur => evalPVOmega (.cons cur (.cons (σ := .nat) a (us.append ρ)))
                (bNat.rename (TyRen.lift TyRen.wk))) k = yVal k := by
          intro a k
          have h1 : evalPVOmega (.cons (σ := .nat) a (us.append ρ)) baseNat.weaken =
              evalPVOmega (.cons (σ := .nat) k (us.append ρ)) baseNat.weaken := by
            simp only [evalPVOmega_weaken]
          have h2 : (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) a (us.append ρ))))
              (stepNat.rename (TyRen.lift2 TyRen.wk))) =
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) k (us.append ρ))))
                (stepNat.rename (TyRen.lift2 TyRen.wk))) := by
            funext cur prev
            rw [evalPVOmega_rename, evalPVOmega_rename]
            dsimp only [TyRen.lift2]
            rw [pullback_lift, pullback_lift, pullback_wk, pullback_lift, pullback_lift, pullback_wk]
          have h3 : (fun cur => evalPVOmega (.cons cur (.cons (σ := .nat) a (us.append ρ)))
              (bNat.rename (TyRen.lift TyRen.wk))) =
              (fun cur => evalPVOmega (.cons cur (.cons (σ := .nat) k (us.append ρ)))
                (bNat.rename (TyRen.lift TyRen.wk))) := by
            funext cur
            simp only [evalPVOmega_rename, pullback_lift, pullback_wk]
          dsimp only [yVal, yTerm]
          change _ = evalLRN _ _ _ _ k
          rw [h1, h2, h3]
        dsimp only [yVal, yTerm]
        change evalLRN _ _ _ _ (m + 1) = _
        rw [evalLRN_succ]
        have hprev := hy_indep (m + 1) ((m + 1) / 2)
        have hstep_eq : ∀ cur prev : Nat,
            evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) (m + 1) (us.append ρ))))
              (stepNat.rename (TyRen.lift2 TyRen.wk)) =
              evalPVOmega (.cons cur (.cons prev (us.append ρ))) stepNat := by
          intro cur prev
          rw [evalPVOmega_rename]; dsimp only [TyRen.lift2]; rw [pullback_lift, pullback_lift, pullback_wk]
        have hbd_eq : evalPVOmega (.cons (m + 1) (.cons (σ := .nat) (m + 1) (us.append ρ)))
            (bNat.rename (TyRen.lift TyRen.wk)) = evalPVOmega (.cons (m + 1) ρ) b := by
          rw [evalPVOmega_rename, pullback_lift, pullback_wk, hb_eval]
        rw [hprev, hbd_eq]
        have hite : (if (m + 1) % 2 = 0 then
            evalPVOmega (.cons (m + 1) (.cons (yVal ((m + 1) / 2)) (.cons (σ := .nat) (m + 1) (us.append ρ))))
              (stepNat.rename (TyRen.lift2 TyRen.wk))
          else
            evalPVOmega (.cons (m + 1) (.cons (yVal ((m + 1) / 2)) (.cons (σ := .nat) (m + 1) (us.append ρ))))
              (stepNat.rename (TyRen.lift2 TyRen.wk))) =
            evalPVOmega (.cons (m + 1) (.cons (yVal ((m + 1) / 2)) (us.append ρ))) stepNat := by
          rw [hstep_eq]; split_ifs <;> rfl
        rw [hite]
      have hvalid_iff : ∀ n : Nat, evalPVOmega (.cons n (us.append ρ)) isValidTerm ≠ 0 ↔ IsValid n := by
        intro n
        dsimp only [isValidTerm, IsValid]
        simp only [evalPVOmega_andBT, evalPVOmega_leBT, evalPVOmega_eqBT, evalPVOmega_subst,
          evalSubst_npRelSub, hb_eval]
        change (if (if yVal n ≤ evalPVOmega (.cons n ρ) b then 1 else 0) = 0 then 0
          else if evalPVOmega (.cons (yVal n) (.cons n ρ)) r₁ = evalPVOmega (.cons (yVal n) (.cons n ρ)) r₂
            then 1 else 0) ≠ 0 ↔ _
        by_cases hle : yVal n ≤ evalPVOmega (.cons n ρ) b
        · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
          by_cases heq : evalPVOmega (.cons (yVal n) (.cons n ρ)) r₁ =
              evalPVOmega (.cons (yVal n) (.cons n ρ)) r₂
          · simp [heq]
          · simp [heq]
        · simp [hle]
      have hfn_inv : ∀ n : Nat,
          fnVal n ≤ n ∧
          (IsValid (fnVal n) → IsValid n) ∧
          (¬ IsValid (fnVal n) →
            (fnVal n = 0 ∧ ¬ IsValid 0) ∨
            (0 < fnVal n ∧ IsValid (fnVal n / 2) ∧ ¬ IsValid (fnVal n))) := by
        have hfn_indep : ∀ (a k : Nat),
            evalLRN 0
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) a (us.append ρ)))) failStep)
              (fun cur prev => evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) a (us.append ρ)))) failStep)
              (fun cur => cur) k = fnVal k := by
          intro a k
          have hst :
              (fun cur prev =>
                evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) a (us.append ρ)))) failStep) =
              (fun cur prev =>
                evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) k (us.append ρ)))) failStep) := by
            funext cur prev
            dsimp only [failStep]
            simp only [evalPVOmega_condT, evalPVOmega_subst, evalSubst_failStepSub, evalPVOmega, TyEnv.lookup]
          dsimp only [fnVal, failNodeTerm]
          change _ = evalLRN 0 _ _ (fun cur => cur) k
          rw [hst]
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                have hf0 : fnVal 0 = 0 := by
                  dsimp only [fnVal, failNodeTerm]
                  change evalLRN 0 _ _ _ 0 = 0
                  rw [evalLRN.eq_def]
                rw [hf0]
                exact ⟨Nat.le_refl 0, id, fun h => Or.inl ⟨rfl, h⟩⟩
            | succ m =>
                obtain ⟨hp_le, hp_val, hp_fail⟩ := ih ((m + 1) / 2) (by omega)
                let p := fnVal ((m + 1) / 2)
                have hfn_step : fnVal (m + 1) =
                    Nat.min (if evalPVOmega (.cons p (us.append ρ)) isValidTerm = 0 then p else m + 1) (m + 1) := by
                  dsimp only [fnVal, failNodeTerm]
                  change evalLRN 0 _ _ (fun cur => cur) (m + 1) = _
                  rw [evalLRN_succ]
                  have hprev : evalLRN 0
                      (fun cur prev =>
                        evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) (m + 1) (us.append ρ)))) failStep)
                      (fun cur prev =>
                        evalPVOmega (.cons cur (.cons prev (.cons (σ := .nat) (m + 1) (us.append ρ)))) failStep)
                      (fun cur => cur) ((m + 1) / 2) = p := hfn_indep (m + 1) ((m + 1) / 2)
                  rw [hprev]
                  have hite : (if (m + 1) % 2 = 0 then
                      evalPVOmega (.cons (m + 1) (.cons p (.cons (σ := .nat) (m + 1) (us.append ρ)))) failStep
                    else
                      evalPVOmega (.cons (m + 1) (.cons p (.cons (σ := .nat) (m + 1) (us.append ρ)))) failStep) =
                      if evalPVOmega (.cons p (us.append ρ)) isValidTerm = 0 then p else m + 1 := by
                    dsimp only [failStep]
                    simp only [evalPVOmega_condT, evalPVOmega_subst, evalSubst_failStepSub, evalPVOmega, TyEnv.lookup]
                    split_ifs <;> rfl
                  rw [hite]
                by_cases hvp : evalPVOmega (.cons p (us.append ρ)) isValidTerm = 0
                · have hnotp : ¬ IsValid p := fun h => (hvalid_iff p).mpr h hvp
                  have hf_eq : fnVal (m + 1) = p := by
                    rw [hfn_step]; simp only [hvp, ↓reduceIte]
                    exact nat_min_eq_left (Nat.le_trans hp_le (Nat.div_le_self (m + 1) 2))
                  rw [hf_eq]
                  exact ⟨Nat.le_trans hp_le (Nat.div_le_self (m + 1) 2),
                    fun h => absurd h hnotp, fun _ => hp_fail hnotp⟩
                · have hvalp : IsValid p := (hvalid_iff p).mp hvp
                  have hf_eq : fnVal (m + 1) = m + 1 := by
                    rw [hfn_step]; simp only [hvp, ↓reduceIte]
                    exact nat_min_eq_left (Nat.le_refl (m + 1))
                  rw [hf_eq]
                  exact ⟨Nat.le_refl (m + 1), id,
                    fun hnot => Or.inr ⟨Nat.succ_pos m, hp_val hvalp, hnot⟩⟩
      have hnot_fail : ¬ ¬ IsValid (fnVal v.1) := by
        intro hnot
        rcases (hfn_inv v.1).2.2 hnot with ⟨hf0, hnot0⟩ | ⟨hfpos, hhalf, hnotf⟩
        · apply hnot0
          have hbase_d := ihb ρ us
              (castDenote (dialNegType_substOne (npForm b r₁ r₂) zeroT).symm (PUnit.unit, PUnit.unit)) fun h => by
            have h' := hΔ h
            dsimp only [extractDialRealizer] at h'
            change dialMatrix ρ _ (lookupMapped dialPosType us h)
              (condVal _ (evalPVOmega (.cons v (us.append ρ))
                (failNodeTerm.subst (subHeadOne (.fst (.var .vz))))) _ _) at h'
            rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
            have hfn0 :
                evalPVOmega (.cons (evalPVOmega (.cons v (us.append ρ)) (.fst (.var .vz))) (us.append ρ))
                  failNodeTerm = 0 := hf0
            rw [hfn0, condVal_zero, evalPVOmega_subst, evalSubst_subHeadOne] at h'
            have hcast_u : evalPVOmega (.cons v (us.append ρ))
                ((PVOmegaTerm.pair .tt .tt).castTy (dialNegType_substOne (npForm b r₁ r₂) zeroT).symm) =
                castDenote (dialNegType_substOne (npForm b r₁ r₂) zeroT).symm (PUnit.unit, PUnit.unit) :=
              evalPVOmega_castTy_eq (dialNegType_substOne (npForm b r₁ r₂) zeroT).symm
                (.cons v (us.append ρ)) (PVOmegaTerm.pair .tt .tt)
            rw [hcast_u] at h'
            exact h'
          have hpos_heq := (evalPVOmega_castTy_heq (dialPosType_substOne (npForm b r₁ r₂) zeroT)
            (us.append ρ) R_b.pos).symm
          have hneg_heq : HEq (castDenote (dialNegType_substOne (npForm b r₁ r₂) zeroT).symm (PUnit.unit, PUnit.unit))
              (PUnit.unit, PUnit.unit) := heq_cast_denote _ _
          have hsub := (dialMatrix_subst_heq (TySubst.one zeroT) ρ (npForm b r₁ r₂) hpos_heq hneg_heq).mp hbase_d
          rw [evalSubst_one, evalPVOmega_zeroT] at hsub
          have hnp := (dialMatrix_npForm_iff ρ 0 b r₁ r₂ _ (PUnit.unit, PUnit.unit)).mp hsub
          change yVal 0 ≤ _ ∧ _
          rw [hy_zero]
          exact hnp
        · apply hnotf
          let k := fnVal v.1
          have hk_ne : k ≠ 0 := Nat.ne_of_gt hfpos
          let prevYVal := yVal (k / 2)
          let usW := castEnv (dialPosTypes_map_weaken (τ := .nat) Δ).symm us
          let wPrev : Denote (dialPosType ((npForm b r₁ r₂).subst (substHalf Γ))) :=
            castDenote (dialTypes_subst (substHalf Γ) (npForm b r₁ r₂)).1.symm (prevYVal, (PUnit.unit, PUnit.unit))
          have hwPrev_heq : HEq wPrev (prevYVal, (PUnit.unit, PUnit.unit)) :=
            heq_cast_denote _ _
          have hstep_d : dialMatrix (.cons k ρ) (npForm b r₁ r₂)
              (evalPVOmega (.cons wPrev (usW.append (.cons k ρ))) R_s.pos) (PUnit.unit, PUnit.unit) := by
            apply ihs (.cons k ρ) (.cons wPrev usW) (PUnit.unit, PUnit.unit)
            intro ψ hψ
            cases hψ with
            | here =>
                have hneg_heq : HEq (evalPVOmega (.cons (PUnit.unit, PUnit.unit)
                    (.cons wPrev (usW.append (.cons k ρ)))) (R_s.neg .here))
                    (PUnit.unit, PUnit.unit) := by
                  have hnt := (dialTypes_subst (substHalf Γ) (npForm b r₁ r₂)).2
                  generalize evalPVOmega (.cons (PUnit.unit, PUnit.unit)
                    (.cons wPrev (usW.append (.cons k ρ)))) (R_s.neg .here) = q
                  cases hnt; cases q; exact HEq.rfl
                have hsub := dialMatrix_subst_heq (substHalf Γ) (.cons k ρ) (npForm b r₁ r₂) hwPrev_heq hneg_heq
                have henv : evalSubst (substHalf Γ) (.cons k ρ) = .cons (k / 2) ρ :=
                  TyEnv.ext fun w => by cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
                rw [henv] at hsub
                exact hsub.mpr ((dialMatrix_npForm_iff ρ (k / 2) b r₁ r₂ _ (PUnit.unit, PUnit.unit)).mpr hhalf)
            | there hm =>
                rcases memIdx_of_map_eq (IPVForm.weaken (τ := .nat)) hm with ⟨θ, rfl, hθ, rfl⟩
                have h' := hΔ hθ
                dsimp only [extractDialRealizer] at h'
                change dialMatrix ρ θ (lookupMapped dialPosType us hθ)
                  (condVal _ (evalPVOmega (.cons v (us.append ρ))
                    (failNodeTerm.subst (subHeadOne (.fst (.var .vz))))) _ _) at h'
                rw [evalPVOmega_subst, evalSubst_subHeadOne] at h'
                have hfnk :
                    evalPVOmega (.cons (evalPVOmega (.cons v (us.append ρ)) (.fst (.var .vz))) (us.append ρ))
                      failNodeTerm = k := rfl
                rw [hfnk, condVal_ne_zero _ hk_ne] at h'
                have hu_heq := lookupMapped_dial_weaken_heq (τ := .nat) us hθ
                have hctxN :
                    .prod .unit .unit :: dialCtx ((npForm b r₁ r₂).subst (substHalf Γ) :: Δ.map IPVForm.weaken) =
                    .prod .unit .unit :: .prod .nat (.prod .unit .unit) :: (Δ.map dialPosType ++ .nat :: Γ) :=
                  congrArg (.prod .unit .unit :: ·) hctx
                have hv_heq :
                    HEq (evalPVOmega (.cons (PUnit.unit, PUnit.unit) (.cons wPrev (usW.append (.cons k ρ))))
                          (R_s.neg (.there (hθ.map (IPVForm.weaken (τ := .nat))))))
                        (evalPVOmega (.cons v (us.append ρ))
                          ((((R_s.neg (.there (hθ.map (IPVForm.weaken (τ := .nat))))).castCtx hctxN).castTy
                              (dialNegType_weaken (τ := .nat) θ)).rename
                              (TyRen.lift (TyRen.lift (swapToFront (Δ.map dialPosType) .nat Γ)))
                            |>.subst (subHeadThree (.pair .tt .tt)
                              (.pair (yTerm.subst (subHeadOne
                                (halfT (failNodeTerm.subst (subHeadOne (.fst (.var .vz))))))) (.pair .tt .tt))
                              (failNodeTerm.subst (subHeadOne (.fst (.var .vz))))))) := by
                  rw [evalPVOmega_subst, evalSubst_subHeadThree, evalPVOmega_rename, pullback_lift,
                    pullback_lift]
                  have hpy : evalPVOmega (.cons v (us.append ρ))
                      (yTerm.subst (subHeadOne (halfT (failNodeTerm.subst (subHeadOne (.fst (.var .vz))))))) =
                      prevYVal := by
                    rw [evalPVOmega_subst, evalSubst_subHeadOne, evalPVOmega_halfT, evalPVOmega_subst,
                      evalSubst_subHeadOne]; rfl
                  have hfn_eval : evalPVOmega (.cons v (us.append ρ))
                      (failNodeTerm.subst (subHeadOne (.fst (.var .vz)))) = k := by
                    rw [evalPVOmega_subst, evalSubst_subHeadOne]; rfl
                  simp only [evalPVOmega, hpy, hfn_eval]
                  rw [pullback_swapToFront]
                  refine HEq.trans ?_ (evalPVOmega_castTy_heq (dialNegType_weaken (τ := .nat) θ) _ _).symm
                  have hcastN :
                      castEnv hctxN.symm (.cons (PUnit.unit, PUnit.unit)
                        (.cons (prevYVal, (PUnit.unit, PUnit.unit)) (us.append (.cons k ρ)))) =
                      .cons (PUnit.unit, PUnit.unit) (.cons wPrev (usW.append (.cons k ρ))) := by
                    have h1 := (dialTypes_subst (substHalf Γ) (npForm b r₁ r₂)).1.trans (dialPosType_npForm b r₁ r₂)
                    have h2 := dialPosTypes_map_weaken (τ := .nat) Δ
                    have hcons1 := castEnv_cons rfl hctx.symm hctxN.symm
                      (PUnit.unit, PUnit.unit) (.cons (prevYVal, (PUnit.unit, PUnit.unit)) (us.append (.cons k ρ)))
                    have hcons2 := castEnv_cons h1.symm (congrArg (· ++ (.nat :: Γ)) h2.symm) hctx.symm
                      (prevYVal, (PUnit.unit, PUnit.unit)) (us.append (.cons k ρ))
                    rw [hcons1, hcons2, ← castEnv_append]
                    rfl
                  exact heq_of_eq ((congrArg
                      (fun env => evalPVOmega env (R_s.neg (.there (hθ.map (IPVForm.weaken (τ := .nat))))))
                      hcastN.symm).trans
                    (evalPVOmega_castCtx hctxN _ _).symm)
                have hren := dialMatrix_rename_heq TyRen.wk (.cons k ρ) θ hu_heq hv_heq
                rw [pullback_wk] at hren
                exact hren.mpr h'
          have hstep_inner :
              evalPVOmega (.cons k (.cons prevYVal (us.append ρ)))
                (((R_s.pos.castCtx hctx).rename
                  (TyRen.lift (swapToFront (Δ.map dialPosType) .nat Γ))).subst (npStepSubst (dialCtx Δ))) =
                evalPVOmega (.cons wPrev (usW.append (.cons k ρ))) R_s.pos := by
            rw [evalPVOmega_subst, evalSubst_npStepSubst, evalPVOmega_rename, pullback_lift,
              pullback_swapToFront, evalPVOmega_castCtx]
            congr 1
            have hcons := castEnv_cons
              ((dialTypes_subst (substHalf Γ) (npForm b r₁ r₂)).1.trans (dialPosType_npForm b r₁ r₂)).symm
              (congrArg (· ++ (.nat :: Γ)) (dialPosTypes_map_weaken (τ := .nat) Δ).symm) hctx.symm
              (prevYVal, (PUnit.unit, PUnit.unit)) (us.append (.cons k ρ))
            rw [hcons, ← castEnv_append]
            rfl
          have hstep_eval :
              evalPVOmega (.cons k (.cons prevYVal (us.append ρ))) stepNat =
                (evalPVOmega (.cons wPrev (usW.append (.cons k ρ))) R_s.pos).1 :=
            congrArg Prod.fst hstep_inner
          have hnp_step := (dialMatrix_npForm_iff ρ k b r₁ r₂ _ (PUnit.unit, PUnit.unit)).mp hstep_d
          rw [← hstep_eval] at hnp_step
          cases hk_eq : k with
          | zero => exact absurd hk_eq hk_ne
          | succ m =>
              rw [hk_eq] at hnp_step
              have hyk : yVal (m + 1) = evalPVOmega (.cons (m + 1) (.cons prevYVal (us.append ρ))) stepNat := by
                rw [hy_succ m]
                have hpy_m : yVal ((m + 1) / 2) = prevYVal := by dsimp only [prevYVal]; rw [hk_eq]
                rw [hpy_m, nat_min_eq_left hnp_step.1]
              have hvalid_k : IsValid (m + 1) := by
                dsimp only [IsValid]
                rw [hyk]
                exact hnp_step
              rw [← hk_eq] at hvalid_k
              exact hvalid_k
      have hvalid_fn : IsValid (fnVal v.1) := by
        by_cases h0 : evalPVOmega (.cons (fnVal v.1) (us.append ρ)) isValidTerm = 0
        · exact False.elim (hnot_fail fun hv => (hvalid_iff (fnVal v.1)).mpr hv h0)
        · exact (hvalid_iff (fnVal v.1)).mp h0
      have hvalid_x : IsValid v.1 := (hfn_inv v.1).2.1 hvalid_fn
      simp only [extractDialRealizer, evalPVOmega, dialMatrix]
      exact (dialMatrix_npForm_iff ρ v.1 b r₁ r₂ (yVal v.1, (PUnit.unit, PUnit.unit)) v.2).mpr hvalid_x
  | @mp_ax hext Γ Δ α s t =>
      cases hext
      intro ρ us v _ hnn
      simp only [extractDialRealizer, evalPVOmega, dialMatrix] at hnn ⊢
      by_cases h : evalPVOmega (.cons (v.1.2 (defaultVal _, PUnit.unit)).1.1 ρ) s =
          evalPVOmega (.cons (v.1.2 (defaultVal _, PUnit.unit)).1.1 ρ) t
      · exact h
      · exact False.elim (hnn h)
  | @ip_ef_ax hext Γ Δ A hEF α B =>
      cases hext
      intro ρ us v _ hL hA
      have hpW : dialPosType (A.weaken (τ := α)) = dialPosType A := dialPosType_weaken A
      have hnW : dialNegType (A.weaken (τ := α)) = dialNegType A := dialNegType_weaken A
      let u0 := defaultVal (dialPosType A)
      let xOut := (v.1.1 u0).1
      have hpos : HEq (evalPVOmega (us.append ρ) (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos)
          ((fun p : Denote (dialPosType (.impl A (.ex α B))) =>
              ((p.1 u0).1,
               ((fun _ : Denote (dialPosType A) => (p.1 u0).2),
                (fun q : Denote (dialPosType A) × Denote (dialNegType B) => p.2 (u0, q.2))))),
           (fun q : Denote (dialPosType (.impl A (.ex α B))) ×
              Denote (dialPosType A) × Denote (dialNegType B) =>
              (u0, q.2.2))) := by
        simp only [extractDialRealizer]
        refine (evalPVOmega_castTy_heq _ _ _).trans ?_
        simp only [evalPVOmega, evalPVOmega_defaultTerm, evalPVOmega_weaken, TyEnv.lookup, u0]
        exact HEq.rfl
      have hF_eq := heq_prod_fst
        (congrArg₂ SimpleType.arrow rfl (congrArg (SimpleType.prod α)
          (congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hpW rfl)
            (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW))))
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod rfl (congrArg₂ SimpleType.prod hpW rfl)) rfl)
        hpos
      have hG_eq := heq_prod_snd
        (congrArg₂ SimpleType.arrow rfl (congrArg (SimpleType.prod α)
          (congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hpW rfl)
            (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW))))
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod rfl (congrArg₂ SimpleType.prod hpW rfl)) rfl)
        hpos
      have hv2_heq : HEq v.2 (castDenote hpW v.2.1, v.2.2) :=
        heq_pair_of_heq hpW rfl (heq_cast_denote hpW v.2.1).symm HEq.rfl
      have hv_heq : HEq v (v.1, (castDenote hpW v.2.1, v.2.2)) :=
        heq_pair_of_heq rfl (congrArg₂ SimpleType.prod hpW rfl) HEq.rfl hv2_heq
      have hGv : (evalPVOmega (us.append ρ) (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos).2 v =
          (u0, v.2.2) := eq_of_heq (heq_arrow_app
        (congrArg₂ SimpleType.prod rfl (congrArg₂ SimpleType.prod hpW rfl)) rfl hG_eq hv_heq)
      have hFv := heq_arrow_app rfl (congrArg (SimpleType.prod α)
          (congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hpW rfl)
            (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW))) hF_eq (HEq.rfl (a := v.1))
      have hx_eq :
          ((evalPVOmega (us.append ρ) (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos).1 v.1).1 =
          xOut :=
        eq_of_heq (heq_prod_fst rfl (congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hpW rfl)
          (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW)) hFv)
      have hpair := heq_prod_snd rfl (congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow hpW rfl)
          (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW)) hFv
      have hF' := heq_prod_fst (congrArg₂ SimpleType.arrow hpW rfl)
          (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW) hpair
      have hG' := heq_prod_snd (congrArg₂ SimpleType.arrow hpW rfl)
          (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod hpW rfl) hnW) hpair
      have hB_eq :
          ((evalPVOmega (us.append ρ) (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos).1 v.1).2.1
            v.2.1 = (v.1.1 u0).2 :=
        eq_of_heq (heq_arrow_app hpW rfl hF' (heq_cast_denote hpW v.2.1).symm)
      have hA_neg_heq :
          HEq (((evalPVOmega (us.append ρ)
                (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos).1 v.1).2.2 v.2)
              (v.1.2 (u0, v.2.2)) :=
        heq_arrow_app (congrArg₂ SimpleType.prod hpW rfl) hnW hG' hv2_heq
      rw [hGv] at hL
      change dialMatrix
        (.cons ((evalPVOmega (us.append ρ)
          (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos).1 v.1).1 ρ)
        B (((evalPVOmega (us.append ρ)
          (extractDialRealizer (.ip_ef_ax (ext := true) rfl hEF α B)).pos).1 v.1).2.1 v.2.1) v.2.2
      rw [hx_eq, hB_eq]
      apply hL
      have hA_ren := dialMatrix_rename_heq TyRen.wk (.cons xOut ρ) A (heq_cast_denote hpW v.2.1).symm hA_neg_heq
      rw [pullback_wk] at hA_ren
      have hA' : dialMatrix ρ A (castDenote hpW v.2.1) (v.1.2 (u0, v.2.2)) := hA_ren.mp (by rw [← hx_eq]; exact hA)
      exact (dialMatrix_isEF_irrel hEF ρ (castDenote hpW v.2.1) u0 (v.1.2 (u0, v.2.2))).mp hA'
  | @ac_ft_ax hext Γ Δ σ τ A =>
      cases hext
      intro ρ us v _ hL
      have hposA : dialPosType (A.subst (acSubst Γ σ τ)) = dialPosType A :=
        (dialTypes_subst (acSubst Γ σ τ) A).1
      have hnegA : dialNegType (A.subst (acSubst Γ σ τ)) = dialNegType A :=
        (dialTypes_subst (acSubst Γ σ τ) A).2
      have hpos : HEq (evalPVOmega (us.append ρ) (extractDialRealizer (.ac_ft_ax (ext := true) rfl σ τ A)).pos)
          ((fun h : Denote σ → Denote τ × Denote (dialPosType A) =>
              ((fun x => (h x).1), (fun x => (h x).2))),
           (fun q : (Denote σ → Denote τ × Denote (dialPosType A)) × (Denote σ × Denote (dialNegType A)) =>
              q.2)) := by
        simp only [extractDialRealizer]
        refine (evalPVOmega_castTy_heq _ _ _).trans ?_
        simp only [evalPVOmega, TyEnv.lookup]
        exact HEq.rfl
      have hF_eq := heq_prod_fst
        (congrArg₂ SimpleType.arrow rfl (congrArg (SimpleType.prod (.arrow σ τ)) (congrArg (SimpleType.arrow σ) hposA)))
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod rfl (congrArg (SimpleType.prod σ) hnegA)) rfl)
        hpos
      have hG_eq := heq_prod_snd
        (congrArg₂ SimpleType.arrow rfl (congrArg (SimpleType.prod (.arrow σ τ)) (congrArg (SimpleType.arrow σ) hposA)))
        (congrArg₂ SimpleType.arrow (congrArg₂ SimpleType.prod rfl (congrArg (SimpleType.prod σ) hnegA)) rfl)
        hpos
      have hv_heq : HEq v (v.1, (v.2.1, castDenote hnegA v.2.2)) :=
        heq_pair_of_heq rfl (congrArg (SimpleType.prod σ) hnegA) HEq.rfl
          (heq_pair_of_heq rfl hnegA HEq.rfl (heq_cast_denote hnegA v.2.2).symm)
      have hGv : (evalPVOmega (us.append ρ) (extractDialRealizer (.ac_ft_ax (ext := true) rfl σ τ A)).pos).2 v =
          (v.2.1, castDenote hnegA v.2.2) := eq_of_heq (heq_arrow_app
        (congrArg₂ SimpleType.prod rfl (congrArg (SimpleType.prod σ) hnegA)) rfl hG_eq hv_heq)
      have hFv := heq_arrow_app rfl
        (congrArg (SimpleType.prod (.arrow σ τ)) (congrArg (SimpleType.arrow σ) hposA)) hF_eq (HEq.rfl (a := v.1))
      have hf_eq : ((evalPVOmega (us.append ρ) (extractDialRealizer (.ac_ft_ax (ext := true) rfl σ τ A)).pos).1 v.1).1 =
          (fun x => (v.1 x).1) :=
        eq_of_heq (heq_prod_fst rfl (congrArg (SimpleType.arrow σ) hposA) hFv)
      have h2_heq := heq_arrow_app rfl hposA
        (heq_prod_snd rfl (congrArg (SimpleType.arrow σ) hposA) hFv) (HEq.rfl (a := v.2.1))
      rw [hGv] at hL
      have hsub := dialMatrix_subst_heq (acSubst Γ σ τ)
        (.cons v.2.1 (.cons (fun x => (v.1 x).1) ρ)) A h2_heq (heq_cast_denote hnegA v.2.2).symm
      have henv : evalSubst (acSubst Γ σ τ) (.cons v.2.1 (.cons (fun x => (v.1 x).1) ρ)) =
          .cons (v.1 v.2.1).1 (.cons v.2.1 ρ) :=
        TyEnv.ext fun w => by
          cases w with
          | vz => rfl
          | vs w => cases w with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
      rw [henv] at hsub
      change dialMatrix (.cons v.2.1 (.cons ((evalPVOmega (us.append ρ)
        (extractDialRealizer (.ac_ft_ax (ext := true) rfl σ τ A)).pos).1 v.1).1 ρ))
        (A.subst (acSubst Γ σ τ)) _ v.2.2
      rw [hf_eq]
      exact hsub.mpr hL

/-! ## Section 3: Feasible Disjunction Property, Feasible Existence Property, & `PV₁` Conservativity -/

/-- **Corollary 3A — Feasible Disjunction Property (`ipvOmega_feasible_disjunction_property`):**
If `IPV^ω ⊢ ∀x : nat, A(x) ∨ B(x)` (for ARBITRARY higher-type formulas `A, B : IPVForm [.nat]`),
then there exists a pure Cobham `PV₁` function `d : PV1Func false 1` — compiled directly into a
clocked `BinaryMachine` `BMPolyTimeFn` — deciding for every `x : Nat` a true disjunct (`Sat`). -/
theorem ipvOmega_feasible_disjunction_property
    (A B : IPVForm [.nat])
    (h : IPVProof false [] [] (.all .nat (.or A B))) :
    ∃ d : PV1Func false 1,
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure d (vec1 (bitsToNat w)))) ∧
      ∀ x : Nat,
        (evalPV1Pure d (vec1 x) = 0 → Sat (.cons x .nil) A) ∧
        (evalPV1Pure d (vec1 x) ≠ 0 → Sat (.cons x .nil) B) := by
  let decTerm : PVOmegaTerm [] (.arrow .nat .nat) :=
    .lam (.fst (.app (extractRealizer h).weaken (.var .vz)))
  let d : PV1Func false 1 := extractPV1Unary decTerm
  refine ⟨d, pv1_unary_to_bmPolyTimeFn d, fun x => ?_⟩
  have hq := ipvOmega_q_realizability h .nil .nil (fun hm => nomatch hm) (fun hm => nomatch hm) x
  have hd_eq : evalPV1Pure d (vec1 x) = (evalPVOmega .nil (extractRealizer h) x).1 := by
    rw [pvOmega_first_order_extracts_pv1 decTerm x]
    simp only [decTerm, evalPVOmega, evalPVOmega_weaken]
    rfl
  rw [hd_eq]
  exact ⟨fun h0 => (hq.1 h0).2, fun hne => (hq.2 hne).2⟩

/-- **Corollary 3B — Feasible Numerical Existence Property (`ipvOmega_feasible_existence_property`):**
If `IPV^ω ⊢ ∀x : nat, ∃y : nat, A(x, y)` (for ARBITRARY higher-type formula `A : IPVForm [.nat, .nat]`),
then there exists a pure Cobham `PV₁` witness function `f : PV1Func false 1` — compiled directly
into a clocked `BinaryMachine` `BMPolyTimeFn` — such that `Sat (.cons (f x) (.cons x .nil)) A`
holds for every `x : Nat`. -/
theorem ipvOmega_feasible_existence_property
    (A : IPVForm [.nat, .nat])
    (h : IPVProof false [] [] (.all .nat (.ex .nat A))) :
    ∃ f : PV1Func false 1,
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
      ∀ x : Nat, Sat (.cons (evalPV1Pure f (vec1 x)) (.cons x .nil)) A := by
  let witTerm : PVOmegaTerm [] (.arrow .nat .nat) :=
    .lam (.fst (.app (extractRealizer h).weaken (.var .vz)))
  let f : PV1Func false 1 := extractPV1Unary witTerm
  refine ⟨f, pv1_unary_to_bmPolyTimeFn f, fun x => ?_⟩
  have hq := ipvOmega_q_realizability h .nil .nil (fun hm => nomatch hm) (fun hm => nomatch hm) x
  have hf_eq : evalPV1Pure f (vec1 x) = (evalPVOmega .nil (extractRealizer h) x).1 := by
    rw [pvOmega_first_order_extracts_pv1 witTerm x]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    rfl
  rw [hf_eq]
  exact hq.2

/-- **Corollary 3B' — Dialectica Feasible Witnessing for `IPV^ω + MP + IP_ef + AC-FT`
(`ipvOmega_ext_dialectica_existence_property`):**
Even in the extended system `IPV^ω + MP + IP_ef + AC-FT` (`IPVProof true`), every proof of
`∀x : nat, ∃y : nat, s(y, x) = t(y, x)` constructively extracts an explicit pure Cobham `PV₁`
witness function `f : PV1Func false 1` AND clocked `BinaryMachine` `BMPolyTimeFn`. -/
theorem ipvOmega_ext_dialectica_existence_property
    (s t : PVOmegaTerm [.nat, .nat] .nat)
    (h : IPVProof true [] [] (.all .nat (.ex .nat (.eq s t)))) :
    ∃ f : PV1Func false 1,
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
      ∀ x : Nat,
        evalPVOmega (.cons (evalPV1Pure f (vec1 x)) (.cons x .nil)) s =
          evalPVOmega (.cons (evalPV1Pure f (vec1 x)) (.cons x .nil)) t := by
  let witTerm : PVOmegaTerm [] (.arrow .nat .nat) :=
    .lam (.fst (.app (extractDialRealizer h).pos.weaken (.var .vz)))
  let f : PV1Func false 1 := extractPV1Unary witTerm
  refine ⟨f, pv1_unary_to_bmPolyTimeFn f, fun x => ?_⟩
  have hd := ipvOmega_dialectica_interpretation h .nil .nil (x, PUnit.unit) (fun hm => nomatch hm)
  have hf_eq : evalPV1Pure f (vec1 x) = (evalPVOmega .nil (extractDialRealizer h).pos x).1 := by
    rw [pvOmega_first_order_extracts_pv1 witTerm x]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    rfl
  rw [hf_eq]
  exact hd

/-- **Corollary 3C — Exact `∀Σ^b_1` & Quantifier-Free Conservativity of `IPV^ω + MP + IP_ef + AC-FT`
over `PV₁` (`ipvOmega_conservative_over_pv1`):**
1. Every `IPV^ω + MP + IP_ef + AC-FT` proof of a universal `PV₁` equation `∀x, s(x) = t(x)` holds
   in the standard model of `PV₁`.
2. Every `IPV^ω + MP + IP_ef + AC-FT` proof of a `∀x ∃y, q(y, x)` sentence over a pure
   quantifier-free `PV₁` matrix `q : PV1QFFormula false 2` yields an explicit pure Cobham `PV₁`
   Skolem function `f : PV1Func false 1` and clocked `BinaryMachine` `BMPolyTimeFn`. -/
theorem ipvOmega_conservative_over_pv1 :
    (∀ (s t : PV1Term false 1),
      IPVProof true [] [] (.all .nat (.eq (pv1TermToPVOmega s) (pv1TermToPVOmega t))) →
      ∀ x : Nat, evalTermPure (vec1 x) s = evalTermPure (vec1 x) t) ∧
    (∀ (q : PV1QFFormula false 2),
      IPVProof true [] [] (.all .nat (.ex .nat (pv1QFToIPVForm q))) →
      ∃ f : PV1Func false 1,
        BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
        ∀ x : Nat, evalQFPure (consEnv (evalPV1Pure f (vec1 x)) (vec1 x)) q = true) := by
  refine ⟨fun s t h x => ?_, fun q h => ?_⟩
  · have hd := ipvOmega_dialectica_interpretation h .nil .nil (x, PUnit.unit) (fun hm => nomatch hm)
    have hvec : vecToTyEnv (vec1 x) = TyEnv.cons x .nil := rfl
    rw [← evalPVOmega_pv1TermToPVOmega (vec1 x) s, ← evalPVOmega_pv1TermToPVOmega (vec1 x) t, hvec]
    exact hd
  · obtain ⟨f, hbm, hsat⟩ := ipvOmega_ext_dialectica_existence_property
      (pv1QFToPVOmegaTerm q) oneT h
    refine ⟨f, hbm, fun x => ?_⟩
    have hq : (if evalQFPure (consEnv (evalPV1Pure f (vec1 x)) (vec1 x)) q = true then 1 else 0) = 1 := by
      have h1 := (evalPVOmega_pv1QFToPVOmegaTerm q (consEnv (evalPV1Pure f (vec1 x)) (vec1 x))).symm
      have h2 : evalPVOmega (vecToTyEnv (consEnv (evalPV1Pure f (vec1 x)) (vec1 x))) (pv1QFToPVOmegaTerm q) =
          evalPVOmega (TyEnv.cons (evalPV1Pure f (vec1 x)) (.cons x .nil)) (oneT (Γ := [.nat, .nat])) :=
        hsat x
      exact h1.trans (h2.trans (evalPVOmega_oneT _))
    cases hb : evalQFPure (consEnv (evalPV1Pure f (vec1 x)) (vec1 x)) q
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq
      exact absurd hq Nat.zero_ne_one
    · rfl

/-! ## Section 4: Unified Constructive Spectrum (`HA` ↔ `IPV^ω` ↔ Physical `BinaryMachine` Heyting Lattice) -/

/-- **Unified Constructive Arithmetic & Feasible Realizability Synthesis
(`cook_urquhart_ipvOmega_and_ha_unification_synthesis`):**
Brings together the complete constructive hierarchy mechanized in this project:
1. Higher-type `PV^ω` first-order conservativity over Cobham `PV₁` and direct compilation to
   clocked `BinaryMachine` transducers (`BMPolyTimeFn`);
2. Cook–Urquhart Modified Realizability and `q`-Realizability for pure `IPV^ω`;
3. Cook–Urquhart Gödel Dialectica `D`-Interpretation for `IPV^ω + MP + IP_ef + AC-FT`;
4. Feasible Disjunction Property and Feasible Numerical Existence Property for `IPV^ω` with
   `PV₁` and `BMPolyTimeFn` witnesses, plus `∀Σ^b_1` conservativity over `PV₁`;
5. Unbounded Heyting Arithmetic (`TextbookHA`) Disjunction Property and Numerical Existence
   Property (`PNP.TextbookHAEquivalence`);
6. Physical `BinaryMachine` Heyting Refutation Lattice (`PNP.HeytingFPBinaryBridge`: exact
   `CorePolyTimeFn ↔ BMPolyTimeFn`, `IPC` soundness, and classical `LEM` failure). -/
theorem cook_urquhart_ipvOmega_and_ha_unification_synthesis :
    (∀ t : PVOmegaTerm [] (.arrow .nat .nat),
      (∀ x : Nat, evalPV1Pure (extractPV1Unary t) (vec1 x) = evalPVOmega .nil t x) ∧
      BMPolyTimeFn (fun w => natToBits (evalPVOmega .nil t (bitsToNat w)))) ∧
    (∀ {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ} (d : IPVProof false Γ Δ φ)
      (ρ : TyEnv Γ) (ws : TyEnv (Δ.map mrType)),
      QRCtx ρ Δ ws → SatCtx ρ Δ →
      qRealizes ρ φ (evalPVOmega (ws.append ρ) (extractRealizer d))) ∧
    (∀ {ext : Bool} {Γ : TyCtx} {Δ : List (IPVForm Γ)} {φ : IPVForm Γ}
      (d : IPVProof ext Γ Δ φ),
      DialSound (extractDialRealizer d)) ∧
    (∀ (A B : IPVForm [.nat]),
      IPVProof false [] [] (.all .nat (.or A B)) →
      ∃ d : PV1Func false 1,
        BMPolyTimeFn (fun w => natToBits (evalPV1Pure d (vec1 (bitsToNat w)))) ∧
        ∀ x : Nat,
          (evalPV1Pure d (vec1 x) = 0 → Sat (.cons x .nil) A) ∧
          (evalPV1Pure d (vec1 x) ≠ 0 → Sat (.cons x .nil) B)) ∧
    (∀ (A : IPVForm [.nat, .nat]),
      IPVProof false [] [] (.all .nat (.ex .nat A)) →
      ∃ f : PV1Func false 1,
        BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
        ∀ x : Nat, Sat (.cons (evalPV1Pure f (vec1 x)) (.cons x .nil)) A) ∧
    (∀ A B : FFL.FirstOrder.Sentenceᵢ ℒₒᵣ,
      TextbookHA ⊢ A ⋎ B → (TextbookHA ⊢ A) ∨ (TextbookHA ⊢ B)) ∧
    (∀ A : FFL.FirstOrder.Semisentenceᵢ ℒₒᵣ 1,
      TextbookHA ⊢ ∃¹ A → ∃ n : Nat, TextbookHA ⊢ A/[(↑n : FFL.FirstOrder.ClosedTerm ℒₒᵣ)]) ∧
    ((∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
     (bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤)) :=
  ⟨fun t => ⟨pvOmega_first_order_extracts_pv1 t, pvOmega_first_order_compiles_to_bm_fp t⟩,
   fun d ρ ws hws hsat => ipvOmega_q_realizability d ρ ws hws hsat,
   fun d => ipvOmega_dialectica_interpretation d,
   ipvOmega_feasible_disjunction_property,
   ipvOmega_feasible_existence_property,
   textbookHA_disjunction_property,
   textbookHA_numerical_existence,
   ⟨corePolyTimeFn_iff_bmPolyTimeFn, bm_lem_fails_on_search_lattice⟩⟩

end PNP.CookUrquhartIPVOmegaRealizability
