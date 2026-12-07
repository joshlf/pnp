/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StrongMajorizabilityPVOmegaCore

/-!
# Ferreira–Oliva Bounded Functional Interpretation (`BFI`) Over `PV^ω`

This module formalizes the **Bounded Functional Interpretation (`BFI`)** of Fernando Ferreira and
Paulo Oliva (*Bounded functional interpretation*, *Ann. Pure Appl. Logic* 135(1–3):73–112, 2005,
`doi:10.1016/j.apal.2004.11.001`) over the higher-type feasible lambda calculus `PV^ω`
(`PNP.CookUrquhartPVOmegaCore`, Cook and Urquhart, *Ann. Pure Appl. Logic* 63(2):103–200, 1993,
`doi:10.1016/0168-0072(93)90044-E`) and Howard–Bezem strong majorizability `≤*`
(`PNP.StrongMajorizabilityPVOmegaCore`).

## Prior-Art Credit and Distinction

Existing formalizations of Gödel's Dialectica interpretation in `mathlib4` (`Dialectica/*`) and
`https://github.com/google-deepmind/formal-papers` (`DialecticaMajorizability.lean`) operate over
unbounded System `T` and `WE-PA^ω` with exact quantifier-free deciders for contraction. By
contrast, Ferreira–Oliva's `BFI` replaces exact witnesses by **monotone majorizing bounds**
`∃ x ≤* b` / `∀ y ≤* c` and merges witnesses and counterexamples via the monotone join `maxTerm`,
eliminating any decidability requirement on arbitrary atomic or bounded matrices while extracting
feasible `PV^ω` / Cobham `PV₁` bounding functionals.

## Contents

1. **Section 1 — Bounded-Quantifier Formula Language `BFIForm` & Standard Semantics (`BFISat`):**
   - Defines `BFIForm Γ` extending `IPVForm` with primitive higher-type majorization atoms
     `s ≤*_σ t` (`maj`) and intensional bounded quantifiers `∃ x ≤*_σ bd, φ` (`bex`) and
     `∀ x ≤*_σ bd, φ` (`ball`), together with renaming, weakening, substitution, and `IsBounded`.
2. **Section 2 — Ferreira–Oliva `BFI` Translation (`bfiPosType`, `bfiNegType`, `bfiMatrix`):**
   - Defines witness and challenge types `bfiPosType φ`, `bfiNegType φ` and the bounded matrix
     `bfiMatrix ρ φ b c` (`A^B := ∃ b ∀ c, A_B(b, c)`).
   - Proves `bfiMatrix_mono_up`, `bfiMatrix_mono_down`, and `bfiMatrix_iff_bfiSat_of_bounded`
     (exact equivalence with `BFISat` on every bounded formula via `UnitLike` types).
3. **Section 3 — `BFI` Proof System (`BFIProof`), `max*` Witness Merging, & Soundness (`bfi_soundness`):**
   - Formalizes `BFIProof Γ Δ φ` covering propositional/predicate logic, bounded quantifiers,
     `PV^ω` conversions, `BFIArithAx`, classical `dneBounded`, bounded collection (`bCollection`,
     specializing to `BΣ^b_1`), bounded Markov's principle (`mpBounded`, `mpBoundedIntensional`),
     bounded independence of premise (`ipBounded`), bounded choice (`acBoundedNat`,
     `acBoundedHigher`), and bounded `PIND` (`pindBounded`).
   - Constructs an explicit self-majorizing `PV^ω` realizer `extractBFI π : BFIRealizer Γ Δ φ`
     using `maxTerm` for contraction, disjunction elimination, and modus ponens (without assuming
     decidability of arbitrary atomic/bounded formulas) and proves `bfi_soundness`.
4. **Section 4 — Derivable Principles & Gödel–Gentzen Classical Predicate Embedding:**
   - Proves `bfi_contraction_no_decidability`, `bfi_bSigma1_collection`, `bfi_mp_bounded`,
     `bfi_mp_bounded_intensional`, `bfi_ac_bounded_sound`, and embeds full classical higher-type
     predicate logic (`ClassicalBFIProof`, with unrestricted `DNE`) via the Gödel–Gentzen
     negative translation `negTrans` (`classical_bfi_soundness`).
-/

namespace PNP.FerreiraOlivaBoundedDialectica

open PNP.CookUrquhartPVOmega
open PNP.StrongMajorizabilityPVOmega
open PNP.PV1BoundedArithmetic

/-! ## Section 0: Context-Management, Casts, & Substitution Helpers -/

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

/-- Map a `MemIdx y (xs.map g)` back to its preimage element `x` and membership witness. -/
def memIdxOfMap {α β : Type} (g : α → β) :
    ∀ {y : β} {xs : List α}, MemIdx y (xs.map g) → Σ' x : α, PProd (g x = y) (MemIdx x xs)
  | _, [], h => nomatch h
  | _, x :: _, .here => ⟨x, ⟨rfl, .here⟩⟩
  | _, _ :: _, .there h =>
      let ⟨x, ⟨hgx, hm⟩⟩ := memIdxOfMap g h
      ⟨x, ⟨hgx, .there hm⟩⟩

/-- Any membership index into `xs.map g` arises from a unique preimage membership index into `xs`. -/
theorem memIdx_map_inv {α β : Type} (g : α → β) :
    ∀ {xs : List α} {y : β} (hm : MemIdx y (xs.map g)),
      ∃ (x : α) (h : MemIdx x xs) (heq : g x = y), hm = heq ▸ h.map g
  | [], _, hm => nomatch hm
  | x :: _, _, .here => ⟨x, .here, rfl, rfl⟩
  | _ :: _, _, .there hm' =>
      let ⟨x, h, heq, hhm⟩ := memIdx_map_inv g hm'
      ⟨x, .there h, heq, by subst heq; subst hhm; rfl⟩

/-- Transport a `Denote σ` value along a type equality `σ = τ`. -/
def castDenote {σ τ : SimpleType} (h : σ = τ) (x : Denote σ) : Denote τ :=
  h ▸ x

/-- Transport a `TyEnv Γ₁` along a context equality `Γ₁ = Γ₂`. -/
def castEnv {Γ₁ Γ₂ : TyCtx} (h : Γ₁ = Γ₂) (ρ : TyEnv Γ₁) : TyEnv Γ₂ :=
  h ▸ ρ

/-- Round-trip transport `castDenote h (castDenote h.symm x) = x`. -/
theorem castDenote_symm_cancel {σ τ : SimpleType} (h : σ = τ) (x : Denote τ) :
    castDenote h (castDenote h.symm x) = x := by
  cases h; rfl

/-- Canceling the intermediate equality in `castDenote h₂ (castDenote (h₁.trans h₂.symm) x)`. -/
theorem castDenote_trans_cancel_right {α β γ : SimpleType}
    (h₁ : α = γ) (h₂ : β = γ) (x : Denote α) :
    castDenote h₂ (castDenote (h₁.trans h₂.symm) x) = castDenote h₁ x := by
  cases h₁; cases h₂; rfl

/-- Round-trip cancellation of symmetric transitive `castDenote` transports. -/
theorem castDenote_trans_symm_cancel {α β γ : SimpleType}
    (h₁ : α = γ) (h₂ : β = γ) (x : Denote β) :
    castDenote (h₁.trans h₂.symm) (castDenote (h₂.trans h₁.symm) x) = x := by
  cases h₁; cases h₂; rfl

/-- Transporting a pair along a second-component type equality acts only on the second component. -/
theorem castDenote_prod_snd {σ τ₁ τ₂ : SimpleType} (h : τ₁ = τ₂) (p : Denote (.prod σ τ₁)) :
    castDenote (congrArg (SimpleType.prod σ) h) p = (p.1, castDenote h p.2) := by
  cases h; rfl

/-- `StrongMaj` is preserved by `castDenote`. -/
theorem strongMaj_castDenote {σ τ : SimpleType} (h : σ = τ) {x y : Denote σ}
    (hxy : StrongMaj σ x y) : StrongMaj τ (castDenote h x) (castDenote h y) := by
  cases h; exact hxy

/-- `StrongMaj` equivalence along heterogeneously equal values of equal simple types. -/
theorem strongMaj_heq_iff {σ₁ σ₂ : SimpleType} (hσ : σ₁ = σ₂)
    {x₁ y₁ : Denote σ₁} {x₂ y₂ : Denote σ₂} (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    StrongMaj σ₁ x₁ y₁ ↔ StrongMaj σ₂ x₂ y₂ := by
  cases hσ; cases hx; cases hy; exact Iff.rfl

/-- `castDenote h x` is heterogeneously equal to `x`. -/
theorem heq_castDenote {σ τ : SimpleType} (h : σ = τ) (x : Denote σ) :
    HEq (castDenote h x) x := by
  cases h; exact HEq.rfl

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

/-- Universal quantification equivalence across equal simple types via `HEq`. -/
theorem forall_denote_heq {σ₁ σ₂ : SimpleType} (hσ : σ₁ = σ₂)
    {P₁ : Denote σ₁ → Prop} {P₂ : Denote σ₂ → Prop}
    (hP : ∀ (x₁ : Denote σ₁) (x₂ : Denote σ₂), HEq x₁ x₂ → (P₁ x₁ ↔ P₂ x₂)) :
    (∀ x₁ : Denote σ₁, P₁ x₁) ↔ (∀ x₂ : Denote σ₂, P₂ x₂) := by
  cases hσ
  exact forall_congr' fun x => hP x x HEq.rfl

/-- Evaluating `defaultTerm σ` always yields `defaultVal σ`. -/
@[simp] theorem evalPVOmega_defaultTerm {Γ : TyCtx} (ρ : TyEnv Γ) :
    ∀ σ : SimpleType, evalPVOmega ρ (defaultTerm σ) = defaultVal σ
  | .unit => rfl
  | .nat => rfl
  | .prod σ τ => Prod.ext (evalPVOmega_defaultTerm ρ σ) (evalPVOmega_defaultTerm ρ τ)
  | .arrow _ τ => funext fun a => evalPVOmega_defaultTerm (.cons a ρ) τ

/-- Evaluating a type-cast `PV^ω` term equals `castDenote h (evalPVOmega ρ t)`. -/
theorem evalPVOmega_castTy_eq {Γ : TyCtx} {σ τ : SimpleType} (h : σ = τ)
    (ρ : TyEnv Γ) (t : PVOmegaTerm Γ σ) :
    evalPVOmega ρ (t.castTy h) = castDenote h (evalPVOmega ρ t) := by
  cases h; rfl

/-- Evaluating a context-cast `PV^ω` term in the transported environment recovers `evalPVOmega`. -/
theorem evalPVOmega_castCtx_direct {Γ₁ Γ₂ : TyCtx} {σ : SimpleType} (h : Γ₁ = Γ₂)
    (ρ : TyEnv Γ₁) (t : PVOmegaTerm Γ₁ σ) :
    evalPVOmega (castEnv h ρ) (t.castCtx h) = evalPVOmega ρ t := by
  cases h; rfl

/-- Monotonicity of a `PV^ω` term is preserved by type casts. -/
theorem isMonotoneTerm_castTy {Γ : TyCtx} {σ τ : SimpleType} (h : σ = τ)
    {t : PVOmegaTerm Γ σ} (ht : IsMonotoneTerm t) : IsMonotoneTerm (t.castTy h) := by
  cases h; exact ht

/-- Monotonicity of a `PV^ω` term is preserved by context casts. -/
theorem isMonotoneTerm_castCtx {Γ₁ Γ₂ : TyCtx} {σ : SimpleType} (h : Γ₁ = Γ₂)
    {t : PVOmegaTerm Γ₁ σ} (ht : IsMonotoneTerm t) : IsMonotoneTerm (t.castCtx h) := by
  cases h; exact ht

/-- `EnvStrongMaj` is preserved by `castEnv`. -/
theorem envStrongMaj_castEnv {Γ₁ Γ₂ : TyCtx} (h : Γ₁ = Γ₂) {ρ₁ ρ₂ : TyEnv Γ₁}
    (hρ : EnvStrongMaj ρ₁ ρ₂) : EnvStrongMaj (castEnv h ρ₁) (castEnv h ρ₂) := by
  cases h; exact hρ

/-- Casting a `castEnv`-transported prefix environment appended to `ρ` recovers `ws.append ρ`. -/
theorem castEnv_append_castEnv {L₁ L₂ Γ : TyCtx} (h : L₁ = L₂) (ws : TyEnv L₂) (ρ : TyEnv Γ) :
    castEnv (congrArg (· ++ Γ) h) ((castEnv h.symm ws).append ρ) = ws.append ρ := by
  cases h; rfl

/-- Evaluating a context-cast term after transporting a prefix `ws` equals evaluating directly. -/
theorem evalPVOmega_castCtx_prefix {L₁ L₂ Γ : TyCtx} {σ : SimpleType}
    (hL : L₁ = L₂) (hctx : L₁ ++ Γ = L₂ ++ Γ)
    (ws : TyEnv L₂) (ρ : TyEnv Γ) (t : PVOmegaTerm (L₁ ++ Γ) σ) :
    evalPVOmega (ws.append ρ) (t.castCtx hctx) =
      evalPVOmega ((castEnv hL.symm ws).append ρ) t := by
  cases hL; rfl

/-- Evaluating a context-cast term with one extra head entry after transporting prefix `ws`. -/
theorem evalPVOmega_castCtx_cons_prefix {L₁ L₂ Γ : TyCtx} {α σ : SimpleType}
    (hL : L₁ = L₂) (hctx : α :: (L₁ ++ Γ) = α :: (L₂ ++ Γ))
    (a : Denote α) (ws : TyEnv L₂) (ρ : TyEnv Γ) (t : PVOmegaTerm (α :: (L₁ ++ Γ)) σ) :
    evalPVOmega (.cons a (ws.append ρ)) (t.castCtx hctx) =
      evalPVOmega (.cons a ((castEnv hL.symm ws).append ρ)) t := by
  cases hL; rfl

/-- Evaluating a context-cast term with two extra head entries after transporting prefix `ws`. -/
theorem evalPVOmega_castCtx_cons2_prefix {L₁ L₂ Γ : TyCtx} {α₁ α₂ β₁ β₂ σ : SimpleType}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hL : L₁ = L₂)
    (hctx : α₁ :: β₁ :: (L₁ ++ Γ) = α₂ :: β₂ :: (L₂ ++ Γ))
    (a : Denote α₂) (b : Denote β₂) (ws : TyEnv L₂) (ρ : TyEnv Γ)
    (t : PVOmegaTerm (α₁ :: β₁ :: (L₁ ++ Γ)) σ) :
    evalPVOmega (.cons a (.cons b (ws.append ρ))) (t.castCtx hctx) =
      evalPVOmega (.cons (castDenote hα.symm a)
        ((TyEnv.cons (castDenote hβ.symm b) (castEnv hL.symm ws)).append ρ)) t := by
  cases hα; cases hβ; cases hL; rfl

/-- Evaluating a context-cast term with three extra head entries after transporting prefix `ws`. -/
theorem evalPVOmega_castCtx_cons3_prefix {L₁ L₂ Γ : TyCtx} {α₁ α₂ β γ σ : SimpleType}
    (hα : α₁ = α₂) (hL : L₁ = L₂)
    (hctx : α₁ :: β :: γ :: (L₁ ++ Γ) = α₂ :: β :: γ :: (L₂ ++ Γ))
    (a : Denote α₂) (b : Denote β) (c : Denote γ) (ws : TyEnv L₂) (ρ : TyEnv Γ)
    (t : PVOmegaTerm (α₁ :: β :: γ :: (L₁ ++ Γ)) σ) :
    evalPVOmega (.cons a (.cons b (.cons c (ws.append ρ)))) (t.castCtx hctx) =
      evalPVOmega (.cons (castDenote hα.symm a)
        ((TyEnv.cons b (.cons c (castEnv hL.symm ws))).append ρ)) t := by
  cases hα; cases hL; rfl

/-- Substitution replacing the head variable `0` of `α :: Γ` by `s : PVOmegaTerm (β :: Γ) α`. -/
def substHead {Γ : TyCtx} {α β : SimpleType} (s : PVOmegaTerm (β :: Γ) α) :
    TySubst (α :: Γ) (β :: Γ)
  | _, .vz => s
  | _, .vs u => .var (.vs u)

/-- Evaluating `substHead s` in `.cons y ρ` replaces `y` by `evalPVOmega (.cons y ρ) s`. -/
theorem evalSubst_substHead {Γ : TyCtx} {α β : SimpleType}
    (y : Denote β) (ρ : TyEnv Γ) (s : PVOmegaTerm (β :: Γ) α) :
    evalSubst (substHead s) (.cons y ρ) = .cons (evalPVOmega (.cons y ρ) s) ρ :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs _ => rw [lookup_evalSubst]; rfl

/-- `substHead s` maps every variable to a monotone term whenever `s` is monotone. -/
theorem isMonotoneTerm_substHead {Γ : TyCtx} {α β : SimpleType} {s : PVOmegaTerm (β :: Γ) α}
    (hs : IsMonotoneTerm s) : ∀ {σ} (v : TyVar (α :: Γ) σ), IsMonotoneTerm (substHead s v)
  | _, .vz => hs
  | _, .vs u => isMonotoneTerm_var (.vs u)

/-- Substitution replacing variable `1` (behind head `β`) by `s : PVOmegaTerm (β :: Γ) α`. -/
def substSecond {Γ : TyCtx} {β α : SimpleType} (s : PVOmegaTerm (β :: Γ) α) :
    TySubst (β :: α :: Γ) (β :: Γ)
  | _, .vz => .var .vz
  | _, .vs .vz => s
  | _, .vs (.vs v) => .var (.vs v)

/-- Evaluating `substSecond s` in `.cons y ρ` inserts `evalPVOmega (.cons y ρ) s` at position `1`. -/
theorem evalSubst_substSecond {Γ : TyCtx} {β α : SimpleType}
    (y : Denote β) (ρ : TyEnv Γ) (s : PVOmegaTerm (β :: Γ) α) :
    evalSubst (substSecond s) (.cons y ρ) = .cons y (.cons (evalPVOmega (.cons y ρ) s) ρ) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- `substSecond s` maps every variable to a monotone term whenever `s` is monotone. -/
theorem isMonotoneTerm_substSecond {Γ : TyCtx} {β α : SimpleType} {s : PVOmegaTerm (β :: Γ) α}
    (hs : IsMonotoneTerm s) : ∀ {σ} (v : TyVar (β :: α :: Γ) σ), IsMonotoneTerm (substSecond s v)
  | _, .vz => isMonotoneTerm_var .vz
  | _, .vs .vz => hs
  | _, .vs (.vs u) => isMonotoneTerm_var (.vs u)

/-- Substitution replacing the top two variables `α, β` by `s₁, s₂` over `γ :: Γ`. -/
def substHead2 {Γ : TyCtx} {α β γ : SimpleType}
    (s₁ : PVOmegaTerm (γ :: Γ) α) (s₂ : PVOmegaTerm (γ :: Γ) β) :
    TySubst (α :: β :: Γ) (γ :: Γ)
  | _, .vz => s₁
  | _, .vs .vz => s₂
  | _, .vs (.vs u) => .var (.vs u)

/-- Evaluating `substHead2 s₁ s₂` in `.cons y ρ` replaces `y` by the two evaluated terms. -/
theorem evalSubst_substHead2 {Γ : TyCtx} {α β γ : SimpleType}
    (y : Denote γ) (ρ : TyEnv Γ) (s₁ : PVOmegaTerm (γ :: Γ) α) (s₂ : PVOmegaTerm (γ :: Γ) β) :
    evalSubst (substHead2 s₁ s₂) (.cons y ρ) =
      .cons (evalPVOmega (.cons y ρ) s₁) (.cons (evalPVOmega (.cons y ρ) s₂) ρ) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- `substHead2 s₁ s₂` preserves monotonicity. -/
theorem isMonotoneTerm_substHead2 {Γ : TyCtx} {α β γ : SimpleType}
    {s₁ : PVOmegaTerm (γ :: Γ) α} {s₂ : PVOmegaTerm (γ :: Γ) β}
    (h₁ : IsMonotoneTerm s₁) (h₂ : IsMonotoneTerm s₂) :
    ∀ {σ} (v : TyVar (α :: β :: Γ) σ), IsMonotoneTerm (substHead2 s₁ s₂ v)
  | _, .vz => h₁
  | _, .vs .vz => h₂
  | _, .vs (.vs u) => isMonotoneTerm_var (.vs u)

/-- Substitution replacing three top variables `α, β, γ` by `s₁, s₂, s₃` over `δ :: Γ`. -/
def substHead3 {Γ : TyCtx} {α β γ δ : SimpleType}
    (s₁ : PVOmegaTerm (δ :: Γ) α) (s₂ : PVOmegaTerm (δ :: Γ) β) (s₃ : PVOmegaTerm (δ :: Γ) γ) :
    TySubst (α :: β :: γ :: Γ) (δ :: Γ)
  | _, .vz => s₁
  | _, .vs .vz => s₂
  | _, .vs (.vs .vz) => s₃
  | _, .vs (.vs (.vs u)) => .var (.vs u)

/-- Evaluating `substHead3` in `.cons y ρ`. -/
theorem evalSubst_substHead3 {Γ : TyCtx} {α β γ δ : SimpleType}
    (y : Denote δ) (ρ : TyEnv Γ)
    (s₁ : PVOmegaTerm (δ :: Γ) α) (s₂ : PVOmegaTerm (δ :: Γ) β) (s₃ : PVOmegaTerm (δ :: Γ) γ) :
    evalSubst (substHead3 s₁ s₂ s₃) (.cons y ρ) =
      .cons (evalPVOmega (.cons y ρ) s₁)
        (.cons (evalPVOmega (.cons y ρ) s₂) (.cons (evalPVOmega (.cons y ρ) s₃) ρ)) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with
      | vz => rfl
      | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- `substHead3` preserves monotonicity. -/
theorem isMonotoneTerm_substHead3 {Γ : TyCtx} {α β γ δ : SimpleType}
    {s₁ : PVOmegaTerm (δ :: Γ) α} {s₂ : PVOmegaTerm (δ :: Γ) β} {s₃ : PVOmegaTerm (δ :: Γ) γ}
    (h₁ : IsMonotoneTerm s₁) (h₂ : IsMonotoneTerm s₂) (h₃ : IsMonotoneTerm s₃) :
    ∀ {σ} (v : TyVar (α :: β :: γ :: Γ) σ), IsMonotoneTerm (substHead3 s₁ s₂ s₃ v)
  | _, .vz => h₁
  | _, .vs .vz => h₂
  | _, .vs (.vs .vz) => h₃
  | _, .vs (.vs (.vs u)) => isMonotoneTerm_var (.vs u)

/-- Substitution replacing four top variables `α, β, γ, δ` by `s₁, s₂, s₃, s₄` over `ε :: Γ`. -/
def substHead4 {Γ : TyCtx} {α β γ δ ε : SimpleType}
    (s₁ : PVOmegaTerm (ε :: Γ) α) (s₂ : PVOmegaTerm (ε :: Γ) β)
    (s₃ : PVOmegaTerm (ε :: Γ) γ) (s₄ : PVOmegaTerm (ε :: Γ) δ) :
    TySubst (α :: β :: γ :: δ :: Γ) (ε :: Γ)
  | _, .vz => s₁
  | _, .vs .vz => s₂
  | _, .vs (.vs .vz) => s₃
  | _, .vs (.vs (.vs .vz)) => s₄
  | _, .vs (.vs (.vs (.vs u))) => .var (.vs u)

/-- Evaluating `substHead4` in `.cons y ρ`. -/
theorem evalSubst_substHead4 {Γ : TyCtx} {α β γ δ ε : SimpleType}
    (y : Denote ε) (ρ : TyEnv Γ)
    (s₁ : PVOmegaTerm (ε :: Γ) α) (s₂ : PVOmegaTerm (ε :: Γ) β)
    (s₃ : PVOmegaTerm (ε :: Γ) γ) (s₄ : PVOmegaTerm (ε :: Γ) δ) :
    evalSubst (substHead4 s₁ s₂ s₃ s₄) (.cons y ρ) =
      .cons (evalPVOmega (.cons y ρ) s₁)
        (.cons (evalPVOmega (.cons y ρ) s₂)
          (.cons (evalPVOmega (.cons y ρ) s₃) (.cons (evalPVOmega (.cons y ρ) s₄) ρ))) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with
      | vz => rfl
      | vs v => cases v with
        | vz => rfl
        | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- `substHead4` preserves monotonicity. -/
theorem isMonotoneTerm_substHead4 {Γ : TyCtx} {α β γ δ ε : SimpleType}
    {s₁ : PVOmegaTerm (ε :: Γ) α} {s₂ : PVOmegaTerm (ε :: Γ) β}
    {s₃ : PVOmegaTerm (ε :: Γ) γ} {s₄ : PVOmegaTerm (ε :: Γ) δ}
    (h₁ : IsMonotoneTerm s₁) (h₂ : IsMonotoneTerm s₂)
    (h₃ : IsMonotoneTerm s₃) (h₄ : IsMonotoneTerm s₄) :
    ∀ {σ} (v : TyVar (α :: β :: γ :: δ :: Γ) σ), IsMonotoneTerm (substHead4 s₁ s₂ s₃ s₄ v)
  | _, .vz => h₁
  | _, .vs .vz => h₂
  | _, .vs (.vs .vz) => h₃
  | _, .vs (.vs (.vs .vz)) => h₄
  | _, .vs (.vs (.vs (.vs u))) => isMonotoneTerm_var (.vs u)

/-- Three-variable substitution replacing variables `0, 1, 2` by `s₀, s₁, s₂` in `Γ`. -/
def substThree {Γ : TyCtx} {α β γ : SimpleType}
    (s₀ : PVOmegaTerm Γ α) (s₁ : PVOmegaTerm Γ β) (s₂ : PVOmegaTerm Γ γ) :
    TySubst (α :: β :: γ :: Γ) Γ
  | _, .vz => s₀
  | _, .vs .vz => s₁
  | _, .vs (.vs .vz) => s₂
  | _, .vs (.vs (.vs u)) => .var u

/-- Evaluating `substThree s₀ s₁ s₂` in `ρ`. -/
theorem evalSubst_substThree {Γ : TyCtx} {α β γ : SimpleType}
    (ρ : TyEnv Γ) (s₀ : PVOmegaTerm Γ α) (s₁ : PVOmegaTerm Γ β) (s₂ : PVOmegaTerm Γ γ) :
    evalSubst (substThree s₀ s₁ s₂) ρ =
      .cons (evalPVOmega ρ s₀) (.cons (evalPVOmega ρ s₁) (.cons (evalPVOmega ρ s₂) ρ)) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with
      | vz => rfl
      | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

/-- `substThree` preserves monotonicity. -/
theorem isMonotoneTerm_substThree {Γ : TyCtx} {α β γ : SimpleType}
    {s₀ : PVOmegaTerm Γ α} {s₁ : PVOmegaTerm Γ β} {s₂ : PVOmegaTerm Γ γ}
    (h₀ : IsMonotoneTerm s₀) (h₁ : IsMonotoneTerm s₁) (h₂ : IsMonotoneTerm s₂) :
    ∀ {σ} (v : TyVar (α :: β :: γ :: Γ) σ), IsMonotoneTerm (substThree s₀ s₁ s₂ v)
  | _, .vz => h₀
  | _, .vs .vz => h₁
  | _, .vs (.vs .vz) => h₂
  | _, .vs (.vs (.vs u)) => isMonotoneTerm_var u

/-! ## Section 1: Bounded-Quantifier Formula Language `BFIForm` & Standard Semantics -/

/-- Higher-type formula language of Ferreira–Oliva's Bounded Functional Interpretation (`BFI`),
extending `PV^ω` arithmetic with primitive higher-type majorization atoms `s ≤*_σ t` (`maj`)
and intensional bounded quantifiers `∃ x ≤*_σ bd, φ` (`bex`) and `∀ x ≤*_σ bd, φ` (`ball`). -/
inductive BFIForm : TyCtx → Type
  | eq {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : BFIForm Γ
  | maj {Γ : TyCtx} (σ : SimpleType) (s t : PVOmegaTerm Γ σ) : BFIForm Γ
  | bot {Γ : TyCtx} : BFIForm Γ
  | and {Γ : TyCtx} (φ ψ : BFIForm Γ) : BFIForm Γ
  | or {Γ : TyCtx} (φ ψ : BFIForm Γ) : BFIForm Γ
  | impl {Γ : TyCtx} (φ ψ : BFIForm Γ) : BFIForm Γ
  | bex {Γ : TyCtx} (σ : SimpleType) (bd : PVOmegaTerm Γ σ) (φ : BFIForm (σ :: Γ)) : BFIForm Γ
  | ball {Γ : TyCtx} (σ : SimpleType) (bd : PVOmegaTerm Γ σ) (φ : BFIForm (σ :: Γ)) : BFIForm Γ
  | ex {Γ : TyCtx} (σ : SimpleType) (φ : BFIForm (σ :: Γ)) : BFIForm Γ
  | all {Γ : TyCtx} (σ : SimpleType) (φ : BFIForm (σ :: Γ)) : BFIForm Γ

/-- Intuitionistic negation `¬φ := φ → ⊥` in `BFIForm`. -/
def BFIForm.neg {Γ : TyCtx} (φ : BFIForm Γ) : BFIForm Γ := .impl φ .bot

/-- Canonical truth `⊤ := (0 = 0)` in `BFIForm`. -/
def BFIForm.top {Γ : TyCtx} : BFIForm Γ := .eq zeroT zeroT

/-- Base-type inequality `s ≤ t` in `BFIForm`, represented via `.maj .nat s t`. -/
def BFIForm.le {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : BFIForm Γ := .maj .nat s t

/-- Predicate recognizing bounded formulas (containing no unbounded `ex` or `all` quantifiers). -/
def IsBounded : ∀ {Γ : TyCtx}, BFIForm Γ → Bool
  | _, .eq _ _ => true
  | _, .maj _ _ _ => true
  | _, .bot => true
  | _, .and φ ψ => IsBounded φ && IsBounded ψ
  | _, .or φ ψ => IsBounded φ && IsBounded ψ
  | _, .impl φ ψ => IsBounded φ && IsBounded ψ
  | _, .bex _ _ φ => IsBounded φ
  | _, .ball _ _ φ => IsBounded φ
  | _, .ex _ _ => false
  | _, .all _ _ => false

/-- Faithful embedding of Cook–Urquhart `IPVForm` into `BFIForm`. -/
def embedIPVForm : ∀ {Γ : TyCtx}, IPVForm Γ → BFIForm Γ
  | _, .eq s t => .eq s t
  | _, .bot => .bot
  | _, .and φ ψ => .and (embedIPVForm φ) (embedIPVForm ψ)
  | _, .or φ ψ => .or (embedIPVForm φ) (embedIPVForm ψ)
  | _, .impl φ ψ => .impl (embedIPVForm φ) (embedIPVForm ψ)
  | _, .ex σ φ => .ex σ (embedIPVForm φ)
  | _, .all σ φ => .all σ (embedIPVForm φ)

/-- Rename free variables in a `BFIForm` along `r : TyRen Γ Δ`. -/
def BFIForm.rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) : BFIForm Γ → BFIForm Δ
  | .eq s t => .eq (s.rename r) (t.rename r)
  | .maj σ s t => .maj σ (s.rename r) (t.rename r)
  | .bot => .bot
  | .and φ ψ => .and (φ.rename r) (ψ.rename r)
  | .or φ ψ => .or (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .bex σ bd φ => .bex σ (bd.rename r) (φ.rename (TyRen.lift r))
  | .ball σ bd φ => .ball σ (bd.rename r) (φ.rename (TyRen.lift r))
  | .ex σ φ => .ex σ (φ.rename (TyRen.lift r))
  | .all σ φ => .all σ (φ.rename (TyRen.lift r))

/-- Weaken a `BFIForm` by prepending one unused variable of type `τ`. -/
def BFIForm.weaken {Γ : TyCtx} {τ : SimpleType} (φ : BFIForm Γ) : BFIForm (τ :: Γ) :=
  φ.rename TyRen.wk

/-- Apply a simultaneous typed substitution `θ : TySubst Γ Δ` to a `BFIForm`. -/
def BFIForm.subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) : BFIForm Γ → BFIForm Δ
  | .eq s t => .eq (s.subst θ) (t.subst θ)
  | .maj σ s t => .maj σ (s.subst θ) (t.subst θ)
  | .bot => .bot
  | .and φ ψ => .and (φ.subst θ) (ψ.subst θ)
  | .or φ ψ => .or (φ.subst θ) (ψ.subst θ)
  | .impl φ ψ => .impl (φ.subst θ) (ψ.subst θ)
  | .bex σ bd φ => .bex σ (bd.subst θ) (φ.subst (TySubst.lift θ))
  | .ball σ bd φ => .ball σ (bd.subst θ) (φ.subst (TySubst.lift θ))
  | .ex σ φ => .ex σ (φ.subst (TySubst.lift θ))
  | .all σ φ => .all σ (φ.subst (TySubst.lift θ))

/-- Single-variable substitution `φ[0 := s]` on a `BFIForm`. -/
def BFIForm.substOne {Γ : TyCtx} {α : SimpleType}
    (φ : BFIForm (α :: Γ)) (s : PVOmegaTerm Γ α) : BFIForm Γ :=
  φ.subst (TySubst.one s)

/-- `IsBounded` is invariant under renaming. -/
theorem isBounded_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : BFIForm Γ, IsBounded (φ.rename r) = IsBounded φ
  | .eq _ _ | .maj _ _ _ | .bot | .ex _ _ | .all _ _ => rfl
  | .and φ ψ => congrArg₂ Bool.and (isBounded_rename r φ) (isBounded_rename r ψ)
  | .or φ ψ => congrArg₂ Bool.and (isBounded_rename r φ) (isBounded_rename r ψ)
  | .impl φ ψ => congrArg₂ Bool.and (isBounded_rename r φ) (isBounded_rename r ψ)
  | .bex _ _ φ => isBounded_rename (TyRen.lift r) φ
  | .ball _ _ φ => isBounded_rename (TyRen.lift r) φ

/-- `IsBounded` is invariant under simultaneous substitution. -/
theorem isBounded_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ φ : BFIForm Γ, IsBounded (φ.subst θ) = IsBounded φ
  | .eq _ _ | .maj _ _ _ | .bot | .ex _ _ | .all _ _ => rfl
  | .and φ ψ => congrArg₂ Bool.and (isBounded_subst θ φ) (isBounded_subst θ ψ)
  | .or φ ψ => congrArg₂ Bool.and (isBounded_subst θ φ) (isBounded_subst θ ψ)
  | .impl φ ψ => congrArg₂ Bool.and (isBounded_subst θ φ) (isBounded_subst θ ψ)
  | .bex _ _ φ => isBounded_subst (TySubst.lift θ) φ
  | .ball _ _ φ => isBounded_subst (TySubst.lift θ) φ

/-- Standard-model satisfaction `BFISat ρ φ` of a `BFIForm` in `TyEnv Γ`. -/
def BFISat : ∀ {Γ : TyCtx}, TyEnv Γ → BFIForm Γ → Prop
  | _, ρ, .eq s t => evalPVOmega ρ s = evalPVOmega ρ t
  | _, ρ, .maj σ s t => StrongMaj σ (evalPVOmega ρ s) (evalPVOmega ρ t)
  | _, _, .bot => False
  | _, ρ, .and φ ψ => BFISat ρ φ ∧ BFISat ρ ψ
  | _, ρ, .or φ ψ => BFISat ρ φ ∨ BFISat ρ ψ
  | _, ρ, .impl φ ψ => BFISat ρ φ → BFISat ρ ψ
  | _, ρ, .bex σ bd φ => ∃ x : Denote σ, StrongMaj σ x (evalPVOmega ρ bd) ∧ BFISat (.cons x ρ) φ
  | _, ρ, .ball σ bd φ => ∀ x : Denote σ, StrongMaj σ x (evalPVOmega ρ bd) → BFISat (.cons x ρ) φ
  | _, ρ, .ex σ φ => ∃ x : Denote σ, BFISat (.cons x ρ) φ
  | _, ρ, .all σ φ => ∀ x : Denote σ, BFISat (.cons x ρ) φ

/-- Embedding `IPVForm` into `BFIForm` preserves standard-model satisfaction identically. -/
theorem bfiSat_embedIPVForm {Γ : TyCtx} (ρ : TyEnv Γ) :
    ∀ φ : IPVForm Γ, BFISat ρ (embedIPVForm φ) ↔ Sat ρ φ
  | .eq _ _ => Iff.rfl
  | .bot => Iff.rfl
  | .and φ ψ => and_congr (bfiSat_embedIPVForm ρ φ) (bfiSat_embedIPVForm ρ ψ)
  | .or φ ψ => or_congr (bfiSat_embedIPVForm ρ φ) (bfiSat_embedIPVForm ρ ψ)
  | .impl φ ψ => imp_congr (bfiSat_embedIPVForm ρ φ) (bfiSat_embedIPVForm ρ ψ)
  | .ex _ φ => exists_congr fun x => bfiSat_embedIPVForm (.cons x ρ) φ
  | .all _ φ => forall_congr' fun x => bfiSat_embedIPVForm (.cons x ρ) φ

/-- Satisfaction of a renamed `BFIForm` equals satisfaction in the pulled-back environment. -/
theorem bfiSat_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ φ : BFIForm Γ, BFISat ρ (φ.rename r) ↔ BFISat (ρ.pullback r) φ
  | .eq _ _ => by simp only [BFIForm.rename, BFISat, evalPVOmega_rename]
  | .maj _ _ _ => by simp only [BFIForm.rename, BFISat, evalPVOmega_rename]
  | .bot => Iff.rfl
  | .and φ ψ => and_congr (bfiSat_rename r ρ φ) (bfiSat_rename r ρ ψ)
  | .or φ ψ => or_congr (bfiSat_rename r ρ φ) (bfiSat_rename r ρ ψ)
  | .impl φ ψ => imp_congr (bfiSat_rename r ρ φ) (bfiSat_rename r ρ ψ)
  | .bex _ _ φ => exists_congr fun x => by
      simp only [evalPVOmega_rename]
      exact and_congr Iff.rfl
        (by simpa only [pullback_lift] using bfiSat_rename (TyRen.lift r) (.cons x ρ) φ)
  | .ball _ _ φ => forall_congr' fun x => by
      simp only [evalPVOmega_rename]
      exact imp_congr Iff.rfl
        (by simpa only [pullback_lift] using bfiSat_rename (TyRen.lift r) (.cons x ρ) φ)
  | .ex _ φ => exists_congr fun x => by
      simpa only [pullback_lift] using bfiSat_rename (TyRen.lift r) (.cons x ρ) φ
  | .all _ φ => forall_congr' fun x => by
      simpa only [pullback_lift] using bfiSat_rename (TyRen.lift r) (.cons x ρ) φ

/-- Satisfaction of a weakened `BFIForm` ignores the head environment entry. -/
@[simp] theorem bfiSat_weaken {Γ : TyCtx} {τ : SimpleType}
    (x : Denote τ) (ρ : TyEnv Γ) (φ : BFIForm Γ) :
    BFISat (.cons x ρ) φ.weaken ↔ BFISat ρ φ := by
  rw [BFIForm.weaken, bfiSat_rename, pullback_wk]

/-- Satisfaction of a substituted `BFIForm` equals satisfaction in `evalSubst θ ρ`. -/
theorem bfiSat_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ φ : BFIForm Γ, BFISat ρ (φ.subst θ) ↔ BFISat (evalSubst θ ρ) φ
  | .eq _ _ => by simp only [BFIForm.subst, BFISat, evalPVOmega_subst]
  | .maj _ _ _ => by simp only [BFIForm.subst, BFISat, evalPVOmega_subst]
  | .bot => Iff.rfl
  | .and φ ψ => and_congr (bfiSat_subst θ ρ φ) (bfiSat_subst θ ρ ψ)
  | .or φ ψ => or_congr (bfiSat_subst θ ρ φ) (bfiSat_subst θ ρ ψ)
  | .impl φ ψ => imp_congr (bfiSat_subst θ ρ φ) (bfiSat_subst θ ρ ψ)
  | .bex _ _ φ => exists_congr fun x => by
      simp only [evalPVOmega_subst]
      exact and_congr Iff.rfl
        (by simpa only [evalSubst_lift] using bfiSat_subst (TySubst.lift θ) (.cons x ρ) φ)
  | .ball _ _ φ => forall_congr' fun x => by
      simp only [evalPVOmega_subst]
      exact imp_congr Iff.rfl
        (by simpa only [evalSubst_lift] using bfiSat_subst (TySubst.lift θ) (.cons x ρ) φ)
  | .ex _ φ => exists_congr fun x => by
      simpa only [evalSubst_lift] using bfiSat_subst (TySubst.lift θ) (.cons x ρ) φ
  | .all _ φ => forall_congr' fun x => by
      simpa only [evalSubst_lift] using bfiSat_subst (TySubst.lift θ) (.cons x ρ) φ

/-- Satisfaction of single-variable substitution `φ.substOne s`. -/
@[simp] theorem bfiSat_substOne {Γ : TyCtx} {α : SimpleType}
    (ρ : TyEnv Γ) (φ : BFIForm (α :: Γ)) (s : PVOmegaTerm Γ α) :
    BFISat ρ (φ.substOne s) ↔ BFISat (.cons (evalPVOmega ρ s) ρ) φ := by
  rw [BFIForm.substOne, bfiSat_subst, evalSubst_one]

/-- Satisfaction of `φ.subst (substHalf Γ)` evaluates the head variable at `x / 2`. -/
theorem bfiSat_substHalf {Γ : TyCtx} (x : Nat) (ρ : TyEnv Γ) (φ : BFIForm (.nat :: Γ)) :
    BFISat (.cons x ρ) (φ.subst (substHalf Γ)) ↔ BFISat (.cons (x / 2) ρ) φ := by
  rw [bfiSat_subst]
  have heq : evalSubst (substHalf Γ) (.cons x ρ) = .cons (x / 2) ρ := by
    apply TyEnv.ext; intro σ v
    cases v with
    | vz => rfl
    | vs _ => rw [lookup_evalSubst]; rfl
  rw [heq]

/-! ## Section 2: Ferreira–Oliva `BFI` Translation (`bfiPosType`, `bfiNegType`, `bfiMatrix`) -/

/-- Jointly defines the positive (witness bound) and negative (challenge bound) simple types
`(bfiPosType φ, bfiNegType φ)` for a `BFIForm`. -/
@[reducible] def bfiTypePair : ∀ {Γ : TyCtx}, BFIForm Γ → SimpleType × SimpleType
  | _, .eq _ _ => (.unit, .unit)
  | _, .maj _ _ _ => (.unit, .unit)
  | _, .bot => (.unit, .unit)
  | _, .and φ ψ =>
      (.prod (bfiTypePair φ).1 (bfiTypePair ψ).1, .prod (bfiTypePair φ).2 (bfiTypePair ψ).2)
  | _, .or φ ψ =>
      (.prod (bfiTypePair φ).1 (bfiTypePair ψ).1, .prod (bfiTypePair φ).2 (bfiTypePair ψ).2)
  | _, .impl φ ψ =>
      (.prod (.arrow (bfiTypePair φ).1 (bfiTypePair ψ).1)
             (.arrow (bfiTypePair φ).1 (.arrow (bfiTypePair ψ).2 (bfiTypePair φ).2)),
       .prod (bfiTypePair φ).1 (bfiTypePair ψ).2)
  | _, .bex _ _ φ => bfiTypePair φ
  | _, .ball _ _ φ => bfiTypePair φ
  | _, .ex σ φ => (.prod σ (bfiTypePair φ).1, (bfiTypePair φ).2)
  | _, .all σ φ => (.arrow σ (bfiTypePair φ).1, .prod σ (bfiTypePair φ).2)

/-- Simple type of positive (bounding witness) functionals `b` in `A^B := ∃ b ∀ c, A_B(b, c)`. -/
abbrev bfiPosType {Γ : TyCtx} (φ : BFIForm Γ) : SimpleType :=
  (bfiTypePair φ).1

/-- Simple type of negative (counterexample bound) functionals `c` in `A^B := ∃ b ∀ c, A_B(b, c)`. -/
abbrev bfiNegType {Γ : TyCtx} (φ : BFIForm Γ) : SimpleType :=
  (bfiTypePair φ).2

/-- Recognizes unit-like simple types (whose denotations are trivially related under `StrongMaj`). -/
def UnitLike : SimpleType → Bool
  | .unit => true
  | .nat => false
  | .prod σ τ => UnitLike σ && UnitLike τ
  | .arrow _ τ => UnitLike τ

/-- Every pair of elements in a `UnitLike` simple type satisfies `StrongMaj` unconditionally. -/
theorem strongMaj_of_unitLike : ∀ {σ : SimpleType}, UnitLike σ = true →
    ∀ x y : Denote σ, StrongMaj σ x y
  | .unit, _, _, _ => trivial
  | .nat, h, _, _ => by cases h
  | .prod σ τ, h, _, _ =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      ⟨strongMaj_of_unitLike (σ := σ) h1 _ _, strongMaj_of_unitLike (σ := τ) h2 _ _⟩
  | .arrow _ τ, h, _, _ => fun _ _ _ =>
      ⟨strongMaj_of_unitLike (σ := τ) h _ _, strongMaj_of_unitLike (σ := τ) h _ _⟩

/-- Every bounded formula has `UnitLike` positive and negative `BFI` types. -/
theorem unitLike_bfiTypes_of_bounded {Γ : TyCtx} {φ : BFIForm Γ} :
    IsBounded φ = true → UnitLike (bfiPosType φ) = true ∧ UnitLike (bfiNegType φ) = true := by
  induction φ with
  | eq _ _ => intro _; exact ⟨rfl, rfl⟩
  | maj _ _ _ => intro _; exact ⟨rfl, rfl⟩
  | bot => intro _; exact ⟨rfl, rfl⟩
  | and _ _ ih1 ih2 =>
      intro h
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have ⟨p1, n1⟩ := ih1 h1; have ⟨p2, n2⟩ := ih2 h2
      exact ⟨by simp [UnitLike, p1, p2], by simp [UnitLike, n1, n2]⟩
  | or _ _ ih1 ih2 =>
      intro h
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have ⟨p1, n1⟩ := ih1 h1; have ⟨p2, n2⟩ := ih2 h2
      exact ⟨by simp [UnitLike, p1, p2], by simp [UnitLike, n1, n2]⟩
  | impl _ _ ih1 ih2 =>
      intro h
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have ⟨p1, n1⟩ := ih1 h1; have ⟨p2, n2⟩ := ih2 h2
      exact ⟨by simp [UnitLike, p2, n1], by simp [UnitLike, p1, n2]⟩
  | bex _ _ _ ih => exact ih
  | ball _ _ _ ih => exact ih
  | ex _ _ _ => intro h; cases h
  | all _ _ _ => intro h; cases h

/-- `bfiPosType` and `bfiNegType` are invariant under variable renaming. -/
theorem bfiTypes_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : BFIForm Γ,
      bfiPosType (φ.rename r) = bfiPosType φ ∧ bfiNegType (φ.rename r) = bfiNegType φ
  | .eq _ _ | .maj _ _ _ | .bot => ⟨rfl, rfl⟩
  | .and φ ψ =>
      let ⟨p1, n1⟩ := bfiTypes_rename r φ; let ⟨p2, n2⟩ := bfiTypes_rename r ψ
      ⟨congrArg₂ SimpleType.prod p1 p2, congrArg₂ SimpleType.prod n1 n2⟩
  | .or φ ψ =>
      let ⟨p1, n1⟩ := bfiTypes_rename r φ; let ⟨p2, n2⟩ := bfiTypes_rename r ψ
      ⟨congrArg₂ SimpleType.prod p1 p2, congrArg₂ SimpleType.prod n1 n2⟩
  | .impl φ ψ =>
      let ⟨p1, n1⟩ := bfiTypes_rename r φ; let ⟨p2, n2⟩ := bfiTypes_rename r ψ
      ⟨congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow p1 p2)
         (congrArg₂ SimpleType.arrow p1 (congrArg₂ SimpleType.arrow n2 n1)),
       congrArg₂ SimpleType.prod p1 n2⟩
  | .bex _ _ φ => bfiTypes_rename (TyRen.lift r) φ
  | .ball _ _ φ => bfiTypes_rename (TyRen.lift r) φ
  | .ex σ φ =>
      let ⟨p1, n1⟩ := bfiTypes_rename (TyRen.lift r) φ
      ⟨congrArg (SimpleType.prod σ) p1, n1⟩
  | .all σ φ =>
      let ⟨p1, n1⟩ := bfiTypes_rename (TyRen.lift r) φ
      ⟨congrArg (SimpleType.arrow σ) p1, congrArg (SimpleType.prod σ) n1⟩

/-- `bfiPosType` and `bfiNegType` are invariant under simultaneous substitution. -/
theorem bfiTypes_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ φ : BFIForm Γ,
      bfiPosType (φ.subst θ) = bfiPosType φ ∧ bfiNegType (φ.subst θ) = bfiNegType φ
  | .eq _ _ | .maj _ _ _ | .bot => ⟨rfl, rfl⟩
  | .and φ ψ =>
      let ⟨p1, n1⟩ := bfiTypes_subst θ φ; let ⟨p2, n2⟩ := bfiTypes_subst θ ψ
      ⟨congrArg₂ SimpleType.prod p1 p2, congrArg₂ SimpleType.prod n1 n2⟩
  | .or φ ψ =>
      let ⟨p1, n1⟩ := bfiTypes_subst θ φ; let ⟨p2, n2⟩ := bfiTypes_subst θ ψ
      ⟨congrArg₂ SimpleType.prod p1 p2, congrArg₂ SimpleType.prod n1 n2⟩
  | .impl φ ψ =>
      let ⟨p1, n1⟩ := bfiTypes_subst θ φ; let ⟨p2, n2⟩ := bfiTypes_subst θ ψ
      ⟨congrArg₂ SimpleType.prod (congrArg₂ SimpleType.arrow p1 p2)
         (congrArg₂ SimpleType.arrow p1 (congrArg₂ SimpleType.arrow n2 n1)),
       congrArg₂ SimpleType.prod p1 n2⟩
  | .bex _ _ φ => bfiTypes_subst (TySubst.lift θ) φ
  | .ball _ _ φ => bfiTypes_subst (TySubst.lift θ) φ
  | .ex σ φ =>
      let ⟨p1, n1⟩ := bfiTypes_subst (TySubst.lift θ) φ
      ⟨congrArg (SimpleType.prod σ) p1, n1⟩
  | .all σ φ =>
      let ⟨p1, n1⟩ := bfiTypes_subst (TySubst.lift θ) φ
      ⟨congrArg (SimpleType.arrow σ) p1, congrArg (SimpleType.prod σ) n1⟩

/-- `bfiPosType` is invariant under weakening. -/
theorem bfiPosType_weaken {Γ : TyCtx} {τ : SimpleType} (φ : BFIForm Γ) :
    bfiPosType (φ.weaken (τ := τ)) = bfiPosType φ :=
  (bfiTypes_rename TyRen.wk φ).1

/-- `bfiNegType` is invariant under weakening. -/
theorem bfiNegType_weaken {Γ : TyCtx} {τ : SimpleType} (φ : BFIForm Γ) :
    bfiNegType (φ.weaken (τ := τ)) = bfiNegType φ :=
  (bfiTypes_rename TyRen.wk φ).2

/-- Mapping `bfiPosType` over weakened hypotheses yields the identical list of witness types. -/
theorem bfiPosTypes_map_weaken {Γ : TyCtx} {τ : SimpleType} (Δ : List (BFIForm Γ)) :
    (Δ.map (BFIForm.weaken (τ := τ))).map bfiPosType = Δ.map bfiPosType := by
  induction Δ with
  | nil => rfl
  | cons φ Δ' ih => simp only [List.map_cons, bfiPosType_weaken, ih]

/-- Ferreira–Oliva Bounded Functional Interpretation matrix `bfiMatrix ρ φ b c` (`A_B(b, c)`). -/
def bfiMatrix : ∀ {Γ : TyCtx}, TyEnv Γ → (φ : BFIForm Γ) →
    Denote (bfiPosType φ) → Denote (bfiNegType φ) → Prop
  | _, ρ, .eq s t, _, _ => evalPVOmega ρ s = evalPVOmega ρ t
  | _, ρ, .maj σ s t, _, _ => StrongMaj σ (evalPVOmega ρ s) (evalPVOmega ρ t)
  | _, _, .bot, _, _ => False
  | _, ρ, .and φ ψ, b, c => bfiMatrix ρ φ b.1 c.1 ∧ bfiMatrix ρ ψ b.2 c.2
  | _, ρ, .or φ ψ, b, c => bfiMatrix ρ φ b.1 c.1 ∨ bfiMatrix ρ ψ b.2 c.2
  | _, ρ, .impl φ ψ, fg, be =>
      ∀ (b' : Denote (bfiPosType φ)) (e' : Denote (bfiNegType ψ)),
        StrongMaj (bfiPosType φ) b' be.1 → StrongMaj (bfiPosType φ) b' b' →
        StrongMaj (bfiNegType ψ) e' be.2 → StrongMaj (bfiNegType ψ) e' e' →
        (∀ cφ : Denote (bfiNegType φ),
          StrongMaj (bfiNegType φ) cφ (fg.2 b' e') → StrongMaj (bfiNegType φ) cφ cφ →
          bfiMatrix ρ φ b' cφ) →
        bfiMatrix ρ ψ (fg.1 b') e'
  | _, ρ, .bex σ bd φ, b, c =>
      ∃ x : Denote σ, StrongMaj σ x (evalPVOmega ρ bd) ∧ bfiMatrix (.cons x ρ) φ b c
  | _, ρ, .ball σ bd φ, b, c =>
      ∀ x : Denote σ, StrongMaj σ x (evalPVOmega ρ bd) → bfiMatrix (.cons x ρ) φ b c
  | _, ρ, .ex σ φ, b, c =>
      ∃ x : Denote σ, StrongMaj σ x b.1 ∧ bfiMatrix (.cons x ρ) φ b.2 c
  | _, ρ, .all σ φ, f, xc =>
      ∀ x' : Denote σ, StrongMaj σ x' xc.1 → StrongMaj σ x' x' →
        ∀ x : Denote σ, StrongMaj σ x x' → bfiMatrix (.cons x ρ) φ (f x') xc.2

/-- **Upward Monotonicity of `bfiMatrix` (`bfiMatrix_mono_up`, choice-free):**
If `b₁ ≤* b₂`, then `A_B(b₁, c)` implies `A_B(b₂, c)` for every `BFIForm` `A`. -/
theorem bfiMatrix_mono_up : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) (φ : BFIForm Γ)
    {b₁ b₂ : Denote (bfiPosType φ)} {c : Denote (bfiNegType φ)},
    StrongMaj (bfiPosType φ) b₁ b₂ → bfiMatrix ρ φ b₁ c → bfiMatrix ρ φ b₂ c
  | _, _, .eq _ _, _, _, _, _, h => h
  | _, _, .maj _ _ _, _, _, _, _, h => h
  | _, _, .bot, _, _, _, _, h => h
  | _, ρ, .and φ ψ, _, _, _, hb, h =>
      ⟨bfiMatrix_mono_up ρ φ hb.1 h.1, bfiMatrix_mono_up ρ ψ hb.2 h.2⟩
  | _, ρ, .or φ ψ, _, _, _, hb, h =>
      h.elim (fun h1 => Or.inl (bfiMatrix_mono_up ρ φ hb.1 h1))
             (fun h2 => Or.inr (bfiMatrix_mono_up ρ ψ hb.2 h2))
  | _, ρ, .impl φ ψ, _, _, _, hfg, h => fun b' e' hb' hb'm he' he'm hA => by
      have hg_app : StrongMaj (bfiNegType φ) _ _ :=
        strongMaj_app (strongMaj_app hfg.2 hb'm) he'm
      have hA1 : ∀ cφ, StrongMaj _ cφ _ → StrongMaj _ cφ cφ → bfiMatrix ρ φ b' cφ :=
        fun cφ hcφ hcφm => hA cφ (strongMaj_trans hcφ hg_app) hcφm
      have hB1 := h b' e' hb' hb'm he' he'm hA1
      exact bfiMatrix_mono_up ρ ψ (strongMaj_app hfg.1 hb'm) hB1
  | _, ρ, .bex _ _ φ, _, _, _, hb, h =>
      let ⟨x, hx, h'⟩ := h
      ⟨x, hx, bfiMatrix_mono_up (.cons x ρ) φ hb h'⟩
  | _, ρ, .ball _ _ φ, _, _, _, hb, h => fun x hx => bfiMatrix_mono_up (.cons x ρ) φ hb (h x hx)
  | _, ρ, .ex _ φ, _, _, _, hb, h =>
      let ⟨x, hx, h'⟩ := h
      ⟨x, strongMaj_trans hx hb.1, bfiMatrix_mono_up (.cons x ρ) φ hb.2 h'⟩
  | _, ρ, .all _ φ, _, _, _, hf, h => fun x' hx' hx'm x hxx' =>
      bfiMatrix_mono_up (.cons x ρ) φ (strongMaj_app hf hx'm) (h x' hx' hx'm x hxx')

/-- **Downward Monotonicity of `bfiMatrix` (`bfiMatrix_mono_down`, choice-free):**
If `c₁ ≤* c₂`, then `A_B(b, c₂)` implies `A_B(b, c₁)` for every `BFIForm` `A`. -/
theorem bfiMatrix_mono_down : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) (φ : BFIForm Γ)
    {b : Denote (bfiPosType φ)} {c₁ c₂ : Denote (bfiNegType φ)},
    StrongMaj (bfiNegType φ) c₁ c₂ → bfiMatrix ρ φ b c₂ → bfiMatrix ρ φ b c₁
  | _, _, .eq _ _, _, _, _, _, h => h
  | _, _, .maj _ _ _, _, _, _, _, h => h
  | _, _, .bot, _, _, _, _, h => h
  | _, ρ, .and φ ψ, _, _, _, hc, h =>
      ⟨bfiMatrix_mono_down ρ φ hc.1 h.1, bfiMatrix_mono_down ρ ψ hc.2 h.2⟩
  | _, ρ, .or φ ψ, _, _, _, hc, h =>
      h.elim (fun h1 => Or.inl (bfiMatrix_mono_down ρ φ hc.1 h1))
             (fun h2 => Or.inr (bfiMatrix_mono_down ρ ψ hc.2 h2))
  | _, _, .impl _ _, _, _, _, hc, h => fun b' e' hb' hb'm he' he'm hA =>
      h b' e' (strongMaj_trans hb' hc.1) hb'm (strongMaj_trans he' hc.2) he'm hA
  | _, ρ, .bex _ _ φ, _, _, _, hc, h =>
      let ⟨x, hx, h'⟩ := h
      ⟨x, hx, bfiMatrix_mono_down (.cons x ρ) φ hc h'⟩
  | _, ρ, .ball _ _ φ, _, _, _, hc, h => fun x hx => bfiMatrix_mono_down (.cons x ρ) φ hc (h x hx)
  | _, ρ, .ex _ φ, _, _, _, hc, h =>
      let ⟨x, hx, h'⟩ := h
      ⟨x, hx, bfiMatrix_mono_down (.cons x ρ) φ hc h'⟩
  | _, ρ, .all _ φ, _, _, _, hc, h => fun x' hx' hx'm x hxx' =>
      bfiMatrix_mono_down (.cons x ρ) φ hc.2 (h x' (strongMaj_trans hx' hc.1) hx'm x hxx')

/-- **Exact Equivalence on Bounded Formulas (`bfiMatrix_iff_bfiSat_of_bounded`):**
For every bounded formula `φ` (`IsBounded φ = true`), `bfiMatrix ρ φ b c ↔ BFISat ρ φ` holds
unconditionally for all `b` and `c`. -/
theorem bfiMatrix_iff_bfiSat_of_bounded : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) {φ : BFIForm Γ},
    IsBounded φ = true →
    ∀ (b : Denote (bfiPosType φ)) (c : Denote (bfiNegType φ)),
      bfiMatrix ρ φ b c ↔ BFISat ρ φ
  | _, _, .eq _ _, _, _, _ => Iff.rfl
  | _, _, .maj _ _ _, _, _, _ => Iff.rfl
  | _, _, .bot, _, _, _ => Iff.rfl
  | _, ρ, .and φ ψ, h, b, c => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact and_congr (bfiMatrix_iff_bfiSat_of_bounded ρ h1 b.1 c.1)
        (bfiMatrix_iff_bfiSat_of_bounded ρ h2 b.2 c.2)
  | _, ρ, .or φ ψ, h, b, c => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact or_congr (bfiMatrix_iff_bfiSat_of_bounded ρ h1 b.1 c.1)
        (bfiMatrix_iff_bfiSat_of_bounded ρ h2 b.2 c.2)
  | _, ρ, .impl φ ψ, h, fg, be => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have ⟨up1, un1⟩ := unitLike_bfiTypes_of_bounded h1
      have ⟨_, un2⟩ := unitLike_bfiTypes_of_bounded h2
      constructor
      · intro hm hφ
        have hψ := hm (defaultVal _) (defaultVal _)
          (strongMaj_of_unitLike up1 _ _) (strongMaj_of_unitLike up1 _ _)
          (strongMaj_of_unitLike un2 _ _) (strongMaj_of_unitLike un2 _ _)
          (fun cφ _ _ => (bfiMatrix_iff_bfiSat_of_bounded ρ h1 _ cφ).mpr hφ)
        exact (bfiMatrix_iff_bfiSat_of_bounded ρ h2 _ _).mp hψ
      · intro himp b' e' _ _ _ _ hA
        have hφ : BFISat ρ φ :=
          (bfiMatrix_iff_bfiSat_of_bounded ρ h1 b' (defaultVal _)).mp
            (hA (defaultVal _) (strongMaj_of_unitLike un1 _ _) (strongMaj_of_unitLike un1 _ _))
        exact (bfiMatrix_iff_bfiSat_of_bounded ρ h2 (fg.1 b') e').mpr (himp hφ)
  | _, ρ, .bex _ _ φ, h, b, c =>
      exists_congr fun x => and_congr Iff.rfl (bfiMatrix_iff_bfiSat_of_bounded (.cons x ρ) h b c)
  | _, ρ, .ball _ _ φ, h, b, c =>
      forall_congr' fun x => imp_congr Iff.rfl (bfiMatrix_iff_bfiSat_of_bounded (.cons x ρ) h b c)
  | _, _, .ex _ _, h, _, _ => by cases h
  | _, _, .all _ _, h, _, _ => by cases h

private def renAsSubst {Γ Δ : TyCtx} (r : TyRen Γ Δ) : TySubst Γ Δ := fun v => .var (r v)

private theorem lift_renAsSubst {Γ Δ : TyCtx} {α : SimpleType} (r : TyRen Γ Δ) :
    @Eq (TySubst (α :: Γ) (α :: Δ)) (TySubst.lift (renAsSubst r)) (renAsSubst (TyRen.lift r)) := by
  apply funext; intro _; apply funext; intro v; cases v <;> rfl

private theorem pvOmegaTerm_subst_renAsSubst {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ), t.subst (renAsSubst r) = t.rename r
  | _, .var _ | _, .tt => rfl
  | _, .pv1 f args => congrArg (PVOmegaTerm.pv1 f) (funext fun j => pvOmegaTerm_subst_renAsSubst r (args j))
  | _, .pair a b => congrArg₂ PVOmegaTerm.pair (pvOmegaTerm_subst_renAsSubst r a) (pvOmegaTerm_subst_renAsSubst r b)
  | _, .fst a => congrArg PVOmegaTerm.fst (pvOmegaTerm_subst_renAsSubst r a)
  | _, .snd a => congrArg PVOmegaTerm.snd (pvOmegaTerm_subst_renAsSubst r a)
  | _, .lam body => by simp only [PVOmegaTerm.subst, PVOmegaTerm.rename, lift_renAsSubst, pvOmegaTerm_subst_renAsSubst]
  | _, .app f a => congrArg₂ PVOmegaTerm.app (pvOmegaTerm_subst_renAsSubst r f) (pvOmegaTerm_subst_renAsSubst r a)
  | _, .condTy c a b => by simp only [PVOmegaTerm.subst, PVOmegaTerm.rename, pvOmegaTerm_subst_renAsSubst]
  | _, .lrnTerm b s0 s1 bd x => by
      have hl2 : @Eq (TySubst (.nat :: .nat :: _) (.nat :: .nat :: Δ))
          (TySubst.lift2 (renAsSubst r)) (renAsSubst (TyRen.lift2 r)) :=
        funext fun _ => funext fun | .vz => rfl | .vs .vz => rfl | .vs (.vs _) => rfl
      simp only [PVOmegaTerm.subst, PVOmegaTerm.rename, hl2, lift_renAsSubst, pvOmegaTerm_subst_renAsSubst]

private theorem bfiForm_subst_renAsSubst {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : BFIForm Γ, φ.subst (renAsSubst r) = φ.rename r
  | .eq _ _ | .maj _ _ _ => by simp only [BFIForm.subst, BFIForm.rename, pvOmegaTerm_subst_renAsSubst]
  | .bot => rfl
  | .and φ ψ => congrArg₂ BFIForm.and (bfiForm_subst_renAsSubst r φ) (bfiForm_subst_renAsSubst r ψ)
  | .or φ ψ => congrArg₂ BFIForm.or (bfiForm_subst_renAsSubst r φ) (bfiForm_subst_renAsSubst r ψ)
  | .impl φ ψ => congrArg₂ BFIForm.impl (bfiForm_subst_renAsSubst r φ) (bfiForm_subst_renAsSubst r ψ)
  | .bex _ _ _ | .ball _ _ _ => by
      simp only [BFIForm.subst, BFIForm.rename, pvOmegaTerm_subst_renAsSubst, lift_renAsSubst,
        bfiForm_subst_renAsSubst]
  | .ex _ _ | .all _ _ => by simp only [BFIForm.subst, BFIForm.rename, lift_renAsSubst, bfiForm_subst_renAsSubst]

private theorem evalSubst_renAsSubst {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    evalSubst (renAsSubst r) ρ = ρ.pullback r :=
  TyEnv.ext fun v => by rw [lookup_evalSubst, lookup_pullback]; rfl

private theorem bfiMatrix_eq_form_heq {Γ : TyCtx} (ρ : TyEnv Γ) {φ₁ φ₂ : BFIForm Γ} (h : φ₁ = φ₂)
    {b₁ : Denote (bfiPosType φ₁)} {b₂ : Denote (bfiPosType φ₂)}
    {c₁ : Denote (bfiNegType φ₁)} {c₂ : Denote (bfiNegType φ₂)}
    (hb : HEq b₁ b₂) (hc : HEq c₁ c₂) :
    bfiMatrix ρ φ₁ b₁ c₁ ↔ bfiMatrix ρ φ₂ b₂ c₂ := by
  subst h; cases hb; cases hc; exact Iff.rfl

/-- `bfiMatrix` commutes with simultaneous substitution along heterogeneously equal data. -/
theorem bfiMatrix_subst_heq {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : BFIForm Γ)
      {b₁ : Denote (bfiPosType (φ.subst θ))} {b₂ : Denote (bfiPosType φ)}
      {c₁ : Denote (bfiNegType (φ.subst θ))} {c₂ : Denote (bfiNegType φ)},
      HEq b₁ b₂ → HEq c₁ c₂ →
      (bfiMatrix ρ (φ.subst θ) b₁ c₁ ↔ bfiMatrix (evalSubst θ ρ) φ b₂ c₂) := by
  intro φ
  induction φ generalizing Δ with
  | eq _ _ | maj _ _ _ =>
      intro _ _ _ _ _ _
      simp only [BFIForm.subst, bfiMatrix, evalPVOmega_subst]
  | bot => intro _ _ _ _ _ _; exact Iff.rfl
  | and φ ψ ih1 ih2 =>
      intro _ _ _ _ hb hc
      let ⟨hp1, hn1⟩ := bfiTypes_subst θ φ
      let ⟨hp2, hn2⟩ := bfiTypes_subst θ ψ
      exact and_congr
        (ih1 θ ρ (heq_prod_fst hp1 hp2 hb) (heq_prod_fst hn1 hn2 hc))
        (ih2 θ ρ (heq_prod_snd hp1 hp2 hb) (heq_prod_snd hn1 hn2 hc))
  | or φ ψ ih1 ih2 =>
      intro _ _ _ _ hb hc
      let ⟨hp1, hn1⟩ := bfiTypes_subst θ φ
      let ⟨hp2, hn2⟩ := bfiTypes_subst θ ψ
      exact or_congr
        (ih1 θ ρ (heq_prod_fst hp1 hp2 hb) (heq_prod_fst hn1 hn2 hc))
        (ih2 θ ρ (heq_prod_snd hp1 hp2 hb) (heq_prod_snd hn1 hn2 hc))
  | impl φ ψ ih1 ih2 =>
      intro _ _ _ _ hb hc
      let ⟨hp1, hn1⟩ := bfiTypes_subst θ φ
      let ⟨hp2, hn2⟩ := bfiTypes_subst θ ψ
      let hf := heq_prod_fst (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow hp1 (congrArg₂ SimpleType.arrow hn2 hn1)) hb
      let hg := heq_prod_snd (congrArg₂ SimpleType.arrow hp1 hp2)
        (congrArg₂ SimpleType.arrow hp1 (congrArg₂ SimpleType.arrow hn2 hn1)) hb
      let hc1 := heq_prod_fst hp1 hn2 hc
      let hc2 := heq_prod_snd hp1 hn2 hc
      exact forall_denote_heq hp1 fun _ _ hb' =>
        forall_denote_heq hn2 fun _ _ he' =>
          imp_congr (strongMaj_heq_iff hp1 hb' hc1)
            (imp_congr (strongMaj_heq_iff hp1 hb' hb')
              (imp_congr (strongMaj_heq_iff hn2 he' hc2)
                (imp_congr (strongMaj_heq_iff hn2 he' he')
                  (imp_congr
                    (forall_denote_heq hn1 fun _ _ hcφ =>
                      let hg1 := heq_arrow_app hp1 (congrArg₂ SimpleType.arrow hn2 hn1) hg hb'
                      let hg2 := heq_arrow_app hn2 hn1 hg1 he'
                      imp_congr (strongMaj_heq_iff hn1 hcφ hg2)
                        (imp_congr (strongMaj_heq_iff hn1 hcφ hcφ)
                          (ih1 θ ρ hb' hcφ)))
                    (ih2 θ ρ (heq_arrow_app hp1 hp2 hf hb') he')))))
  | bex _ _ φ ih =>
      intro _ _ _ _ hb hc
      exact exists_congr fun x => by
        simp only [evalPVOmega_subst]
        exact and_congr Iff.rfl
          (by simpa only [evalSubst_lift] using ih (TySubst.lift θ) (.cons x ρ) hb hc)
  | ball _ _ φ ih =>
      intro _ _ _ _ hb hc
      exact forall_congr' fun x => by
        simp only [evalPVOmega_subst]
        exact imp_congr Iff.rfl
          (by simpa only [evalSubst_lift] using ih (TySubst.lift θ) (.cons x ρ) hb hc)
  | ex σ φ ih =>
      intro b₁ b₂ _ _ hb hc
      let ⟨hp, _⟩ := bfiTypes_subst (TySubst.lift θ) φ
      have hx : b₁.1 = b₂.1 := eq_of_heq (heq_prod_fst rfl hp hb)
      have hb2 := heq_prod_snd rfl hp hb
      simp only [BFIForm.subst, bfiMatrix, hx]
      exact exists_congr fun x => and_congr Iff.rfl
        (by simpa only [evalSubst_lift] using ih (TySubst.lift θ) (.cons x ρ) hb2 hc)
  | all σ φ ih =>
      intro _ _ c₁ c₂ hb hc
      let ⟨hp, hn⟩ := bfiTypes_subst (TySubst.lift θ) φ
      have hx : c₁.1 = c₂.1 := eq_of_heq (heq_prod_fst rfl hn hc)
      have hc2 := heq_prod_snd rfl hn hc
      simp only [BFIForm.subst, bfiMatrix, hx]
      exact forall_congr' fun x' => imp_congr Iff.rfl (imp_congr Iff.rfl (forall_congr' fun x =>
        imp_congr Iff.rfl (by
          simpa only [evalSubst_lift] using
            ih (TySubst.lift θ) (.cons x ρ) (heq_arrow_app rfl hp hb (HEq.rfl (a := x'))) hc2)))

/-- `bfiMatrix` commutes with variable renaming along heterogeneously equal data. -/
theorem bfiMatrix_rename_heq {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ)
    (φ : BFIForm Γ)
    {b₁ : Denote (bfiPosType (φ.rename r))} {b₂ : Denote (bfiPosType φ)}
    {c₁ : Denote (bfiNegType (φ.rename r))} {c₂ : Denote (bfiNegType φ)}
    (hb : HEq b₁ b₂) (hc : HEq c₁ c₂) :
    bfiMatrix ρ (φ.rename r) b₁ c₁ ↔ bfiMatrix (ρ.pullback r) φ b₂ c₂ := by
  have hsub := bfiForm_subst_renAsSubst r φ
  have h1 := bfiMatrix_subst_heq (renAsSubst r) ρ φ
    (b₁ := castDenote (congrArg bfiPosType hsub.symm) b₁)
    (c₁ := castDenote (congrArg bfiNegType hsub.symm) c₁)
    ((heq_castDenote _ b₁).trans hb) ((heq_castDenote _ c₁).trans hc)
  rw [evalSubst_renAsSubst] at h1
  exact (bfiMatrix_eq_form_heq ρ hsub.symm (heq_castDenote _ b₁).symm (heq_castDenote _ c₁).symm).trans h1

/-- `bfiMatrix` commutes with variable renaming up to type-transport of `b` and `c`. -/
theorem bfiMatrix_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) (φ : BFIForm Γ)
    (b : Denote (bfiPosType (φ.rename r))) (c : Denote (bfiNegType (φ.rename r))) :
    bfiMatrix ρ (φ.rename r) b c ↔
      bfiMatrix (ρ.pullback r) φ
        (castDenote (bfiTypes_rename r φ).1 b) (castDenote (bfiTypes_rename r φ).2 c) :=
  bfiMatrix_rename_heq r ρ φ (heq_castDenote _ b).symm (heq_castDenote _ c).symm

/-- `bfiMatrix` commutes with single-variable weakening up to type transport. -/
theorem bfiMatrix_weaken {Γ : TyCtx} {τ : SimpleType} (x : Denote τ) (ρ : TyEnv Γ) (φ : BFIForm Γ)
    (b : Denote (bfiPosType (φ.weaken (τ := τ)))) (c : Denote (bfiNegType (φ.weaken (τ := τ)))) :
    bfiMatrix (.cons x ρ) (φ.weaken (τ := τ)) b c ↔
      bfiMatrix ρ φ
        (castDenote (bfiPosType_weaken (τ := τ) φ) b)
        (castDenote (bfiNegType_weaken (τ := τ) φ) c) := by
  simpa only [BFIForm.weaken, pullback_wk] using
    bfiMatrix_rename (TyRen.wk (Γ := Γ) (τ := τ)) (.cons x ρ) φ b c

/-- `bfiMatrix` commutes with simultaneous substitution up to type-transport of `b` and `c`. -/
theorem bfiMatrix_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) (φ : BFIForm Γ)
    (b : Denote (bfiPosType (φ.subst θ))) (c : Denote (bfiNegType (φ.subst θ))) :
    bfiMatrix ρ (φ.subst θ) b c ↔
      bfiMatrix (evalSubst θ ρ) φ
        (castDenote (bfiTypes_subst θ φ).1 b) (castDenote (bfiTypes_subst θ φ).2 c) :=
  bfiMatrix_subst_heq θ ρ φ (heq_castDenote _ b).symm (heq_castDenote _ c).symm

/-- `bfiPosType` and `bfiNegType` are invariant under single-variable substitution `substOne`. -/
theorem bfiTypes_substOne {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ)
    (φ : BFIForm (σ :: Γ)) :
    bfiPosType (φ.substOne t) = bfiPosType φ ∧ bfiNegType (φ.substOne t) = bfiNegType φ :=
  bfiTypes_subst (TySubst.one t) φ

/-- `bfiMatrix` commutes with single-variable substitution `substOne` up to type transport. -/
theorem bfiMatrix_substOne {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) (ρ : TyEnv Γ)
    (φ : BFIForm (σ :: Γ))
    (b : Denote (bfiPosType (φ.substOne t))) (c : Denote (bfiNegType (φ.substOne t))) :
    bfiMatrix ρ (φ.substOne t) b c ↔
      bfiMatrix (.cons (evalPVOmega ρ t) ρ) φ
        (castDenote (bfiTypes_substOne t φ).1 b) (castDenote (bfiTypes_substOne t φ).2 c) := by
  simpa only [BFIForm.substOne, evalSubst_one] using bfiMatrix_subst (TySubst.one t) ρ φ b c

/-! ## Section 3: `BFI` Proof System, `max*` Witness Merging, & Soundness -/

/-- Bounded arithmetic axioms in `BFIForm` (covering `PV₁` arithmetic plus order axioms of `≤*`). -/
inductive BFIArithAx {Γ : TyCtx} : BFIForm Γ → Type
  | ofPV1 {φ : IPVForm Γ} (ax : PV1ArithAx φ) : BFIArithAx (embedIPVForm φ)
  | maj_right_refl (σ : SimpleType) (s t : PVOmegaTerm Γ σ) :
      BFIArithAx (.impl (.maj σ s t) (.maj σ t t))
  | maj_trans (σ : SimpleType) (r s t : PVOmegaTerm Γ σ) :
      BFIArithAx (.impl (.maj σ r s) (.impl (.maj σ s t) (.maj σ r t)))
  | maj_nat_zero (t : PVOmegaTerm Γ .nat) :
      BFIArithAx (.maj .nat zeroT t)
  | maj_nat_half (t : PVOmegaTerm Γ .nat) :
      BFIArithAx (.maj .nat (halfT t) t)

/-- Every `BFIArithAx` formula is bounded. -/
theorem isBounded_bfiArithAx {Γ : TyCtx} {φ : BFIForm Γ} (ax : BFIArithAx φ) :
    IsBounded φ = true := by
  cases ax with
  | ofPV1 a => cases a <;> rfl
  | maj_right_refl _ _ _ | maj_trans _ _ _ _ | maj_nat_zero _ | maj_nat_half _ => rfl

/-- Every `BFIArithAx` formula holds in the standard model `BFISat`. -/
theorem bfiSat_arithAx {Γ : TyCtx} {φ : BFIForm Γ} (ax : BFIArithAx φ) (ρ : TyEnv Γ) :
    BFISat ρ φ := by
  cases ax with
  | ofPV1 a => exact (bfiSat_embedIPVForm ρ _).mpr (sat_pv1ArithAx a ρ)
  | maj_right_refl _ _ _ => intro h; exact strongMaj_right_refl h
  | maj_trans _ _ _ _ => intro h1 h2; exact strongMaj_trans h1 h2
  | maj_nat_zero _ => exact Nat.zero_le _
  | maj_nat_half _ => exact Nat.div_le_self _ 2

/-- Substitution instantiating `A(y, x, γ)` inside `∀ x, ∃ y ≤* f x, A(y, x, γ)` for `AC^b`. -/
def acBoundedSubst (Γ : TyCtx) (σ τ : SimpleType) :
    TySubst (τ :: σ :: Γ) (τ :: σ :: (.arrow σ τ) :: Γ)
  | _, .vz => .var .vz
  | _, .vs .vz => .var (.vs .vz)
  | _, .vs (.vs v) => .var (.vs (.vs (.vs v)))

/-- Proof-relevant higher-type natural-deduction calculus `BFIProof Γ Δ φ` for Ferreira–Oliva's
Bounded Functional Interpretation over `PV^ω`. -/
inductive BFIProof : (Γ : TyCtx) → List (BFIForm Γ) → BFIForm Γ → Type
  | hyp {Γ Δ φ} (h : MemIdx φ Δ) : BFIProof Γ Δ φ
  | botE {Γ Δ φ} (d : BFIProof Γ Δ .bot) : BFIProof Γ Δ φ
  | andI {Γ Δ φ ψ} (d₁ : BFIProof Γ Δ φ) (d₂ : BFIProof Γ Δ ψ) : BFIProof Γ Δ (.and φ ψ)
  | andEL {Γ Δ φ ψ} (d : BFIProof Γ Δ (.and φ ψ)) : BFIProof Γ Δ φ
  | andER {Γ Δ φ ψ} (d : BFIProof Γ Δ (.and φ ψ)) : BFIProof Γ Δ ψ
  | orIL {Γ Δ φ ψ} (d : BFIProof Γ Δ φ) : BFIProof Γ Δ (.or φ ψ)
  | orIR {Γ Δ φ ψ} (d : BFIProof Γ Δ ψ) : BFIProof Γ Δ (.or φ ψ)
  | orE {Γ Δ φ ψ χ} (d : BFIProof Γ Δ (.or φ ψ))
      (d₁ : BFIProof Γ (φ :: Δ) χ) (d₂ : BFIProof Γ (ψ :: Δ) χ) : BFIProof Γ Δ χ
  | impI {Γ Δ φ ψ} (d : BFIProof Γ (φ :: Δ) ψ) : BFIProof Γ Δ (.impl φ ψ)
  | impE {Γ Δ φ ψ} (d₁ : BFIProof Γ Δ (.impl φ ψ)) (d₂ : BFIProof Γ Δ φ) : BFIProof Γ Δ ψ
  | allI {Γ Δ σ φ} (d : BFIProof (σ :: Γ) (Δ.map BFIForm.weaken) φ) : BFIProof Γ Δ (.all σ φ)
  | allE {Γ Δ σ φ} (d : BFIProof Γ Δ (.all σ φ)) (t : PVOmegaTerm Γ σ) :
      BFIProof Γ Δ (φ.substOne t)
  | exI {Γ Δ σ φ} (t : PVOmegaTerm Γ σ) (d : BFIProof Γ Δ (φ.substOne t)) :
      BFIProof Γ Δ (.ex σ φ)
  | exE {Γ Δ σ φ χ} (d₁ : BFIProof Γ Δ (.ex σ φ))
      (d₂ : BFIProof (σ :: Γ) (φ :: Δ.map BFIForm.weaken) χ.weaken) : BFIProof Γ Δ χ
  | ballI {Γ Δ σ bd φ}
      (d : BFIProof (σ :: Γ) (.maj σ (.var .vz) bd.weaken :: Δ.map BFIForm.weaken) φ) :
      BFIProof Γ Δ (.ball σ bd φ)
  | ballE {Γ Δ σ bd φ} (d : BFIProof Γ Δ (.ball σ bd φ)) (t : PVOmegaTerm Γ σ)
      (hmaj : BFIProof Γ Δ (.maj σ t bd)) : BFIProof Γ Δ (φ.substOne t)
  | bexI {Γ Δ σ bd φ} (t : PVOmegaTerm Γ σ)
      (hmaj : BFIProof Γ Δ (.maj σ t bd))
      (d : BFIProof Γ Δ (φ.substOne t)) : BFIProof Γ Δ (.bex σ bd φ)
  | bexE {Γ Δ σ bd φ χ} (d₁ : BFIProof Γ Δ (.bex σ bd φ))
      (d₂ : BFIProof (σ :: Γ)
        (.maj σ (.var .vz) bd.weaken :: φ :: Δ.map BFIForm.weaken) χ.weaken) :
      BFIProof Γ Δ χ
  | eqConv {Γ Δ} {s t : PVOmegaTerm Γ .nat} (h : PVOmegaConv s t) : BFIProof Γ Δ (.eq s t)
  | eqSubst {Γ Δ} (φ : BFIForm (.nat :: Γ)) (s t : PVOmegaTerm Γ .nat)
      (heq : BFIProof Γ Δ (.eq s t)) (hφ : BFIProof Γ Δ (φ.substOne s)) :
      BFIProof Γ Δ (φ.substOne t)
  | arithAx {Γ Δ φ} (ax : BFIArithAx φ) : BFIProof Γ Δ φ
  | dneBounded {Γ Δ} (φ : BFIForm Γ) (hb : IsBounded φ = true) :
      BFIProof Γ Δ (.impl (.neg (.neg φ)) φ)
  | bCollection {Γ Δ} (σ τ : SimpleType) (bd : PVOmegaTerm Γ σ)
      (φ : BFIForm (τ :: σ :: Γ)) :
      BFIProof Γ Δ
        (.impl (.ball σ bd (.ex τ φ))
               (.ex τ (.ball σ bd.weaken
                 (.bex τ (.var (.vs .vz))
                   (φ.rename (TyRen.lift (TyRen.lift TyRen.wk)))))))
  | mpBounded {Γ Δ} (σ : SimpleType) (φ : BFIForm (σ :: Γ)) (hb : IsBounded φ = true) :
      BFIProof Γ Δ (.impl (.neg (.all σ φ)) (.ex σ (.neg φ)))
  | mpBoundedIntensional {Γ Δ} (σ : SimpleType) (φ : BFIForm (σ :: Γ)) (hb : IsBounded φ = true) :
      BFIProof Γ Δ
        (.impl (.neg (.all σ φ))
               (.ex σ (.neg (.ball σ (.var .vz) (φ.rename (TyRen.lift TyRen.wk))))))
  | ipBounded {Γ Δ} (σ : SimpleType) (A : BFIForm Γ) (hb : IsBounded A = true)
      (B : BFIForm (σ :: Γ)) :
      BFIProof Γ Δ (.impl (.impl A (.ex σ B)) (.ex σ (.impl A.weaken B)))
  | acBoundedNat {Γ Δ} (τ : SimpleType) (φ : BFIForm (τ :: .nat :: Γ)) :
      BFIProof Γ Δ
        (.impl (.all .nat (.ex τ φ))
               (.ex (.arrow .nat τ) (.all .nat
                 (.bex τ (.app (.var (.vs .vz)) (.var .vz))
                   (φ.subst (acBoundedSubst Γ .nat τ))))))
  | acBoundedHigher {Γ Δ} (σ τ : SimpleType) (φ : BFIForm (τ :: σ :: Γ)) :
      BFIProof Γ Δ
        (.impl (.all σ (.ex τ φ))
               (.ex (.arrow σ τ) (.all σ
                 (.impl (.maj σ (.var .vz) (.var .vz))
                   (.bex τ (.app (.var (.vs .vz)) (.var .vz))
                     (φ.subst (acBoundedSubst Γ σ τ)))))))
  | pindBounded {Γ Δ} (φ : BFIForm (.nat :: Γ)) (hb : IsBounded φ = true)
      (hbase : BFIProof Γ Δ (φ.substOne zeroT))
      (hstep : BFIProof (.nat :: Γ) (φ.subst (substHalf Γ) :: Δ.map BFIForm.weaken) φ) :
      BFIProof Γ Δ (.all .nat φ)

/-- Typing context of positive hypothesis witness variables followed by object variables. -/
abbrev bfiCtx {Γ : TyCtx} (Δ : List (BFIForm Γ)) : TyCtx :=
  Δ.map bfiPosType ++ Γ

/-- Syntactic `PV^ω` realizer pair extracted by `BFI` for a derivation `Δ ⊢ φ`. -/
structure BFIRealizer (Γ : TyCtx) (Δ : List (BFIForm Γ)) (φ : BFIForm Γ) where
  pos : PVOmegaTerm (bfiCtx Δ) (bfiPosType φ)
  neg : ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → PVOmegaTerm (bfiNegType φ :: bfiCtx Δ) (bfiNegType ψ)
  pos_mono : IsMonotoneTerm pos
  neg_mono : ∀ {ψ : BFIForm Γ} (h : MemIdx ψ Δ), IsMonotoneTerm (neg h)

/-- Soundness predicate `BFISound r` for a `BFIRealizer`. -/
def BFISound {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ}
    (r : BFIRealizer Γ Δ φ) : Prop :=
  ∀ (ρ ρStar : TyEnv Γ) (ws : TyEnv (Δ.map bfiPosType)) (c : Denote (bfiNegType φ)),
    EnvStrongMaj ρ ρStar →
    EnvStrongMaj ws ws →
    StrongMaj (bfiNegType φ) c c →
    (∀ {ψ : BFIForm Γ} (h : MemIdx ψ Δ) (cψ : Denote (bfiNegType ψ)),
      StrongMaj (bfiNegType ψ) cψ (evalPVOmega (.cons c (ws.append ρStar)) (r.neg h)) →
      StrongMaj (bfiNegType ψ) cψ cψ →
      bfiMatrix ρ ψ (lookupMapped bfiPosType ws h) cψ) →
    bfiMatrix ρ φ (evalPVOmega (ws.append ρStar) r.pos) c

/-- Helper packaging a `BFIRealizer` together with its `BFISound` certificate. -/
structure SoundBFI (Γ : TyCtx) (Δ : List (BFIForm Γ)) (φ : BFIForm Γ) where
  real : BFIRealizer Γ Δ φ
  sound : BFISound real

/-- Pointwise `maxTerm` merging of two monotone challenge-bound families on context `Δ`. -/
def mergeNeg {Γ : TyCtx} {Δ : List (BFIForm Γ)} {α : SimpleType}
    (n₁ n₂ : ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → PVOmegaTerm (α :: bfiCtx Δ) (bfiNegType ψ)) :
    ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → PVOmegaTerm (α :: bfiCtx Δ) (bfiNegType ψ) :=
  fun {ψ} h => maxTerm (bfiNegType ψ) (n₁ h) (n₂ h)

/-- `mergeNeg` preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_mergeNeg {Γ : TyCtx} {Δ : List (BFIForm Γ)} {α : SimpleType}
    {n₁ n₂ : ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → PVOmegaTerm (α :: bfiCtx Δ) (bfiNegType ψ)}
    (h₁ : ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (n₁ h))
    (h₂ : ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (n₂ h)) :
    ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (mergeNeg n₁ n₂ h) :=
  fun h => isMonotoneTerm_maxTerm (h₁ h) (h₂ h)

private abbrev substHeadNeg {Γ Δ} {χ φ : BFIForm Γ} (r : BFIRealizer Γ (χ :: Δ) φ)
    (s : PVOmegaTerm (bfiCtx Δ) (bfiPosType χ)) {ψ : BFIForm Γ} (h : MemIdx ψ Δ) :
    PVOmegaTerm (bfiNegType φ :: bfiCtx Δ) (bfiNegType ψ) :=
  (r.neg (.there h)).subst (substSecond s.weaken)

private theorem isMonotoneTerm_substHeadNeg {Γ Δ} {χ φ : BFIForm Γ} (r : BFIRealizer Γ (χ :: Δ) φ)
    {s : PVOmegaTerm (bfiCtx Δ) (bfiPosType χ)} (hs : IsMonotoneTerm s) {ψ : BFIForm Γ} (h : MemIdx ψ Δ) :
    IsMonotoneTerm (substHeadNeg r s h) :=
  isMonotoneTerm_subst (isMonotoneTerm_substSecond (isMonotoneTerm_weaken hs)) (r.neg_mono (.there h))

private abbrev substHeadHere {Γ Δ} {χ φ : BFIForm Γ} (r : BFIRealizer Γ (χ :: Δ) φ)
    (s : PVOmegaTerm (bfiCtx Δ) (bfiPosType χ)) :
    PVOmegaTerm (bfiNegType φ :: bfiCtx Δ) (bfiNegType χ) :=
  (r.neg .here).subst (substSecond s.weaken)

private theorem isMonotoneTerm_substHeadHere {Γ Δ} {χ φ : BFIForm Γ} (r : BFIRealizer Γ (χ :: Δ) φ)
    {s : PVOmegaTerm (bfiCtx Δ) (bfiPosType χ)} (hs : IsMonotoneTerm s) :
    IsMonotoneTerm (substHeadHere r s) :=
  isMonotoneTerm_subst (isMonotoneTerm_substSecond (isMonotoneTerm_weaken hs)) (r.neg_mono .here)

private theorem castEnv_cons_eq {α₁ α₂ L₁ L₂} (ha : α₁ = α₂) (hL : L₁ = L₂) (w : Denote α₂) (ws : TyEnv L₂) :
    castEnv (congrArg₂ List.cons ha hL).symm (.cons w ws) =
      .cons (castDenote ha.symm w) (castEnv hL.symm ws) := by
  cases ha; cases hL; rfl

private theorem lookupMapped_castEnv_map_weaken {Γ σ} :
    ∀ {Δ : List (BFIForm Γ)} (ws : TyEnv (Δ.map bfiPosType)) {χ : BFIForm Γ} (h : MemIdx χ Δ),
      HEq (lookupMapped bfiPosType
            (castEnv (bfiPosTypes_map_weaken (τ := σ) Δ).symm ws) (h.map (BFIForm.weaken (τ := σ))))
          (lookupMapped bfiPosType ws h)
  | [], _, _, h => nomatch h
  | φ :: Δ', .cons w ws, _, h => by
      have hhd := bfiPosType_weaken (τ := σ) φ
      have htl := bfiPosTypes_map_weaken (τ := σ) Δ'
      rw [show (bfiPosTypes_map_weaken (τ := σ) (φ :: Δ')).symm =
        (congrArg₂ List.cons hhd htl).symm from rfl, castEnv_cons_eq hhd htl w ws]
      cases h with
      | here => exact heq_castDenote hhd.symm w
      | there h' => exact lookupMapped_castEnv_map_weaken ws h'

private theorem bfiMatrix_weaken_mapped {Γ σ Δ}
    (ρ : TyEnv Γ) (x : Denote σ) (ws : TyEnv (Δ.map bfiPosType)) {χ : BFIForm Γ} (h : MemIdx χ Δ)
    (cψ : Denote (bfiNegType (χ.weaken (τ := σ))))
    (hmat : bfiMatrix ρ χ (lookupMapped bfiPosType ws h) (castDenote (bfiNegType_weaken (τ := σ) χ) cψ)) :
    bfiMatrix (.cons x ρ) (χ.weaken (τ := σ))
      (lookupMapped bfiPosType (castEnv (bfiPosTypes_map_weaken (τ := σ) Δ).symm ws)
        (h.map (BFIForm.weaken (τ := σ)))) cψ := by
  have h1 := bfiMatrix_rename_heq (TyRen.wk (Γ := Γ) (τ := σ)) (.cons x ρ) χ
    (lookupMapped_castEnv_map_weaken ws h) (heq_castDenote (bfiNegType_weaken (τ := σ) χ) cψ).symm
  rw [pullback_wk] at h1
  exact h1.mpr hmat

private def soundBFI_of_bounded_valid {Γ Δ} {φ : BFIForm Γ}
    (hb : IsBounded φ = true) (hval : ∀ ρ : TyEnv Γ, BFISat ρ φ) : SoundBFI Γ Δ φ where
  real :=
    { pos := defaultTerm (bfiPosType φ)
      neg := fun {ψ} _ => defaultTerm (bfiNegType ψ)
      pos_mono := isMonotoneTerm_defaultTerm _
      neg_mono := fun _ => isMonotoneTerm_defaultTerm _ }
  sound := fun ρ _ _ _ _ _ _ _ => (bfiMatrix_iff_bfiSat_of_bounded ρ hb _ _).mpr (hval ρ)

private def soundBFI_closed_impl {Γ Δ} {A B : BFIForm Γ}
    (fTerm : PVOmegaTerm (bfiCtx Δ) (.arrow (bfiPosType A) (bfiPosType B)))
    (gTerm : PVOmegaTerm (bfiCtx Δ) (.arrow (bfiPosType A) (.arrow (bfiNegType B) (bfiNegType A))))
    (hf : IsMonotoneTerm fTerm) (hg : IsMonotoneTerm gTerm)
    (hsound : ∀ (ρ ρStar : TyEnv Γ) (ws : TyEnv (Δ.map bfiPosType))
      (b' : Denote (bfiPosType A)) (e' : Denote (bfiNegType B)),
      EnvStrongMaj ρ ρStar → EnvStrongMaj ws ws →
      StrongMaj (bfiPosType A) b' b' → StrongMaj (bfiNegType B) e' e' →
      (∀ cA : Denote (bfiNegType A),
        StrongMaj (bfiNegType A) cA ((evalPVOmega (ws.append ρStar) gTerm) b' e') →
        StrongMaj (bfiNegType A) cA cA → bfiMatrix ρ A b' cA) →
      bfiMatrix ρ B ((evalPVOmega (ws.append ρStar) fTerm) b') e') :
    SoundBFI Γ Δ (.impl A B) where
  real :=
    { pos := .pair fTerm gTerm
      neg := fun {ψ} _ => defaultTerm (bfiNegType ψ)
      pos_mono := isMonotoneTerm_pair hf hg
      neg_mono := fun _ => isMonotoneTerm_defaultTerm _ }
  sound := fun ρ ρStar ws _ hρ hws _ _ b' e' _ hb'm _ he'm hA =>
    hsound ρ ρStar ws b' e' hρ hws hb'm he'm hA

private theorem bfiMatrix_eq_transport {Γ} (ρ : TyEnv Γ) (φ : BFIForm (.nat :: Γ))
    {s t : PVOmegaTerm Γ .nat} (heq : evalPVOmega ρ s = evalPVOmega ρ t)
    (b : Denote (bfiPosType (φ.substOne s))) (c : Denote (bfiNegType (φ.substOne s))) :
    bfiMatrix ρ (φ.substOne s) b c →
      bfiMatrix ρ (φ.substOne t)
        (castDenote ((bfiTypes_substOne s φ).1.trans (bfiTypes_substOne t φ).1.symm) b)
        (castDenote ((bfiTypes_substOne s φ).2.trans (bfiTypes_substOne t φ).2.symm) c) := by
  intro h
  have h1 := (bfiMatrix_substOne s ρ φ b c).mp h
  rw [heq] at h1
  refine (bfiMatrix_substOne t ρ φ _ _).mpr ?_
  rw [castDenote_trans_cancel_right, castDenote_trans_cancel_right]
  exact h1

private theorem isMonotoneTerm_two {Γ α β} {s₀ : PVOmegaTerm Γ α} {s₁ : PVOmegaTerm Γ β}
    (h₀ : IsMonotoneTerm s₀) (h₁ : IsMonotoneTerm s₁) :
    ∀ {σ} (v : TyVar (α :: β :: Γ) σ), IsMonotoneTerm (TySubst.two s₀ s₁ v)
  | _, .vz => h₀
  | _, .vs .vz => h₁
  | _, .vs (.vs u) => isMonotoneTerm_var u

private abbrev liftNeg {Γ₁ Γ₂ Γ₃ Γ₄ α β} (hc : Γ₁ = Γ₂) (ht : α = β) (r : TyRen Γ₂ Γ₃)
    (θ : TySubst Γ₃ Γ₄) (t : PVOmegaTerm Γ₁ α) : PVOmegaTerm Γ₄ β :=
  (((t.castCtx hc).castTy ht).rename r).subst θ

private theorem isMonotoneTerm_liftNeg {Γ₁ Γ₂ Γ₃ Γ₄ α β}
    {hc : Γ₁ = Γ₂} {ht : α = β} {r : TyRen Γ₂ Γ₃} {θ : TySubst Γ₃ Γ₄}
    {t : PVOmegaTerm Γ₁ α} (hθ : ∀ {σ} (v : TyVar Γ₃ σ), IsMonotoneTerm (θ v))
    (hm : IsMonotoneTerm t) : IsMonotoneTerm (liftNeg hc ht r θ t) :=
  isMonotoneTerm_subst hθ (isMonotoneTerm_rename _ (isMonotoneTerm_castTy _ (isMonotoneTerm_castCtx _ hm)))

private theorem strongMaj_mergeNeg_left {Γ Δ α} {E : TyEnv (α :: bfiCtx Δ)}
    (n₁ n₂ : ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → PVOmegaTerm (α :: bfiCtx Δ) (bfiNegType ψ))
    {ψ : BFIForm Γ} (h : MemIdx ψ Δ) {cψ : Denote (bfiNegType ψ)}
    (hcψ : StrongMaj _ cψ (evalPVOmega E (n₁ h)))
    (hm₂ : StrongMaj _ (evalPVOmega E (n₂ h)) (evalPVOmega E (n₂ h))) :
    StrongMaj _ cψ (evalPVOmega E (mergeNeg n₁ n₂ h)) := by
  rw [mergeNeg, evalPVOmega_maxTerm]; exact strongMaj_le_maxVal_left hcψ hm₂

private theorem strongMaj_mergeNeg_right {Γ Δ α} {E : TyEnv (α :: bfiCtx Δ)}
    (n₁ n₂ : ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → PVOmegaTerm (α :: bfiCtx Δ) (bfiNegType ψ))
    {ψ : BFIForm Γ} (h : MemIdx ψ Δ) {cψ : Denote (bfiNegType ψ)}
    (hcψ : StrongMaj _ cψ (evalPVOmega E (n₂ h)))
    (hm₁ : StrongMaj _ (evalPVOmega E (n₁ h)) (evalPVOmega E (n₁ h))) :
    StrongMaj _ cψ (evalPVOmega E (mergeNeg n₁ n₂ h)) := by
  rw [mergeNeg, evalPVOmega_maxTerm]; exact strongMaj_le_maxVal_right hm₁ hcψ

private theorem pullback_lift_swapToFront {L Γ α σ}
    (a : Denote α) (ws : TyEnv L) (x : Denote σ) (ρ : TyEnv Γ) :
    (TyEnv.cons a (.cons x (ws.append ρ))).pullback (TyRen.lift (swapToFront L σ Γ)) =
      .cons a (ws.append (.cons x ρ)) := by
  rw [pullback_lift]
  exact congrArg (TyEnv.cons a) (TyEnv.ext fun v => by rw [lookup_pullback]; exact lookup_swapToFront ws x ρ v)

private theorem evalSubst_acBoundedSubst {Γ σ τ}
    (y : Denote τ) (x : Denote σ) (f : Denote (.arrow σ τ)) (ρ : TyEnv Γ) :
    evalSubst (acBoundedSubst Γ σ τ) (.cons y (.cons x (.cons f ρ))) = .cons y (.cons x ρ) :=
  TyEnv.ext fun v => by
    cases v with
    | vz => rfl
    | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl

private theorem evalPVOmega_subst_substHead {Γ α σ τ}
    (t : PVOmegaTerm (σ :: Γ) τ) (s : PVOmegaTerm (α :: Γ) σ) (c : Denote α) (E : TyEnv Γ) :
    evalPVOmega (.cons c E) (t.subst (substHead s)) =
      evalPVOmega (.cons (evalPVOmega (.cons c E) s) E) t := by
  rw [evalPVOmega_subst, evalSubst_substHead]

private theorem evalPVOmega_subst_substHead2 {Γ α β γ τ}
    (t : PVOmegaTerm (β :: γ :: Γ) τ) (s₁ : PVOmegaTerm (α :: Γ) β) (s₂ : PVOmegaTerm (α :: Γ) γ)
    (c : Denote α) (E : TyEnv Γ) :
    evalPVOmega (.cons c E) (t.subst (substHead2 s₁ s₂)) =
      evalPVOmega (.cons (evalPVOmega (.cons c E) s₁) (.cons (evalPVOmega (.cons c E) s₂) E)) t := by
  rw [evalPVOmega_subst, evalSubst_substHead2]

private theorem strongMaj_substHead {Γ α σ τ} {cψ : Denote τ}
    {t : PVOmegaTerm (σ :: Γ) τ} {s : PVOmegaTerm (α :: Γ) σ} {c : Denote α} {E : TyEnv Γ}
    (h : StrongMaj τ cψ (evalPVOmega (.cons (evalPVOmega (.cons c E) s) E) t)) :
    StrongMaj τ cψ (evalPVOmega (.cons c E) (t.subst (substHead s))) := by
  rwa [evalPVOmega_subst_substHead]

private theorem strongMaj_substOne_tt_weaken {Γ α β} {cψ : Denote α}
    {y : Denote β} {ρ : TyEnv Γ} {t : PVOmegaTerm (.unit :: Γ) α}
    (h : StrongMaj α cψ (evalPVOmega (.cons PUnit.unit ρ) t)) :
    StrongMaj α cψ (evalPVOmega (.cons y ρ) ((t.substOne .tt).weaken)) := by
  rwa [evalPVOmega_weaken, evalPVOmega_substOne]

private theorem strongMaj_substSecond_weaken {Γ α β γ} {cψ : Denote γ}
    {y : Denote β} {ρ : TyEnv Γ} {s : PVOmegaTerm Γ α} {t : PVOmegaTerm (β :: α :: Γ) γ}
    (h : StrongMaj γ cψ (evalPVOmega (.cons y (.cons (evalPVOmega ρ s) ρ)) t)) :
    StrongMaj γ cψ (evalPVOmega (.cons y ρ) (t.subst (substSecond s.weaken))) := by
  rwa [evalPVOmega_subst, evalSubst_substSecond, evalPVOmega_weaken]

private theorem evalPVOmega_pullback_ren {Γ₁ Γ₂ Δ σ}
    {r : TyRen Γ₁ Δ} {θ : TySubst Δ Γ₂} {E : TyEnv Γ₂} {E' : TyEnv Γ₁}
    (hpull : (evalSubst θ E).pullback r = E') (t : PVOmegaTerm Γ₁ σ) :
    evalPVOmega E ((t.rename r).subst θ) = evalPVOmega E' t := by
  rw [evalPVOmega_subst, evalPVOmega_rename, hpull]

private theorem evalPVOmega_pullback_castTy {Γ₁ Γ₂ Δ σ τ}
    {r : TyRen Γ₁ Δ} {θ : TySubst Δ Γ₂} {E : TyEnv Γ₂} {E' : TyEnv Γ₁}
    (hpull : (evalSubst θ E).pullback r = E') (h : σ = τ) (t : PVOmegaTerm Γ₁ σ) :
    evalPVOmega E (((t.castTy h).rename r).subst θ) = castDenote h (evalPVOmega E' t) := by
  rw [evalPVOmega_subst, evalPVOmega_rename, evalPVOmega_castTy_eq, hpull]

private theorem strongMaj_substHead_castVar {Γ σ τ α}
    {h : σ = τ} {t : PVOmegaTerm (τ :: Γ) α} {c : Denote σ} {E : TyEnv Γ} {cψ : Denote α}
    (hcψ : StrongMaj α cψ (evalPVOmega (.cons (castDenote h c) E) t)) :
    StrongMaj α cψ (evalPVOmega (.cons c E) (t.subst (substHead ((PVOmegaTerm.var .vz).castTy h)))) := by
  rw [evalPVOmega_subst_substHead, evalPVOmega_castTy_eq]; exact hcψ

private theorem isMonotoneTerm_subst_head {Γ α σ τ}
    {t : PVOmegaTerm (σ :: Γ) τ} {s : PVOmegaTerm (α :: Γ) σ}
    (ht : IsMonotoneTerm t) (hs : IsMonotoneTerm s) :
    IsMonotoneTerm (t.subst (substHead s)) :=
  isMonotoneTerm_subst (isMonotoneTerm_substHead hs) ht

private theorem evalPVOmega_pair_eq {Γ α β} (E : TyEnv Γ) (a : PVOmegaTerm Γ α) (b : PVOmegaTerm Γ β) :
    evalPVOmega E (.pair a b) = (evalPVOmega E a, evalPVOmega E b) := rfl

private theorem strongMaj_castDenote_unit {α} (h : α = .unit) :
    StrongMaj α (castDenote h.symm PUnit.unit) (castDenote h.symm PUnit.unit) := by
  cases h; exact trivial

private theorem strongMaj_castCtx_substOne_tt_weaken {Γ α β δ}
    (hα : α = .unit) {y : Denote β} {ρ : TyEnv Γ} {t : PVOmegaTerm (α :: Γ) δ} {cψ : Denote δ}
    (h : StrongMaj δ cψ (evalPVOmega (.cons (castDenote hα.symm PUnit.unit) ρ) t)) :
    StrongMaj δ cψ (evalPVOmega (.cons y ρ) (((t.castCtx (congrArg (· :: Γ) hα)).substOne .tt).weaken)) := by
  cases hα; exact strongMaj_substOne_tt_weaken h

private def soundBFI_andI {Γ Δ} {φ ψ : BFIForm Γ}
    (s₁ : SoundBFI Γ Δ φ) (s₂ : SoundBFI Γ Δ ψ) : SoundBFI Γ Δ (.and φ ψ) :=
  let r₁ := s₁.real; let r₂ := s₂.real
  let n₁ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => (r₁.neg h).subst (substHead (.fst (.var .vz)))
  let n₂ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => (r₂.neg h).subst (substHead (.snd (.var .vz)))
  have hn1m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₁ h) := fun h =>
    isMonotoneTerm_subst_head (r₁.neg_mono h) (isMonotoneTerm_fst (isMonotoneTerm_var .vz))
  have hn2m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₂ h) := fun h =>
    isMonotoneTerm_subst_head (r₂.neg_mono h) (isMonotoneTerm_snd (isMonotoneTerm_var .vz))
  { real :=
      { pos := .pair r₁.pos r₂.pos
        neg := mergeNeg n₁ n₂
        pos_mono := isMonotoneTerm_pair r₁.pos_mono r₂.pos_mono
        neg_mono := isMonotoneTerm_mergeNeg hn1m hn2m }
    sound := fun ρ ρStar ws c hρ hws hcm hΔ =>
      let hEc := EnvStrongMaj.cons hcm (envStrongMaj_append hws (envStrongMaj_right_refl hρ))
      ⟨s₁.sound ρ ρStar ws c.1 hρ hws hcm.1 fun h cθ hcθ hcθm =>
        hΔ h cθ (strongMaj_mergeNeg_left n₁ n₂ h (strongMaj_substHead hcθ) (hn2m h hEc)) hcθm,
       s₂.sound ρ ρStar ws c.2 hρ hws hcm.2 fun h cθ hcθ hcθm =>
        hΔ h cθ (strongMaj_mergeNeg_right n₁ n₂ h (strongMaj_substHead hcθ) (hn1m h hEc)) hcθm⟩ }

private def soundBFI_orE {Γ Δ} {φ ψ χ : BFIForm Γ}
    (s : SoundBFI Γ Δ (.or φ ψ)) (s₁ : SoundBFI Γ (φ :: Δ) χ) (s₂ : SoundBFI Γ (ψ :: Δ) χ) :
    SoundBFI Γ Δ χ :=
  let r := s.real; let r₁ := s₁.real; let r₂ := s₂.real
  let p₁ : PVOmegaTerm (bfiCtx Δ) (bfiPosType χ) := r₁.pos.substOne (.fst r.pos)
  let p₂ : PVOmegaTerm (bfiCtx Δ) (bfiPosType χ) := r₂.pos.substOne (.snd r.pos)
  let cφT := substHeadHere r₁ (.fst r.pos)
  let cψT := substHeadHere r₂ (.snd r.pos)
  let n₀ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => (r.neg h).subst (substHead (.pair cφT cψT))
  let n₁ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => substHeadNeg r₁ (.fst r.pos) h
  let n₂ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => substHeadNeg r₂ (.snd r.pos) h
  have hp1m : IsMonotoneTerm p₁ := isMonotoneTerm_substOne r₁.pos_mono (isMonotoneTerm_fst r.pos_mono)
  have hp2m : IsMonotoneTerm p₂ := isMonotoneTerm_substOne r₂.pos_mono (isMonotoneTerm_snd r.pos_mono)
  have hcφm : IsMonotoneTerm cφT := isMonotoneTerm_substHeadHere r₁ (isMonotoneTerm_fst r.pos_mono)
  have hcψm : IsMonotoneTerm cψT := isMonotoneTerm_substHeadHere r₂ (isMonotoneTerm_snd r.pos_mono)
  have hn0m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₀ h) := fun h =>
    isMonotoneTerm_subst_head (r.neg_mono h) (isMonotoneTerm_pair hcφm hcψm)
  have hn1m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₁ h) := fun h =>
    isMonotoneTerm_substHeadNeg r₁ (isMonotoneTerm_fst r.pos_mono) h
  have hn2m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₂ h) := fun h =>
    isMonotoneTerm_substHeadNeg r₂ (isMonotoneTerm_snd r.pos_mono) h
  { real :=
      { pos := maxTerm (bfiPosType χ) p₁ p₂
        neg := mergeNeg n₀ (mergeNeg n₁ n₂)
        pos_mono := isMonotoneTerm_maxTerm hp1m hp2m
        neg_mono := isMonotoneTerm_mergeNeg hn0m (isMonotoneTerm_mergeNeg hn1m hn2m) }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ
      have hE := envStrongMaj_append hws (envStrongMaj_right_refl hρ)
      have hEc := EnvStrongMaj.cons hcm hE
      have hsm := r.pos_mono hE
      have hdisj : ∀ c₁ c₂,
          StrongMaj _ c₁ (evalPVOmega (.cons c (ws.append ρStar)) cφT) → StrongMaj _ c₁ c₁ →
          StrongMaj _ c₂ (evalPVOmega (.cons c (ws.append ρStar)) cψT) → StrongMaj _ c₂ c₂ →
          bfiMatrix ρ _ (evalPVOmega (ws.append ρStar) r.pos).1 c₁ ∨
          bfiMatrix ρ _ (evalPVOmega (ws.append ρStar) r.pos).2 c₂ := by
        intro c₁ c₂ hc1 hc1m hc2 hc2m
        apply s.sound ρ ρStar ws (c₁, c₂) hρ hws ⟨hc1m, hc2m⟩
        intro θ h cθ hcθ hcθm
        have hstep : StrongMaj (bfiNegType θ)
            (evalPVOmega (.cons (c₁, c₂) (ws.append ρStar)) (r.neg h))
            (evalPVOmega (.cons c (ws.append ρStar)) (n₀ h)) :=
          evalPVOmega_subst_substHead (r.neg h) (.pair cφT cψT) c (ws.append ρStar) ▸
            r.neg_mono h (.cons ⟨hc1, hc2⟩ hE)
        exact hΔ h cθ (strongMaj_mergeNeg_left n₀ (mergeNeg n₁ n₂) h (strongMaj_trans hcθ hstep)
          (isMonotoneTerm_mergeNeg hn1m hn2m h hEc)) hcθm
      change bfiMatrix ρ χ (evalPVOmega (ws.append ρStar) (maxTerm (bfiPosType χ) p₁ p₂)) c
      rw [evalPVOmega_maxTerm]
      by_cases hA : ∀ c₁,
          StrongMaj _ c₁ (evalPVOmega (.cons c (ws.append ρStar)) cφT) → StrongMaj _ c₁ c₁ →
          bfiMatrix ρ _ (evalPVOmega (ws.append ρStar) r.pos).1 c₁
      · have hχ1 : bfiMatrix ρ χ (evalPVOmega (ws.append ρStar) p₁) c := by
          change bfiMatrix ρ χ (evalPVOmega (ws.append ρStar) (r₁.pos.substOne (.fst r.pos))) c
          rw [evalPVOmega_substOne]
          apply s₁.sound ρ ρStar (.cons (evalPVOmega (ws.append ρStar) r.pos).1 ws) c hρ (.cons hsm.1 hws) hcm
          intro θ hm cθ hcθ hcθm
          cases hm with
          | here => exact hA cθ (strongMaj_substSecond_weaken hcθ) hcθm
          | there h =>
              exact hΔ h cθ (strongMaj_mergeNeg_right n₀ (mergeNeg n₁ n₂) h
                (strongMaj_mergeNeg_left n₁ n₂ h (strongMaj_substSecond_weaken hcθ) (hn2m h hEc))
                (hn0m h hEc)) hcθm
        exact bfiMatrix_mono_up ρ χ (strongMaj_le_maxVal_left (hp1m hE) (hp2m hE)) hχ1
      · have hnot : ∃ c₁,
            StrongMaj _ c₁ (evalPVOmega (.cons c (ws.append ρStar)) cφT) ∧ StrongMaj _ c₁ c₁ ∧
            ¬ bfiMatrix ρ _ (evalPVOmega (ws.append ρStar) r.pos).1 c₁ := by
          by_contra hall; apply hA; intro c₁ hc1 hc1m; by_contra hna; exact hall ⟨c₁, hc1, hc1m, hna⟩
        rcases hnot with ⟨c₁, hc1, hc1m, hnotA⟩
        have hχ2 : bfiMatrix ρ χ (evalPVOmega (ws.append ρStar) p₂) c := by
          change bfiMatrix ρ χ (evalPVOmega (ws.append ρStar) (r₂.pos.substOne (.snd r.pos))) c
          rw [evalPVOmega_substOne]
          apply s₂.sound ρ ρStar (.cons (evalPVOmega (ws.append ρStar) r.pos).2 ws) c hρ (.cons hsm.2 hws) hcm
          intro θ hm cθ hcθ hcθm
          cases hm with
          | here => exact (hdisj c₁ cθ hc1 hc1m (strongMaj_substSecond_weaken hcθ) hcθm).resolve_left hnotA
          | there h =>
              exact hΔ h cθ (strongMaj_mergeNeg_right n₀ (mergeNeg n₁ n₂) h
                (strongMaj_mergeNeg_right n₁ n₂ h (strongMaj_substSecond_weaken hcθ) (hn1m h hEc))
                (hn0m h hEc)) hcθm
        exact bfiMatrix_mono_up ρ χ (strongMaj_le_maxVal_right (hp1m hE) (hp2m hE)) hχ2 }

private def soundBFI_impI {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ ψ : BFIForm Γ}
    (s : SoundBFI Γ (φ :: Δ) ψ) : SoundBFI Γ Δ (.impl φ ψ) where
  real :=
    { pos := .pair (.lam s.real.pos) (.lam (.lam (s.real.neg .here)))
      neg := fun h => (s.real.neg (.there h)).subst (substHead2 (.snd (.var .vz)) (.fst (.var .vz)))
      pos_mono := isMonotoneTerm_pair (isMonotoneTerm_lam s.real.pos_mono)
        (isMonotoneTerm_lam (isMonotoneTerm_lam (s.real.neg_mono .here)))
      neg_mono := fun h => isMonotoneTerm_subst
        (isMonotoneTerm_substHead2 (isMonotoneTerm_snd (isMonotoneTerm_var .vz))
          (isMonotoneTerm_fst (isMonotoneTerm_var .vz))) (s.real.neg_mono (.there h)) }
  sound := fun ρ ρStar ws be hρ hws _ hΔ b' e' hb' hb'm he' he'm hφ =>
    let hE := envStrongMaj_append hws (envStrongMaj_right_refl hρ)
    s.sound ρ ρStar (.cons b' ws) e' hρ (.cons hb'm hws) he'm fun {χ} hm cχ hcχ hcχm => by
      cases hm with
      | here => exact hφ cχ hcχ hcχm
      | there h =>
          have hmono : StrongMaj (bfiNegType χ)
              (evalPVOmega (.cons e' (.cons b' (ws.append ρStar))) (s.real.neg (.there h)))
              (evalPVOmega (.cons be (ws.append ρStar))
                ((s.real.neg (.there h)).subst (substHead2 (.snd (.var .vz)) (.fst (.var .vz))))) := by
            rw [evalPVOmega_subst_substHead2]
            exact s.real.neg_mono (.there h) (.cons he' (.cons hb' hE))
          exact hΔ h cχ (strongMaj_trans hcχ hmono) hcχm

private def soundBFI_impE {Γ Δ} {φ ψ : BFIForm Γ}
    (s₁ : SoundBFI Γ Δ (.impl φ ψ)) (s₂ : SoundBFI Γ Δ φ) : SoundBFI Γ Δ ψ :=
  let r₁ := s₁.real; let r₂ := s₂.real
  let cφTerm : PVOmegaTerm (bfiNegType ψ :: bfiCtx Δ) (bfiNegType φ) :=
    .app (.app (.snd r₁.pos.weaken) r₂.pos.weaken) (.var .vz)
  let n₁ := fun {χ : BFIForm Γ} (h : MemIdx χ Δ) => (r₁.neg h).subst (substHead (.pair r₂.pos.weaken (.var .vz)))
  let n₂ := fun {χ : BFIForm Γ} (h : MemIdx χ Δ) => (r₂.neg h).subst (substHead cφTerm)
  have hcφm : IsMonotoneTerm cφTerm := isMonotoneTerm_app
    (isMonotoneTerm_app (isMonotoneTerm_snd (isMonotoneTerm_weaken r₁.pos_mono)) (isMonotoneTerm_weaken r₂.pos_mono))
    (isMonotoneTerm_var .vz)
  have hn1m : ∀ {χ} (h : MemIdx χ Δ), IsMonotoneTerm (n₁ h) := fun h =>
    isMonotoneTerm_subst_head (r₁.neg_mono h)
      (isMonotoneTerm_pair (isMonotoneTerm_weaken r₂.pos_mono) (isMonotoneTerm_var .vz))
  have hn2m : ∀ {χ} (h : MemIdx χ Δ), IsMonotoneTerm (n₂ h) := fun h =>
    isMonotoneTerm_subst_head (r₂.neg_mono h) hcφm
  { real :=
      { pos := .app (.fst r₁.pos) r₂.pos
        neg := mergeNeg n₁ n₂
        pos_mono := isMonotoneTerm_app (isMonotoneTerm_fst r₁.pos_mono) r₂.pos_mono
        neg_mono := isMonotoneTerm_mergeNeg hn1m hn2m }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ
      have hE := envStrongMaj_append hws (envStrongMaj_right_refl hρ)
      have hEc := EnvStrongMaj.cons hcm hE
      have hb₂m := r₂.pos_mono hE
      have himp := s₁.sound ρ ρStar ws (evalPVOmega (ws.append ρStar) r₂.pos, c) hρ hws ⟨hb₂m, hcm⟩
        fun h cχ hcχ hcχm => hΔ h cχ (strongMaj_mergeNeg_left n₁ n₂ h
          (by rw [evalPVOmega_subst_substHead, evalPVOmega_pair_eq, evalPVOmega_weaken]; exact hcχ)
          (hn2m h hEc)) hcχm
      change bfiMatrix ρ ψ ((evalPVOmega (ws.append ρStar) r₁.pos).1 (evalPVOmega (ws.append ρStar) r₂.pos)) c
      apply himp (evalPVOmega (ws.append ρStar) r₂.pos) c hb₂m hb₂m hcm hcm
      intro cφ hcφ hcφm'
      apply s₂.sound ρ ρStar ws cφ hρ hws hcφm'
      intro χ h cχ hcχ hcχm
      have hcφ' : StrongMaj (bfiNegType φ) cφ (evalPVOmega (.cons c (ws.append ρStar)) cφTerm) := by
        change StrongMaj (bfiNegType φ) cφ
          ((evalPVOmega (.cons c (ws.append ρStar)) r₁.pos.weaken).2
            (evalPVOmega (.cons c (ws.append ρStar)) r₂.pos.weaken) c)
        rw [evalPVOmega_weaken, evalPVOmega_weaken]
        exact hcφ
      have hstep : StrongMaj (bfiNegType χ)
          (evalPVOmega (.cons cφ (ws.append ρStar)) (r₂.neg h))
          (evalPVOmega (.cons c (ws.append ρStar)) (n₂ h)) :=
        evalPVOmega_subst_substHead (r₂.neg h) cφTerm c (ws.append ρStar) ▸ r₂.neg_mono h (.cons hcφ' hE)
      exact hΔ h cχ (strongMaj_mergeNeg_right n₁ n₂ h (strongMaj_trans hcχ hstep) (hn1m h hEc)) hcχm }

private def soundBFI_allI {Γ : TyCtx} {Δ : List (BFIForm Γ)} {σ : SimpleType} {φ : BFIForm (σ :: Γ)}
    (s : SoundBFI (σ :: Γ) (Δ.map BFIForm.weaken) φ) : SoundBFI Γ Δ (.all σ φ) :=
  let r := s.real
  let hwk := bfiPosTypes_map_weaken (τ := σ) Δ
  let hctx := congrArg (· ++ σ :: Γ) hwk
  let hnc := congrArg (bfiNegType φ :: ·) hctx
  let sw : TyRen (Δ.map bfiPosType ++ σ :: Γ) (σ :: bfiCtx Δ) := swapToFront (Δ.map bfiPosType) σ Γ
  let sub : TySubst (bfiNegType φ :: σ :: bfiCtx Δ) (.prod σ (bfiNegType φ) :: bfiCtx Δ) :=
    substHead2 (.snd (.var .vz)) (.fst (.var .vz))
  { real :=
      { pos := .lam ((r.pos.castCtx hctx).rename sw)
        neg := fun {χ} h => liftNeg hnc (bfiNegType_weaken χ) (TyRen.lift sw) sub (r.neg (h.map BFIForm.weaken))
        pos_mono := isMonotoneTerm_lam (isMonotoneTerm_rename _ (isMonotoneTerm_castCtx _ r.pos_mono))
        neg_mono := fun _ => isMonotoneTerm_liftNeg
          (isMonotoneTerm_substHead2 (isMonotoneTerm_snd (isMonotoneTerm_var .vz))
            (isMonotoneTerm_fst (isMonotoneTerm_var .vz))) (r.neg_mono _) }
    sound := by
      intro ρ ρStar ws xc hρ hws hcm hΔ x' hx' _ x hxx'
      have hρm := envStrongMaj_right_refl hρ
      have hpos_eq := (evalPVOmega_swapToFront ws x' ρStar (r.pos.castCtx hctx)).trans
        (evalPVOmega_castCtx_prefix hwk hctx ws (.cons x' ρStar) r.pos)
      change bfiMatrix (.cons x ρ) φ (evalPVOmega (.cons x' (ws.append ρStar)) _) xc.2
      rw [hpos_eq]
      apply s.sound (.cons x ρ) (.cons x' ρStar) (castEnv hwk.symm ws) xc.2
        (.cons hxx' hρ) (envStrongMaj_castEnv _ hws) hcm.2
      intro ψ hm cψ hcψ hcψm
      obtain ⟨χ, hχm, rfl, rfl⟩ := memIdx_map_inv (BFIForm.weaken (τ := σ)) hm
      exact bfiMatrix_weaken_mapped ρ x ws hχm cψ <| by
        have hn := bfiNegType_weaken (τ := σ) χ
        have hev := (evalPVOmega_subst_substHead2
            ((((r.neg (hχm.map BFIForm.weaken)).castCtx hnc).castTy hn).rename (TyRen.lift sw))
            (.snd (.var .vz)) (.fst (.var .vz)) xc (ws.append ρStar)).trans <|
          (evalPVOmega_rename _ _ _).trans <|
          (evalPVOmega_castTy_eq hn _ _).trans <|
          congrArg (castDenote hn) <|
            (congrArg (evalPVOmega · _) (pullback_lift_swapToFront xc.2 ws xc.1 ρStar)).trans
              (evalPVOmega_castCtx_cons_prefix hwk _ xc.2 ws (.cons xc.1 ρStar) _)
        exact hΔ hχm _
          (hev ▸ strongMaj_castDenote hn (strongMaj_trans hcψ
            (r.neg_mono (hχm.map BFIForm.weaken)
              (.cons hcm.2 (envStrongMaj_append (envStrongMaj_castEnv _ hws) (.cons hx' hρm))))))
          (strongMaj_castDenote hn hcψm) }

private def soundBFI_allE {Γ Δ} {σ : SimpleType} {φ : BFIForm (σ :: Γ)}
    (s : SoundBFI Γ Δ (.all σ φ)) (t : PVOmegaTerm Γ σ) : SoundBFI Γ Δ (φ.substOne t) :=
  let r := s.real
  let tW := (majorizeTerm t).rename (dropPrefixRen (Δ.map bfiPosType) Γ)
  have htWm : IsMonotoneTerm tW := isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm t)
  have hty := bfiTypes_substOne t φ
  { real :=
      { pos := (PVOmegaTerm.app r.pos tW).castTy hty.1.symm
        neg := fun h => (r.neg h).subst (substHead (.pair tW.weaken ((PVOmegaTerm.var .vz).castTy hty.2)))
        pos_mono := isMonotoneTerm_castTy _ (isMonotoneTerm_app r.pos_mono htWm)
        neg_mono := fun h => isMonotoneTerm_subst_head (r.neg_mono h)
          (isMonotoneTerm_pair (isMonotoneTerm_weaken htWm) (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz))) }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ
      have htMaj := pvOmega_strong_majorizability t hρ
      have htStar := strongMaj_right_refl htMaj.1
      have htW_eq := evalPVOmega_dropPrefix ws ρStar (majorizeTerm t)
      have hall := s.sound ρ ρStar ws (evalPVOmega ρStar (majorizeTerm t), castDenote hty.2 c) hρ hws
        ⟨htStar, strongMaj_castDenote hty.2 hcm⟩ fun h cχ hcχ hcχm =>
          hΔ h cχ (by
            rw [evalPVOmega_subst_substHead, evalPVOmega_pair_eq, evalPVOmega_weaken, htW_eq, evalPVOmega_castTy_eq]
            exact hcχ) hcχm
      have hinst := hall (evalPVOmega ρStar (majorizeTerm t)) htStar htStar (evalPVOmega ρ t) htMaj.1
      refine (bfiMatrix_substOne t ρ φ _ c).mpr ?_
      change bfiMatrix (.cons (evalPVOmega ρ t) ρ) φ
        (castDenote hty.1 (evalPVOmega (ws.append ρStar) ((PVOmegaTerm.app r.pos tW).castTy hty.1.symm)))
        (castDenote hty.2 c)
      rw [evalPVOmega_castTy_eq, castDenote_symm_cancel]
      change bfiMatrix _ φ ((evalPVOmega (ws.append ρStar) r.pos) (evalPVOmega (ws.append ρStar) tW)) _
      rw [htW_eq]; exact hinst }

private def soundBFI_exI {Γ Δ} {σ : SimpleType} {φ : BFIForm (σ :: Γ)}
    (t : PVOmegaTerm Γ σ) (s : SoundBFI Γ Δ (φ.substOne t)) : SoundBFI Γ Δ (.ex σ φ) :=
  let r := s.real
  let tW := (majorizeTerm t).rename (dropPrefixRen (Δ.map bfiPosType) Γ)
  have htWm : IsMonotoneTerm tW := isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm t)
  have hty := bfiTypes_substOne t φ
  { real :=
      { pos := .pair tW (r.pos.castTy hty.1)
        neg := fun h => (r.neg h).subst (substHead ((PVOmegaTerm.var .vz).castTy hty.2.symm))
        pos_mono := isMonotoneTerm_pair htWm (isMonotoneTerm_castTy _ r.pos_mono)
        neg_mono := fun h => isMonotoneTerm_subst_head (r.neg_mono h)
          (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz)) }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ
      have htMaj := pvOmega_strong_majorizability t hρ
      have htW_eq := evalPVOmega_dropPrefix ws ρStar (majorizeTerm t)
      have hsub := s.sound ρ ρStar ws (castDenote hty.2.symm c) hρ hws (strongMaj_castDenote hty.2.symm hcm)
        fun h cχ hcχ hcχm => hΔ h cχ (strongMaj_substHead_castVar hcχ) hcχm
      have hsub' := (bfiMatrix_substOne t ρ φ _ _).mp hsub
      rw [castDenote_symm_cancel] at hsub'
      refine ⟨evalPVOmega ρ t, ?_, ?_⟩
      · change StrongMaj σ (evalPVOmega ρ t) (evalPVOmega (ws.append ρStar) tW)
        rw [htW_eq]; exact htMaj.1
      · change bfiMatrix (.cons (evalPVOmega ρ t) ρ) φ (evalPVOmega (ws.append ρStar) (r.pos.castTy hty.1)) c
        rw [evalPVOmega_castTy_eq]; exact hsub' }

private def soundBFI_exE {Γ Δ} {σ : SimpleType} {φ : BFIForm (σ :: Γ)}
    {χ : BFIForm Γ} (s₁ : SoundBFI Γ Δ (.ex σ φ))
    (s₂ : SoundBFI (σ :: Γ) (φ :: Δ.map BFIForm.weaken) χ.weaken) : SoundBFI Γ Δ χ :=
  let r₁ := s₁.real; let r₂ := s₂.real
  let hwk := bfiPosTypes_map_weaken (τ := σ) Δ
  let hnw := bfiNegType_weaken (τ := σ) χ
  let hpw := bfiPosType_weaken (τ := σ) χ
  let hctx := congrArg (bfiPosType φ :: ·) (congrArg (· ++ σ :: Γ) hwk)
  let hnc := congrArg₂ List.cons hnw hctx
  let sw : TyRen (bfiPosType φ :: Δ.map bfiPosType ++ σ :: Γ) (σ :: bfiPosType φ :: bfiCtx Δ) :=
    swapToFront (bfiPosType φ :: Δ.map bfiPosType) σ Γ
  let p₂Moved := ((r₂.pos.castCtx hctx).castTy hpw).rename sw
  let sub3 : TySubst (bfiNegType χ :: σ :: bfiPosType φ :: bfiCtx Δ) (bfiNegType χ :: bfiCtx Δ) :=
    substHead3 (PVOmegaTerm.var .vz) (PVOmegaTerm.fst r₁.pos).weaken (PVOmegaTerm.snd r₁.pos).weaken
  have hsub3m : ∀ {α} (v : TyVar (bfiNegType χ :: σ :: bfiPosType φ :: bfiCtx Δ) α), IsMonotoneTerm (sub3 v) :=
    isMonotoneTerm_substHead3 (isMonotoneTerm_var .vz)
      (isMonotoneTerm_weaken (isMonotoneTerm_fst r₁.pos_mono))
      (isMonotoneTerm_weaken (isMonotoneTerm_snd r₁.pos_mono))
  let cφTerm := (((r₂.neg .here).castCtx hnc).rename (TyRen.lift sw)).subst sub3
  let n₁ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => (r₁.neg h).subst (substHead cφTerm)
  let n₂ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) =>
    liftNeg hnc (bfiNegType_weaken θ) (TyRen.lift sw) sub3 (r₂.neg (.there (h.map BFIForm.weaken)))
  have hcφm : IsMonotoneTerm cφTerm :=
    isMonotoneTerm_subst hsub3m (isMonotoneTerm_rename _ (isMonotoneTerm_castCtx _ (r₂.neg_mono .here)))
  have hn1m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₁ h) := fun h =>
    isMonotoneTerm_subst_head (r₁.neg_mono h) hcφm
  have hn2m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₂ h) := fun _ =>
    isMonotoneTerm_liftNeg hsub3m (r₂.neg_mono _)
  { real :=
      { pos := p₂Moved.subst (TySubst.two (.fst r₁.pos) (.snd r₁.pos))
        neg := mergeNeg n₁ n₂
        pos_mono := isMonotoneTerm_subst (isMonotoneTerm_two (isMonotoneTerm_fst r₁.pos_mono)
          (isMonotoneTerm_snd r₁.pos_mono))
          (isMonotoneTerm_rename _ (isMonotoneTerm_castTy _ (isMonotoneTerm_castCtx _ r₂.pos_mono)))
        neg_mono := isMonotoneTerm_mergeNeg hn1m hn2m }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ
      have hE := envStrongMaj_append hws (envStrongMaj_right_refl hρ)
      have hEc := EnvStrongMaj.cons hcm hE
      have hs1m := r₁.pos_mono hE
      let xStar := (evalPVOmega (ws.append ρStar) r₁.pos).1
      let bφStar := (evalPVOmega (ws.append ρStar) r₁.pos).2
      have hex : bfiMatrix ρ (.ex σ φ) (xStar, bφStar) (evalPVOmega (.cons c (ws.append ρStar)) cφTerm) := by
        apply s₁.sound ρ ρStar ws (evalPVOmega (.cons c (ws.append ρStar)) cφTerm) hρ hws (hcφm hEc)
        intro θ h cθ hcθ hcθm
        exact hΔ h cθ (strongMaj_mergeNeg_left n₁ n₂ h (strongMaj_substHead hcθ) (hn2m h hEc)) hcθm
      rcases hex with ⟨x, hxx, hφsat⟩
      have hpull : (evalSubst sub3 (.cons c (ws.append ρStar))).pullback (TyRen.lift sw) =
          .cons c (.cons bφStar (ws.append (.cons xStar ρStar))) := by
        rw [evalSubst_substHead3, evalPVOmega_weaken, evalPVOmega_weaken]
        exact pullback_lift_swapToFront c (.cons bφStar ws) xStar ρStar
      have h₂ := s₂.sound (.cons x ρ) (.cons xStar ρStar) (.cons bφStar (castEnv hwk.symm ws))
        (castDenote hnw.symm c) (.cons hxx hρ) (.cons hs1m.2 (envStrongMaj_castEnv _ hws))
        (strongMaj_castDenote hnw.symm hcm) fun {ψ} hm => by
          cases hm with
          | here =>
              intro cψ hcψ _
              have hev := (evalPVOmega_pullback_ren hpull ((r₂.neg .here).castCtx hnc)).trans
                (evalPVOmega_castCtx_cons2_prefix hnw rfl hwk hnc c bφStar ws (.cons xStar ρStar) _)
              exact bfiMatrix_mono_down (.cons x ρ) φ (hev.symm ▸ hcψ) hφsat
          | there hm' =>
              intro cψ hcψ hcψm
              obtain ⟨θ, hθm, rfl, rfl⟩ := memIdx_map_inv (BFIForm.weaken (τ := σ)) hm'
              exact bfiMatrix_weaken_mapped ρ x ws hθm cψ <| by
                have hnθ := bfiNegType_weaken (τ := σ) θ
                have hev := (evalPVOmega_pullback_castTy hpull hnθ
                    ((r₂.neg (.there (hθm.map BFIForm.weaken))).castCtx hnc)).trans <|
                  congrArg (castDenote hnθ)
                    (evalPVOmega_castCtx_cons2_prefix hnw rfl hwk hnc c bφStar ws (.cons xStar ρStar) _)
                exact hΔ hθm _ (strongMaj_mergeNeg_right n₁ n₂ hθm
                  (hev.symm ▸ strongMaj_castDenote hnθ hcψ) (hn1m hθm hEc)) (strongMaj_castDenote hnθ hcψm)
      have h₂' := (bfiMatrix_weaken x ρ χ _ _).mp h₂
      rw [castDenote_symm_cancel] at h₂'
      have hpos_eq : evalPVOmega (ws.append ρStar) (p₂Moved.subst (TySubst.two (.fst r₁.pos) (.snd r₁.pos))) =
          castDenote hpw (evalPVOmega ((TyEnv.cons bφStar (castEnv hwk.symm ws)).append
            (.cons xStar ρStar)) r₂.pos) := by
        rw [evalPVOmega_subst, evalSubst_two]
        exact (evalPVOmega_swapToFront (L := bfiPosType φ :: Δ.map bfiPosType)
          (.cons bφStar ws) xStar ρStar ((r₂.pos.castCtx hctx).castTy hpw)).trans <|
          (evalPVOmega_castTy_eq hpw _ _).trans <|
          congrArg (castDenote hpw) (evalPVOmega_castCtx_cons_prefix hwk hctx bφStar ws (.cons xStar ρStar) r₂.pos)
      exact hpos_eq.symm ▸ h₂' }

private def soundBFI_ballI {Γ Δ} {σ : SimpleType}
    (bd : PVOmegaTerm Γ σ) {φ : BFIForm (σ :: Γ)}
    (s : SoundBFI (σ :: Γ) (.maj σ (.var .vz) bd.weaken :: Δ.map BFIForm.weaken) φ) :
    SoundBFI Γ Δ (.ball σ bd φ) :=
  let r := s.real
  let hwk := bfiPosTypes_map_weaken (τ := σ) Δ
  let hctx := congrArg (SimpleType.unit :: ·) (congrArg (· ++ σ :: Γ) hwk)
  let hnc := congrArg (bfiNegType φ :: ·) hctx
  let bdW := (majorizeTerm bd).rename (dropPrefixRen (Δ.map bfiPosType) Γ)
  have hbdWm : IsMonotoneTerm bdW := isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm bd)
  let sw : TyRen (.unit :: Δ.map bfiPosType ++ σ :: Γ) (σ :: .unit :: bfiCtx Δ) :=
    swapToFront (.unit :: Δ.map bfiPosType) σ Γ
  let pMoved := (r.pos.castCtx hctx).rename sw
  let subB : TySubst (bfiNegType φ :: σ :: .unit :: bfiCtx Δ) (bfiNegType φ :: bfiCtx Δ) :=
    substHead3 (PVOmegaTerm.var .vz) bdW.weaken .tt
  { real :=
      { pos := pMoved.subst (TySubst.two bdW .tt)
        neg := fun {χ} h =>
          liftNeg hnc (bfiNegType_weaken χ) (TyRen.lift sw) subB (r.neg (.there (h.map BFIForm.weaken)))
        pos_mono := isMonotoneTerm_subst (isMonotoneTerm_two hbdWm isMonotoneTerm_tt)
          (isMonotoneTerm_rename _ (isMonotoneTerm_castCtx _ r.pos_mono))
        neg_mono := fun _ => isMonotoneTerm_liftNeg
          (isMonotoneTerm_substHead3 (isMonotoneTerm_var .vz) (isMonotoneTerm_weaken hbdWm) isMonotoneTerm_tt)
          (r.neg_mono _) }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ x hxb
      have hbdMaj := pvOmega_strong_majorizability bd hρ
      have hbdW_eq := evalPVOmega_dropPrefix ws ρStar (majorizeTerm bd)
      have hpos_eq : evalPVOmega (ws.append ρStar) (pMoved.subst (TySubst.two bdW .tt)) =
          evalPVOmega ((TyEnv.cons PUnit.unit (castEnv hwk.symm ws)).append
            (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)) r.pos := by
        rw [evalPVOmega_subst, evalSubst_two, hbdW_eq]
        exact (evalPVOmega_swapToFront (L := .unit :: Δ.map bfiPosType) (.cons (PUnit.unit : Denote .unit) ws)
          (evalPVOmega ρStar (majorizeTerm bd)) ρStar (r.pos.castCtx hctx)).trans
          (evalPVOmega_castCtx_cons_prefix (α := .unit) hwk _ PUnit.unit ws (.cons _ ρStar) r.pos)
      change bfiMatrix (.cons x ρ) φ (evalPVOmega (ws.append ρStar) (pMoved.subst (TySubst.two bdW .tt))) c
      rw [hpos_eq]
      apply s.sound (.cons x ρ) (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)
        (.cons PUnit.unit (castEnv hwk.symm ws)) c (.cons (strongMaj_trans hxb hbdMaj.1) hρ)
        (.cons trivial (envStrongMaj_castEnv _ hws)) hcm
      intro ψ hm
      cases hm with
      | here =>
          intro _ _ _
          change StrongMaj σ x (evalPVOmega (.cons x ρ) bd.weaken)
          rw [evalPVOmega_weaken]; exact hxb
      | there hm' =>
          intro cψ hcψ hcψm
          obtain ⟨χ, hχm, rfl, rfl⟩ := memIdx_map_inv (BFIForm.weaken (τ := σ)) hm'
          exact bfiMatrix_weaken_mapped ρ x ws hχm cψ <| by
            have hnχ := bfiNegType_weaken (τ := σ) χ
            have hpull : (evalSubst subB (.cons c (ws.append ρStar))).pullback (TyRen.lift sw) =
                .cons c ((TyEnv.cons (PUnit.unit : Denote .unit) ws).append
                  (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)) := by
              rw [evalSubst_substHead3, evalPVOmega_weaken, hbdW_eq]
              exact pullback_lift_swapToFront (L := .unit :: Δ.map bfiPosType)
                c (.cons (PUnit.unit : Denote .unit) ws) (evalPVOmega ρStar (majorizeTerm bd)) ρStar
            have hev := (evalPVOmega_pullback_castTy hpull hnχ
                ((r.neg (.there (hχm.map BFIForm.weaken))).castCtx hnc)).trans <|
              congrArg (castDenote hnχ)
                (evalPVOmega_castCtx_cons2_prefix (α₁ := bfiNegType φ) (β₁ := .unit)
                  rfl rfl hwk hnc c PUnit.unit ws (.cons _ ρStar) _)
            exact hΔ hχm _ (hev ▸ strongMaj_castDenote hnχ hcψ) (strongMaj_castDenote hnχ hcψm) }

private def soundBFI_castMerge {Γ Δ} {A B C : BFIForm Γ}
    (hp : bfiPosType A = bfiPosType C) (hn : bfiNegType C = bfiNegType A) (hbneg : bfiNegType B = .unit)
    (s₁ : SoundBFI Γ Δ A) (s₂ : SoundBFI Γ Δ B)
    (hC : ∀ ρ b₁ b₂ c,
      bfiMatrix ρ B b₂ (castDenote hbneg.symm PUnit.unit) →
      bfiMatrix ρ A b₁ (castDenote hn c) →
      bfiMatrix ρ C (castDenote hp b₁) c) :
    SoundBFI Γ Δ C :=
  let r₁ := s₁.real; let r₂ := s₂.real
  let n₁ := fun {ψ : BFIForm Γ} (h : MemIdx ψ Δ) => (r₁.neg h).subst (substHead ((PVOmegaTerm.var .vz).castTy hn))
  let n₂ := fun {ψ : BFIForm Γ} (h : MemIdx ψ Δ) =>
    (((r₂.neg h).castCtx (congrArg (· :: bfiCtx Δ) hbneg)).substOne .tt).weaken
  have hn1m : ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (n₁ h) := fun h =>
    isMonotoneTerm_subst_head (r₁.neg_mono h) (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz))
  have hn2m : ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (n₂ h) := fun h =>
    isMonotoneTerm_weaken (isMonotoneTerm_substOne (isMonotoneTerm_castCtx _ (r₂.neg_mono h)) isMonotoneTerm_tt)
  { real :=
      { pos := r₁.pos.castTy hp
        neg := mergeNeg n₁ n₂
        pos_mono := isMonotoneTerm_castTy _ r₁.pos_mono
        neg_mono := isMonotoneTerm_mergeNeg hn1m hn2m }
    sound := fun ρ ρStar ws c hρ hws hcm hΔ =>
      let hEc := EnvStrongMaj.cons hcm (envStrongMaj_append hws (envStrongMaj_right_refl hρ))
      let hm := s₂.sound ρ ρStar ws (castDenote hbneg.symm PUnit.unit) hρ hws
        (strongMaj_castDenote_unit hbneg) fun h cψ hcψ hcψm =>
          hΔ h cψ (strongMaj_mergeNeg_right n₁ n₂ h
            (strongMaj_castCtx_substOne_tt_weaken hbneg hcψ) (hn1m h hEc)) hcψm
      let hA := s₁.sound ρ ρStar ws (castDenote hn c) hρ hws (strongMaj_castDenote hn hcm)
        fun h cψ hcψ hcψm =>
          hΔ h cψ (strongMaj_mergeNeg_left n₁ n₂ h (strongMaj_substHead_castVar hcψ) (hn2m h hEc)) hcψm
      (evalPVOmega_castTy_eq hp (ws.append ρStar) r₁.pos).symm ▸ hC ρ _ _ c hm hA }

private def soundBFI_ballE {Γ Δ} {σ : SimpleType} {bd : PVOmegaTerm Γ σ} {φ : BFIForm (σ :: Γ)}
    (s : SoundBFI Γ Δ (.ball σ bd φ)) (t : PVOmegaTerm Γ σ) (sm : SoundBFI Γ Δ (.maj σ t bd)) :
    SoundBFI Γ Δ (φ.substOne t) :=
  have hty := bfiTypes_substOne t φ
  soundBFI_castMerge hty.1.symm hty.2 rfl s sm fun ρ _ _ c hm hball =>
    (bfiMatrix_substOne t ρ φ _ c).mpr <| (castDenote_symm_cancel hty.1 _).symm ▸ hball (evalPVOmega ρ t) hm

private def soundBFI_bexI {Γ Δ} {σ : SimpleType} {bd : PVOmegaTerm Γ σ} {φ : BFIForm (σ :: Γ)}
    (t : PVOmegaTerm Γ σ) (sm : SoundBFI Γ Δ (.maj σ t bd)) (s : SoundBFI Γ Δ (φ.substOne t)) :
    SoundBFI Γ Δ (.bex σ bd φ) :=
  have hty := bfiTypes_substOne t φ
  soundBFI_castMerge hty.1 hty.2.symm rfl s sm fun ρ _ _ c hm hd =>
    ⟨evalPVOmega ρ t, hm, castDenote_symm_cancel hty.2 c ▸ (bfiMatrix_substOne t ρ φ _ _).mp hd⟩

private def soundBFI_bexE {Γ Δ} {σ : SimpleType}
    {bd : PVOmegaTerm Γ σ} {φ : BFIForm (σ :: Γ)} {χ : BFIForm Γ}
    (s₁ : SoundBFI Γ Δ (.bex σ bd φ))
    (s₂ : SoundBFI (σ :: Γ) (.maj σ (.var .vz) bd.weaken :: φ :: Δ.map BFIForm.weaken) χ.weaken) :
    SoundBFI Γ Δ χ :=
  let r₁ := s₁.real; let r₂ := s₂.real
  let hwk := bfiPosTypes_map_weaken (τ := σ) Δ
  let hnw := bfiNegType_weaken (τ := σ) χ
  let hpw := bfiPosType_weaken (τ := σ) χ
  let hctx := congrArg (SimpleType.unit :: bfiPosType φ :: ·) (congrArg (· ++ σ :: Γ) hwk)
  let hnc := congrArg₂ List.cons hnw hctx
  let bdW := (majorizeTerm bd).rename (dropPrefixRen (Δ.map bfiPosType) Γ)
  have hbdWm : IsMonotoneTerm bdW := isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm bd)
  let sw : TyRen (.unit :: bfiPosType φ :: Δ.map bfiPosType ++ σ :: Γ)
      (σ :: .unit :: bfiPosType φ :: bfiCtx Δ) :=
    swapToFront (.unit :: bfiPosType φ :: Δ.map bfiPosType) σ Γ
  let pMoved := ((r₂.pos.castCtx hctx).castTy hpw).rename sw
  let sub4 : TySubst (bfiNegType χ :: σ :: .unit :: bfiPosType φ :: bfiCtx Δ) (bfiNegType χ :: bfiCtx Δ) :=
    substHead4 (PVOmegaTerm.var .vz) bdW.weaken .tt r₁.pos.weaken
  have hsub4m : ∀ {α} (v : TyVar (bfiNegType χ :: σ :: .unit :: bfiPosType φ :: bfiCtx Δ) α),
      IsMonotoneTerm (sub4 v) :=
    isMonotoneTerm_substHead4 (isMonotoneTerm_var .vz)
      (isMonotoneTerm_weaken hbdWm) isMonotoneTerm_tt (isMonotoneTerm_weaken r₁.pos_mono)
  let cφTerm := (((r₂.neg (.there .here)).castCtx hnc).rename (TyRen.lift sw)).subst sub4
  let n₁ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) => (r₁.neg h).subst (substHead cφTerm)
  let n₂ := fun {θ : BFIForm Γ} (h : MemIdx θ Δ) =>
    liftNeg hnc (bfiNegType_weaken θ) (TyRen.lift sw) sub4 (r₂.neg (.there (.there (h.map BFIForm.weaken))))
  have hcφm : IsMonotoneTerm cφTerm := isMonotoneTerm_subst hsub4m
    (isMonotoneTerm_rename _ (isMonotoneTerm_castCtx _ (r₂.neg_mono (.there .here))))
  have hn1m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₁ h) := fun h =>
    isMonotoneTerm_subst_head (r₁.neg_mono h) hcφm
  have hn2m : ∀ {θ} (h : MemIdx θ Δ), IsMonotoneTerm (n₂ h) := fun _ =>
    isMonotoneTerm_liftNeg hsub4m (r₂.neg_mono _)
  { real :=
      { pos := pMoved.subst (substThree bdW .tt r₁.pos)
        neg := mergeNeg n₁ n₂
        pos_mono := isMonotoneTerm_subst (isMonotoneTerm_substThree hbdWm isMonotoneTerm_tt r₁.pos_mono)
          (isMonotoneTerm_rename _ (isMonotoneTerm_castTy _ (isMonotoneTerm_castCtx _ r₂.pos_mono)))
        neg_mono := isMonotoneTerm_mergeNeg hn1m hn2m }
    sound := by
      intro ρ ρStar ws c hρ hws hcm hΔ
      have hE := envStrongMaj_append hws (envStrongMaj_right_refl hρ)
      have hEc := EnvStrongMaj.cons hcm hE
      have hs1m := r₁.pos_mono hE
      have hbdMaj := pvOmega_strong_majorizability bd hρ
      have hbdW_eq := evalPVOmega_dropPrefix ws ρStar (majorizeTerm bd)
      let bφStar := evalPVOmega (ws.append ρStar) r₁.pos
      have hbex : bfiMatrix ρ (.bex σ bd φ) bφStar (evalPVOmega (.cons c (ws.append ρStar)) cφTerm) := by
        apply s₁.sound ρ ρStar ws (evalPVOmega (.cons c (ws.append ρStar)) cφTerm) hρ hws (hcφm hEc)
        intro θ h cθ hcθ hcθm
        exact hΔ h cθ (strongMaj_mergeNeg_left n₁ n₂ h (strongMaj_substHead hcθ) (hn2m h hEc)) hcθm
      rcases hbex with ⟨x, hxb, hφsat⟩
      have hpull : (evalSubst sub4 (.cons c (ws.append ρStar))).pullback (TyRen.lift sw) =
          .cons c ((TyEnv.cons (PUnit.unit : Denote .unit) (.cons bφStar ws)).append
            (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)) := by
        rw [evalSubst_substHead4, evalPVOmega_weaken, evalPVOmega_weaken, hbdW_eq]
        exact pullback_lift_swapToFront (L := .unit :: bfiPosType φ :: Δ.map bfiPosType)
          c (.cons (PUnit.unit : Denote .unit) (.cons bφStar ws)) (evalPVOmega ρStar (majorizeTerm bd)) ρStar
      have h₂ := s₂.sound (.cons x ρ) (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)
        (.cons PUnit.unit (.cons bφStar (castEnv hwk.symm ws))) (castDenote hnw.symm c)
        (.cons (strongMaj_trans hxb hbdMaj.1) hρ) (.cons trivial (.cons hs1m (envStrongMaj_castEnv _ hws)))
        (strongMaj_castDenote hnw.symm hcm) fun {ψ} hm => by
          cases hm with
          | here =>
              intro _ _ _
              change StrongMaj σ x (evalPVOmega (.cons x ρ) bd.weaken)
              rw [evalPVOmega_weaken]; exact hxb
          | there hm1 =>
              cases hm1 with
              | here =>
                  intro cψ hcψ _
                  have hev := (evalPVOmega_pullback_ren hpull ((r₂.neg (.there .here)).castCtx hnc)).trans
                    (evalPVOmega_castCtx_cons3_prefix hnw hwk hnc c PUnit.unit bφStar ws (.cons _ ρStar) _)
                  exact bfiMatrix_mono_down (.cons x ρ) φ (hev.symm ▸ hcψ) hφsat
              | there hm' =>
                  intro cψ hcψ hcψm
                  obtain ⟨θ, hθm, rfl, rfl⟩ := memIdx_map_inv (BFIForm.weaken (τ := σ)) hm'
                  exact bfiMatrix_weaken_mapped ρ x ws hθm cψ <| by
                    have hnθ := bfiNegType_weaken (τ := σ) θ
                    have hev := (evalPVOmega_pullback_castTy hpull hnθ
                        ((r₂.neg (.there (.there (hθm.map BFIForm.weaken)))).castCtx hnc)).trans <|
                      congrArg (castDenote hnθ)
                        (evalPVOmega_castCtx_cons3_prefix hnw hwk hnc c PUnit.unit bφStar ws (.cons _ ρStar) _)
                    exact hΔ hθm _ (strongMaj_mergeNeg_right n₁ n₂ hθm
                      (hev.symm ▸ strongMaj_castDenote hnθ hcψ) (hn1m hθm hEc)) (strongMaj_castDenote hnθ hcψm)
      have h₂' := (bfiMatrix_weaken x ρ χ _ _).mp h₂
      rw [castDenote_symm_cancel] at h₂'
      have hpos_eq : evalPVOmega (ws.append ρStar) (pMoved.subst (substThree bdW .tt r₁.pos)) =
          castDenote hpw (evalPVOmega ((TyEnv.cons PUnit.unit (.cons bφStar (castEnv hwk.symm ws))).append
            (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)) r₂.pos) := by
        rw [evalPVOmega_subst, evalSubst_substThree, hbdW_eq]
        exact (evalPVOmega_swapToFront (L := .unit :: bfiPosType φ :: Δ.map bfiPosType)
          (.cons (PUnit.unit : Denote .unit) (.cons bφStar ws))
          (evalPVOmega ρStar (majorizeTerm bd)) ρStar ((r₂.pos.castCtx hctx).castTy hpw)).trans <|
          (evalPVOmega_castTy_eq hpw _ _).trans <|
          congrArg (castDenote hpw)
            (evalPVOmega_castCtx_cons2_prefix (α₁ := .unit) (β₁ := bfiPosType φ)
              rfl rfl hwk _ PUnit.unit bφStar ws (.cons _ ρStar) r₂.pos)
      exact hpos_eq.symm ▸ h₂' }

private def soundBFI_eqSubst {Γ Δ}
    (φ : BFIForm (.nat :: Γ)) (s t : PVOmegaTerm Γ .nat)
    (seq : SoundBFI Γ Δ (.eq s t)) (sφ : SoundBFI Γ Δ (φ.substOne s)) :
    SoundBFI Γ Δ (φ.substOne t) :=
  have hps := (bfiTypes_substOne s φ).1
  have hns := (bfiTypes_substOne s φ).2
  have hpt := (bfiTypes_substOne t φ).1
  have hnt := (bfiTypes_substOne t φ).2
  soundBFI_castMerge (hps.trans hpt.symm) (hnt.trans hns.symm) rfl sφ seq fun ρ _ _ c heq_sat hφ_sat =>
    castDenote_trans_symm_cancel hns hnt c ▸ bfiMatrix_eq_transport ρ φ heq_sat _ _ hφ_sat

private def soundBFI_bCollection {Γ Δ} (σ τ : SimpleType)
    (bd : PVOmegaTerm Γ σ) (φ : BFIForm (τ :: σ :: Γ)) :
    SoundBFI Γ Δ (.impl (.ball σ bd (.ex τ φ))
      (.ex τ (.ball σ bd.weaken (.bex τ (.var (.vs .vz)) (φ.rename (TyRen.lift (TyRen.lift TyRen.wk))))))) :=
  let hty := bfiTypes_rename (TyRen.lift (TyRen.lift (TyRen.wk (Γ := Γ) (τ := τ)))) φ
  let fTerm := PVOmegaTerm.lam ((PVOmegaTerm.var .vz).castTy (congrArg (SimpleType.prod τ) hty.1.symm))
  let gTerm := PVOmegaTerm.lam (.lam ((PVOmegaTerm.var .vz).castTy hty.2))
  soundBFI_closed_impl fTerm gTerm
    (isMonotoneTerm_lam (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz)))
    (isMonotoneTerm_lam (isMonotoneTerm_lam (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz))))
    fun ρ ρStar ws b' e' _ _ hb'm he'm hLHS => by
      have hg_eq : evalPVOmega (ws.append ρStar) gTerm b' e' = castDenote hty.2 e' :=
        evalPVOmega_castTy_eq hty.2 _ (.var .vz)
      have h1 := hLHS (castDenote hty.2 e') (hg_eq ▸ strongMaj_castDenote hty.2 he'm) (strongMaj_castDenote hty.2 he'm)
      have hf_eq : evalPVOmega (ws.append ρStar) fTerm b' = (b'.1, castDenote hty.1.symm b'.2) :=
        (evalPVOmega_castTy_eq (congrArg (SimpleType.prod τ) hty.1.symm) (.cons b' (ws.append ρStar)) (.var .vz)).trans
          (castDenote_prod_snd hty.1.symm b')
      rw [hf_eq]
      refine ⟨b'.1, hb'm.1, fun x hx => ?_⟩
      rcases h1 x (by rw [evalPVOmega_weaken] at hx; exact hx) with ⟨y, hy, hmat⟩
      refine ⟨y, hy, (bfiMatrix_rename _ (.cons y (.cons x (.cons b'.1 ρ))) φ _ _).mpr ?_⟩
      rw [pullback_lift, pullback_lift, pullback_wk, castDenote_symm_cancel]
      exact hmat

private theorem mpBounded_neg_all_bot {Γ : TyCtx} {σ : SimpleType} (ρ : TyEnv Γ)
    {φ : BFIForm (σ :: Γ)} (hb : IsBounded φ = true) {fg : Denote (bfiPosType (.neg (.all σ φ)))}
    {gVal : Denote (bfiNegType (.neg (.all σ φ)))}
    {hLHS : ∀ cA, StrongMaj (bfiNegType (.neg (.all σ φ))) cA gVal →
      StrongMaj (bfiNegType (.neg (.all σ φ))) cA cA → bfiMatrix ρ (.neg (.all σ φ)) fg cA}
    (hall : ∀ x : Denote σ, StrongMaj σ x (fg.2 (defaultVal _) PUnit.unit).1 → BFISat (.cons x ρ) φ) :
    False := by
  have ⟨up, _⟩ := unitLike_bfiTypes_of_bounded hb
  have uAll : UnitLike (bfiPosType (.all σ φ)) = true := by simp [UnitLike, up]
  have uNegAll : UnitLike (bfiNegType (.neg (.all σ φ))) = true := by
    simp [BFIForm.neg, bfiNegType, bfiTypePair, UnitLike, up]
  have hbot := hLHS (defaultVal _, PUnit.unit)
    (strongMaj_of_unitLike uNegAll _ _) (strongMaj_of_unitLike uNegAll _ _)
  apply hbot (defaultVal _) PUnit.unit (strongMaj_of_unitLike uAll _ _) (strongMaj_of_unitLike uAll _ _)
    trivial trivial
  intro xc hxc _ x' hx' _ x hxx'
  exact (bfiMatrix_iff_bfiSat_of_bounded (.cons x ρ) hb _ _).mpr
    (hall x (strongMaj_trans hxx' (strongMaj_trans hx' hxc.1)))

private def soundBFI_mpBounded_aux {Γ Δ} {σ : SimpleType} (φ ψ : BFIForm (σ :: Γ))
    (hsound : ∀ (ρ : TyEnv Γ) (fg : Denote (bfiPosType (.neg (.all σ φ)))),
      StrongMaj (bfiPosType (.neg (.all σ φ))) fg fg →
      (∀ cA, StrongMaj _ cA (defaultVal _, PUnit.unit) →
        StrongMaj _ cA cA → bfiMatrix ρ (.neg (.all σ φ)) fg cA) →
      ∃ x : Denote σ, StrongMaj σ x (fg.2 (defaultVal _) PUnit.unit).1 ∧
        ∀ c : Denote (bfiNegType (.ex σ ψ)), bfiMatrix (.cons x ρ) ψ (defaultVal (bfiPosType ψ)) c) :
    SoundBFI Γ Δ (.impl (.neg (.all σ φ)) (.ex σ ψ)) :=
  let fTerm : PVOmegaTerm (bfiCtx Δ) (.arrow (bfiPosType (.neg (.all σ φ))) (bfiPosType (.ex σ ψ))) :=
    .lam (.pair (.fst (.app (.app (.snd (.var .vz)) (defaultTerm _)) .tt)) (defaultTerm _))
  let gTerm : PVOmegaTerm (bfiCtx Δ)
      (.arrow (bfiPosType (.neg (.all σ φ))) (.arrow (bfiNegType (.ex σ ψ)) (bfiNegType (.neg (.all σ φ))))) :=
    .lam (.lam (defaultTerm _))
  soundBFI_closed_impl fTerm gTerm
    (isMonotoneTerm_lam (isMonotoneTerm_pair
      (isMonotoneTerm_fst (isMonotoneTerm_app
        (isMonotoneTerm_app (isMonotoneTerm_snd (isMonotoneTerm_var .vz)) (isMonotoneTerm_defaultTerm _))
        isMonotoneTerm_tt))
      (isMonotoneTerm_defaultTerm _)))
    (isMonotoneTerm_lam (isMonotoneTerm_lam (isMonotoneTerm_defaultTerm _)))
    fun ρ ρStar ws fg ae _ _ hfgm _ hLHS => by
      have hg_eq : evalPVOmega (ws.append ρStar) gTerm fg ae = (defaultVal _, PUnit.unit) :=
        Prod.ext (evalPVOmega_defaultTerm _ _) rfl
      have ⟨x, hx, hmat⟩ := hsound ρ fg hfgm fun cA hcA hcAm => hLHS cA (hg_eq ▸ hcA) hcAm
      have hf_eq : evalPVOmega (ws.append ρStar) fTerm fg =
          ((fg.2 (defaultVal _) PUnit.unit).1, defaultVal (bfiPosType ψ)) :=
        Prod.ext (congrArg (fun d => (fg.2 d PUnit.unit).1) (evalPVOmega_defaultTerm _ _))
          (evalPVOmega_defaultTerm _ _)
      dsimp only [fTerm]; rw [hf_eq]; exact ⟨x, hx, hmat ae⟩

private def soundBFI_ipBounded {Γ Δ} (σ : SimpleType)
    (A : BFIForm Γ) (hb : IsBounded A = true) (B : BFIForm (σ :: Γ)) :
    SoundBFI Γ Δ (.impl (.impl A (.ex σ B)) (.ex σ (.impl A.weaken B))) :=
  have ⟨upA, unA⟩ := unitLike_bfiTypes_of_bounded hb
  have hpw := bfiPosType_weaken (τ := σ) A
  have hnw := bfiNegType_weaken (τ := σ) A
  let fTerm :=
    PVOmegaTerm.lam (.pair
      (.fst (.app (.fst (.var .vz)) (defaultTerm _)))
      (.pair
        (.lam (.snd (.app (.fst (.var (.vs .vz))) ((PVOmegaTerm.var .vz).castTy hpw))))
        (.lam (.lam ((PVOmegaTerm.app (.app (.snd (.var (.vs (.vs .vz))))
          ((PVOmegaTerm.var (.vs .vz)).castTy hpw)) (.var .vz)).castTy hnw.symm)))))
  let gTerm := PVOmegaTerm.lam (.lam (.pair (defaultTerm (bfiPosType A)) (.snd (.var .vz))))
  soundBFI_closed_impl fTerm gTerm
    (isMonotoneTerm_lam (isMonotoneTerm_pair
      (isMonotoneTerm_fst (isMonotoneTerm_app (isMonotoneTerm_fst (isMonotoneTerm_var .vz))
        (isMonotoneTerm_defaultTerm _)))
      (isMonotoneTerm_pair
        (isMonotoneTerm_lam (isMonotoneTerm_snd (isMonotoneTerm_app
          (isMonotoneTerm_fst (isMonotoneTerm_var (.vs .vz))) (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz)))))
        (isMonotoneTerm_lam (isMonotoneTerm_lam (isMonotoneTerm_castTy _
          (isMonotoneTerm_app (isMonotoneTerm_app (isMonotoneTerm_snd (isMonotoneTerm_var (.vs (.vs .vz))))
            (isMonotoneTerm_castTy _ (isMonotoneTerm_var (.vs .vz)))) (isMonotoneTerm_var .vz))))))))
    (isMonotoneTerm_lam (isMonotoneTerm_lam
      (isMonotoneTerm_pair (isMonotoneTerm_defaultTerm _) (isMonotoneTerm_snd (isMonotoneTerm_var .vz)))))
    fun ρ ρStar ws fg ae _ _ hfgm haem hLHS => by
      have hg_eq : evalPVOmega (ws.append ρStar) gTerm fg ae = (defaultVal (bfiPosType A), ae.2) :=
        Prod.ext (evalPVOmega_defaultTerm _ _) rfl
      rw [hg_eq] at hLHS
      have h1 := hLHS (defaultVal _, ae.2) ⟨strongMaj_of_unitLike upA _ _, haem.2⟩ ⟨strongMaj_defaultVal _, haem.2⟩
      have hf_eq : evalPVOmega (ws.append ρStar) fTerm fg =
          ((fg.1 (defaultVal (bfiPosType A))).1,
            (fun b' => (fg.1 (castDenote hpw b')).2,
             fun b' e' => castDenote hnw.symm (fg.2 (castDenote hpw b') e'))) :=
        Prod.ext (congrArg (fun d => (fg.1 d).1) (evalPVOmega_defaultTerm _ _))
          (Prod.ext (funext fun b' => congrArg (fun x => (fg.1 x).2) (evalPVOmega_castTy_eq hpw _ _))
            (funext fun b' => funext fun e' => (evalPVOmega_castTy_eq hnw.symm _ _).trans
              (congrArg (castDenote hnw.symm) (congrArg (fg.2 · e') (evalPVOmega_castTy_eq hpw _ _)))))
      rw [hf_eq]
      by_cases hA_sat : BFISat ρ A
      · have ⟨x, hx, hB⟩ := h1 (defaultVal _) ae.2
          (strongMaj_of_unitLike upA _ _) (strongMaj_defaultVal _) haem.2 haem.2
          (fun cA _ _ => (bfiMatrix_iff_bfiSat_of_bounded ρ hb _ cA).mpr hA_sat)
        refine ⟨x, hx, fun b' e' _ _ he' _ _ => ?_⟩
        have hup := bfiMatrix_mono_up (.cons x ρ) B
          (strongMaj_app hfgm.1 (strongMaj_of_unitLike upA (defaultVal _) (castDenote hpw b'))).2 hB
        exact bfiMatrix_mono_down (.cons x ρ) B he' hup
      · refine ⟨(fg.1 (defaultVal _)).1, (strongMaj_app hfgm.1 (strongMaj_defaultVal _)).1,
          fun b' _ _ _ _ _ hA' => False.elim <| hA_sat ?_⟩
        have hAw := (bfiMatrix_rename TyRen.wk (.cons _ ρ) A _ _).mp
          (hA' (defaultVal _)
            (strongMaj_of_unitLike (hnw ▸ unA) _ _)
            (strongMaj_of_unitLike (hnw ▸ unA) _ _))
        rw [pullback_wk] at hAw
        exact (bfiMatrix_iff_bfiSat_of_bounded ρ hb _ _).mp hAw

private def soundBFI_acBoundedNat {Γ Δ} (τ : SimpleType) (φ : BFIForm (τ :: .nat :: Γ)) :
    SoundBFI Γ Δ (.impl (.all .nat (.ex τ φ))
      (.ex (.arrow .nat τ) (.all .nat
        (.bex τ (.app (.var (.vs .vz)) (.var .vz)) (φ.subst (acBoundedSubst Γ .nat τ)))))) :=
  have hty := bfiTypes_subst (acBoundedSubst Γ .nat τ) φ
  let fTerm := PVOmegaTerm.lam (.pair
    (.lam (.fst (.app (.var (.vs .vz)) (.var .vz))))
    (.lam ((PVOmegaTerm.snd (.app (.var (.vs .vz)) (.var .vz))).castTy hty.1.symm)))
  let gTerm := PVOmegaTerm.lam (.lam (.pair (.fst (.var .vz)) ((PVOmegaTerm.snd (.var .vz)).castTy hty.2)))
  soundBFI_closed_impl fTerm gTerm
    (isMonotoneTerm_lam (isMonotoneTerm_pair
      (isMonotoneTerm_lam (isMonotoneTerm_fst (isMonotoneTerm_app
        (isMonotoneTerm_var (.vs .vz)) (isMonotoneTerm_var .vz))))
      (isMonotoneTerm_lam (isMonotoneTerm_castTy _ (isMonotoneTerm_snd (isMonotoneTerm_app
        (isMonotoneTerm_var (.vs .vz)) (isMonotoneTerm_var .vz)))))))
    (isMonotoneTerm_lam (isMonotoneTerm_lam (isMonotoneTerm_pair
      (isMonotoneTerm_fst (isMonotoneTerm_var .vz))
      (isMonotoneTerm_castTy _ (isMonotoneTerm_snd (isMonotoneTerm_var .vz))))))
    fun ρ ρStar ws F xc _ _ hFm hxcm hLHS => by
      have hg_eq : evalPVOmega (ws.append ρStar) gTerm F xc = (xc.1, castDenote hty.2 xc.2) :=
        Prod.ext rfl (evalPVOmega_castTy_eq hty.2 _ _)
      rw [hg_eq] at hLHS
      have h1 := hLHS (xc.1, castDenote hty.2 xc.2)
        ⟨hxcm.1, strongMaj_castDenote hty.2 hxcm.2⟩ ⟨hxcm.1, strongMaj_castDenote hty.2 hxcm.2⟩
      have hf_eq : evalPVOmega (ws.append ρStar) fTerm F =
          (fun x => (F x).1, fun x => castDenote hty.1.symm (F x).2) :=
        Prod.ext rfl (funext fun x => evalPVOmega_castTy_eq hty.1.symm _ _)
      rw [hf_eq]
      refine ⟨fun x => (F x).1, fun a b hab => ⟨(hFm a b hab).1.1, (hFm a b hab).2.1⟩, ?_⟩
      intro x' hx' _ x hxx'
      rcases h1 x (Nat.le_trans hxx' hx') (Nat.le_refl x) x (Nat.le_refl x) with ⟨y, hy, hmat⟩
      refine ⟨y, hy, (bfiMatrix_subst (acBoundedSubst Γ .nat τ)
        (.cons y (.cons x (.cons (fun n => (F n).1) ρ))) φ _ _).mpr ?_⟩
      rw [evalSubst_acBoundedSubst, castDenote_symm_cancel]
      exact bfiMatrix_mono_up (.cons y (.cons x ρ)) φ (hFm x x' hxx').1.2 hmat

private def soundBFI_acBoundedHigher {Γ Δ} (σ τ : SimpleType) (φ : BFIForm (τ :: σ :: Γ)) :
    SoundBFI Γ Δ (.impl (.all σ (.ex τ φ))
      (.ex (.arrow σ τ) (.all σ (.impl (.maj σ (.var .vz) (.var .vz))
        (.bex τ (.app (.var (.vs .vz)) (.var .vz)) (φ.subst (acBoundedSubst Γ σ τ))))))) :=
  have hty := bfiTypes_subst (acBoundedSubst Γ σ τ) φ
  let fTerm := PVOmegaTerm.lam (.pair
    (.lam (.fst (.app (.var (.vs .vz)) (.var .vz))))
    (.lam (.pair
      (.lam ((PVOmegaTerm.snd (.app (.var (.vs (.vs .vz))) (.var (.vs .vz)))).castTy hty.1.symm))
      (.lam (.lam .tt)))))
  let gTerm :=
    PVOmegaTerm.lam (.lam (.pair (.fst (.var .vz)) ((PVOmegaTerm.snd (.snd (.var .vz))).castTy hty.2)))
  soundBFI_closed_impl fTerm gTerm
    (isMonotoneTerm_lam (isMonotoneTerm_pair
      (isMonotoneTerm_lam (isMonotoneTerm_fst (isMonotoneTerm_app
        (isMonotoneTerm_var (.vs .vz)) (isMonotoneTerm_var .vz))))
      (isMonotoneTerm_lam (isMonotoneTerm_pair
        (isMonotoneTerm_lam (isMonotoneTerm_castTy _ (isMonotoneTerm_snd (isMonotoneTerm_app
          (isMonotoneTerm_var (.vs (.vs .vz))) (isMonotoneTerm_var (.vs .vz))))))
        (isMonotoneTerm_lam (isMonotoneTerm_lam isMonotoneTerm_tt))))))
    (isMonotoneTerm_lam (isMonotoneTerm_lam (isMonotoneTerm_pair
      (isMonotoneTerm_fst (isMonotoneTerm_var .vz))
      (isMonotoneTerm_castTy _ (isMonotoneTerm_snd (isMonotoneTerm_snd (isMonotoneTerm_var .vz)))))))
    fun ρ ρStar ws F xuc _ _ hFm hxucm hLHS => by
      have hg_eq : evalPVOmega (ws.append ρStar) gTerm F xuc = (xuc.1, castDenote hty.2 xuc.2.2) :=
        Prod.ext rfl (evalPVOmega_castTy_eq hty.2 _ _)
      rw [hg_eq] at hLHS
      have h1 := hLHS (xuc.1, castDenote hty.2 xuc.2.2)
        ⟨hxucm.1, strongMaj_castDenote hty.2 hxucm.2.2⟩ ⟨hxucm.1, strongMaj_castDenote hty.2 hxucm.2.2⟩
      refine ⟨fun x => (F x).1, fun a b hab => ⟨(hFm a b hab).1.1, (hFm a b hab).2.1⟩, ?_⟩
      intro x' hx' _ x hxx' u e' _ _ he' _ hmaj
      cases u
      have hxm : StrongMaj σ x x := hmaj PUnit.unit trivial trivial
      rcases h1 x (strongMaj_trans hxx' hx') hxm x hxm with ⟨y, hy, hmat⟩
      have hf_eq : ((evalPVOmega (ws.append ρStar) fTerm F).2 x').1 PUnit.unit =
          castDenote hty.1.symm (F x').2 :=
        evalPVOmega_castTy_eq hty.1.symm _ _
      change bfiMatrix (.cons x (.cons (fun x => (F x).1) ρ))
        (.bex τ (.app (.var (.vs .vz)) (.var .vz)) (φ.subst (acBoundedSubst Γ σ τ)))
        (((evalPVOmega (ws.append ρStar) fTerm F).2 x').1 PUnit.unit) e'
      rw [hf_eq]
      refine ⟨y, hy, (bfiMatrix_subst (acBoundedSubst Γ σ τ)
        (.cons y (.cons x (.cons (fun n => (F n).1) ρ))) φ _ _).mpr ?_⟩
      rw [evalSubst_acBoundedSubst, castDenote_symm_cancel]
      exact bfiMatrix_mono_down (.cons y (.cons x ρ)) φ (strongMaj_castDenote hty.2 he')
        (bfiMatrix_mono_up (.cons y (.cons x ρ)) φ (hFm x x' hxx').1.2 hmat)

private def soundBFI_pindBounded {Γ Δ} (φ : BFIForm (.nat :: Γ))
    (hb : IsBounded φ = true)
    (sb : SoundBFI Γ Δ (φ.substOne zeroT))
    (ss : SoundBFI (.nat :: Γ) (φ.subst (substHalf Γ) :: Δ.map BFIForm.weaken) φ) :
    SoundBFI Γ Δ (.all .nat φ) :=
  let rb := sb.real; let rs := ss.real
  let hwk := bfiPosTypes_map_weaken (τ := .nat) Δ
  let hctx := congrArg (bfiPosType (φ.subst (substHalf Γ)) :: ·) (congrArg (· ++ .nat :: Γ) hwk)
  let hnc := congrArg (bfiNegType φ :: ·) hctx
  let nBase := fun {ψ : BFIForm Γ} (h : MemIdx ψ Δ) => ((rb.neg h).substOne (defaultTerm _)).weaken
  let subStep : TySubst (bfiNegType φ :: .nat :: bfiPosType (φ.subst (substHalf Γ)) :: bfiCtx Δ)
      (.prod .nat (bfiNegType φ) :: bfiCtx Δ) :=
    substHead3 (defaultTerm (bfiNegType φ)) (.fst (.var .vz)) (defaultTerm (bfiPosType (φ.subst (substHalf Γ))))
  have hsubSm : ∀ {α} (v : TyVar (bfiNegType φ :: .nat :: bfiPosType (φ.subst (substHalf Γ)) :: bfiCtx Δ) α),
      IsMonotoneTerm (subStep v) :=
    isMonotoneTerm_substHead3 (isMonotoneTerm_defaultTerm _) (isMonotoneTerm_fst (isMonotoneTerm_var .vz))
      (isMonotoneTerm_defaultTerm _)
  let sw : TyRen (bfiPosType (φ.subst (substHalf Γ)) :: Δ.map bfiPosType ++ .nat :: Γ)
      (.nat :: bfiPosType (φ.subst (substHalf Γ)) :: bfiCtx Δ) :=
    swapToFront (bfiPosType (φ.subst (substHalf Γ)) :: Δ.map bfiPosType) .nat Γ
  let nStep := fun {ψ : BFIForm Γ} (h : MemIdx ψ Δ) =>
    liftNeg hnc (bfiNegType_weaken ψ) (TyRen.lift sw) subStep (rs.neg (.there (h.map BFIForm.weaken)))
  have hnBm : ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (nBase h) := fun h =>
    isMonotoneTerm_weaken (isMonotoneTerm_substOne (rb.neg_mono h) (isMonotoneTerm_defaultTerm _))
  have hnSm : ∀ {ψ} (h : MemIdx ψ Δ), IsMonotoneTerm (nStep h) := fun _ =>
    isMonotoneTerm_liftNeg hsubSm (rs.neg_mono _)
  { real :=
      { pos := defaultTerm (.arrow .nat (bfiPosType φ))
        neg := mergeNeg nBase nStep
        pos_mono := isMonotoneTerm_defaultTerm _
        neg_mono := isMonotoneTerm_mergeNeg hnBm hnSm }
    sound := by
      intro ρ ρStar ws xc hρ hws hcm hΔ
      have hρm := envStrongMaj_right_refl hρ
      have hE := envStrongMaj_append hws hρm
      have hEc := EnvStrongMaj.cons hcm hE
      have hpull : (evalSubst subStep (.cons xc (ws.append ρStar))).pullback (TyRen.lift sw) =
          .cons (defaultVal (bfiNegType φ))
            ((TyEnv.cons (defaultVal (bfiPosType (φ.subst (substHalf Γ)))) ws).append (.cons xc.1 ρStar)) := by
        rw [evalSubst_substHead3, evalPVOmega_defaultTerm, evalPVOmega_defaultTerm]
        exact pullback_lift_swapToFront (L := bfiPosType (φ.subst (substHalf Γ)) :: Δ.map bfiPosType)
          (defaultVal (bfiNegType φ))
          (.cons (defaultVal (bfiPosType (φ.subst (substHalf Γ)))) ws) xc.1 ρStar
      have hall : ∀ x : Nat, x ≤ xc.1 → BFISat (.cons x ρ) φ := by
        intro x
        induction x using Nat.strongRecOn with
        | ind x ih =>
            intro hxle
            cases x with
            | zero =>
                have h0 := sb.sound ρ ρStar ws (defaultVal _) hρ hws (strongMaj_defaultVal _) fun h cψ hcψ hcψm =>
                  hΔ h cψ (strongMaj_mergeNeg_left nBase nStep h
                    (by dsimp only [nBase]; rwa [evalPVOmega_weaken, evalPVOmega_substOne, evalPVOmega_defaultTerm])
                    (hnSm h hEc)) hcψm
                have hb0 : IsBounded (φ.substOne zeroT) = true := by rw [BFIForm.substOne, isBounded_subst]; exact hb
                exact (bfiSat_substOne ρ φ zeroT).mp ((bfiMatrix_iff_bfiSat_of_bounded ρ hb0 _ _).mp h0)
            | succ m =>
                have hhalf_sub : BFISat (.cons (m + 1) ρ) (φ.subst (substHalf Γ)) :=
                  (bfiSat_substHalf (m + 1) ρ φ).mpr
                    (ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) Nat.one_lt_two)
                      (Nat.le_trans (Nat.div_le_self _ 2) hxle))
                have hhb : IsBounded (φ.subst (substHalf Γ)) = true := by rw [isBounded_subst]; exact hb
                have hst := ss.sound (.cons (m + 1) ρ) (.cons (m + 1) ρStar)
                  (.cons (defaultVal _) (castEnv hwk.symm ws)) (defaultVal _)
                  (.cons (Nat.le_refl _) hρ) (.cons (strongMaj_defaultVal _) (envStrongMaj_castEnv _ hws))
                  (strongMaj_defaultVal _) fun {ψ} hm => by
                    cases hm with
                    | here =>
                        intro _ _ _
                        exact (bfiMatrix_iff_bfiSat_of_bounded (.cons (m + 1) ρ) hhb _ _).mpr hhalf_sub
                    | there hm' =>
                        intro cψ hcψ hcψm
                        obtain ⟨θ, hθm, rfl, rfl⟩ := memIdx_map_inv (BFIForm.weaken (τ := .nat)) hm'
                        exact bfiMatrix_weaken_mapped ρ (m + 1) ws hθm cψ <| by
                          have hnθ := bfiNegType_weaken (τ := .nat) θ
                          have hev := (evalPVOmega_pullback_castTy hpull hnθ
                              ((rs.neg (.there (hθm.map BFIForm.weaken))).castCtx hnc)).trans <|
                            congrArg (castDenote hnθ)
                              (evalPVOmega_castCtx_cons2_prefix rfl rfl hwk hnc (defaultVal _) (defaultVal _) ws
                                (.cons xc.1 ρStar) _)
                          have hstep_m := rs.neg_mono (.there (hθm.map BFIForm.weaken))
                            (EnvStrongMaj.cons (strongMaj_defaultVal (bfiNegType φ))
                              (envStrongMaj_append
                                (EnvStrongMaj.cons (strongMaj_defaultVal (bfiPosType (φ.subst (substHalf Γ))))
                                  (envStrongMaj_castEnv hwk.symm hws))
                                (EnvStrongMaj.cons (σ := .nat) hxle hρm)))
                          exact hΔ hθm _ (strongMaj_mergeNeg_right nBase nStep hθm
                            (hev.symm ▸ strongMaj_castDenote hnθ (strongMaj_trans hcψ hstep_m)) (hnBm hθm hEc))
                            (strongMaj_castDenote hnθ hcψm)
                exact (bfiMatrix_iff_bfiSat_of_bounded (.cons (m + 1) ρ) hb _ _).mp hst
      intro x' hx' _ x hxx'
      exact (bfiMatrix_iff_bfiSat_of_bounded (.cons x ρ) hb _ _).mpr (hall x (Nat.le_trans hxx' hx')) }

/-- Main Ferreira–Oliva `BFI` realizer extraction and soundness recursion over `BFIProof`.
Constructs explicit self-majorizing `PV^ω` witness and challenge functionals using `maxTerm`
for contraction, disjunction elimination, modus ponens, and existential elimination without
assuming decidability of arbitrary atomic or bounded formulas. -/
def extractSoundBFI : ∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ},
    BFIProof Γ Δ φ → SoundBFI Γ Δ φ
  | _, _, φ, .hyp h =>
      { real :=
          { pos := .var (memIdxToTyVar bfiPosType h)
            neg := fun {ψ} h' =>
              if hsame : h'.samePos h = true then
                (PVOmegaTerm.var .vz).castTy (congrArg bfiNegType (MemIdx.eq_of_samePos h' h hsame).symm)
              else
                defaultTerm (bfiNegType ψ)
            pos_mono := isMonotoneTerm_var _
            neg_mono := fun h' => by
              split_ifs
              · exact isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz)
              · exact isMonotoneTerm_defaultTerm _ }
        sound := fun ρ ρStar ws c _ _ hcm hΔ =>
          have hneg : evalPVOmega (.cons c (ws.append ρStar))
              (if hsame : h.samePos h = true then
                (PVOmegaTerm.var .vz).castTy (congrArg bfiNegType (MemIdx.eq_of_samePos h h hsame).symm)
              else defaultTerm (bfiNegType φ)) = c := by
            split_ifs with hs
            · rw [evalPVOmega_castTy_eq]; rfl
            · exact absurd (MemIdx.samePos_refl h) hs
          lookup_append_memIdx bfiPosType ws ρStar h ▸ hΔ h c (by rw [hneg]; exact hcm) hcm }
  | _, _, φ, .botE d =>
      let s := extractSoundBFI d
      { real :=
          { pos := defaultTerm (bfiPosType φ)
            neg := fun h => ((s.real.neg h).substOne .tt).weaken
            pos_mono := isMonotoneTerm_defaultTerm _
            neg_mono := fun h =>
              isMonotoneTerm_weaken (isMonotoneTerm_substOne (s.real.neg_mono h) isMonotoneTerm_tt) }
        sound := fun ρ ρStar ws _ hρ hws _ hΔ => False.elim <|
          s.sound ρ ρStar ws PUnit.unit hρ hws trivial fun h cψ hcψ hcψm =>
            hΔ h cψ (strongMaj_substOne_tt_weaken hcψ) hcψm }
  | _, _, _, .andI d₁ d₂ => soundBFI_andI (extractSoundBFI d₁) (extractSoundBFI d₂)
  | _, _, _, .andEL d =>
      let s := extractSoundBFI d
      { real :=
          { pos := .fst s.real.pos
            neg := fun h => (s.real.neg h).subst (substHead (.pair (.var .vz) (defaultTerm _)))
            pos_mono := isMonotoneTerm_fst s.real.pos_mono
            neg_mono := fun h => isMonotoneTerm_subst_head (s.real.neg_mono h)
              (isMonotoneTerm_pair (isMonotoneTerm_var .vz) (isMonotoneTerm_defaultTerm _)) }
        sound := fun ρ ρStar ws c hρ hws hcm hΔ =>
          (s.sound ρ ρStar ws (c, defaultVal _) hρ hws ⟨hcm, strongMaj_defaultVal _⟩ fun h cθ hcθ hcθm =>
            hΔ h cθ (by
              rw [evalPVOmega_subst_substHead, evalPVOmega_pair_eq, evalPVOmega_defaultTerm]; exact hcθ) hcθm).1 }
  | _, _, _, .andER d =>
      let s := extractSoundBFI d
      { real :=
          { pos := .snd s.real.pos
            neg := fun h => (s.real.neg h).subst (substHead (.pair (defaultTerm _) (.var .vz)))
            pos_mono := isMonotoneTerm_snd s.real.pos_mono
            neg_mono := fun h => isMonotoneTerm_subst_head (s.real.neg_mono h)
              (isMonotoneTerm_pair (isMonotoneTerm_defaultTerm _) (isMonotoneTerm_var .vz)) }
        sound := fun ρ ρStar ws c hρ hws hcm hΔ =>
          (s.sound ρ ρStar ws (defaultVal _, c) hρ hws ⟨strongMaj_defaultVal _, hcm⟩ fun h cθ hcθ hcθm =>
            hΔ h cθ (by
              rw [evalPVOmega_subst_substHead, evalPVOmega_pair_eq, evalPVOmega_defaultTerm]; exact hcθ) hcθm).2 }
  | _, _, _, .orIL (ψ := ψ) d =>
      let s := extractSoundBFI d
      { real :=
          { pos := .pair s.real.pos (defaultTerm _)
            neg := fun h => (s.real.neg h).subst (substHead (.fst (.var .vz)))
            pos_mono := isMonotoneTerm_pair s.real.pos_mono (isMonotoneTerm_defaultTerm _)
            neg_mono := fun h =>
              isMonotoneTerm_subst_head (s.real.neg_mono h) (isMonotoneTerm_fst (isMonotoneTerm_var .vz)) }
        sound := fun ρ ρStar ws c hρ hws hcm hΔ => Or.inl <|
          s.sound ρ ρStar ws c.1 hρ hws hcm.1 fun h cθ hcθ hcθm => hΔ h cθ (strongMaj_substHead hcθ) hcθm }
  | _, _, _, .orIR (φ := φ) d =>
      let s := extractSoundBFI d
      { real :=
          { pos := .pair (defaultTerm _) s.real.pos
            neg := fun h => (s.real.neg h).subst (substHead (.snd (.var .vz)))
            pos_mono := isMonotoneTerm_pair (isMonotoneTerm_defaultTerm _) s.real.pos_mono
            neg_mono := fun h =>
              isMonotoneTerm_subst_head (s.real.neg_mono h) (isMonotoneTerm_snd (isMonotoneTerm_var .vz)) }
        sound := fun ρ ρStar ws c hρ hws hcm hΔ => Or.inr <|
          s.sound ρ ρStar ws c.2 hρ hws hcm.2 fun h cθ hcθ hcθm => hΔ h cθ (strongMaj_substHead hcθ) hcθm }
  | _, _, _, .orE d d₁ d₂ => soundBFI_orE (extractSoundBFI d) (extractSoundBFI d₁) (extractSoundBFI d₂)
  | _, _, _, .impI d => soundBFI_impI (extractSoundBFI d)
  | _, _, _, .impE d₁ d₂ => soundBFI_impE (extractSoundBFI d₁) (extractSoundBFI d₂)
  | _, _, _, .allI d => soundBFI_allI (extractSoundBFI d)
  | _, _, _, .allE d t => soundBFI_allE (extractSoundBFI d) t
  | _, _, _, .exI t d => soundBFI_exI t (extractSoundBFI d)
  | _, _, _, .exE d₁ d₂ => soundBFI_exE (extractSoundBFI d₁) (extractSoundBFI d₂)
  | _, _, _, .ballI (bd := bd) d => soundBFI_ballI bd (extractSoundBFI d)
  | _, _, _, .ballE d t hmaj => soundBFI_ballE (extractSoundBFI d) t (extractSoundBFI hmaj)
  | _, _, _, .bexI t hmaj d => soundBFI_bexI t (extractSoundBFI hmaj) (extractSoundBFI d)
  | _, _, _, .bexE d₁ d₂ => soundBFI_bexE (extractSoundBFI d₁) (extractSoundBFI d₂)
  | _, _, _, .eqConv h => soundBFI_of_bounded_valid rfl (evalPVOmega_conv h)
  | _, _, _, .eqSubst φ s t heq hφ => soundBFI_eqSubst φ s t (extractSoundBFI heq) (extractSoundBFI hφ)
  | _, _, _, .arithAx ax => soundBFI_of_bounded_valid (isBounded_bfiArithAx ax) (bfiSat_arithAx ax)
  | _, _, _, .dneBounded φ hb =>
      soundBFI_of_bounded_valid (by simp [IsBounded, BFIForm.neg, hb]) (fun ρ hnn => Classical.byContradiction hnn)
  | _, _, _, .bCollection σ τ bd φ => soundBFI_bCollection σ τ bd φ
  | _, _, _, .mpBounded σ φ hb =>
      have ⟨_, _⟩ := unitLike_bfiTypes_of_bounded hb
      soundBFI_mpBounded_aux φ (.neg φ) fun ρ fg _ hLHS => by
        have hneg : ¬ ∀ x : Denote σ, StrongMaj σ x (fg.2 (defaultVal _) PUnit.unit).1 → BFISat (.cons x ρ) φ :=
          fun hall => mpBounded_neg_all_bot ρ hb (hLHS := hLHS) hall
        have ⟨x, hx, hnotφ⟩ : ∃ x : Denote σ,
            StrongMaj σ x (fg.2 (defaultVal _) PUnit.unit).1 ∧ ¬ BFISat (.cons x ρ) φ := by
          by_contra hno; apply hneg; intro x hx; by_contra hnf; exact hno ⟨x, hx, hnf⟩
        exact ⟨x, hx, fun _ =>
          (bfiMatrix_iff_bfiSat_of_bounded (.cons x ρ) (by simp [IsBounded, BFIForm.neg, hb]) _ _).mpr hnotφ⟩
  | _, _, _, .mpBoundedIntensional σ φ hb =>
      have ⟨_, _⟩ := unitLike_bfiTypes_of_bounded hb
      soundBFI_mpBounded_aux φ (.neg (.ball σ (.var .vz) (φ.rename (TyRen.lift TyRen.wk)))) fun ρ fg hfgm hLHS => by
        have hb_inner : IsBounded (.neg (.ball σ (.var .vz) (φ.rename (TyRen.lift TyRen.wk)))) = true := by
          simp [IsBounded, BFIForm.neg, isBounded_rename, hb]
        have hx0m : StrongMaj σ (fg.2 (defaultVal _) PUnit.unit).1 (fg.2 (defaultVal _) PUnit.unit).1 :=
          (strongMaj_app (strongMaj_app hfgm.2 (strongMaj_defaultVal _)) trivial).1
        exact ⟨(fg.2 (defaultVal _) PUnit.unit).1, hx0m, fun _ =>
          (bfiMatrix_iff_bfiSat_of_bounded _ hb_inner _ _).mpr fun hall =>
            mpBounded_neg_all_bot ρ hb (hLHS := hLHS) fun x hx => by
              have hsat := hall x hx
              rw [bfiSat_rename, pullback_lift, pullback_wk] at hsat
              exact hsat⟩
  | _, _, _, .ipBounded σ A hb B => soundBFI_ipBounded σ A hb B
  | _, _, _, .acBoundedNat τ φ => soundBFI_acBoundedNat τ φ
  | _, _, _, .acBoundedHigher σ τ φ => soundBFI_acBoundedHigher σ τ φ
  | _, _, _, .pindBounded φ hb hbase hstep =>
      soundBFI_pindBounded φ hb (extractSoundBFI hbase) (extractSoundBFI hstep)

/-- Extracted `PV^ω` `BFI` realizer for any `BFIProof Γ Δ φ`. -/
def extractBFI {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ}
    (π : BFIProof Γ Δ φ) : BFIRealizer Γ Δ φ :=
  (extractSoundBFI π).real

/-- **Ferreira–Oliva ('05) Bounded Functional Interpretation Soundness Theorem (`bfi_soundness`):**
Every derivation `π : BFIProof Γ Δ φ` extracts a self-majorizing `PV^ω` realizer `extractBFI π`
satisfying `BFISound`. -/
theorem bfi_soundness {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ}
    (π : BFIProof Γ Δ φ) : BFISound (extractBFI π) :=
  (extractSoundBFI π).sound

/-- Closed `BFI` soundness corollary: every closed derivation `π : BFIProof [] [] φ` yields a
self-majorizing closed `PV^ω` witness term `b := (extractBFI π).pos` such that
`bfiMatrix .nil φ (evalPVOmega .nil b) c` holds for every self-majorizing challenge `c`. -/
theorem bfi_soundness_closed {φ : BFIForm []} (π : BFIProof [] [] φ) :
    StrongMaj (bfiPosType φ) (evalPVOmega .nil (extractBFI π).pos) (evalPVOmega .nil (extractBFI π).pos) ∧
    ∀ c : Denote (bfiNegType φ), StrongMaj (bfiNegType φ) c c →
      bfiMatrix .nil φ (evalPVOmega .nil (extractBFI π).pos) c :=
  ⟨(extractBFI π).pos_mono EnvStrongMaj.nil,
   fun c hcm => bfi_soundness π .nil .nil .nil c EnvStrongMaj.nil EnvStrongMaj.nil hcm
     (fun h => nomatch h)⟩

/-! ## Section 4: Derivable Principles (`max*` Contraction, `BΣ^b_1`, `MP^b`, `AC^b`) & Classical Embedding -/

/-- Decidability-free contraction derivation `A → A ∧ A` in `BFIProof` for arbitrary `A`. -/
def bfiContractionProof {Γ : TyCtx} (A : BFIForm Γ) : BFIProof Γ [] (.impl A (.and A A)) :=
  .impI (.andI (.hyp .here) (.hyp .here))

/-- **Decidability-Free Contraction (`bfi_contraction_no_decidability`):**
For ANY `BFIForm` `A` (with NO decidability assumption on `A` or its `BFI` matrix), `A → A ∧ A`
admits a sound, self-majorizing `PV^ω` `BFI` realizer merging challenges via `maxTerm`. -/
theorem bfi_contraction_no_decidability (A : BFIForm []) :
    ∃ r : BFIRealizer [] [] (.impl A (.and A A)), BFISound r :=
  ⟨extractBFI (bfiContractionProof A), bfi_soundness (bfiContractionProof A)⟩

/-- **Bounded Collection `BΣ^b_1` (`bfi_bSigma1_collection`):**
Specialization of `BFIProof.bCollection` to base-type `Σ^b_1` formulas (`σ = τ = .nat`),
extracting a sound `PV^ω` `BFI` realizer for `(∀ x ≤ bd, ∃ y, φ(y, x)) → ∃ b, ∀ x ≤ bd, ∃ y ≤ b, φ(y, x)`. -/
theorem bfi_bSigma1_collection {Γ : TyCtx} (bd : PVOmegaTerm Γ .nat)
    (φ : BFIForm (.nat :: .nat :: Γ)) :
    let goal := BFIForm.impl (.ball .nat bd (.ex .nat φ))
      (.ex .nat (.ball .nat bd.weaken
        (.bex .nat (.var (.vs .vz)) (φ.rename (TyRen.lift (TyRen.lift TyRen.wk))))))
    ∃ r : BFIRealizer Γ [] goal, BFISound r :=
  ⟨extractBFI (.bCollection .nat .nat bd φ), bfi_soundness (.bCollection .nat .nat bd φ)⟩

/-- **Bounded Markov's Principle `MP^b` (`bfi_mp_bounded`):**
Every bounded predicate `φ` admits a sound `PV^ω` `BFI` realizer for `¬ (∀ x, φ) → ∃ x, ¬ φ`. -/
theorem bfi_mp_bounded {Γ : TyCtx} (σ : SimpleType) (φ : BFIForm (σ :: Γ))
    (hb : IsBounded φ = true) :
    ∃ r : BFIRealizer Γ [] (.impl (.neg (.all σ φ)) (.ex σ (.neg φ))), BFISound r :=
  ⟨extractBFI (.mpBounded σ φ hb), bfi_soundness (.mpBounded σ φ hb)⟩

/-- **Intensional Bounded Markov's Principle (`bfi_mp_bounded_intensional`):**
Every bounded predicate `φ` admits a sound `PV^ω` `BFI` realizer for
`¬ (∀ x, φ) → ∃ b, ¬ (∀ x ≤* b, φ)`. -/
theorem bfi_mp_bounded_intensional {Γ : TyCtx} (σ : SimpleType) (φ : BFIForm (σ :: Γ))
    (hb : IsBounded φ = true) :
    ∃ r : BFIRealizer Γ []
      (.impl (.neg (.all σ φ))
        (.ex σ (.neg (.ball σ (.var .vz) (φ.rename (TyRen.lift TyRen.wk)))))),
      BFISound r :=
  ⟨extractBFI (.mpBoundedIntensional σ φ hb), bfi_soundness (.mpBoundedIntensional σ φ hb)⟩

/-- **Bounded Choice `AC^b` (`bfi_ac_bounded_sound`):**
Both base-type `AC^b` and higher-type monotone-guarded `AC^b` are sound under `BFI`. -/
theorem bfi_ac_bounded_sound {Γ : TyCtx} (σ τ : SimpleType)
    (φ₀ : BFIForm (τ :: .nat :: Γ)) (φ : BFIForm (τ :: σ :: Γ)) :
    (∃ r : BFIRealizer Γ []
      (.impl (.all .nat (.ex τ φ₀))
        (.ex (.arrow .nat τ) (.all .nat
          (.bex τ (.app (.var (.vs .vz)) (.var .vz))
            (φ₀.subst (acBoundedSubst Γ .nat τ)))))), BFISound r) ∧
    (∃ r : BFIRealizer Γ []
      (.impl (.all σ (.ex τ φ))
        (.ex (.arrow σ τ) (.all σ
          (.impl (.maj σ (.var .vz) (.var .vz))
            (.bex τ (.app (.var (.vs .vz)) (.var .vz))
              (φ.subst (acBoundedSubst Γ σ τ))))))), BFISound r) :=
  ⟨⟨extractBFI (.acBoundedNat τ φ₀), bfi_soundness (.acBoundedNat τ φ₀)⟩,
   ⟨extractBFI (.acBoundedHigher σ τ φ), bfi_soundness (.acBoundedHigher σ τ φ)⟩⟩

/-- Gödel–Gentzen negative translation `negTrans φ` mapping arbitrary classical formulas into the
double-negation-stable fragment of `BFIForm`. -/
def negTrans : ∀ {Γ : TyCtx}, BFIForm Γ → BFIForm Γ
  | _, .eq s t => .neg (.neg (.eq s t))
  | _, .maj σ s t => .neg (.neg (.maj σ s t))
  | _, .bot => .bot
  | _, .and φ ψ => .and (negTrans φ) (negTrans ψ)
  | _, .or φ ψ => .neg (.and (.neg (negTrans φ)) (.neg (negTrans ψ)))
  | _, .impl φ ψ => .impl (negTrans φ) (negTrans ψ)
  | _, .bex σ bd φ => .neg (.ball σ bd (.neg (negTrans φ)))
  | _, .ball σ bd φ => .ball σ bd (negTrans φ)
  | _, .ex σ φ => .neg (.all σ (.neg (negTrans φ)))
  | _, .all σ φ => .all σ (negTrans φ)

/-- `negTrans` commutes with variable renaming. -/
theorem negTrans_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : BFIForm Γ, negTrans (φ.rename r) = (negTrans φ).rename r
  | .eq _ _ | .maj _ _ _ | .bot => rfl
  | .and φ ψ => congrArg₂ BFIForm.and (negTrans_rename r φ) (negTrans_rename r ψ)
  | .or φ ψ => by
      simp only [BFIForm.rename, negTrans, BFIForm.neg, negTrans_rename r φ, negTrans_rename r ψ]
  | .impl φ ψ => congrArg₂ BFIForm.impl (negTrans_rename r φ) (negTrans_rename r ψ)
  | .bex _ _ φ => by
      simp only [BFIForm.rename, negTrans, BFIForm.neg, negTrans_rename (TyRen.lift r) φ]
  | .ball σ bd φ => congrArg (BFIForm.ball σ (bd.rename r)) (negTrans_rename (TyRen.lift r) φ)
  | .ex _ φ => by
      simp only [BFIForm.rename, negTrans, BFIForm.neg, negTrans_rename (TyRen.lift r) φ]
  | .all σ φ => congrArg (BFIForm.all σ) (negTrans_rename (TyRen.lift r) φ)

/-- `negTrans` commutes with weakening. -/
theorem negTrans_weaken {Γ : TyCtx} {τ : SimpleType} (φ : BFIForm Γ) :
    negTrans (φ.weaken (τ := τ)) = (negTrans φ).weaken :=
  negTrans_rename TyRen.wk φ

/-- `negTrans` commutes with simultaneous substitution. -/
theorem negTrans_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ φ : BFIForm Γ, negTrans (φ.subst θ) = (negTrans φ).subst θ
  | .eq _ _ | .maj _ _ _ | .bot => rfl
  | .and φ ψ => congrArg₂ BFIForm.and (negTrans_subst θ φ) (negTrans_subst θ ψ)
  | .or φ ψ => by
      simp only [BFIForm.subst, negTrans, BFIForm.neg, negTrans_subst θ φ, negTrans_subst θ ψ]
  | .impl φ ψ => congrArg₂ BFIForm.impl (negTrans_subst θ φ) (negTrans_subst θ ψ)
  | .bex _ _ φ => by
      simp only [BFIForm.subst, negTrans, BFIForm.neg, negTrans_subst (TySubst.lift θ) φ]
  | .ball σ bd φ => congrArg (BFIForm.ball σ (bd.subst θ)) (negTrans_subst (TySubst.lift θ) φ)
  | .ex _ φ => by
      simp only [BFIForm.subst, negTrans, BFIForm.neg, negTrans_subst (TySubst.lift θ) φ]
  | .all σ φ => congrArg (BFIForm.all σ) (negTrans_subst (TySubst.lift θ) φ)

private def liftMemMap {α : Type} {Δ Δ' : List α} {χ : α}
    (f : ∀ {ψ : α}, MemIdx ψ Δ → MemIdx ψ Δ') :
    ∀ {ψ : α}, MemIdx ψ (χ :: Δ) → MemIdx ψ (χ :: Δ')
  | _, .here => .here
  | _, .there h => .there (f h)

private def mapWeakenMemMap {Γ : TyCtx} {σ : SimpleType} {Δ Δ' : List (BFIForm Γ)}
    (f : ∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → MemIdx ψ Δ') :
    ∀ {ψ : BFIForm (σ :: Γ)},
      MemIdx ψ (Δ.map BFIForm.weaken) → MemIdx ψ (Δ'.map BFIForm.weaken) :=
  fun hm =>
    let ⟨_, ⟨hχ, hχm⟩⟩ := memIdxOfMap BFIForm.weaken hm
    hχ ▸ (f hχm).map BFIForm.weaken

/-- Structural context weakening for `BFIProof` along any membership map `Δ → Δ'`. -/
def BFIProof.weakenCtx : ∀ {Γ : TyCtx} {Δ Δ' : List (BFIForm Γ)} {φ : BFIForm Γ},
    (∀ {ψ : BFIForm Γ}, MemIdx ψ Δ → MemIdx ψ Δ') → BFIProof Γ Δ φ → BFIProof Γ Δ' φ
  | _, _, _, _, f, .hyp h => .hyp (f h)
  | _, _, _, _, f, .botE d => .botE (d.weakenCtx f)
  | _, _, _, _, f, .andI d₁ d₂ => .andI (d₁.weakenCtx f) (d₂.weakenCtx f)
  | _, _, _, _, f, .andEL d => .andEL (d.weakenCtx f)
  | _, _, _, _, f, .andER d => .andER (d.weakenCtx f)
  | _, _, _, _, f, .orIL d => .orIL (d.weakenCtx f)
  | _, _, _, _, f, .orIR d => .orIR (d.weakenCtx f)
  | _, _, _, _, f, .orE d d₁ d₂ =>
      .orE (d.weakenCtx f) (d₁.weakenCtx (liftMemMap f)) (d₂.weakenCtx (liftMemMap f))
  | _, _, _, _, f, .impI d => .impI (d.weakenCtx (liftMemMap f))
  | _, _, _, _, f, .impE d₁ d₂ => .impE (d₁.weakenCtx f) (d₂.weakenCtx f)
  | _, _, _, _, f, .allI d => .allI (d.weakenCtx (mapWeakenMemMap f))
  | _, _, _, _, f, .allE d t => .allE (d.weakenCtx f) t
  | _, _, _, _, f, .exI t d => .exI t (d.weakenCtx f)
  | _, _, _, _, f, .exE d₁ d₂ =>
      .exE (d₁.weakenCtx f) (d₂.weakenCtx (liftMemMap (mapWeakenMemMap f)))
  | _, _, _, _, f, .ballI d =>
      .ballI (d.weakenCtx (liftMemMap (mapWeakenMemMap f)))
  | _, _, _, _, f, .ballE d t hm => .ballE (d.weakenCtx f) t (hm.weakenCtx f)
  | _, _, _, _, f, .bexI t hm d => .bexI t (hm.weakenCtx f) (d.weakenCtx f)
  | _, _, _, _, f, .bexE d₁ d₂ =>
      .bexE (d₁.weakenCtx f) (d₂.weakenCtx (liftMemMap (liftMemMap (mapWeakenMemMap f))))
  | _, _, _, _, _, .eqConv h => .eqConv h
  | _, _, _, _, f, .eqSubst φ s t heq hφ => .eqSubst φ s t (heq.weakenCtx f) (hφ.weakenCtx f)
  | _, _, _, _, _, .arithAx ax => .arithAx ax
  | _, _, _, _, _, .dneBounded φ hb => .dneBounded φ hb
  | _, _, _, _, _, .bCollection σ τ bd φ => .bCollection σ τ bd φ
  | _, _, _, _, _, .mpBounded σ φ hb => .mpBounded σ φ hb
  | _, _, _, _, _, .mpBoundedIntensional σ φ hb => .mpBoundedIntensional σ φ hb
  | _, _, _, _, _, .ipBounded σ A hb B => .ipBounded σ A hb B
  | _, _, _, _, _, .acBoundedNat τ φ => .acBoundedNat τ φ
  | _, _, _, _, _, .acBoundedHigher σ τ φ => .acBoundedHigher σ τ φ
  | _, _, _, _, f, .pindBounded φ hb hbase hstep =>
      .pindBounded φ hb (hbase.weakenCtx f) (hstep.weakenCtx (liftMemMap (mapWeakenMemMap f)))

/-- Intuitionistic triple-negation elimination `¬¬¬φ → ¬φ` in `BFIProof`. -/
def bfiTripleNegElim {Γ : TyCtx} {Δ : List (BFIForm Γ)} (φ : BFIForm Γ) :
    BFIProof Γ Δ (.impl (.neg (.neg (.neg φ))) (.neg φ)) :=
  .impI (.impI (.impE (.hyp (.there .here)) (.impI (.impE (.hyp .here) (.hyp (.there .here))))))

private theorem tySubst_lift_congr {Γ Δ : TyCtx} {α : SimpleType} {θ₁ θ₂ : TySubst Γ Δ}
    (h : ∀ {σ} (v : TyVar Γ σ), θ₁ v = θ₂ v) {σ} (v : TyVar (α :: Γ) σ) :
    TySubst.lift θ₁ v = TySubst.lift θ₂ v := by
  cases v with | vz => rfl | vs u => exact congrArg PVOmegaTerm.weaken (h u)

private theorem pvOmegaTerm_subst_congr {Γ Δ : TyCtx} {θ₁ θ₂ : TySubst Γ Δ}
    (h : ∀ {σ : SimpleType} (v : TyVar Γ σ), θ₁ v = θ₂ v) :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ), t.subst θ₁ = t.subst θ₂
  | _, .var v => h v
  | _, .tt => rfl
  | _, .pv1 f args => congrArg (PVOmegaTerm.pv1 f) (funext fun j => pvOmegaTerm_subst_congr h (args j))
  | _, .pair a b => congrArg₂ PVOmegaTerm.pair (pvOmegaTerm_subst_congr h a) (pvOmegaTerm_subst_congr h b)
  | _, .fst a => congrArg PVOmegaTerm.fst (pvOmegaTerm_subst_congr h a)
  | _, .snd a => congrArg PVOmegaTerm.snd (pvOmegaTerm_subst_congr h a)
  | _, .lam b => congrArg PVOmegaTerm.lam (pvOmegaTerm_subst_congr (tySubst_lift_congr h) b)
  | _, .app f a => congrArg₂ PVOmegaTerm.app (pvOmegaTerm_subst_congr h f) (pvOmegaTerm_subst_congr h a)
  | _, .condTy c a b => by
      simp only [PVOmegaTerm.subst, pvOmegaTerm_subst_congr h c, pvOmegaTerm_subst_congr h a,
        pvOmegaTerm_subst_congr h b]
  | _, .lrnTerm b s0 s1 bd x => by
      have hl1 : ∀ {σ} (v : TyVar (.nat :: Γ) σ), TySubst.lift (α := .nat) θ₁ v = TySubst.lift θ₂ v :=
        tySubst_lift_congr h
      have hl2 : ∀ {σ} (v : TyVar (.nat :: .nat :: Γ) σ),
          TySubst.lift2 (α := .nat) (β := .nat) θ₁ v = TySubst.lift2 θ₂ v := tySubst_lift_congr hl1
      simp only [PVOmegaTerm.subst, pvOmegaTerm_subst_congr h b, pvOmegaTerm_subst_congr hl2 s0,
        pvOmegaTerm_subst_congr hl2 s1, pvOmegaTerm_subst_congr hl1 bd, pvOmegaTerm_subst_congr h x]

private theorem tySubst_lift_comp_ren {Γ Δ Ξ α} (r : TyRen Γ Δ) (θ : TySubst Δ Ξ) :
    ∀ {σ} (v : TyVar (α :: Γ) σ), TySubst.lift θ (TyRen.lift r v) = TySubst.lift (fun u => θ (r u)) v
  | _, .vz | _, .vs _ => rfl

private theorem tySubst_lift2_comp_ren {Γ Δ Ξ} (r : TyRen Γ Δ) (θ : TySubst Δ Ξ) :
    ∀ {σ} (v : TyVar (.nat :: .nat :: Γ) σ),
      TySubst.lift2 (α := .nat) (β := .nat) θ (TyRen.lift2 r v) = TySubst.lift2 (fun u => θ (r u)) v
  | _, .vz | _, .vs .vz | _, .vs (.vs _) => rfl

private theorem tySubst_lift_id {Γ α} :
    ∀ {σ} (v : TyVar (α :: Γ) σ), TySubst.lift (α := α) TySubst.id v = TySubst.id v
  | _, .vz | _, .vs _ => rfl

private theorem tySubst_lift2_id {Γ} :
    ∀ {σ} (v : TyVar (.nat :: .nat :: Γ) σ),
      TySubst.lift2 (α := .nat) (β := .nat) TySubst.id v = TySubst.id v
  | _, .vz | _, .vs .vz | _, .vs (.vs _) => rfl

private theorem pvOmegaTerm_subst_comp_rename {Γ Δ Ξ : TyCtx}
    (r : TyRen Γ Δ) (θ : TySubst Δ Ξ) :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ),
      (t.rename r).subst θ = t.subst (fun v => θ (r v))
  | _, .var _ | _, .tt => rfl
  | _, .pv1 f args => congrArg (PVOmegaTerm.pv1 f) (funext fun j => pvOmegaTerm_subst_comp_rename r θ (args j))
  | _, .pair a b =>
      congrArg₂ PVOmegaTerm.pair (pvOmegaTerm_subst_comp_rename r θ a) (pvOmegaTerm_subst_comp_rename r θ b)
  | _, .fst a => congrArg PVOmegaTerm.fst (pvOmegaTerm_subst_comp_rename r θ a)
  | _, .snd a => congrArg PVOmegaTerm.snd (pvOmegaTerm_subst_comp_rename r θ a)
  | _, .lam body => congrArg PVOmegaTerm.lam
      ((pvOmegaTerm_subst_comp_rename (TyRen.lift r) (TySubst.lift θ) body).trans
        (pvOmegaTerm_subst_congr (tySubst_lift_comp_ren r θ) body))
  | _, .app f a => congrArg₂ PVOmegaTerm.app (pvOmegaTerm_subst_comp_rename r θ f) (pvOmegaTerm_subst_comp_rename r θ a)
  | _, .condTy c a b => by
      simp only [PVOmegaTerm.rename, PVOmegaTerm.subst, pvOmegaTerm_subst_comp_rename r θ c,
        pvOmegaTerm_subst_comp_rename r θ a, pvOmegaTerm_subst_comp_rename r θ b]
  | _, .lrnTerm b s0 s1 bd x => by
      simp only [PVOmegaTerm.rename, PVOmegaTerm.subst, pvOmegaTerm_subst_comp_rename r θ b,
        pvOmegaTerm_subst_comp_rename (TyRen.lift2 r) (TySubst.lift2 θ) s0,
        pvOmegaTerm_subst_comp_rename (TyRen.lift2 r) (TySubst.lift2 θ) s1,
        pvOmegaTerm_subst_comp_rename (TyRen.lift r) (TySubst.lift θ) bd,
        pvOmegaTerm_subst_comp_rename r θ x]
      rw [pvOmegaTerm_subst_congr (tySubst_lift2_comp_ren r θ) s0,
        pvOmegaTerm_subst_congr (tySubst_lift2_comp_ren r θ) s1,
        pvOmegaTerm_subst_congr (tySubst_lift_comp_ren r θ) bd]

private theorem pvOmegaTerm_subst_id {Γ : TyCtx} :
    ∀ {σ : SimpleType} (t : PVOmegaTerm Γ σ), t.subst TySubst.id = t
  | _, .var _ | _, .tt => rfl
  | _, .pv1 f args => congrArg (PVOmegaTerm.pv1 f) (funext fun j => pvOmegaTerm_subst_id (args j))
  | _, .pair a b => congrArg₂ PVOmegaTerm.pair (pvOmegaTerm_subst_id a) (pvOmegaTerm_subst_id b)
  | _, .fst a => congrArg PVOmegaTerm.fst (pvOmegaTerm_subst_id a)
  | _, .snd a => congrArg PVOmegaTerm.snd (pvOmegaTerm_subst_id a)
  | _, .lam body => congrArg PVOmegaTerm.lam
      ((pvOmegaTerm_subst_congr tySubst_lift_id body).trans (pvOmegaTerm_subst_id body))
  | _, .app f a => congrArg₂ PVOmegaTerm.app (pvOmegaTerm_subst_id f) (pvOmegaTerm_subst_id a)
  | _, .condTy c a b => by
      simp only [PVOmegaTerm.subst, pvOmegaTerm_subst_id c, pvOmegaTerm_subst_id a, pvOmegaTerm_subst_id b]
  | _, .lrnTerm b s0 s1 bd x => by
      simp only [PVOmegaTerm.subst, pvOmegaTerm_subst_id b, pvOmegaTerm_subst_id x]
      rw [(pvOmegaTerm_subst_congr tySubst_lift2_id s0).trans (pvOmegaTerm_subst_id s0),
          (pvOmegaTerm_subst_congr tySubst_lift2_id s1).trans (pvOmegaTerm_subst_id s1),
          (pvOmegaTerm_subst_congr tySubst_lift_id bd).trans (pvOmegaTerm_subst_id bd)]

private theorem bfiForm_subst_congr {Γ Δ : TyCtx} {θ₁ θ₂ : TySubst Γ Δ}
    (h : ∀ {σ : SimpleType} (v : TyVar Γ σ), θ₁ v = θ₂ v) :
    ∀ φ : BFIForm Γ, φ.subst θ₁ = φ.subst θ₂
  | .eq s t => congrArg₂ BFIForm.eq (pvOmegaTerm_subst_congr h s) (pvOmegaTerm_subst_congr h t)
  | .maj σ s t => congrArg₂ (BFIForm.maj σ) (pvOmegaTerm_subst_congr h s) (pvOmegaTerm_subst_congr h t)
  | .bot => rfl
  | .and φ ψ => congrArg₂ BFIForm.and (bfiForm_subst_congr h φ) (bfiForm_subst_congr h ψ)
  | .or φ ψ => congrArg₂ BFIForm.or (bfiForm_subst_congr h φ) (bfiForm_subst_congr h ψ)
  | .impl φ ψ => congrArg₂ BFIForm.impl (bfiForm_subst_congr h φ) (bfiForm_subst_congr h ψ)
  | .bex σ bd body => congrArg₂ (BFIForm.bex σ) (pvOmegaTerm_subst_congr h bd)
      (bfiForm_subst_congr (tySubst_lift_congr h) body)
  | .ball σ bd body => congrArg₂ (BFIForm.ball σ) (pvOmegaTerm_subst_congr h bd)
      (bfiForm_subst_congr (tySubst_lift_congr h) body)
  | .ex σ body => congrArg (BFIForm.ex σ) (bfiForm_subst_congr (tySubst_lift_congr h) body)
  | .all σ body => congrArg (BFIForm.all σ) (bfiForm_subst_congr (tySubst_lift_congr h) body)

private theorem bfiForm_subst_comp_rename {Γ Δ Ξ : TyCtx} (r : TyRen Γ Δ) (θ : TySubst Δ Ξ) :
    ∀ φ : BFIForm Γ, (φ.rename r).subst θ = φ.subst (fun v => θ (r v))
  | .eq s t => congrArg₂ BFIForm.eq (pvOmegaTerm_subst_comp_rename r θ s) (pvOmegaTerm_subst_comp_rename r θ t)
  | .maj σ s t => congrArg₂ (BFIForm.maj σ) (pvOmegaTerm_subst_comp_rename r θ s) (pvOmegaTerm_subst_comp_rename r θ t)
  | .bot => rfl
  | .and φ ψ => congrArg₂ BFIForm.and (bfiForm_subst_comp_rename r θ φ) (bfiForm_subst_comp_rename r θ ψ)
  | .or φ ψ => congrArg₂ BFIForm.or (bfiForm_subst_comp_rename r θ φ) (bfiForm_subst_comp_rename r θ ψ)
  | .impl φ ψ => congrArg₂ BFIForm.impl (bfiForm_subst_comp_rename r θ φ) (bfiForm_subst_comp_rename r θ ψ)
  | .bex σ bd body => congrArg₂ (BFIForm.bex σ) (pvOmegaTerm_subst_comp_rename r θ bd)
      ((bfiForm_subst_comp_rename (TyRen.lift r) (TySubst.lift θ) body).trans
        (bfiForm_subst_congr (tySubst_lift_comp_ren r θ) body))
  | .ball σ bd body => congrArg₂ (BFIForm.ball σ) (pvOmegaTerm_subst_comp_rename r θ bd)
      ((bfiForm_subst_comp_rename (TyRen.lift r) (TySubst.lift θ) body).trans
        (bfiForm_subst_congr (tySubst_lift_comp_ren r θ) body))
  | .ex σ body => congrArg (BFIForm.ex σ)
      ((bfiForm_subst_comp_rename (TyRen.lift r) (TySubst.lift θ) body).trans
        (bfiForm_subst_congr (tySubst_lift_comp_ren r θ) body))
  | .all σ body => congrArg (BFIForm.all σ)
      ((bfiForm_subst_comp_rename (TyRen.lift r) (TySubst.lift θ) body).trans
        (bfiForm_subst_congr (tySubst_lift_comp_ren r θ) body))

private theorem bfiForm_subst_id {Γ : TyCtx} : ∀ φ : BFIForm Γ, φ.subst TySubst.id = φ
  | .eq s t => congrArg₂ BFIForm.eq (pvOmegaTerm_subst_id s) (pvOmegaTerm_subst_id t)
  | .maj σ s t => congrArg₂ (BFIForm.maj σ) (pvOmegaTerm_subst_id s) (pvOmegaTerm_subst_id t)
  | .bot => rfl
  | .and φ ψ => congrArg₂ BFIForm.and (bfiForm_subst_id φ) (bfiForm_subst_id ψ)
  | .or φ ψ => congrArg₂ BFIForm.or (bfiForm_subst_id φ) (bfiForm_subst_id ψ)
  | .impl φ ψ => congrArg₂ BFIForm.impl (bfiForm_subst_id φ) (bfiForm_subst_id ψ)
  | .bex σ bd body => congrArg₂ (BFIForm.bex σ) (pvOmegaTerm_subst_id bd)
      ((bfiForm_subst_congr tySubst_lift_id body).trans (bfiForm_subst_id body))
  | .ball σ bd body => congrArg₂ (BFIForm.ball σ) (pvOmegaTerm_subst_id bd)
      ((bfiForm_subst_congr tySubst_lift_id body).trans (bfiForm_subst_id body))
  | .ex σ body => congrArg (BFIForm.ex σ)
      ((bfiForm_subst_congr tySubst_lift_id body).trans (bfiForm_subst_id body))
  | .all σ body => congrArg (BFIForm.all σ)
      ((bfiForm_subst_congr tySubst_lift_id body).trans (bfiForm_subst_id body))

private theorem bfiForm_substOne_rename_lift_wk {Γ : TyCtx} {σ : SimpleType}
    (φ : BFIForm (σ :: Γ)) :
    (φ.rename (TyRen.lift (TyRen.wk (Γ := Γ) (τ := σ)))).substOne (.var .vz) = φ := by
  rw [BFIForm.substOne, bfiForm_subst_comp_rename]
  exact (bfiForm_subst_congr (θ₂ := TySubst.id) (fun v => by cases v <;> rfl) φ).trans (bfiForm_subst_id φ)

/-- Every Gödel–Gentzen negatively translated formula `negTrans φ` satisfies double-negation
elimination `¬¬(negTrans φ) → negTrans φ` provably inside `BFIProof`. -/
def negTrans_dne : ∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} (φ : BFIForm Γ),
    BFIProof Γ Δ (.impl (.neg (.neg (negTrans φ))) (negTrans φ))
  | _, _, .eq _ _ => bfiTripleNegElim _
  | _, _, .maj _ _ _ => bfiTripleNegElim _
  | _, _, .bot => .impI (.impE (.hyp .here) (.impI (.hyp .here)))
  | _, _, .and φ ψ =>
      .impI (.andI
        (.impE (negTrans_dne φ) (.impI (.impE (.hyp (.there .here))
          (.impI (.impE (.hyp (.there .here)) (.andEL (.hyp .here)))))))
        (.impE (negTrans_dne ψ) (.impI (.impE (.hyp (.there .here))
          (.impI (.impE (.hyp (.there .here)) (.andER (.hyp .here))))))))
  | _, _, .or _ _ => bfiTripleNegElim _
  | _, _, .impl _ ψ =>
      .impI (.impI (.impE (negTrans_dne ψ)
        (.impI (.impE (.hyp (.there (.there .here)))
          (.impI (.impE (.hyp (.there .here)) (.impE (.hyp .here) (.hyp (.there (.there .here))))))))))
  | _, _, .bex _ _ _ => bfiTripleNegElim _
  | _, _, .ball _ _ φ =>
      .impI (.ballI (.impE (negTrans_dne φ)
        (.impI (.impE (.hyp (.there (.there .here)))
          (.impI (.impE (.hyp (.there .here))
            (bfiForm_substOne_rename_lift_wk (negTrans φ) ▸
              .ballE (.hyp .here) (.var .vz) (.hyp (.there (.there .here))))))))))
  | _, _, .ex _ _ => bfiTripleNegElim _
  | _, _, .all _ φ =>
      .impI (.allI (.impE (negTrans_dne φ)
        (.impI (.impE (.hyp (.there .here))
          (.impI (.impE (.hyp (.there .here))
            (bfiForm_substOne_rename_lift_wk (negTrans φ) ▸
              .allE (.hyp .here) (.var .vz))))))))

/-- Full classical higher-type predicate calculus `ClassicalBFIProof Γ Δ φ` over `BFIForm`,
extending intuitionistic predicate logic with unrestricted double-negation elimination `dne`
for arbitrary (including unbounded higher-type) formulas `φ`. -/
inductive ClassicalBFIProof : (Γ : TyCtx) → List (BFIForm Γ) → BFIForm Γ → Type
  | hyp {Γ Δ φ} (h : MemIdx φ Δ) : ClassicalBFIProof Γ Δ φ
  | botE {Γ Δ φ} (d : ClassicalBFIProof Γ Δ .bot) : ClassicalBFIProof Γ Δ φ
  | dne {Γ Δ φ} (d : ClassicalBFIProof Γ Δ (.neg (.neg φ))) : ClassicalBFIProof Γ Δ φ
  | andI {Γ Δ φ ψ} (d₁ : ClassicalBFIProof Γ Δ φ) (d₂ : ClassicalBFIProof Γ Δ ψ) :
      ClassicalBFIProof Γ Δ (.and φ ψ)
  | andEL {Γ Δ φ ψ} (d : ClassicalBFIProof Γ Δ (.and φ ψ)) : ClassicalBFIProof Γ Δ φ
  | andER {Γ Δ φ ψ} (d : ClassicalBFIProof Γ Δ (.and φ ψ)) : ClassicalBFIProof Γ Δ ψ
  | orIL {Γ Δ φ ψ} (d : ClassicalBFIProof Γ Δ φ) : ClassicalBFIProof Γ Δ (.or φ ψ)
  | orIR {Γ Δ φ ψ} (d : ClassicalBFIProof Γ Δ ψ) : ClassicalBFIProof Γ Δ (.or φ ψ)
  | orE {Γ Δ φ ψ χ} (d : ClassicalBFIProof Γ Δ (.or φ ψ))
      (d₁ : ClassicalBFIProof Γ (φ :: Δ) χ) (d₂ : ClassicalBFIProof Γ (ψ :: Δ) χ) :
      ClassicalBFIProof Γ Δ χ
  | impI {Γ Δ φ ψ} (d : ClassicalBFIProof Γ (φ :: Δ) ψ) : ClassicalBFIProof Γ Δ (.impl φ ψ)
  | impE {Γ Δ φ ψ} (d₁ : ClassicalBFIProof Γ Δ (.impl φ ψ)) (d₂ : ClassicalBFIProof Γ Δ φ) :
      ClassicalBFIProof Γ Δ ψ
  | allI {Γ Δ σ φ} (d : ClassicalBFIProof (σ :: Γ) (Δ.map BFIForm.weaken) φ) :
      ClassicalBFIProof Γ Δ (.all σ φ)
  | allE {Γ Δ σ φ} (d : ClassicalBFIProof Γ Δ (.all σ φ)) (t : PVOmegaTerm Γ σ) :
      ClassicalBFIProof Γ Δ (φ.substOne t)
  | exI {Γ Δ σ φ} (t : PVOmegaTerm Γ σ) (d : ClassicalBFIProof Γ Δ (φ.substOne t)) :
      ClassicalBFIProof Γ Δ (.ex σ φ)
  | exE {Γ Δ σ φ χ} (d₁ : ClassicalBFIProof Γ Δ (.ex σ φ))
      (d₂ : ClassicalBFIProof (σ :: Γ) (φ :: Δ.map BFIForm.weaken) χ.weaken) :
      ClassicalBFIProof Γ Δ χ
  | eqConv {Γ Δ} {s t : PVOmegaTerm Γ .nat} (h : PVOmegaConv s t) :
      ClassicalBFIProof Γ Δ (.eq s t)

/-- Mapping `negTrans` commutes with mapping `BFIForm.weaken` across a context list `Δ`. -/
theorem map_negTrans_weaken {Γ : TyCtx} {σ : SimpleType} (Δ : List (BFIForm Γ)) :
    (Δ.map (BFIForm.weaken (τ := σ))).map negTrans =
      (Δ.map negTrans).map (BFIForm.weaken (τ := σ)) := by
  induction Δ with
  | nil => rfl
  | cons φ Δ' ih => simp only [List.map_cons, negTrans_weaken, ih]

/-- **Gödel–Gentzen Embedding of Full Classical Predicate Logic into `BFIProof`
(`classical_to_bfi_negTrans`):**
Every classical derivation `ClassicalBFIProof Γ Δ φ` (with unrestricted `dne`) translates
constructively into `BFIProof Γ (Δ.map negTrans) (negTrans φ)`. -/
def classical_to_bfi_negTrans : ∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ},
    ClassicalBFIProof Γ Δ φ → BFIProof Γ (Δ.map negTrans) (negTrans φ)
  | _, _, _, .hyp h => .hyp (h.map negTrans)
  | _, _, _, .botE d => .botE (classical_to_bfi_negTrans d)
  | _, _, φ, .dne d => .impE (negTrans_dne φ) (classical_to_bfi_negTrans d)
  | _, _, _, .andI d₁ d₂ => .andI (classical_to_bfi_negTrans d₁) (classical_to_bfi_negTrans d₂)
  | _, _, _, .andEL d => .andEL (classical_to_bfi_negTrans d)
  | _, _, _, .andER d => .andER (classical_to_bfi_negTrans d)
  | _, _, _, .orIL d =>
      .impI (.impE (.andEL (.hyp .here)) ((classical_to_bfi_negTrans d).weakenCtx .there))
  | _, _, _, .orIR d =>
      .impI (.impE (.andER (.hyp .here)) ((classical_to_bfi_negTrans d).weakenCtx .there))
  | _, _, χ, .orE d d₁ d₂ =>
      let td := classical_to_bfi_negTrans d
      let td₁ := classical_to_bfi_negTrans d₁
      let td₂ := classical_to_bfi_negTrans d₂
      .impE (negTrans_dne χ)
        (.impI (.impE (td.weakenCtx .there)
          (.andI
            (.impI (.impE (.hyp (.there .here))
              (td₁.weakenCtx (liftMemMap (fun h => .there h)))))
            (.impI (.impE (.hyp (.there .here))
              (td₂.weakenCtx (liftMemMap (fun h => .there h))))))))
  | _, _, _, .impI d => .impI (classical_to_bfi_negTrans d)
  | _, _, _, .impE d₁ d₂ => .impE (classical_to_bfi_negTrans d₁) (classical_to_bfi_negTrans d₂)
  | _, Δ, _, .allI (σ := σ) d =>
      .allI (map_negTrans_weaken (σ := σ) Δ ▸ classical_to_bfi_negTrans d)
  | _, _, _, .allE (φ := φ) d t => by
      have h := BFIProof.allE (classical_to_bfi_negTrans d) t
      rw [BFIForm.substOne, ← negTrans_subst] at h
      exact h
  | Γ, Δ, _, .exI (φ := φ) t d => by
      have td : BFIProof Γ (Δ.map negTrans) ((negTrans φ).substOne t) := by
        have h := classical_to_bfi_negTrans d
        rw [BFIForm.substOne, negTrans_subst] at h
        exact h
      exact .impI (.impE (.allE (.hyp .here) t) (td.weakenCtx .there))
  | _, Δ, χ, .exE (σ := σ) (φ := φ) d₁ d₂ =>
      let td₁ := classical_to_bfi_negTrans d₁
      let td₂ : BFIProof (σ :: _) (negTrans φ :: (Δ.map negTrans).map BFIForm.weaken)
          (negTrans χ).weaken := by
        have h1 := classical_to_bfi_negTrans d₂
        rw [List.map_cons, map_negTrans_weaken, negTrans_weaken] at h1
        exact h1
      .impE (negTrans_dne χ)
        (.impI (.impE (td₁.weakenCtx .there)
          (.allI (.impI (.impE (.hyp (.there .here))
            (td₂.weakenCtx (liftMemMap (fun h => .there h))))))))
  | _, _, _, .eqConv h => .impI (.impE (.hyp .here) (.eqConv h))

/-- **Soundness of Classical `BFI` (`classical_bfi_soundness`):**
Every classical predicate derivation `ClassicalBFIProof Γ Δ φ` (including full `DNE` / `LEM`)
extracts a sound, self-majorizing `PV^ω` `BFI` realizer for its Gödel–Gentzen translation
`negTrans φ` under `Δ.map negTrans`. -/
theorem classical_bfi_soundness {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ}
    (π : ClassicalBFIProof Γ Δ φ) :
    BFISound (extractBFI (classical_to_bfi_negTrans π)) :=
  bfi_soundness (classical_to_bfi_negTrans π)

end PNP.FerreiraOlivaBoundedDialectica
