/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicCore
import PNP.SoftLinearLogicNorm

/-!
# Weighted Subject Reduction for Bounded Linear Logic (`PNP.BoundedLinearLogicSubjectReduction`)

This module proves the Girard–Scedrov–Scott (1992, *Bounded linear logic: a modular approach to
polynomial-time computability*, Theoretical Computer Science 97(1), 1–66) weighted subject
reduction theorem for the `BLL2` calculus of `PNP.BoundedLinearLogicCore`: every cut-elimination
step preserves typing and strictly decreases the explicit resource-polynomial weight of the
derivation (up to the two weight-neutral commuting conversions, which strictly decrease the
commuting score `commScore`).

## Main Components

1. **Type-Map Stability (`HasBLLType.mapTy_all`):**
   A single generic stability theorem for typing under type-variable shifting
   (`HasBLLType.tyShift_all`), type substitution (`HasBLLType.tySubst_all`), and resource
   instantiation (`HasBLLType.resSubst_all`, the genericity of free resource variables).
2. **Weighted Renaming and Parallel Substitution (`HasBLLType.rename_all`,
   `HasBLLType.subst_all`):**
   Linear renaming preserves weights exactly, and linear parallel substitution adds the total
   weight of the substituted terms.
3. **Exponential Contractions:**
   Weighted typing of rank-`r` multiplexing against a promoted box
   (`reduceBang_preserves_typing`) and of head merging (`mergeHead_preserves_typing`).
4. **Weighted Subject Reduction (`bllStep_weighted_subject_reduction`,
   `bllStep_preserves_typing`):**
   Every `BLLStep` across all linear, exponential (dereliction, weakening, multiplexing,
   contraction, digging, head merging, promotion), additive, and polymorphic contractions
   preserves `HasBLLType` and satisfies the decrease certificate `BLLDecr`.

Prior art and the exact formalized `BLL2` fragment are documented in
`PNP.BoundedLinearLogicCore`. Every declaration in this module is constructive and
`Classical.choice`-free.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic

/-! ## Section 1: Stability of Typing under Type Maps -/

/-- Apply a type-level map `f : BLLTy → BLLTy` across all active entries of a `BLLCtx`. -/
def mapCtx (f : BLLTy → BLLTy) (Γ : BLLCtx) : BLLCtx :=
  Γ.map (Option.map f)

private theorem allNone_mapCtx (f : BLLTy → BLLTy) {Γ : BLLCtx} (h : AllNone Γ) :
    AllNone (mapCtx f Γ) := by
  induction Γ with
  | nil => trivial
  | cons o Γ ih =>
      cases o with
      | none => exact ih h
      | some _ => cases h

private theorem singleton_mapCtx (f : BLLTy → BLLTy) {Γ : BLLCtx} {i : Nat} {A : BLLTy}
    (h : IsSingletonCtx Γ i A) : IsSingletonCtx (mapCtx f Γ) i (f A) := by
  induction h with
  | head hn => exact .head (allNone_mapCtx f hn)
  | tail _ ih => exact .tail ih

private theorem ctxSplit_mapCtx (f : BLLTy → BLLTy) {Γ₁ Γ₂ Γ : BLLCtx}
    (h : CtxSplit Γ₁ Γ₂ Γ) : CtxSplit (mapCtx f Γ₁) (mapCtx f Γ₂) (mapCtx f Γ) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (f A)) ih
      | right A => exact .cons (.right (f A)) ih

private theorem mapCtx_replicate_append (f : BLLTy → BLLTy) (r : Nat) (A : BLLTy) (Γ : BLLCtx) :
    mapCtx f (List.replicate r (some A) ++ Γ) =
      List.replicate r (some (f A)) ++ mapCtx f Γ := by
  induction r with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, mapCtx, List.map_cons, Option.map_some]
      exact congrArg (some (f A) :: ·) ih

private theorem mapCtx_map_some (f : BLLTy → BLLTy) (As : List BLLTy) :
    mapCtx f (As.map some) = (As.map f).map some := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg (some (f A) :: ·) ih

/-- Generic stability of weighted typing under a binder-depth-indexed family of type maps
`f k` acting homomorphically on formulas and by the resource substitution `τ` on storage bounds
and weights. -/
theorem HasBLLType.mapTy_all (f : Nat → BLLTy → BLLTy) (τ : Nat → ResPoly)
    (hOne : ∀ k, f k .one = .one)
    (hLolli : ∀ k A B, f k (.lolli A B) = .lolli (f k A) (f k B))
    (hTensor : ∀ k A B, f k (.tensor A B) = .tensor (f k A) (f k B))
    (hOplus : ∀ k A B, f k (.oplus A B) = .oplus (f k A) (f k B))
    (hBang : ∀ k p A, f k (.bang p A) = .bang (p.subst τ) (f k A))
    (hForall : ∀ k A, f k (.forallTy A) = .forallTy (f (k + 1) A))
    (hSubst0 : ∀ k S A, f k (tySubst0 S A) = tySubst0 (f k S) (f (k + 1) A))
    (hShift0 : ∀ k T, f (k + 1) (tyShift0 T) = tyShift0 (f k T)) :
    (∀ {Γ t A w}, HasBLLType Γ t A w → ∀ k,
      HasBLLType (mapCtx (f k) Γ) t (f k A) (w.subst τ)) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w → ∀ k,
      HasBLLTypeList (mapCtx (f k) Γ) ts (As.map (f k)) (w.subst τ)) := by
  apply HasBLLType.inductWithList
  · intro Γ i A _ hs k
    exact .var (singleton_mapCtx _ hs)
  · intro Γ _ hn hw k
    rw [hOne]
    exact .unitI (allNone_mapCtx _ hn) (hw.subst τ)
  · intro Γ₁ Γ₂ Γ t u C _ _ _ hsp _ _ hw iht ihu k
    have h1 := iht k
    rw [hOne] at h1
    exact .unitE (ctxSplit_mapCtx _ hsp) h1 (ihu k) (hw.subst τ)
  · intro Γ A B u _ _ _ hw ihu k
    rw [hLolli]
    exact .lolliI (ihu k) (hw.subst τ)
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ hw ihu ihv k
    have h1 := ihu k
    rw [hLolli] at h1
    exact .lolliE (ctxSplit_mapCtx _ hsp) h1 (ihv k) (hw.subst τ)
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ hw ihu ihv k
    rw [hTensor]
    exact .tensorI (ctxSplit_mapCtx _ hsp) (ihu k) (ihv k) (hw.subst τ)
  · intro Γ₁ Γ₂ Γ A B C t u _ _ _ hsp _ _ hw iht ihu k
    have h1 := iht k
    rw [hTensor] at h1
    exact .tensorE (ctxSplit_mapCtx _ hsp) h1 (ihu k) (hw.subst τ)
  · intro Γ A B t _ _ _ hw iht k
    rw [hOplus]
    exact .oplusIL (iht k) (hw.subst τ)
  · intro Γ A B t _ _ _ hw iht k
    rw [hOplus]
    exact .oplusIR (iht k) (hw.subst τ)
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ _ _ _ _ _ hsp _ _ _ _ hw iht ihenv ihu₁ ihu₂ k
    have h1 := iht k
    rw [hOplus] at h1
    refine .oplusE (ctxSplit_mapCtx _ hsp) h1 (ihenv k) ?_ ?_ (hw.subst τ)
    · simpa only [mapCtx, List.map_cons, Option.map_some, ← mapCtx_map_some] using ihu₁ k
    · simpa only [mapCtx, List.map_cons, Option.map_some, ← mapCtx_map_some] using ihu₂ k
  · intro Γ A u _ _ _ hw ihu k
    rw [hForall]
    have hctx : ctxTyShift0 (mapCtx (f k) Γ) = mapCtx (f (k + 1)) (ctxTyShift0 Γ) := by
      unfold ctxTyShift0 mapCtx
      rw [List.map_map, List.map_map]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some T =>
          simp only [Function.comp_apply, Option.map_some]
          exact congrArg some (hShift0 k T).symm
    refine .forallI ?_ (hw.subst τ)
    rw [hctx]
    exact ihu (k + 1)
  · intro Γ A S u _ _ _ hw ihu k
    have h1 := ihu k
    rw [hForall] at h1
    rw [hSubst0]
    exact .forallE (f k S) h1 (hw.subst τ)
  · intro Γ As B p args v _ _ _ hp _ _ hw ihargs ihv k
    have hmap : (As.map (BLLTy.bang p)).map (f k) =
        (As.map (f k)).map (BLLTy.bang (p.subst τ)) := by
      simp [List.map_map, Function.comp_def, hBang]
    have h1 := ihargs k
    rw [hmap] at h1
    have h2 := ihv k
    rw [mapCtx_map_some] at h2
    rw [hBang]
    exact .promote (hp.subst τ) h1 h2 (hw.subst τ)
  · intro Γ₁ Γ₂ Γ A C p r z u _ _ _ hsp _ hr _ hw ihz ihu k
    have h1 := ihz k
    rw [hBang] at h1
    have h2 := ihu k
    rw [mapCtx_replicate_append] at h2
    exact .multiplex r (ctxSplit_mapCtx _ hsp) h1 (hr.subst τ) h2 (hw.subst τ)
  · intro Γ A P' p q z _ _ _ hp hq hpq hw ihz k
    have h1 := ihz k
    rw [hBang] at h1
    rw [hTensor, hBang, hBang]
    exact .contr (p.subst τ) (q.subst τ) h1 (hp.subst τ) (hq.subst τ) (hpq.subst τ) (hw.subst τ)
  · intro Γ A P' p q z _ _ _ hp hq hpq hw ihz k
    have h1 := ihz k
    rw [hBang] at h1
    rw [hBang, hBang]
    exact .dig (p.subst τ) (q.subst τ) h1 (hp.subst τ) (hq.subst τ) (hpq.subst τ) (hw.subst τ)
  · intro Γ _ hn k
    exact .nil (allNone_mapCtx _ hn)
  · intro Γ₁ Γ₂ Γ t ts A As _ _ _ hsp _ _ hw iht ihts k
    exact .cons (ctxSplit_mapCtx _ hsp) (iht k) (ihts k) (hw.subst τ)

/-- Type-variable shifting preserves `HasBLLType` and `HasBLLTypeList` with the same weight. -/
theorem HasBLLType.tyShift_all (d c : Nat) :
    (∀ {Γ t A w}, HasBLLType Γ t A w →
      HasBLLType (mapCtx (tyShift d c) Γ) t (tyShift d c A) w) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w →
      HasBLLTypeList (mapCtx (tyShift d c) Γ) ts (As.map (tyShift d c)) w) := by
  have hgen := HasBLLType.mapTy_all (fun k => tyShift d (c + k)) ResPoly.var
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun k p A => by
      simp only [tyShift, ResPoly.subst_var])
    (fun _ _ => rfl)
    (fun k S A => by
      have hsub := tyShift_tySubst_ge d 0 (c + k) S A
      simp only [Nat.zero_add] at hsub
      exact hsub)
    (fun k T => by
      have hcomm := tyShift_tyShift_comm 1 d 0 (c + k) (Nat.zero_le _) T
      rw [show c + (k + 1) = c + k + 1 by omega]
      exact hcomm.symm)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := hgen.1 h 0
    rwa [ResPoly.subst_var] at h0
  · have h0 := hgen.2 h 0
    rwa [ResPoly.subst_var] at h0

/-- Type-variable substitution preserves `HasBLLType` and `HasBLLTypeList` with the same
weight. -/
theorem HasBLLType.tySubst_all (target : Nat) (S : BLLTy) :
    (∀ {Γ t A w}, HasBLLType Γ t A w →
      HasBLLType (mapCtx (tySubst target S) Γ) t (tySubst target S A) w) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w →
      HasBLLTypeList (mapCtx (tySubst target S) Γ) ts (As.map (tySubst target S)) w) := by
  have hgen := HasBLLType.mapTy_all (fun k => tySubst (target + k) S) ResPoly.var
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun k p A => by
      simp only [tySubst, ResPoly.subst_var])
    (fun _ _ => rfl)
    (fun k R A => tySubst_tySubst0 (target + k) S R A)
    (fun k T => by
      rw [show target + (k + 1) = target + k + 1 by omega]
      exact (tyShift_tySubst_le 1 0 (target + k) (Nat.zero_le _) S T).symm)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := hgen.1 h 0
    rwa [ResPoly.subst_var] at h0
  · have h0 := hgen.2 h 0
    rwa [ResPoly.subst_var] at h0

/-- **Resource Genericity:** typing derivations are generic in their free resource variables,
so instantiating them by any resource substitution `σ` preserves `HasBLLType` and
`HasBLLTypeList`, instantiating the weight polynomial accordingly. -/
theorem HasBLLType.resSubst_all (σ : Nat → ResPoly) :
    (∀ {Γ t A w}, HasBLLType Γ t A w →
      HasBLLType (ctxResSubst σ Γ) t (tyResSubst σ A) (w.subst σ)) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w →
      HasBLLTypeList (ctxResSubst σ Γ) ts (As.map (tyResSubst σ)) (w.subst σ)) := by
  have hgen := HasBLLType.mapTy_all (fun _ => tyResSubst σ) σ
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ S A => tyResSubst_tySubst σ 0 S A)
    (fun _ T => tyResSubst_tyShift σ 1 0 T)
  exact ⟨fun h => hgen.1 h 0, fun h => hgen.2 h 0⟩

/-- Instantiating the outermost type quantifier of a context-shifted derivation. -/
theorem HasBLLType.tySubst0_of_shifted {Γ : BLLCtx} {u : BLLTerm} {A : BLLTy} {w : ResPoly}
    (S : BLLTy) (hu : HasBLLType (ctxTyShift0 Γ) u A w) : HasBLLType Γ u (tySubst0 S A) w := by
  have hsub := (HasBLLType.tySubst_all 0 S).1 hu
  have hctx : mapCtx (tySubst 0 S) (ctxTyShift0 Γ) = Γ := by
    unfold mapCtx ctxTyShift0
    rw [List.map_map]
    have hid : (Option.map (tySubst 0 S) ∘ Option.map tyShift0) = id := by
      funext o
      cases o with
      | none => rfl
      | some T =>
          have hc := tySubst_tyShift_cancel 0 S T
          simp only [Function.comp_apply, Option.map_some, id_eq]
          exact congrArg some hc
    rw [hid, List.map_id]
  rw [hctx] at hsub
  exact hsub

/-! ## Section 2: Context Algebra and Weighted Linear Renaming -/

/-- Associativity of `CtxSplit`: if `Γ₁ ⋈ Γ₂ = Γ` and `Γ₂₁ ⋈ Γ₂₂ = Γ₂`, then there exists `Δ`
such that `Γ₁ ⋈ Γ₂₁ = Δ` and `Δ ⋈ Γ₂₂ = Γ`. -/
theorem CtxSplit.assoc_right {Γ₁ Γ₂ Γ Γ₂₁ Γ₂₂ : BLLCtx}
    (h : CtxSplit Γ₁ Γ₂ Γ) (h₂ : CtxSplit Γ₂₁ Γ₂₂ Γ₂) :
    ∃ Δ : BLLCtx, CtxSplit Γ₁ Γ₂₁ Δ ∧ CtxSplit Δ Γ₂₂ Γ := by
  induction h generalizing Γ₂₁ Γ₂₂ with
  | nil =>
      cases h₂
      exact ⟨[], .nil, .nil⟩
  | cons he _ ih =>
      cases h₂ with
      | cons he₂ htl₂ =>
          obtain ⟨Δ, hΔ₁, hΔ₂⟩ := ih htl₂
          cases he with
          | none =>
              cases he₂
              exact ⟨none :: Δ, .cons .none hΔ₁, .cons .none hΔ₂⟩
          | left A =>
              cases he₂
              exact ⟨some A :: Δ, .cons (.left A) hΔ₁, .cons (.left A) hΔ₂⟩
          | right A =>
              cases he₂ with
              | left _ => exact ⟨some A :: Δ, .cons (.right A) hΔ₁, .cons (.left A) hΔ₂⟩
              | right _ => exact ⟨none :: Δ, .cons .none hΔ₁, .cons (.right A) hΔ₂⟩

private theorem ctxSplit_allNone_self {Δ : BLLCtx} (h : AllNone Δ) : CtxSplit Δ Δ Δ := by
  induction Δ with
  | nil => exact .nil
  | cons o Δ ih =>
      cases o with
      | none => exact .cons .none (ih h)
      | some _ => cases h

/-- Build a singleton context of length `n` with `some A` at position `i < n` and `none` elsewhere. -/
def mkSingletonCtx : Nat → Nat → BLLTy → BLLCtx
  | 0, _, _ => []
  | n + 1, 0, A => some A :: List.replicate n none
  | n + 1, i + 1, A => none :: mkSingletonCtx n i A

private theorem mkSingletonCtx_length : ∀ n i A, (mkSingletonCtx n i A).length = n
  | 0, _, _ => rfl
  | n + 1, 0, _ => by simp [mkSingletonCtx]
  | n + 1, i + 1, A => congrArg Nat.succ (mkSingletonCtx_length n i A)

private theorem mkSingletonCtx_isSingleton : ∀ {n i : Nat} (A : BLLTy), i < n →
    IsSingletonCtx (mkSingletonCtx n i A) i A
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, 0, _, _ => .head (allNone_replicate n)
  | _ + 1, _ + 1, A, hi => .tail (mkSingletonCtx_isSingleton A (Nat.lt_of_succ_lt_succ hi))
/-- Linear variable-renaming context relation `RenameCtx Γ Δ ρ`: maps each `some A` at position
`x` in `Γ` injectively onto `some A` at `ρ x` in `Δ` with no leftover active entries in `Δ`. -/
inductive RenameCtx : BLLCtx → BLLCtx → (Nat → Nat) → Prop
  | nil {Δ : BLLCtx} {ρ : Nat → Nat} :
      AllNone Δ → RenameCtx [] Δ ρ
  | consNone {Γ Δ : BLLCtx} {ρ : Nat → Nat} :
      RenameCtx Γ Δ (fun x => ρ (x + 1)) →
      RenameCtx (none :: Γ) Δ ρ
  | consSome {A : BLLTy} {Γ Δ₁ Δ₂ Δ : BLLCtx} {ρ : Nat → Nat} :
      CtxSplit Δ₁ Δ₂ Δ →
      IsSingletonCtx Δ₁ (ρ 0) A →
      RenameCtx Γ Δ₂ (fun x => ρ (x + 1)) →
      RenameCtx (some A :: Γ) Δ ρ

private theorem RenameCtx.congr {Γ Δ : BLLCtx} {ρ₁ ρ₂ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ₁) (heq : ∀ x, ρ₁ x = ρ₂ x) : RenameCtx Γ Δ ρ₂ := by
  induction h generalizing ρ₂ with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone (ih (fun x => heq (x + 1)))
  | consSome hsp hs _ ih =>
      exact .consSome hsp (heq 0 ▸ hs) (ih (fun x => heq (x + 1)))

private theorem RenameCtx.allNone {Γ Δ : BLLCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) (hn : AllNone Γ) : AllNone Δ := by
  induction h with
  | nil hΔ => exact hΔ
  | consNone _ ih => exact ih hn
  | consSome _ _ _ _ => cases hn

private theorem RenameCtx.singleton {Γ Δ : BLLCtx} {ρ : Nat → Nat} {i : Nat} {A : BLLTy}
    (h : RenameCtx Γ Δ ρ) (hs : IsSingletonCtx Γ i A) : IsSingletonCtx Δ (ρ i) A := by
  induction h generalizing i with
  | nil _ => cases hs
  | consNone _ ih =>
      cases hs with
      | tail hs' => exact ih hs'
  | consSome hsp hs₀ hrest _ =>
      cases hs with
      | head hn =>
          have hnone : AllNone _ := hrest.allNone hn
          have heq := hsp.eq_of_allNone_right hnone
          exact heq ▸ hs₀

private theorem RenameCtx.split {Γ₁ Γ₂ Γ Δ : BLLCtx} {ρ : Nat → Nat}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hren : RenameCtx Γ Δ ρ) :
    ∃ Δ₁ Δ₂, CtxSplit Δ₁ Δ₂ Δ ∧ RenameCtx Γ₁ Δ₁ ρ ∧ RenameCtx Γ₂ Δ₂ ρ := by
  induction hsp generalizing Δ ρ with
  | nil =>
      cases hren with
      | nil hn => exact ⟨Δ, Δ, ctxSplit_allNone_self hn, .nil hn, .nil hn⟩
  | cons he _ ih =>
      cases he with
      | none =>
          cases hren with
          | consNone hrest =>
              obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := ih hrest
              exact ⟨Δ₁, Δ₂, hdsp, .consNone hr₁, .consNone hr₂⟩
      | left A =>
          cases hren with
          | consSome hd0 hs₀ hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hr₁, hr₂⟩ := ih hrest
              obtain ⟨Δ₁, hd_left, hd_top⟩ := hd0.assoc_right hdr
              exact ⟨Δ₁, Δ_r2, hd_top, .consSome hd_left hs₀ hr₁, .consNone hr₂⟩
      | right A =>
          cases hren with
          | consSome hd0 hs₀ hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hr₁, hr₂⟩ := ih hrest
              obtain ⟨Δ₂, hd_right, hd_top⟩ := hd0.assoc_right hdr.symm
              exact ⟨Δ_r1, Δ₂, hd_top.symm, .consNone hr₁, .consSome hd_right hs₀ hr₂⟩

private theorem RenameCtx.padOne {Γ Δ : BLLCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx Γ (none :: Δ) (fun x => 1 + ρ x) := by
  induction h with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone ih
  | @consSome A_t _ Δ₁_t _ _ ρ_t hsp hs₀ _ ih =>
      have hs' : IsSingletonCtx (none :: Δ₁_t) (1 + ρ_t 0) A_t := by
        rw [Nat.add_comm 1 (ρ_t 0)]
        exact .tail hs₀
      exact .consSome (.cons .none hsp) hs' ih

private theorem RenameCtx.liftOne (B : BLLTy) {Γ Δ : BLLCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx (some B :: Γ) (some B :: Δ) (liftRen 1 ρ) := by
  have hsp : CtxSplit (some B :: List.replicate Δ.length none) (none :: Δ) (some B :: Δ) :=
    .cons (.left B) (ctxSplit_none_left Δ)
  have hs₀ : IsSingletonCtx (some B :: List.replicate Δ.length none) (liftRen 1 ρ 0) B :=
    .head (allNone_replicate Δ.length)
  have hrest : RenameCtx Γ (none :: Δ) (fun x => liftRen 1 ρ (x + 1)) :=
    h.padOne.congr fun x => by simp [liftRen]
  exact .consSome hsp hs₀ hrest

private theorem RenameCtx.liftTwo (A B : BLLTy) {Γ Δ : BLLCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) :
    RenameCtx (some A :: some B :: Γ) (some A :: some B :: Δ) (liftRen 2 ρ) := by
  refine ((h.liftOne B).liftOne A).congr fun x => ?_
  simp only [liftRen]
  by_cases hx0 : x < 1
  · have hx2 : x < 2 := by omega
    simp [hx0, hx2]
  · by_cases hx1 : x - 1 < 1
    · have hx2 : x < 2 := by omega
      have hval : 1 + (x - 1) = x := by omega
      simp [hx0, hx1, hx2, hval]
    · have hx2 : ¬ x < 2 := by omega
      have hsub : x - 1 - 1 = x - 2 := by omega
      have hadd : 1 + (1 + ρ (x - 2)) = 2 + ρ (x - 2) := by omega
      simp [hx0, hx1, hx2, hsub, hadd]

private theorem RenameCtx.liftRep : ∀ (r : Nat) (A : BLLTy) {Γ Δ : BLLCtx} {ρ : Nat → Nat},
    RenameCtx Γ Δ ρ →
    RenameCtx (List.replicate r (some A) ++ Γ) (List.replicate r (some A) ++ Δ) (liftRen r ρ)
  | 0, _, _, _, _, h =>
      h.congr fun x => by simp [liftRen]
  | r + 1, A, _, _, ρ, h => by
      have ih := (RenameCtx.liftRep r A h).liftOne A
      refine ih.congr fun x => ?_
      simp only [liftRen]
      by_cases hx0 : x < 1
      · have hxr : x < r + 1 := by omega
        simp [hx0, hxr]
      · by_cases hxr : x - 1 < r
        · have hxr' : x < r + 1 := by omega
          have hval : 1 + (x - 1) = x := by omega
          simp [hx0, hxr, hxr', hval]
        · have hxr' : ¬ x < r + 1 := by omega
          have hsub : x - 1 - r = x - (r + 1) := by omega
          have hadd : 1 + (r + ρ (x - (r + 1))) = r + 1 + ρ (x - (r + 1)) := by omega
          simp [hx0, hxr, hxr', hsub, hadd]

private theorem RenameCtx.tyShift0 {Γ Δ : BLLCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx (ctxTyShift0 Γ) (ctxTyShift0 Δ) ρ := by
  induction h with
  | nil hn => exact .nil (allNone_mapCtx _ hn)
  | consNone _ ih => exact .consNone ih
  | consSome hsp hs₀ _ ih =>
      exact .consSome (ctxSplit_mapCtx _ hsp) (singleton_mapCtx _ hs₀) ih

private theorem RenameCtx.id : ∀ Γ : BLLCtx, RenameCtx Γ Γ (fun x => x)
  | [] => .nil trivial
  | none :: Γ =>
      .consNone ((RenameCtx.id Γ).padOne.congr fun x => Nat.add_comm 1 x)
  | some A :: Γ =>
      ((RenameCtx.id Γ).liftOne A).congr fun x => by
        simp only [liftRen]
        split <;> omega

/-- Variable renaming preserves `HasBLLType` and `HasBLLTypeList` with the same weight. -/
theorem HasBLLType.rename_all :
    (∀ {Γ t A w}, HasBLLType Γ t A w → ∀ {Δ ρ}, RenameCtx Γ Δ ρ →
      HasBLLType Δ (rename ρ t) A w) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w → ∀ {Δ ρ}, RenameCtx Γ Δ ρ →
      HasBLLTypeList Δ (renameList ρ ts) As w) := by
  apply HasBLLType.inductWithList
  · intro Γ i A _ hs Δ ρ hr
    exact .var (hr.singleton hs)
  · intro Γ _ hn hw Δ ρ hr
    exact .unitI (hr.allNone hn) hw
  · intro Γ₁ Γ₂ Γ t u C _ _ _ hsp _ _ hw iht ihu Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .unitE hdsp (iht hr₁) (ihu hr₂) hw
  · intro Γ A B u _ _ _ hw ihu Δ ρ hr
    exact .lolliI (ihu (hr.liftOne A)) hw
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ hw ihu ihv Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .lolliE hdsp (ihu hr₁) (ihv hr₂) hw
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ hw ihu ihv Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .tensorI hdsp (ihu hr₁) (ihv hr₂) hw
  · intro Γ₁ Γ₂ Γ A B C t u _ _ _ hsp _ _ hw iht ihu Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .tensorE hdsp (iht hr₁) (ihu (hr₂.liftTwo A B)) hw
  · intro Γ A B t _ _ _ hw iht Δ ρ hr
    exact .oplusIL (iht hr) hw
  · intro Γ A B t _ _ _ hw iht Δ ρ hr
    exact .oplusIR (iht hr) hw
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ _ _ _ _ _ hsp _ _ hu₁ hu₂ hw iht ihenv _ _ Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    refine .oplusE hdsp (iht hr₁) (ihenv hr₂) hu₁ hu₂ ?_
    rw [renameList_length]
    exact hw
  · intro Γ A u _ _ _ hw ihu Δ ρ hr
    exact .forallI (ihu hr.tyShift0) hw
  · intro Γ A S u _ _ _ hw ihu Δ ρ hr
    exact .forallE S (ihu hr) hw
  · intro Γ As B p args v _ _ _ hp _ hv hw ihargs _ Δ ρ hr
    refine .promote hp (ihargs hr) hv ?_
    rw [renameList_length]
    exact hw
  · intro Γ₁ Γ₂ Γ A C p r z u _ _ _ hsp _ hrk _ hw ihz ihu Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .multiplex r hdsp (ihz hr₁) hrk (ihu (hr₂.liftRep r A)) hw
  · intro Γ A P' p q z _ _ _ hp hq hpq hw ihz Δ ρ hr
    exact .contr p q (ihz hr) hp hq hpq hw
  · intro Γ A P' p q z _ _ _ hp hq hpq hw ihz Δ ρ hr
    exact .dig p q (ihz hr) hp hq hpq hw
  · intro Γ _ hn Δ ρ hr
    exact .nil (hr.allNone hn)
  · intro Γ₁ Γ₂ Γ t ts A As _ _ _ hsp _ _ hw iht ihts Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .cons hdsp (iht hr₁) (ihts hr₂) hw

/-- Prepending `none` to a linear context types `rename (· + 1) t` at the same weight. -/
theorem HasBLLType.padOne {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) : HasBLLType (none :: Γ) (rename (· + 1) t) A w := by
  have hr : RenameCtx Γ (none :: Γ) (· + 1) :=
    (RenameCtx.id Γ).padOne.congr fun x => Nat.add_comm 1 x
  exact HasBLLType.rename_all.1 ht hr

/-- Prepending `b` `none` entries to a linear context types `rename (· + b) t` at the same
weight. -/
theorem HasBLLType.padRep : ∀ (b : Nat) {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w : ResPoly},
    HasBLLType Γ t A w → HasBLLType (List.replicate b none ++ Γ) (rename (· + b) t) A w
  | 0, _, t, _, _, ht => by
      simpa [rename_id_all.1 t] using ht
  | b + 1, _, t, _, _, ht => by
      have ih := (HasBLLType.padRep b ht).padOne
      rw [rename_comp_all.1] at ih
      have heq : rename (fun x => x + b + 1) t = rename (· + (b + 1)) t :=
        rename_congr.1 t _ _ fun x => by omega
      simpa only [List.replicate_succ, List.cons_append, heq] using ih

/-- Appending `none` entries at the end of a linear context preserves typing of the same term
at the same weight. -/
theorem HasBLLType.padEnd {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (n : Nat) : HasBLLType (Γ ++ List.replicate n none) t A w := by
  have hr : RenameCtx Γ (Γ ++ List.replicate n none) (fun x => x) := by
    have aux : ∀ Γ' : BLLCtx, RenameCtx Γ' (Γ' ++ List.replicate n none) (fun x => x) := by
      intro Γ'
      induction Γ' with
      | nil => exact .nil (allNone_replicate n)
      | cons o Γ' ih =>
          cases o with
          | none =>
              exact .consNone (ih.padOne.congr fun x => Nat.add_comm 1 x)
          | some B =>
              refine (ih.liftOne B).congr fun x => ?_
              simp only [liftRen]
              split <;> omega
    exact aux Γ
  have h := HasBLLType.rename_all.1 ht hr
  rwa [rename_id_all.1] at h

/-! ## Section 3: Weighted Linear Parallel Substitution -/

/-- Weighted linear substitution typing witness `SubstCtx Γ Δ σ W`: partitions the target
context `Δ` linearly among the active assumptions of `Γ` so that each `some A` at position `x`
in `Γ` types `σ x : A` in its slice of `Δ`, with total weight of the substituted terms bounded
by `W`. -/
inductive SubstCtx : BLLCtx → BLLCtx → (Nat → BLLTerm) → ResPoly → Prop
  | nil {Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly} :
      AllNone Δ → SubstCtx [] Δ σ W
  | consNone {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly} :
      SubstCtx Γ Δ (fun x => σ (x + 1)) W →
      SubstCtx (none :: Γ) Δ σ W
  | consSome {A : BLLTy} {Γ Δ₁ Δ₂ Δ : BLLCtx} {σ : Nat → BLLTerm} {W₁ W₂ W : ResPoly} :
      CtxSplit Δ₁ Δ₂ Δ →
      HasBLLType Δ₁ (σ 0) A W₁ →
      SubstCtx Γ Δ₂ (fun x => σ (x + 1)) W₂ →
      ResPolyLe (W₁ + W₂) W →
      SubstCtx (some A :: Γ) Δ σ W

/-- `SubstCtx` only depends on the pointwise values of the substitution. -/
theorem SubstCtx.congr {Γ Δ : BLLCtx} {σ₁ σ₂ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ₁ W) (heq : ∀ x, σ₁ x = σ₂ x) : SubstCtx Γ Δ σ₂ W := by
  induction h generalizing σ₂ with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone (ih (fun x => heq (x + 1)))
  | consSome hsp ht _ hw ih =>
      exact .consSome hsp (heq 0 ▸ ht) (ih (fun x => heq (x + 1))) hw

/-- The weight bound of a `SubstCtx` may always be increased. -/
theorem SubstCtx.weaken {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W W' : ResPoly}
    (h : SubstCtx Γ Δ σ W) (hle : ResPolyLe W W') : SubstCtx Γ Δ σ W' := by
  induction h generalizing W' with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone (ih hle)
  | consSome hsp ht hrest hw _ => exact .consSome hsp ht hrest (hw.trans hle)

/-- A substitution out of an all-`none` context targets an all-`none` context. -/
theorem SubstCtx.allNone {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ W) (hn : AllNone Γ) : AllNone Δ := by
  induction h with
  | nil hΔ => exact hΔ
  | consNone _ ih => exact ih hn
  | consSome _ _ _ _ _ => cases hn

/-- A substitution out of a singleton context types the substituted term in the whole target
context. -/
theorem SubstCtx.singleton {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly} {i : Nat}
    {A : BLLTy} (h : SubstCtx Γ Δ σ W) (hs : IsSingletonCtx Γ i A) :
    HasBLLType Δ (σ i) A W := by
  induction h generalizing i with
  | nil _ => cases hs
  | consNone _ ih =>
      cases hs with
      | tail hs' => exact ih hs'
  | consSome hsp ht hrest hw _ =>
      cases hs with
      | head hn =>
          have hnone : AllNone _ := hrest.allNone hn
          have heq := hsp.eq_of_allNone_right hnone
          refine (heq ▸ ht).weaken ?_
          respoly

/-- Splitting the source context of a `SubstCtx` splits the target context and the weight. -/
theorem SubstCtx.split {Γ₁ Γ₂ Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hsub : SubstCtx Γ Δ σ W) :
    ∃ Δ₁ Δ₂ W₁ W₂, CtxSplit Δ₁ Δ₂ Δ ∧ SubstCtx Γ₁ Δ₁ σ W₁ ∧ SubstCtx Γ₂ Δ₂ σ W₂ ∧
      ResPolyLe (W₁ + W₂) W := by
  induction hsp generalizing Δ σ W with
  | nil =>
      cases hsub with
      | nil hn =>
          refine ⟨Δ, Δ, 0, 0, ctxSplit_allNone_self hn, .nil hn, .nil hn, ?_⟩
          respoly
  | cons he _ ih =>
      cases he with
      | none =>
          cases hsub with
          | consNone hrest =>
              obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hw⟩ := ih hrest
              exact ⟨Δ₁, Δ₂, W₁, W₂, hdsp, .consNone hs₁, .consNone hs₂, hw⟩
      | left A =>
          cases hsub with
          | @consSome _ _ _ _ _ _ W₀ Wr _ hd0 ht hrest hw₀ =>
              obtain ⟨Δ_r1, Δ_r2, W₁, W₂, hdr, hs₁, hs₂, hw⟩ := ih hrest
              obtain ⟨Δ₁, hd_left, hd_top⟩ := hd0.assoc_right hdr
              refine ⟨Δ₁, Δ_r2, W₀ + W₁, W₂, hd_top,
                .consSome hd_left ht hs₁ (ResPolyLe.refl _), .consNone hs₂, ?_⟩
              respoly
      | right A =>
          cases hsub with
          | @consSome _ _ _ _ _ _ W₀ Wr _ hd0 ht hrest hw₀ =>
              obtain ⟨Δ_r1, Δ_r2, W₁, W₂, hdr, hs₁, hs₂, hw⟩ := ih hrest
              obtain ⟨Δ₂, hd_right, hd_top⟩ := hd0.assoc_right hdr.symm
              refine ⟨Δ_r1, Δ₂, W₁, W₀ + W₂, hd_top.symm, .consNone hs₁,
                .consSome hd_right ht hs₂ (ResPolyLe.refl _), ?_⟩
              respoly

/-- Prepending `none` to the target context of a `SubstCtx`. -/
theorem SubstCtx.padOne {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ W) : SubstCtx Γ (none :: Δ) (fun x => rename (· + 1) (σ x)) W := by
  induction h with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone ih
  | consSome hsp ht _ hw ih =>
      exact .consSome (.cons .none hsp) ht.padOne ih hw

/-- Lifting a `SubstCtx` across one fresh linear binder. -/
theorem SubstCtx.liftOne (B : BLLTy) {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ W) : SubstCtx (some B :: Γ) (some B :: Δ) (liftSubst 1 σ) W := by
  have hsp : CtxSplit (some B :: List.replicate Δ.length none) (none :: Δ) (some B :: Δ) :=
    .cons (.left B) (ctxSplit_none_left Δ)
  have ht₀ : HasBLLType (some B :: List.replicate Δ.length none) (liftSubst 1 σ 0) B 0 :=
    .var (.head (allNone_replicate Δ.length))
  have hrest : SubstCtx Γ (none :: Δ) (fun x => liftSubst 1 σ (x + 1)) W :=
    h.padOne.congr fun x => by simp [liftSubst]
  refine .consSome hsp ht₀ hrest ?_
  respoly

/-- Lifting a `SubstCtx` across two fresh linear binders. -/
theorem SubstCtx.liftTwo (A B : BLLTy) {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ W) :
    SubstCtx (some A :: some B :: Γ) (some A :: some B :: Δ) (liftSubst 2 σ) W := by
  refine ((h.liftOne B).liftOne A).congr fun x => ?_
  simp only [liftSubst]
  by_cases hx0 : x < 1
  · have hx2 : x < 2 := by omega
    simp [hx0, hx2]
  · by_cases hx1 : x - 1 < 1
    · have hx2 : x < 2 := by omega
      have hxval : x = 1 := by omega
      subst hxval
      rfl
    · have hx2 : ¬ x < 2 := by omega
      have hsub : x - 1 - 1 = x - 2 := by omega
      simp only [hx0, hx1, hx2, ↓reduceIte, hsub, rename_comp_all.1]
      try exact rename_congr.1 _ _ _ fun y => by omega

/-- Lifting a `SubstCtx` across `r` fresh linear binders of the same type. -/
theorem SubstCtx.liftRep : ∀ (r : Nat) (A : BLLTy) {Γ Δ : BLLCtx} {σ : Nat → BLLTerm}
    {W : ResPoly}, SubstCtx Γ Δ σ W →
    SubstCtx (List.replicate r (some A) ++ Γ) (List.replicate r (some A) ++ Δ) (liftSubst r σ) W
  | 0, _, _, _, _, _, h =>
      h.congr fun x => by simp [liftSubst, rename_id_all.1]
  | r + 1, A, _, _, σ, _, h => by
      have ih := (SubstCtx.liftRep r A h).liftOne A
      refine ih.congr fun x => ?_
      simp only [liftSubst]
      by_cases hx0 : x < 1
      · have hxr : x < r + 1 := by omega
        simp [hx0, hxr]
      · by_cases hxr : x - 1 < r
        · have hxr' : x < r + 1 := by omega
          have hval : x - 1 + 1 = x := by omega
          simp [hx0, hxr, hxr', rename, hval]
        · have hxr' : ¬ x < r + 1 := by omega
          have hsub : x - 1 - r = x - (r + 1) := by omega
          simp only [hx0, hxr, hxr', ↓reduceIte, hsub, rename_comp_all.1]
          exact rename_congr.1 _ _ _ fun y => by omega

/-- Entering a type-variable binder shifts both contexts of a `SubstCtx`. -/
theorem SubstCtx.tyShift0 {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ W) : SubstCtx (ctxTyShift0 Γ) (ctxTyShift0 Δ) σ W := by
  induction h with
  | nil hn => exact .nil (allNone_mapCtx _ hn)
  | consNone _ ih => exact .consNone ih
  | consSome hsp ht _ hw ih =>
      exact .consSome (ctxSplit_mapCtx _ hsp) ((HasBLLType.tyShift_all 1 0).1 ht) ih hw

/-- The identity substitution has weight `0`. -/
theorem SubstCtx.id : ∀ Γ : BLLCtx, SubstCtx Γ Γ SLLTerm.var 0
  | [] => .nil trivial
  | none :: Γ =>
      .consNone ((SubstCtx.id Γ).padOne.congr fun _ => rfl)
  | some A :: Γ => by
      refine ((SubstCtx.id Γ).liftOne A).congr fun x => ?_
      cases x <;> rfl

/-- **Weighted Parallel Substitution Theorem:** a linear substitution `SubstCtx Γ Δ σ W`
transports `HasBLLType Γ t A w` to `HasBLLType Δ (subst σ t) A (w + W)`. -/
theorem HasBLLType.subst_all :
    (∀ {Γ t A w}, HasBLLType Γ t A w → ∀ {Δ σ W}, SubstCtx Γ Δ σ W →
      HasBLLType Δ (subst σ t) A (w + W)) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w → ∀ {Δ σ W}, SubstCtx Γ Δ σ W →
      HasBLLTypeList Δ (substList σ ts) As (w + W)) := by
  apply HasBLLType.inductWithList
  · intro Γ i A w hs Δ σ W hsub
    refine (hsub.singleton hs).weaken ?_
    respoly
  · intro Γ _ hn hw Δ σ W hsub
    refine .unitI (hsub.allNone hn) ?_
    respoly
  · intro Γ₁ Γ₂ Γ t u C _ _ _ hsp _ _ hw iht ihu Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .unitE hdsp (iht hs₁) (ihu hs₂) ?_
    respoly
  · intro Γ A B u _ _ _ hw ihu Δ σ W hsub
    refine .lolliI (ihu (hsub.liftOne A)) ?_
    respoly
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ hw ihu ihv Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .lolliE hdsp (ihu hs₁) (ihv hs₂) ?_
    respoly
  · intro Γ₁ Γ₂ Γ A B u v _ _ _ hsp _ _ hw ihu ihv Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .tensorI hdsp (ihu hs₁) (ihv hs₂) ?_
    respoly
  · intro Γ₁ Γ₂ Γ A B C t u _ _ _ hsp _ _ hw iht ihu Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .tensorE hdsp (iht hs₁) (ihu (hs₂.liftTwo A B)) ?_
    respoly
  · intro Γ A B t _ _ _ hw iht Δ σ W hsub
    refine .oplusIL (iht hsub) ?_
    respoly
  · intro Γ A B t _ _ _ hw iht Δ σ W hsub
    refine .oplusIR (iht hsub) ?_
    respoly
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ _ _ _ _ _ hsp _ _ hu₁ hu₂ hw iht ihenv _ _ Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .oplusE hdsp (iht hs₁) (ihenv hs₂) hu₁ hu₂ ?_
    rw [substList_length]
    respoly
  · intro Γ A u _ _ _ hw ihu Δ σ W hsub
    refine .forallI (ihu hsub.tyShift0) ?_
    respoly
  · intro Γ A S u _ _ _ hw ihu Δ σ W hsub
    refine .forallE S (ihu hsub) ?_
    respoly
  · intro Γ As B p args v _ _ _ hp _ hv hw ihargs _ Δ σ W hsub
    refine .promote hp (ihargs hsub) hv ?_
    rw [substList_length]
    respoly
  · intro Γ₁ Γ₂ Γ A C p r z u _ _ _ hsp _ hrk _ hw ihz ihu Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .multiplex r hdsp (ihz hs₁) hrk (ihu (hs₂.liftRep r A)) ?_
    respoly
  · intro Γ A P' p q z _ _ _ hp hq hpq hw ihz Δ σ W hsub
    refine .contr p q (ihz hsub) hp hq hpq ?_
    respoly
  · intro Γ A P' p q z _ _ _ hp hq hpq hw ihz Δ σ W hsub
    refine .dig p q (ihz hsub) hp hq hpq ?_
    respoly
  · intro Γ _ hn Δ σ W hsub
    exact .nil (hsub.allNone hn)
  · intro Γ₁ Γ₂ Γ t ts A As _ _ _ hsp _ _ hw iht ihts Δ σ W hsub
    obtain ⟨Δ₁, Δ₂, W₁, W₂, hdsp, hs₁, hs₂, hW⟩ := hsub.split hsp
    refine .cons hdsp (iht hs₁) (ihts hs₂) ?_
    respoly

/-- A typed list of terms is a linear substitution for the context of its types, with the
same total weight. -/
theorem substCtx_of_hasBLLTypeList :
    ∀ {Γ : BLLCtx} {env : List BLLTerm} {As : List BLLTy} {w : ResPoly},
      HasBLLTypeList Γ env As w →
      SubstCtx (As.map some) Γ (fun i => env[i]?.getD (.var 0)) w
  | _, [], [], _, .nil hn => .nil hn
  | _, _ :: _, _ :: _, _, .cons hsp ht hts hw =>
      .consSome hsp ht ((substCtx_of_hasBLLTypeList hts).congr fun _ => rfl) hw

/-- Context block of length `r` activating `none` at `< s` and `some A` at `s ≤ idx < r`. -/
def mkSuffixBlock : Nat → Nat → BLLTy → BLLCtx
  | 0, _, _ => []
  | r + 1, 0, A => some A :: mkSuffixBlock r 0 A
  | r + 1, s + 1, A => none :: mkSuffixBlock r s A

private theorem mkSuffixBlock_length : ∀ r s A, (mkSuffixBlock r s A).length = r
  | 0, _, _ => rfl
  | r + 1, 0, A => congrArg Nat.succ (mkSuffixBlock_length r 0 A)
  | r + 1, s + 1, A => congrArg Nat.succ (mkSuffixBlock_length r s A)

private theorem mkSuffixBlock_self (r : Nat) (A : BLLTy) :
    mkSuffixBlock r r A = List.replicate r none := by
  induction r with
  | zero => rfl
  | succ k ih => exact congrArg (none :: ·) ih

private theorem mkSuffixBlock_zero (r : Nat) (A : BLLTy) :
    mkSuffixBlock r 0 A = List.replicate r (some A) := by
  induction r with
  | zero => rfl
  | succ k ih => exact congrArg (some A :: ·) ih

private theorem mkSuffixBlock_split : ∀ {r s : Nat} (A : BLLTy), s < r →
    CtxSplit (mkSingletonCtx r s A) (mkSuffixBlock r (s + 1) A) (mkSuffixBlock r s A)
  | 0, _, _, hs => False.elim (Nat.not_lt_zero _ hs)
  | r + 1, 0, A, _ => by
      have hsp := ctxSplit_none_left (mkSuffixBlock r 0 A)
      rw [mkSuffixBlock_length] at hsp
      exact .cons (.left A) hsp
  | _ + 1, _ + 1, A, hs =>
      .cons .none (mkSuffixBlock_split A (Nat.lt_of_succ_lt_succ hs))

/-- Concatenation of `mkSuffixBlock r s A` across a reversed list of promoted argument types. -/
def multiplexSuffixCtx (r s : Nat) : List BLLTy → BLLCtx
  | [] => []
  | A :: RevAs => mkSuffixBlock r s A ++ multiplexSuffixCtx r s RevAs

/-- Concatenation of single-slot `mkSingletonCtx r j A` blocks across a list of types. -/
def multiplexSingleSlice (r j : Nat) : List BLLTy → BLLCtx
  | [] => []
  | A :: RevAs => mkSingletonCtx r j A ++ multiplexSingleSlice r j RevAs

private theorem ctxSplit_append {Γ₁ Γ₂ Γ Δ₁ Δ₂ Δ : BLLCtx}
    (h₁ : CtxSplit Γ₁ Γ₂ Γ) (h₂ : CtxSplit Δ₁ Δ₂ Δ) :
    CtxSplit (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) (Γ ++ Δ) := by
  induction h₁ with
  | nil => exact h₂
  | cons he _ ih => exact .cons he ih

private theorem isSingletonCtx_append_right {Pre Γ : BLLCtx} {i : Nat} {A : BLLTy}
    (hpre : AllNone Pre) (hs : IsSingletonCtx Γ i A) :
    IsSingletonCtx (Pre ++ Γ) (Pre.length + i) A := by
  induction Pre with
  | nil => simpa using hs
  | cons o Pre ih =>
      cases o with
      | none =>
          have ih' := ih hpre
          simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using IsSingletonCtx.tail ih'
      | some _ => cases hpre

private theorem isSingletonCtx_append_left {Γ Post : BLLCtx} {i : Nat} {A : BLLTy}
    (hs : IsSingletonCtx Γ i A) (hpost : AllNone Post) :
    IsSingletonCtx (Γ ++ Post) i A := by
  induction hs with
  | head hn => exact .head (allNone_append hn hpost)
  | tail _ ih => exact .tail ih

private theorem multiplexSingleSlice_length (r j : Nat) : ∀ RevAs : List BLLTy,
    (multiplexSingleSlice r j RevAs).length = RevAs.length * r
  | [] => by simp [multiplexSingleSlice]
  | _ :: RevAs => by
      simp only [multiplexSingleSlice, List.length_append, mkSingletonCtx_length,
        multiplexSingleSlice_length r j RevAs, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem multiplexSingleSlice_append (r j : Nat) (Xs Ys : List BLLTy) :
    multiplexSingleSlice r j (Xs ++ Ys) =
      multiplexSingleSlice r j Xs ++ multiplexSingleSlice r j Ys := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
      simp [multiplexSingleSlice, ih, List.append_assoc]

private theorem multiplexSuffixCtx_split (r s : Nat) (hs : s < r) : ∀ RevAs : List BLLTy,
    CtxSplit (multiplexSingleSlice r s RevAs) (multiplexSuffixCtx r (s + 1) RevAs)
      (multiplexSuffixCtx r s RevAs)
  | [] => .nil
  | A :: RevAs =>
      ctxSplit_append (mkSuffixBlock_split A hs) (multiplexSuffixCtx_split r s hs RevAs)

private theorem renameCtx_multiplexSingle (r j : Nat) (hj : j < r) :
    ∀ (As : List BLLTy) (Post : BLLCtx), AllNone Post →
      RenameCtx (As.map some) (multiplexSingleSlice r j As.reverse ++ Post)
        (bangCopyRen r As.length j) := by
  intro As
  induction As with
  | nil =>
      intro Post hpost
      exact .nil hpost
  | cons A As ihAs =>
      intro Post hpost
      rw [List.reverse_cons, multiplexSingleSlice_append]
      simp only [multiplexSingleSlice, List.append_nil, List.append_assoc]
      let L := As.length * r
      have hL : (multiplexSingleSlice r j As.reverse).length = L := by
        simp [L, multiplexSingleSlice_length]
      let Δ₁ := List.replicate L none ++ (mkSingletonCtx r j A ++ List.replicate Post.length none)
      let Δ₂ := multiplexSingleSlice r j As.reverse ++ (List.replicate r none ++ Post)
      have hsp₁ : CtxSplit (List.replicate L none) (multiplexSingleSlice r j As.reverse)
          (multiplexSingleSlice r j As.reverse) := by
        have h := ctxSplit_none_left (multiplexSingleSlice r j As.reverse)
        rwa [hL] at h
      have hsp₂ : CtxSplit (mkSingletonCtx r j A) (List.replicate r none) (mkSingletonCtx r j A) := by
        have h := ctxSplit_none_right (mkSingletonCtx r j A)
        rwa [mkSingletonCtx_length] at h
      have hsp₃ : CtxSplit (List.replicate Post.length none) Post Post :=
        ctxSplit_none_left Post
      have hsp : CtxSplit Δ₁ Δ₂
          (multiplexSingleSlice r j As.reverse ++ (mkSingletonCtx r j A ++ Post)) :=
        ctxSplit_append hsp₁ (ctxSplit_append hsp₂ hsp₃)
      have hs_mid : IsSingletonCtx (mkSingletonCtx r j A ++ List.replicate Post.length none) j A :=
        isSingletonCtx_append_left (mkSingletonCtx_isSingleton A hj) (allNone_replicate Post.length)
      have hs₀_raw : IsSingletonCtx Δ₁ (L + j) A := by
        simpa [Δ₁] using isSingletonCtx_append_right (allNone_replicate L) hs_mid
      have hidx : bangCopyRen r (A :: As).length j 0 = L + j := by
        simp [bangCopyRen, L]
      have hs₀ : IsSingletonCtx Δ₁ (bangCopyRen r (A :: As).length j 0) A := hidx ▸ hs₀_raw
      have ih := ihAs (List.replicate r none ++ Post)
        (allNone_append (allNone_replicate r) hpost)
      have hren_eq : ∀ x < As.length,
          bangCopyRen r As.length j x = bangCopyRen r (A :: As).length j (x + 1) := by
        intro x hx
        have hx' : x + 1 < (A :: As).length := by simp; omega
        have hsub : As.length - 1 - x = As.length - (x + 1) := by omega
        simp [bangCopyRen, hx, hx', hsub]
      have hcongr : ∀ {Xs : List BLLTy} {Δ : BLLCtx} {ρ₁ ρ₂ : Nat → Nat},
          RenameCtx (Xs.map some) Δ ρ₁ → (∀ x < Xs.length, ρ₁ x = ρ₂ x) →
          RenameCtx (Xs.map some) Δ ρ₂ := by
        intro Xs
        induction Xs with
        | nil => intro Δ ρ₁ ρ₂ hr _; cases hr with | nil hn => exact .nil hn
        | cons X Xs ihX =>
            intro Δ ρ₁ ρ₂ hr heq
            cases hr with
            | consSome hd hs htl =>
                exact .consSome hd (heq 0 (Nat.zero_lt_succ _) ▸ hs)
                  (ihX htl fun x hx => heq (x + 1) (Nat.succ_lt_succ hx))
      exact .consSome hsp hs₀ (hcongr ih hren_eq)

private theorem replicate_append_replicate {α : Type} (m n : Nat) (a : α) :
    List.replicate m a ++ List.replicate n a = List.replicate (m + n) a := by
  induction m with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem multiplexSuffixCtx_self_eq (r : Nat) : ∀ Xs : List BLLTy,
    multiplexSuffixCtx r r Xs = List.replicate (Xs.length * r) none
  | [] => by simp [multiplexSuffixCtx]
  | T :: Ts => by
      simp only [multiplexSuffixCtx, mkSuffixBlock_self, multiplexSuffixCtx_self_eq r Ts,
        replicate_append_replicate, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm r]

private theorem multiplexSuffixCtx_zero_eq (r : Nat) : ∀ Xs : List BLLTy,
    multiplexSuffixCtx r 0 Xs = Xs.flatMap (fun A => List.replicate r (some A))
  | [] => rfl
  | A :: Xs => by
      simp [multiplexSuffixCtx, mkSuffixBlock_zero, multiplexSuffixCtx_zero_eq r Xs]

/-! ## Section 4: Exponential Contractions -/

/-- Prepending `b` `none` entries to the target context of a `SubstCtx`. -/
theorem SubstCtx.padRep {Γ Δ : BLLCtx} {σ : Nat → BLLTerm} {W : ResPoly}
    (h : SubstCtx Γ Δ σ W) :
    ∀ b : Nat, SubstCtx Γ (List.replicate b none ++ Δ) (fun x => rename (· + b) (σ x)) W
  | 0 => h.congr fun x => (rename_id_all.1 (σ x)).symm
  | b + 1 => by
      refine (h.padRep b).padOne.congr fun x => ?_
      rw [rename_comp_all.1]
      exact rename_congr.1 _ _ _ fun y => by omega

/-- Linear substitution of the `k` multiplexed copies of a promoted box body `v` of weight
`wᵥ` has total weight `k * wᵥ`. -/
private theorem substCtx_bangCopies (r : Nat) (As : List BLLTy) {B : BLLTy} {v : BLLTerm}
    {wᵥ : ResPoly} (hv : HasBLLType (As.map some) v B wᵥ) (Γ_u : BLLCtx) :
    ∀ k : Nat, k ≤ r →
      SubstCtx (List.replicate k (some B) ++ Γ_u)
        (multiplexSuffixCtx r (r - k) As.reverse ++ Γ_u)
        (fun x => bangSubstMap r As.length v (x + (r - k))) (ResPoly.const k * wᵥ) := by
  intro k hk
  induction k with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, Nat.sub_zero]
      have hpre_eq : multiplexSuffixCtx r r As.reverse = List.replicate (As.length * r) none := by
        simpa using multiplexSuffixCtx_self_eq r As.reverse
      rw [hpre_eq]
      have hid : SubstCtx Γ_u Γ_u SLLTerm.var (ResPoly.const 0 * wᵥ) := by
        refine (SubstCtx.id Γ_u).weaken ?_
        respoly
      refine (hid.padRep (As.length * r)).congr fun x => ?_
      have hnotlt : ¬ x + r < r := by omega
      have hsub : x + r - r = x := by omega
      simp only [bangSubstMap, rename, hnotlt, ↓reduceIte, hsub]
      exact congrArg SLLTerm.var (Nat.add_comm x (As.length * r))
  | succ b ih =>
      let s := r - (b + 1)
      have hs_lt : s < r := by omega
      have hs_succ : s + 1 = r - b := by omega
      have ihb := ih (by omega)
      rw [← hs_succ] at ihb
      have hsp_pre := multiplexSuffixCtx_split r s hs_lt As.reverse
      have hsp_tot : CtxSplit
          (multiplexSingleSlice r s As.reverse ++ List.replicate Γ_u.length none)
          (multiplexSuffixCtx r (s + 1) As.reverse ++ Γ_u)
          (multiplexSuffixCtx r s As.reverse ++ Γ_u) :=
        ctxSplit_append hsp_pre (ctxSplit_none_left Γ_u)
      have hren := renameCtx_multiplexSingle r s hs_lt As (List.replicate Γ_u.length none)
        (allNone_replicate Γ_u.length)
      have ht₀_raw : HasBLLType
          (multiplexSingleSlice r s As.reverse ++ List.replicate Γ_u.length none)
          (rename (bangCopyRen r As.length s) v) B wᵥ :=
        HasBLLType.rename_all.1 hv hren
      have ht₀ : HasBLLType
          (multiplexSingleSlice r s As.reverse ++ List.replicate Γ_u.length none)
          (bangSubstMap r As.length v (0 + s)) B wᵥ := by
        simpa [bangSubstMap, hs_lt] using ht₀_raw
      have ihb' : SubstCtx (List.replicate b (some B) ++ Γ_u)
          (multiplexSuffixCtx r (s + 1) As.reverse ++ Γ_u)
          (fun x => bangSubstMap r As.length v (x + 1 + s)) (ResPoly.const b * wᵥ) :=
        ihb.congr fun x => by
          have : x + (s + 1) = x + 1 + s := by omega
          rw [this]
      have hw : ResPolyLe (wᵥ + ResPoly.const b * wᵥ) (ResPoly.const (b + 1) * wᵥ) := by
        intro ρ
        simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_const, Nat.add_mul,
          Nat.one_mul]
        omega
      simpa only [List.replicate_succ, List.cons_append] using
        SubstCtx.consSome hsp_tot ht₀ ihb' hw

/-- Wrapping the re-multiplexed arguments of a contracted box around a typed core adds the
argument weights and one unit of weight per multiplexing node. -/
private theorem wrapLetBangs_preserves_typing (r : Nat) {C : BLLTy} {p : ResPoly}
    (hr : ResPolyLe (ResPoly.const r) p) {wc : ResPoly} :
    ∀ {As : List BLLTy} {args : List BLLTerm} {Γ_prom Γ_u Γ : BLLCtx} {wₐ : ResPoly}
      (depth : Nat) (Pre : BLLCtx) (core : BLLTerm),
      Pre.length = depth * r →
      CtxSplit Γ_prom Γ_u Γ →
      HasBLLTypeList Γ_prom args (As.map (BLLTy.bang p)) wₐ →
      HasBLLType (As.reverse.flatMap (fun A => List.replicate r (some A)) ++ Pre ++ Γ_u)
        core C wc →
      HasBLLType (Pre ++ Γ) (wrapLetBangs r depth args core) C
        (wₐ + ResPoly.const args.length + wc) := by
  intro As
  induction As with
  | nil =>
      intro args Γ_prom Γ_u Γ wₐ depth Pre core _ hsp hargs hcore
      cases hargs with
      | nil hn =>
          have heq := hsp.eq_of_allNone_left hn
          subst heq
          have h : HasBLLType (Pre ++ Γ_u) (wrapLetBangs r depth [] core) C wc := by
            simpa [wrapLetBangs] using hcore
          refine h.weaken ?_
          respoly
  | cons A As ihAs =>
      intro args Γ_prom Γ_u Γ wₐ depth Pre core hpreLen hsp hargs hcore
      cases hargs with
      | @cons Γ_s Γ_rest _ s rest _ _ ws wrest _ hsp_args hs hrest hwₐ =>
          obtain ⟨Γ_ru, h1, h2⟩ := hsp.symm.assoc_right hsp_args.symm
          have hsp_mid : CtxSplit Γ_rest Γ_u Γ_ru := h1.symm
          have hsp_outer : CtxSplit Γ_s Γ_ru Γ := h2.symm
          have hsp_pre_outer : CtxSplit
              (List.replicate Pre.length none ++ Γ_s) (Pre ++ Γ_ru) (Pre ++ Γ) :=
            ctxSplit_append (ctxSplit_none_left Pre) hsp_outer
          have hs_pad : HasBLLType (List.replicate Pre.length none ++ Γ_s)
              (rename (· + depth * r) s) (.bang p A) ws :=
            hpreLen ▸ hs.padRep Pre.length
          let Pre' := List.replicate r (some A) ++ Pre
          have hpreLen' : Pre'.length = (depth + 1) * r := by
            simp only [Pre', List.length_append, List.length_replicate, hpreLen, Nat.add_mul,
              Nat.one_mul]
            omega
          have hcore' : HasBLLType
              (As.reverse.flatMap (fun T => List.replicate r (some T)) ++ Pre' ++ Γ_u)
              core C wc := by
            simpa only [Pre', List.reverse_cons, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.append_assoc] using hcore
          have ih := ihAs (depth + 1) Pre' core hpreLen' hsp_mid hrest hcore'
          have ih' : HasBLLType (List.replicate r (some A) ++ (Pre ++ Γ_ru))
              (wrapLetBangs r (depth + 1) rest core) C
              (wrest + ResPoly.const rest.length + wc) := by
            simpa only [Pre', List.append_assoc] using ih
          refine .multiplex r hsp_pre_outer hs_pad hr ih' ?_
          respoly

/-- Exponential `betaBang` contraction preserves `BLL2` typing: multiplexing a promoted box of
body weight `wᵥ` at rank `r` costs `r * wᵥ` plus one unit per re-multiplexed argument. -/
theorem reduceBang_preserves_typing {Γ₁ Γ₂ Γ : BLLCtx} {As : List BLLTy} {B C : BLLTy}
    {p : ResPoly} (r : Nat) {args : List BLLTerm} {v u : BLLTerm} {wₐ wᵥ wᵤ : ResPoly}
    (hsp : CtxSplit Γ₁ Γ₂ Γ)
    (hr : ResPolyLe (ResPoly.const r) p)
    (hargs : HasBLLTypeList Γ₁ args (As.map (BLLTy.bang p)) wₐ)
    (hv : HasBLLType (As.map some) v B wᵥ)
    (hu : HasBLLType (List.replicate r (some B) ++ Γ₂) u C wᵤ) :
    HasBLLType Γ (reduceBang r args v u) C
      (wₐ + ResPoly.const args.length + (wᵤ + ResPoly.const r * wᵥ)) := by
  have hlen : args.length = As.length := by
    have h := hargs.length_eq
    simpa using h
  have hsub_raw := substCtx_bangCopies r As hv Γ₂ r (Nat.le_refl r)
  simp only [Nat.sub_self, Nat.add_zero, multiplexSuffixCtx_zero_eq] at hsub_raw
  have hsub : SubstCtx (List.replicate r (some B) ++ Γ₂)
      (As.reverse.flatMap (fun A => List.replicate r (some A)) ++ Γ₂)
      (bangSubstMap r args.length v) (ResPoly.const r * wᵥ) := hlen ▸ hsub_raw
  have hcore : HasBLLType
      (As.reverse.flatMap (fun A => List.replicate r (some A)) ++ [] ++ Γ₂)
      (subst (bangSubstMap r args.length v) u) C (wᵤ + ResPoly.const r * wᵥ) := by
    simpa using HasBLLType.subst_all.1 hu hsub
  simpa [reduceBang] using
    wrapLetBangs_preserves_typing r hr 0 [] _ (by simp) hsp hargs hcore

/-- Concatenation of two linearly partitioned typed lists. -/
theorem HasBLLTypeList.append :
    ∀ {xs ys : List BLLTerm} {Xs Ys : List BLLTy} {Γ₁ Γ₂ Γ : BLLCtx} {w₁ w₂ : ResPoly},
      CtxSplit Γ₁ Γ₂ Γ → HasBLLTypeList Γ₁ xs Xs w₁ → HasBLLTypeList Γ₂ ys Ys w₂ →
      HasBLLTypeList Γ (xs ++ ys) (Xs ++ Ys) (w₁ + w₂)
  | [], _, _, _, _, _, _, _, _, hsp, .nil hn, hys => by
      have heq := hsp.eq_of_allNone_left hn
      subst heq
      refine hys.weaken ?_
      respoly
  | _ :: _, _, _, _, _, _, _, _, _, hsp, .cons hsp₁ hx hxs hw, hys => by
      obtain ⟨Δ, h1, h2⟩ := hsp.symm.assoc_right hsp₁.symm
      refine .cons h2.symm hx (HasBLLTypeList.append h1.symm hxs hys) ?_
      respoly

/-- **Head Merging Preserves Typing:** composing the promoted head argument of a box into the
box body preserves its storage type and strictly decreases its weight by at least `2`. -/
theorem mergeHead_preserves_typing {Γ : BLLCtx} {bs rest : List BLLTerm} {w₀ v : BLLTerm}
    {T : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ (.promote (.promote bs w₀ :: rest) v) T w) :
    ∃ w', HasBLLType Γ (mergeHead bs w₀ rest v) T w' ∧ ResPolyLe (w' + 2) w := by
  cases ht with
  | @promote _ As B p _ _ wₐ wᵥ _ hp hargs hv hw =>
      cases As with
      | nil => cases hargs
      | cons A₀ Rs =>
          cases hargs with
          | @cons Γ₁ Γ₂ _ _ _ _ _ wh wr _ hsp hhead hrest hwₐ =>
              cases hhead with
              | @promote _ Bs _ _ _ _ wb ww _ _ hbs hw₀ hwh =>
                  have hblen : bs.length = Bs.length := by
                    have h := hbs.length_eq
                    simpa using h
                  have hrlen : rest.length = Rs.length := by
                    have h := hrest.length_eq
                    simpa using h
                  have hargs' : HasBLLTypeList Γ (bs ++ rest)
                      ((Bs ++ Rs).map (BLLTy.bang p)) (wb + wr) := by
                    rw [List.map_append]
                    exact HasBLLTypeList.append hsp hbs hrest
                  have hsplit : CtxSplit (Bs.map some ++ List.replicate Rs.length none)
                      (List.replicate Bs.length none ++ Rs.map some)
                      (Bs.map some ++ Rs.map some) := by
                    have h1 := ctxSplit_none_right (Bs.map some)
                    have h2 := ctxSplit_none_left (Rs.map some)
                    rw [List.length_map] at h1 h2
                    exact ctxSplit_append h1 h2
                  have hrestSub : SubstCtx (Rs.map some)
                      (List.replicate Bs.length none ++ Rs.map some)
                      (fun x => mergeSubstMap bs.length w₀ (x + 1)) 0 := by
                    refine ((SubstCtx.id (Rs.map some)).padRep Bs.length).congr fun x => ?_
                    simp only [mergeSubstMap, rename, hblen]
                  have hsub : SubstCtx ((A₀ :: Rs).map some) ((Bs ++ Rs).map some)
                      (mergeSubstMap bs.length w₀) ww := by
                    rw [List.map_append]
                    refine .consSome hsplit (hw₀.padEnd Rs.length) hrestSub ?_
                    respoly
                  have hbody := HasBLLType.subst_all.1 hv hsub
                  refine ⟨_, .promote hp hargs' hbody (ResPolyLe.refl _), ?_⟩
                  intro ρ
                  have h1 := hw ρ
                  have h2 := hwₐ ρ
                  have h3 := hwh ρ
                  simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_const,
                    ResPoly.eval_one, ResPoly.eval_two, List.length_append, List.length_cons,
                    Nat.mul_add] at h1 h2 h3 ⊢
                  omega

/-! ## Section 5: Weighted Subject Reduction -/

/-- Weight-decrease certificate for a reduction step `t → t'` between derivations of weights
`w` and `w'`: either the weight strictly decreases, or (for the two commuting conversions) the
weight does not increase, the number of multiplexing nodes is preserved, and the commuting
score strictly decreases. -/
def BLLDecr (w' w : ResPoly) (t' t : BLLTerm) : Prop :=
  ResPolyLe (w' + 1) w ∨
    (ResPolyLe w' w ∧ bangCount t' = bangCount t ∧ commScore t' < commScore t)

/-- List version of the weight-decrease certificate `BLLDecr`. -/
def BLLDecrList (w' w : ResPoly) (ts' ts : List BLLTerm) : Prop :=
  ResPolyLe (w' + 1) w ∨
    (ResPolyLe w' w ∧ bangCountList ts' = bangCountList ts ∧
      commScoreList ts' < commScoreList ts)

/-- A decrease certificate never increases the weight. -/
theorem BLLDecr.le {w' w : ResPoly} {t' t : BLLTerm} (h : BLLDecr w' w t' t) :
    ResPolyLe w' w := by
  rcases h with h | ⟨h, _, _⟩
  · respoly
  · exact h

/-- Transport a decrease certificate from a subterm to an enclosing term. -/
theorem BLLDecr.lift {w₁' w₁ W' w : ResPoly} {u' u T' T : BLLTerm} (hd : BLLDecr w₁' w₁ u' u)
    (hstrict : ResPolyLe (w₁' + 1) w₁ → ResPolyLe (W' + 1) w)
    (hle : ResPolyLe w₁' w₁ → ResPolyLe W' w)
    (hbc : bangCount u' = bangCount u → bangCount T' = bangCount T)
    (hcs : bangCount u' = bangCount u → commScore u' < commScore u →
      commScore T' < commScore T) :
    BLLDecr W' w T' T := by
  rcases hd with h | ⟨h, hb, hc⟩
  · exact .inl (hstrict h)
  · exact .inr ⟨hle h, hbc hb, hcs hb hc⟩

/-- Transport a list decrease certificate to an enclosing term. -/
theorem BLLDecrList.lift {w₁' w₁ W' w : ResPoly} {us' us : List BLLTerm} {T' T : BLLTerm}
    (hd : BLLDecrList w₁' w₁ us' us)
    (hstrict : ResPolyLe (w₁' + 1) w₁ → ResPolyLe (W' + 1) w)
    (hle : ResPolyLe w₁' w₁ → ResPolyLe W' w)
    (hbc : bangCountList us' = bangCountList us → bangCount T' = bangCount T)
    (hcs : bangCountList us' = bangCountList us → commScoreList us' < commScoreList us →
      commScore T' < commScore T) :
    BLLDecr W' w T' T := by
  rcases hd with h | ⟨h, hb, hc⟩
  · exact .inl (hstrict h)
  · exact .inr ⟨hle h, hbc hb, hcs hb hc⟩

/-- Close `bangCount` / `commScore` side goals of a congruence step by unfolding one constructor
layer and running linear arithmetic. -/
macro "score_arith" : tactic =>
  `(tactic| (simp only [bangCount, commScore, bangCountList, commScoreList] at *
             omega))

/-- Stepping one position of a typed list preserves list typing with a list decrease
certificate. -/
theorem HasBLLTypeList.step_position {e e' : BLLTerm}
    (hstep : ∀ {Γ A w}, HasBLLType Γ e A w → ∃ w', HasBLLType Γ e' A w' ∧ BLLDecr w' w e' e)
    (post : List BLLTerm) :
    ∀ (pre : List BLLTerm) {Γ : BLLCtx} {As : List BLLTy} {w : ResPoly},
      HasBLLTypeList Γ (pre ++ e :: post) As w →
      ∃ w', HasBLLTypeList Γ (pre ++ e' :: post) As w' ∧
        BLLDecrList w' w (pre ++ e' :: post) (pre ++ e :: post)
  | [], _, _, _, h => by
      cases h with
      | @cons _ _ _ _ _ _ _ w₁ w₂ _ hsp he hpost hw =>
          obtain ⟨w₁', he', hd⟩ := hstep he
          refine ⟨w₁' + w₂, .cons hsp he' hpost (ResPolyLe.refl _), ?_⟩
          rcases hd with hd | ⟨hle, hbc, hcs⟩
          · refine .inl ?_
            respoly
          · refine .inr ⟨?_, ?_, ?_⟩
            · respoly
            · simp only [List.nil_append]
              score_arith
            · simp only [List.nil_append]
              score_arith
  | a :: pre, _, _, _, h => by
      cases h with
      | @cons _ _ _ _ _ _ _ w₁ w₂ _ hsp ha hrest hw =>
          obtain ⟨w₂', hrest', hd⟩ := HasBLLTypeList.step_position hstep post pre hrest
          refine ⟨w₁ + w₂', .cons hsp ha hrest' (ResPolyLe.refl _), ?_⟩
          rcases hd with hd | ⟨hle, hbc, hcs⟩
          · refine .inl ?_
            respoly
          · refine .inr ⟨?_, ?_, ?_⟩
            · respoly
            · simp only [List.cons_append]
              score_arith
            · simp only [List.cons_append]
              score_arith

/-- Padding a renaming target with `k` leading `none` entries. -/
private theorem renameCtx_padRep (Γ : BLLCtx) :
    ∀ k : Nat, RenameCtx Γ (List.replicate k none ++ Γ) (· + k)
  | 0 => (RenameCtx.id Γ).congr (fun _ => rfl)
  | k + 1 => (renameCtx_padRep Γ k).padOne.congr fun x => by omega

/-- Prepending `k` active entries on the left component of a context split. -/
private theorem ctxSplit_replicate_left (A : BLLTy) {Γ₁ Γ₂ Γ : BLLCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    ∀ k : Nat, CtxSplit (List.replicate k (some A) ++ Γ₁) (List.replicate k none ++ Γ₂)
      (List.replicate k (some A) ++ Γ)
  | 0 => h
  | k + 1 => .cons (.left A) (ctxSplit_replicate_left A h k)

/-- The commuting conversion `commBangApp` preserves the number of multiplexing nodes and
strictly decreases the commuting score. -/
theorem commBangApp_scores (r : Nat) (z u v : BLLTerm) :
    bangCount (.letBang r z (.app u (rename (· + r) v))) = bangCount (.app (.letBang r z u) v) ∧
      commScore (.letBang r z (.app u (rename (· + r) v))) <
        commScore (.app (.letBang r z u) v) := by
  have h := (sllStep_weightAt_decr (maxRank (.app (.letBang r z u) v))).1
    (SLLStep.commBangApp (r := r) (z := z) (u := u) (v := v)) (Nat.le_refl _)
  rcases h with hlt | ⟨_, hb, hc⟩
  · simp only [lafontWeightAt, (lafontWeightAt_rename _).1] at hlt
    omega
  · exact ⟨hb, hc⟩

/-- The commuting conversion `commBangPair` preserves the number of multiplexing nodes and
strictly decreases the commuting score. -/
theorem commBangPair_scores (r : Nat) (z u w : BLLTerm) :
    bangCount (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w))) =
        bangCount (.letPair (.letBang r z u) w) ∧
      commScore (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w))) <
        commScore (.letPair (.letBang r z u) w) := by
  have h := (sllStep_weightAt_decr (maxRank (.letPair (.letBang r z u) w))).1
    (SLLStep.commBangPair (r := r) (z := z) (u := u) (w := w)) (Nat.le_refl _)
  rcases h with hlt | ⟨_, hb, hc⟩
  · simp only [lafontWeightAt, (lafontWeightAt_rename _).1] at hlt
    omega
  · exact ⟨hb, hc⟩

/-- **Weighted Subject Reduction for Soft Root Contractions:** every linear β-contraction and
every multiplexing contraction strictly decreases the weight, and the two commuting conversions
preserve the weight while strictly decreasing the commuting score. -/
theorem bllSoftRoot_weighted_subject_reduction {t t' : BLLTerm} (hr : BLLSoftRoot t t')
    {Γ : BLLCtx} {A : BLLTy} {w : ResPoly} (ht : HasBLLType Γ t A w) :
    ∃ w', HasBLLType Γ t' A w' ∧ BLLDecr w' w t' t := by
  cases hr with
  | betaUnit =>
      cases ht with
      | unitE hsp h1 hu hw =>
          cases h1 with
          | unitI hn hw₁ =>
              have heq := hsp.eq_of_allNone_left hn
              subst heq
              refine ⟨_, hu, .inl ?_⟩
              respoly
  | @betaLam u v h0 =>
      cases ht with
      | lolliE hsp hfn harg hw =>
          cases hfn with
          | lolliI hu hw₁ =>
              have hsub : SubstCtx (some _ :: _) Γ
                  (fun x => match x with | 0 => v | n + 1 => .var n) _ :=
                .consSome hsp.symm harg (SubstCtx.id _) (ResPolyLe.refl _)
              refine ⟨_, HasBLLType.subst_all.1 hu hsub, .inl ?_⟩
              respoly
  | @betaPair v₁ v₂ u h0 h1 =>
      cases ht with
      | tensorE hsp hp hu hw =>
          cases hp with
          | tensorI hsp_p hv₁ hv₂ hw₁ =>
              obtain ⟨Δ_rest, hd1, hd2⟩ := hsp.symm.assoc_right hsp_p.symm
              have hsub₁ : SubstCtx (some _ :: _) Δ_rest
                  (fun x => match x with | 0 => v₂ | n + 1 => .var n) _ :=
                .consSome hd1.symm hv₂ (SubstCtx.id _) (ResPolyLe.refl _)
              have hsub : SubstCtx (some _ :: some _ :: _) Γ
                  (fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n) _ :=
                .consSome hd2.symm hv₁ (hsub₁.congr fun x => by cases x <;> rfl)
                  (ResPolyLe.refl _)
              refine ⟨_, HasBLLType.subst_all.1 hu hsub, .inl ?_⟩
              respoly
  | @betaInl env v u₁ u₂ h0 he hc =>
      cases ht with
      | oplusE hsp hscrut henv hu₁ hu₂ hw =>
          cases hscrut with
          | oplusIL hv hw₀ =>
              have hsub : SubstCtx (some _ :: _) Γ (caseSubstMap v env) _ :=
                .consSome hsp hv (substCtx_of_hasBLLTypeList henv) (ResPolyLe.refl _)
              refine ⟨_, HasBLLType.subst_all.1 hu₁ hsub, .inl ?_⟩
              respoly
  | @betaInr env v u₁ u₂ h0 he hc =>
      cases ht with
      | oplusE hsp hscrut henv hu₁ hu₂ hw =>
          cases hscrut with
          | oplusIR hv hw₀ =>
              have hsub : SubstCtx (some _ :: _) Γ (caseSubstMap v env) _ :=
                .consSome hsp hv (substCtx_of_hasBLLTypeList henv) (ResPolyLe.refl _)
              refine ⟨_, HasBLLType.subst_all.1 hu₂ hsub, .inl ?_⟩
              respoly
  | betaTy =>
      cases ht with
      | forallE S hfn hw =>
          cases hfn with
          | forallI hu hw₁ =>
              refine ⟨_, HasBLLType.tySubst0_of_shifted S hu, .inl ?_⟩
              respoly
  | @betaBang r args v u ho hc =>
      cases ht with
      | multiplex _ hsp hz hr hu hw =>
          cases hz with
          | @promote _ _ _ _ _ _ wₐ wᵥ _ hp hargs hv hw₁ =>
              refine ⟨_, reduceBang_preserves_typing r hsp hr hargs hv hu, .inl ?_⟩
              intro ρ
              have h1 := hw ρ
              have h2 := hw₁ ρ
              have h3 := Nat.mul_le_mul_right (wᵥ.eval ρ) (hr ρ)
              simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_const,
                ResPoly.eval_one] at h1 h2 h3 ⊢
              omega
  | @commBangApp r z u v =>
      cases ht with
      | @lolliE Γ₁ Γ₂ _ _ _ _ _ w₁ w₂ _ hsp hlb hv hw =>
          cases hlb with
          | @multiplex Γ₁₁ Γ₁₂ _ A' _ _ _ _ _ wz wu _ hsp1 hz hr hu hw₁ =>
              obtain ⟨Δ, hΔ₁, hΔ₂⟩ := hsp.symm.assoc_right hsp1.symm
              have hv' := hv.padRep r
              have hsp_in := ctxSplit_replicate_left A' hΔ₁.symm r
              have hsc := commBangApp_scores r z u v
              refine ⟨_, .multiplex r hΔ₂.symm hz hr
                (.lolliE hsp_in hu hv' (ResPolyLe.refl _)) (ResPolyLe.refl _),
                .inr ⟨?_, hsc.1, hsc.2⟩⟩
              respoly
  | @commBangPair r z u w' =>
      cases ht with
      | @tensorE Γ₁ Γ₂ _ A_t B_t _ _ _ w₁ w₂ _ hsp hlb hw' hw =>
          cases hlb with
          | @multiplex Γ₁₁ Γ₁₂ _ A_b _ _ _ _ _ wz wu _ hsp1 hz hr hu hw₁ =>
              obtain ⟨Δ, hΔ₁, hΔ₂⟩ := hsp.symm.assoc_right hsp1.symm
              have hren := HasBLLType.rename_all.1 hw'
                ((renameCtx_padRep Γ₂ r).liftTwo A_t B_t)
              have hsp_in := ctxSplit_replicate_left A_b hΔ₁.symm r
              have hsc := commBangPair_scores r z u w'
              refine ⟨_, .multiplex r hΔ₂.symm hz hr
                (.tensorE hsp_in hu hren (ResPolyLe.refl _)) (ResPolyLe.refl _),
                .inr ⟨?_, hsc.1, hsc.2⟩⟩
              respoly

/-- **Weighted Subject Reduction for Structural Root Contractions:** contraction and digging
of a closed box and head merging preserve typing and strictly decrease the weight. -/
theorem bllStructRoot_weighted_subject_reduction {t t' : BLLTerm} (hr : BLLStructRoot t t')
    {Γ : BLLCtx} {A : BLLTy} {w : ResPoly} (ht : HasBLLType Γ t A w) :
    ∃ w', HasBLLType Γ t' A w' ∧ ResPolyLe (w' + 1) w := by
  cases hr with
  | contrBox hc =>
      cases ht with
      | forallE S hu hw => cases hu
      | contr p q hz hp hq hpq hw =>
          cases hz with
          | @promote _ As _ P _ _ wₐ wᵥ _ hP hargs hv hw₁ =>
              cases As with
              | cons _ _ => cases hargs
              | nil =>
                  cases hargs with
                  | nil hn =>
                      have hbox : ∀ p' : ResPoly, ResPolyLe 1 p' →
                          HasBLLType Γ (.promote [] _) (.bang p' _)
                            (0 + ResPoly.const 0 + p' * wᵥ + 1) :=
                        fun p' hp' => .promote (As := []) hp' (.nil hn) hv (ResPolyLe.refl _)
                      refine ⟨_, .tensorI (ctxSplit_allNone_self hn) (hbox p hp) (hbox q hq)
                        (ResPolyLe.refl _), ?_⟩
                      intro ρ
                      have h1 := hw ρ
                      have h2 := hw₁ ρ
                      have h3 := Nat.mul_le_mul_right (wᵥ.eval ρ) (hpq ρ)
                      simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_const,
                        ResPoly.eval_zero, ResPoly.eval_one, ResPoly.eval_three, List.length_nil,
                        Nat.add_mul] at h1 h2 h3 ⊢
                      omega
  | digBox hc =>
      cases ht with
      | forallE S hu hw => cases hu
      | dig p q hz hp hq hpq hw =>
          cases hz with
          | @promote _ As _ P _ _ wₐ wᵥ _ hP hargs hv hw₁ =>
              cases As with
              | cons _ _ => cases hargs
              | nil =>
                  cases hargs with
                  | nil hn =>
                      have hinner : HasBLLType [] (.promote [] _) (.bang q _)
                          (0 + ResPoly.const 0 + q * wᵥ + 1) :=
                        .promote (As := []) hq (.nil trivial) hv (ResPolyLe.refl _)
                      have houter : HasBLLType Γ (.promote [] (.promote [] _))
                          (.bang p (.bang q _))
                          (0 + ResPoly.const 0 + p * (0 + ResPoly.const 0 + q * wᵥ + 1) + 1) :=
                        .promote (As := []) hp (.nil hn) hinner (ResPolyLe.refl _)
                      refine ⟨_, houter, ?_⟩
                      intro ρ
                      have h1 := hw ρ
                      have h2 := hw₁ ρ
                      have h3 := Nat.mul_le_mul_right (wᵥ.eval ρ) (hpq ρ)
                      simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_const,
                        ResPoly.eval_zero, ResPoly.eval_one, List.length_nil, Nat.mul_add,
                        Nat.mul_one, Nat.mul_assoc] at h1 h2 h3 ⊢
                      omega
  | mergeContr hcw hcv ho =>
      cases ht with
      | forallE S hu hw => cases hu
      | contr p q hz hp hq hpq hw =>
          obtain ⟨w₁', hz', hlt⟩ := mergeHead_preserves_typing hz
          refine ⟨_, .contr p q hz' hp hq hpq (ResPolyLe.refl _), ?_⟩
          respoly
  | mergeDig hcw hcv ho =>
      cases ht with
      | forallE S hu hw => cases hu
      | dig p q hz hp hq hpq hw =>
          obtain ⟨w₁', hz', hlt⟩ := mergeHead_preserves_typing hz
          refine ⟨_, .dig p q hz' hp hq hpq (ResPolyLe.refl _), ?_⟩
          respoly

/-- No root contraction rewrites a term headed by `inl`. -/
theorem bllRoot_inl_absurd {z t' : BLLTerm} (h : BLLRoot (.inl z) t') : False := by
  rcases h with h | h <;> cases h

/-- No root contraction rewrites a term headed by `inr`. -/
theorem bllRoot_inr_absurd {z t' : BLLTerm} (h : BLLRoot (.inr z) t') : False := by
  rcases h with h | h <;> cases h

/-- Weight arithmetic for a strict step inside a promoted box body. -/
theorem ResPolyLe.promote_strict {p wₐ n wᵥ' wᵥ w : ResPoly} (hp : ResPolyLe 1 p)
    (h : ResPolyLe (wᵥ' + 1) wᵥ) (hw : ResPolyLe (wₐ + n + p * wᵥ + 1) w) :
    ResPolyLe (wₐ + n + p * wᵥ' + 1 + 1) w := by
  intro ρ
  have h1 := hp ρ
  have h2 := hw ρ
  have h3 := Nat.mul_le_mul_left (p.eval ρ) (h ρ)
  simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_one, Nat.mul_add,
    Nat.mul_one] at h1 h2 h3 ⊢
  omega

/-- Weight arithmetic for a weight-neutral step inside a promoted box body. -/
theorem ResPolyLe.promote_le {p wₐ n wᵥ' wᵥ w : ResPoly}
    (h : ResPolyLe wᵥ' wᵥ) (hw : ResPolyLe (wₐ + n + p * wᵥ + 1) w) :
    ResPolyLe (wₐ + n + p * wᵥ' + 1) w := by
  intro ρ
  have h2 := hw ρ
  have h3 := Nat.mul_le_mul_left (p.eval ρ) (h ρ)
  simp only [ResPoly.eval_add, ResPoly.eval_mul, ResPoly.eval_one] at h2 h3 ⊢
  omega

/-- **Weighted Subject Reduction (`bllStep_weighted_subject_reduction`):** every single-step
cut-elimination `BLLStep t t'` preserves `BLL2` typing and yields a derivation of the reduct
whose Girard–Scedrov–Scott weight satisfies the decrease certificate `BLLDecr`. -/
theorem bllStep_weighted_subject_reduction {t t' : BLLTerm} (hs : BLLStep t t') :
    ∀ {Γ : BLLCtx} {A : BLLTy} {w : ResPoly}, HasBLLType Γ t A w →
      ∃ w', HasBLLType Γ t' A w' ∧ BLLDecr w' w t' t := by
  induction hs with
  | root hr =>
      intro Γ A w ht
      rcases hr with hsoft | hstruct
      · exact bllSoftRoot_weighted_subject_reduction hsoft ht
      · obtain ⟨w', ht', hlt⟩ := bllStructRoot_weighted_subject_reduction hstruct ht
        exact ⟨w', ht', .inl hlt⟩
  | stepLetUnitL _ ih =>
      intro Γ A w ht
      cases ht with
      | unitE hsp h1 h2 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .unitE hsp h1' h2 (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepLetUnitR _ ih =>
      intro Γ A w ht
      cases ht with
      | unitE hsp h1 h2 hw =>
          obtain ⟨w₂', h2', hd⟩ := ih h2
          exact ⟨_, .unitE hsp h1 h2' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepLam _ ih =>
      intro Γ A w ht
      cases ht with
      | lolliI h1 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .lolliI h1' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepAppL _ ih =>
      intro Γ A w ht
      cases ht with
      | lolliE hsp h1 h2 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .lolliE hsp h1' h2 (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepAppR _ ih =>
      intro Γ A w ht
      cases ht with
      | lolliE hsp h1 h2 hw =>
          obtain ⟨w₂', h2', hd⟩ := ih h2
          exact ⟨_, .lolliE hsp h1 h2' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepPairL _ ih =>
      intro Γ A w ht
      cases ht with
      | tensorI hsp h1 h2 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .tensorI hsp h1' h2 (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepPairR _ ih =>
      intro Γ A w ht
      cases ht with
      | tensorI hsp h1 h2 hw =>
          obtain ⟨w₂', h2', hd⟩ := ih h2
          exact ⟨_, .tensorI hsp h1 h2' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepLetPairL _ ih =>
      intro Γ A w ht
      cases ht with
      | tensorE hsp h1 h2 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .tensorE hsp h1' h2 (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepLetPairR _ ih =>
      intro Γ A w ht
      cases ht with
      | tensorE hsp h1 h2 hw =>
          obtain ⟨w₂', h2', hd⟩ := ih h2
          exact ⟨_, .tensorE hsp h1 h2' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepInl _ ih =>
      intro Γ A w ht
      cases ht with
      | oplusIL h1 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .oplusIL h1' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepInr _ ih =>
      intro Γ A w ht
      cases ht with
      | oplusIR h1 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .oplusIR h1' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | @stepCaseEnv pre post e e' s u₁ u₂ _ ih =>
      intro Γ A w ht
      cases ht with
      | oplusE hsp h0 henv hu₁ hu₂ hw =>
          obtain ⟨wₑ', henv', hd⟩ := HasBLLTypeList.step_position ih post pre henv
          exact ⟨_, .oplusE hsp h0 henv' hu₁ hu₂ (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepCaseScrut _ ih =>
      intro Γ A w ht
      cases ht with
      | oplusE hsp h0 henv hu₁ hu₂ hw =>
          obtain ⟨w₀', h0', hd⟩ := ih h0
          exact ⟨_, .oplusE hsp h0' henv hu₁ hu₂ (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepCaseL _ ih =>
      intro Γ A w ht
      cases ht with
      | oplusE hsp h0 henv hu₁ hu₂ hw =>
          obtain ⟨w₁', hu₁', hd⟩ := ih hu₁
          exact ⟨_, .oplusE hsp h0 henv hu₁' hu₂ (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepCaseR _ ih =>
      intro Γ A w ht
      cases ht with
      | oplusE hsp h0 henv hu₁ hu₂ hw =>
          obtain ⟨w₂', hu₂', hd⟩ := ih hu₂
          exact ⟨_, .oplusE hsp h0 henv hu₁ hu₂' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepTLam _ ih =>
      intro Γ A w ht
      cases ht with
      | forallI h1 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .forallI h1' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepTApp hs' ih =>
      intro Γ A w ht
      cases ht with
      | forallE S h1 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .forallE S h1' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
      | contr p q hz hp hq hpq hw =>
          obtain ⟨w₁', hu', hd⟩ := ih (HasBLLType.oplusIR (A := .one) hz (ResPolyLe.refl _))
          cases hs' with
          | root hr => exact (bllRoot_inr_absurd hr).elim
          | stepInr hz' =>
              cases hu' with
              | oplusIR hz'' hw'' =>
                  exact ⟨_, .contr p q hz'' hp hq hpq (ResPolyLe.refl _),
                    hd.lift (fun _ => by respoly) (fun _ => by respoly)
                      (fun _ => by score_arith) (fun _ _ => by score_arith)⟩
      | dig p q hz hp hq hpq hw =>
          obtain ⟨w₁', hu', hd⟩ := ih (HasBLLType.oplusIL (B := .one) hz (ResPolyLe.refl _))
          cases hs' with
          | root hr => exact (bllRoot_inl_absurd hr).elim
          | stepInl hz' =>
              cases hu' with
              | oplusIL hz'' hw'' =>
                  exact ⟨_, .dig p q hz'' hp hq hpq (ResPolyLe.refl _),
                    hd.lift (fun _ => by respoly) (fun _ => by respoly)
                      (fun _ => by score_arith) (fun _ _ => by score_arith)⟩
  | @stepPromoteArgs pre post a a' v _ ih =>
      intro Γ A w ht
      cases ht with
      | promote hp hargs hv hw =>
          obtain ⟨wₐ', hargs', hd⟩ := HasBLLTypeList.step_position ih post pre hargs
          exact ⟨_, .promote hp hargs' hv (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | stepPromoteBody _ ih =>
      intro Γ A w ht
      cases ht with
      | promote hp hargs hv hw =>
          obtain ⟨wᵥ', hv', hd⟩ := ih hv
          exact ⟨_, .promote hp hargs hv' (ResPolyLe.refl _),
            hd.lift (fun h => ResPolyLe.promote_strict hp h hw)
              (fun h => ResPolyLe.promote_le h hw) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | @stepBangScrut r z z' u _ ih =>
      intro Γ A w ht
      cases ht with
      | multiplex _ hsp h1 hr h2 hw =>
          obtain ⟨w₁', h1', hd⟩ := ih h1
          exact ⟨_, .multiplex r hsp h1' hr h2 (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩
  | @stepBangBody r z u u' _ ih =>
      intro Γ A w ht
      cases ht with
      | multiplex _ hsp h1 hr h2 hw =>
          obtain ⟨w₂', h2', hd⟩ := ih h2
          exact ⟨_, .multiplex r hsp h1 hr h2' (ResPolyLe.refl _),
            hd.lift (fun _ => by respoly) (fun _ => by respoly) (fun _ => by score_arith)
              (fun _ _ => by score_arith)⟩

/-- **Subject Reduction (`bllStep_preserves_typing`):** every single-step cut-elimination
`BLLStep t t'` across all linear, exponential (weakening, dereliction, multiplexing,
contraction, digging, head merging, promotion), additive, and polymorphic contractions
preserves `BLL2` typing, with a weight that does not increase. -/
theorem bllStep_preserves_typing {t t' : BLLTerm} (hs : BLLStep t t') {Γ : BLLCtx} {A : BLLTy}
    {w : ResPoly} (ht : HasBLLType Γ t A w) : ∃ w', HasBLLType Γ t' A w' ∧ ResPolyLe w' w := by
  obtain ⟨w', ht', hd⟩ := bllStep_weighted_subject_reduction hs ht
  exact ⟨w', ht', hd.le⟩

/-- Multi-step reduction `BLLSteps` preserves `BLL2` typing at the original weight. -/
theorem bllSteps_preserves_typing {t t' : BLLTerm} {n : Nat} (hs : BLLSteps t n t') :
    ∀ {Γ : BLLCtx} {A : BLLTy} {w : ResPoly}, HasBLLType Γ t A w → HasBLLType Γ t' A w := by
  induction hs with
  | refl _ =>
      intro Γ A w ht
      exact ht
  | step h1 _ ih =>
      intro Γ A w ht
      obtain ⟨w', ht', hle⟩ := bllStep_preserves_typing h1 ht
      exact ih (ht'.weaken hle)

end PNP.BoundedLinearLogic
