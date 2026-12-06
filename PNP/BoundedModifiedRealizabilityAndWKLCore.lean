/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FerreiraOlivaBoundedDialecticaCore
import PNP.KPTStudentTeacherCore
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Bounded Modified Realizability (`BMR`), Weak König's Lemma (`WKL`), & `KPT` Extraction

This module formalizes:
1. **Bounded Modified Realizability (`BMR`)** of Gilda Ferreira and Paulo Oliva (*On bounded
   functional interpretations*, *Ann. Pure Appl. Logic* 163(8):1030–1049, 2012,
   `doi:10.1016/j.apal.2011.12.025`) over `PV^ω` and Howard–Bezem strong majorizability `≤*`
   (`PNP.StrongMajorizabilityPVOmegaCore`, `PNP.FerreiraOlivaBoundedDialecticaCore`),
2. **Weak König's Lemma (`WKL`)** and the **Finite-Tree Fan Principle** for `{0, 1}`-branching
   binary trees, showing how `constOneTerm` (`λ n. 1`) uniformly majorizes every binary path
   and yields constructive uniform `PV^ω` compactness bounds (`bfi_binary_compactness_uniform_bound`,
   `bfi_pvOmega_binary_fan_uniform_bound`), and
3. **Monotone `PV^ω` / Cobham `PV₁` Bounding-Function Extraction into `KPTStudentTeacherCore`**
   (Krajíček, Pudlák, and Takeuti, *Ann. Pure Appl. Logic* 52(1–2):143–153, 1991,
   `doi:10.1016/0168-0072(91)90043-L`; Cook and Urquhart, *Ann. Pure Appl. Logic*
   63(2):103–200, 1993, `doi:10.1016/0168-0072(93)90044-E`), paired with an explicit barrier
   alignment respecting `PNP.PichVTC0AndVNC1Unprovability`.

## Prior-Art Credit and Scope Guard

Existing Dialectica formalizations in `mathlib4` (`Dialectica/*`) and
`https://github.com/google-deepmind/formal-papers` (`DialecticaMajorizability.lean`) cover
unbounded System `T` / `WE-PA^ω`. Here we formalize bounded modified realizability (`BMR`),
binary-tree `WKL` / Fan compactness, and monotone `PV^ω` bounding-function extraction into
`PV₁` / `KPT`. All extraction results explicitly respect `PNP.PichVTC0AndVNC1Unprovability`:
no provability of superpolynomial circuit lower bounds in `PV₁`, `S¹₂`, `VTC⁰`, or `VNC¹` is
claimed.
-/

namespace PNP.BoundedModifiedRealizabilityAndWKL

open PNP.CookUrquhartPVOmega
open PNP.StrongMajorizabilityPVOmega
open PNP.FerreiraOlivaBoundedDialectica
open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.HeytingFPBinaryBridge
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Gilda Ferreira–Paulo Oliva ('12) Bounded Modified Realizability (`BMR`) -/

/-- The simple finite type of a Bounded Modified Realizer (`bmrType φ`) for a `BFIForm`:
conjunctions and disjunctions share product type (using monotone `maxTerm` merging rather than
case-split tags), bounded quantifiers preserve the type, and unbounded quantifiers introduce
majorizing witness bounds (`σ × τ`) and monotone bounding functionals (`σ → τ`). -/
@[reducible] def bmrType : ∀ {Γ : TyCtx}, BFIForm Γ → SimpleType
  | _, .eq _ _ => .unit
  | _, .maj _ _ _ => .unit
  | _, .bot => .unit
  | _, .and φ ψ => .prod (bmrType φ) (bmrType ψ)
  | _, .or φ ψ => .prod (bmrType φ) (bmrType ψ)
  | _, .impl φ ψ => .arrow (bmrType φ) (bmrType ψ)
  | _, .bex _ _ φ => bmrType φ
  | _, .ball _ _ φ => bmrType φ
  | _, .ex σ φ => .prod σ (bmrType φ)
  | _, .all σ φ => .arrow σ (bmrType φ)

/-- Every bounded formula has a `UnitLike` `BMR` realizer type. -/
theorem unitLike_bmrType_of_bounded : ∀ {Γ : TyCtx} (φ : BFIForm Γ),
    IsBounded φ = true → UnitLike (bmrType φ) = true
  | _, .eq _ _, _ => rfl
  | _, .maj _ _ _, _ => rfl
  | _, .bot, _ => rfl
  | _, .and φ ψ, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simp [UnitLike, unitLike_bmrType_of_bounded φ h1, unitLike_bmrType_of_bounded ψ h2]
  | _, .or φ ψ, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simp [UnitLike, unitLike_bmrType_of_bounded φ h1, unitLike_bmrType_of_bounded ψ h2]
  | _, .impl _ ψ, h => by
      have ⟨_, h2⟩ := Bool.and_eq_true_iff.mp h
      exact unitLike_bmrType_of_bounded ψ h2
  | _, .bex _ _ φ, h => unitLike_bmrType_of_bounded φ h
  | _, .ball _ _ φ, h => unitLike_bmrType_of_bounded φ h
  | _, .ex _ _, h => by cases h
  | _, .all _ _, h => by cases h

/-- `bmrType` is invariant under variable renaming. -/
theorem bmrType_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) :
    ∀ φ : BFIForm Γ, bmrType (φ.rename r) = bmrType φ
  | .eq _ _ | .maj _ _ _ | .bot => rfl
  | .and φ ψ => congrArg₂ SimpleType.prod (bmrType_rename r φ) (bmrType_rename r ψ)
  | .or φ ψ => congrArg₂ SimpleType.prod (bmrType_rename r φ) (bmrType_rename r ψ)
  | .impl φ ψ => congrArg₂ SimpleType.arrow (bmrType_rename r φ) (bmrType_rename r ψ)
  | .bex _ _ φ => bmrType_rename (TyRen.lift r) φ
  | .ball _ _ φ => bmrType_rename (TyRen.lift r) φ
  | .ex σ φ => congrArg (SimpleType.prod σ) (bmrType_rename (TyRen.lift r) φ)
  | .all σ φ => congrArg (SimpleType.arrow σ) (bmrType_rename (TyRen.lift r) φ)

/-- `bmrType` is invariant under weakening. -/
theorem bmrType_weaken {Γ : TyCtx} {τ : SimpleType} (φ : BFIForm Γ) :
    bmrType (φ.weaken (τ := τ)) = bmrType φ :=
  bmrType_rename TyRen.wk φ

/-- `bmrType` is invariant under simultaneous substitution. -/
theorem bmrType_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) :
    ∀ φ : BFIForm Γ, bmrType (φ.subst θ) = bmrType φ
  | .eq _ _ | .maj _ _ _ | .bot => rfl
  | .and φ ψ => congrArg₂ SimpleType.prod (bmrType_subst θ φ) (bmrType_subst θ ψ)
  | .or φ ψ => congrArg₂ SimpleType.prod (bmrType_subst θ φ) (bmrType_subst θ ψ)
  | .impl φ ψ => congrArg₂ SimpleType.arrow (bmrType_subst θ φ) (bmrType_subst θ ψ)
  | .bex _ _ φ => bmrType_subst (TySubst.lift θ) φ
  | .ball _ _ φ => bmrType_subst (TySubst.lift θ) φ
  | .ex σ φ => congrArg (SimpleType.prod σ) (bmrType_subst (TySubst.lift θ) φ)
  | .all σ φ => congrArg (SimpleType.arrow σ) (bmrType_subst (TySubst.lift θ) φ)

/-- Mapping `bmrType` over weakened hypotheses yields the identical list of realizer types. -/
theorem bmrTypes_map_weaken {Γ : TyCtx} {τ : SimpleType} (Δ : List (BFIForm Γ)) :
    (Δ.map (BFIForm.weaken (τ := τ))).map bmrType = Δ.map bmrType := by
  induction Δ with
  | nil => rfl
  | cons φ Δ' ih => simp only [List.map_cons, bmrType_weaken, ih]

/-- Ferreira–Oliva ('12) Bounded Modified Realizability relation `bmrRealizes ρ φ w` (`w bmr φ`):
witnesses are upward-monotone under `StrongMaj` across all finite types, and disjunctions are
realized by pairs `(w₁, w₂)` with `w₁ bmr φ ∨ w₂ bmr ψ` (no decidability bit required). -/
def bmrRealizes : ∀ {Γ : TyCtx}, TyEnv Γ → (φ : BFIForm Γ) → Denote (bmrType φ) → Prop
  | _, ρ, .eq s t, _ => evalPVOmega ρ s = evalPVOmega ρ t
  | _, ρ, .maj σ s t, _ => StrongMaj σ (evalPVOmega ρ s) (evalPVOmega ρ t)
  | _, _, .bot, _ => False
  | _, ρ, .and φ ψ, w => bmrRealizes ρ φ w.1 ∧ bmrRealizes ρ ψ w.2
  | _, ρ, .or φ ψ, w => bmrRealizes ρ φ w.1 ∨ bmrRealizes ρ ψ w.2
  | _, ρ, .impl φ ψ, f =>
      ∀ a : Denote (bmrType φ), StrongMaj (bmrType φ) a a → bmrRealizes ρ φ a →
        bmrRealizes ρ ψ (f a)
  | _, ρ, .bex σ bd φ, w =>
      ∃ x : Denote σ, StrongMaj σ x (evalPVOmega ρ bd) ∧ bmrRealizes (.cons x ρ) φ w
  | _, ρ, .ball σ bd φ, w =>
      ∀ x : Denote σ, StrongMaj σ x (evalPVOmega ρ bd) → bmrRealizes (.cons x ρ) φ w
  | _, ρ, .ex σ φ, w =>
      ∃ x : Denote σ, StrongMaj σ x w.1 ∧ bmrRealizes (.cons x ρ) φ w.2
  | _, ρ, .all σ φ, f =>
      ∀ x' x : Denote σ, StrongMaj σ x' x' → StrongMaj σ x x' → bmrRealizes (.cons x ρ) φ (f x')

/-- **Upward Monotonicity of `BMR` (`bmrRealizes_mono`, choice-free):**
If `w₁ ≤* w₂` and `w₁ bmr φ`, then `w₂ bmr φ`. -/
theorem bmrRealizes_mono : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) (φ : BFIForm Γ)
    {w₁ w₂ : Denote (bmrType φ)},
    StrongMaj (bmrType φ) w₁ w₂ → bmrRealizes ρ φ w₁ → bmrRealizes ρ φ w₂
  | _, _, .eq _ _, _, _, _, h => h
  | _, _, .maj _ _ _, _, _, _, h => h
  | _, _, .bot, _, _, _, h => h
  | _, ρ, .and φ ψ, _, _, h, ha =>
      ⟨bmrRealizes_mono ρ φ h.1 ha.1, bmrRealizes_mono ρ ψ h.2 ha.2⟩
  | _, ρ, .or φ ψ, _, _, h, ha =>
      ha.elim (fun h1 => Or.inl (bmrRealizes_mono ρ φ h.1 h1))
              (fun h2 => Or.inr (bmrRealizes_mono ρ ψ h.2 h2))
  | _, ρ, .impl _ ψ, _, _, hf, h => fun a ham ha =>
      bmrRealizes_mono ρ ψ (strongMaj_app hf ham) (h a ham ha)
  | _, ρ, .bex _ _ φ, _, _, hw, h =>
      let ⟨x, hx, h'⟩ := h
      ⟨x, hx, bmrRealizes_mono (.cons x ρ) φ hw h'⟩
  | _, ρ, .ball _ _ φ, _, _, hw, h => fun x hx => bmrRealizes_mono (.cons x ρ) φ hw (h x hx)
  | _, ρ, .ex _ φ, _, _, h, ha =>
      let ⟨x, hx, h'⟩ := ha
      ⟨x, strongMaj_trans hx h.1, bmrRealizes_mono (.cons x ρ) φ h.2 h'⟩
  | _, ρ, .all _ φ, _, _, hf, h => fun x' x hx'm hxx' =>
      bmrRealizes_mono (.cons x ρ) φ (strongMaj_app hf hx'm) (h x' x hx'm hxx')

/-- On every bounded formula `φ` (`IsBounded φ = true`), `bmrRealizes ρ φ w` is unconditionally
equivalent to standard-model truth `BFISat ρ φ`. -/
theorem bmrRealizes_iff_bfiSat_of_bounded : ∀ {Γ : TyCtx} (ρ : TyEnv Γ) {φ : BFIForm Γ},
    IsBounded φ = true → ∀ w : Denote (bmrType φ), bmrRealizes ρ φ w ↔ BFISat ρ φ
  | _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, .maj _ _ _, _, _ => Iff.rfl
  | _, _, .bot, _, _ => Iff.rfl
  | _, ρ, .and φ ψ, h, w => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact and_congr (bmrRealizes_iff_bfiSat_of_bounded ρ h1 w.1)
        (bmrRealizes_iff_bfiSat_of_bounded ρ h2 w.2)
  | _, ρ, .or φ ψ, h, w => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact or_congr (bmrRealizes_iff_bfiSat_of_bounded ρ h1 w.1)
        (bmrRealizes_iff_bfiSat_of_bounded ρ h2 w.2)
  | _, ρ, .impl φ ψ, h, f => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have u1 := unitLike_bmrType_of_bounded φ h1
      constructor
      · intro hf hφ
        exact (bmrRealizes_iff_bfiSat_of_bounded ρ h2 _).mp
          (hf (defaultVal _) (strongMaj_of_unitLike u1 _ _)
            ((bmrRealizes_iff_bfiSat_of_bounded ρ h1 _).mpr hφ))
      · intro himp a _ ha
        exact (bmrRealizes_iff_bfiSat_of_bounded ρ h2 _).mpr
          (himp ((bmrRealizes_iff_bfiSat_of_bounded ρ h1 a).mp ha))
  | _, ρ, .bex _ _ φ, h, w =>
      exists_congr fun x => and_congr Iff.rfl (bmrRealizes_iff_bfiSat_of_bounded (.cons x ρ) h w)
  | _, ρ, .ball _ _ φ, h, w =>
      forall_congr' fun x => imp_congr Iff.rfl (bmrRealizes_iff_bfiSat_of_bounded (.cons x ρ) h w)
  | _, _, .ex _ _, h, _ => by cases h
  | _, _, .all _ _, h, _ => by cases h

/-- `bmrRealizes` commutes with variable renaming along heterogeneously equal realizers. -/
theorem bmrRealizes_rename_heq {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : BFIForm Γ)
      {w₁ : Denote (bmrType (φ.rename r))} {w₂ : Denote (bmrType φ)},
      HEq w₁ w₂ → (bmrRealizes ρ (φ.rename r) w₁ ↔ bmrRealizes (ρ.pullback r) φ w₂)
  | .eq _ _, _, _, _ => by simp only [BFIForm.rename, bmrRealizes, evalPVOmega_rename]
  | .maj _ _ _, _, _, _ => by simp only [BFIForm.rename, bmrRealizes, evalPVOmega_rename]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, hw =>
      and_congr
        (bmrRealizes_rename_heq r ρ φ (heq_prod_fst (bmrType_rename r φ) (bmrType_rename r ψ) hw))
        (bmrRealizes_rename_heq r ρ ψ (heq_prod_snd (bmrType_rename r φ) (bmrType_rename r ψ) hw))
  | .or φ ψ, _, _, hw =>
      or_congr
        (bmrRealizes_rename_heq r ρ φ (heq_prod_fst (bmrType_rename r φ) (bmrType_rename r ψ) hw))
        (bmrRealizes_rename_heq r ρ ψ (heq_prod_snd (bmrType_rename r φ) (bmrType_rename r ψ) hw))
  | .impl φ ψ, _, _, hf =>
      let h1 := bmrType_rename r φ
      let h2 := bmrType_rename r ψ
      forall_denote_heq h1 fun _ _ ha =>
        imp_congr (strongMaj_heq_iff h1 ha ha)
          (imp_congr (bmrRealizes_rename_heq r ρ φ ha)
            (bmrRealizes_rename_heq r ρ ψ (heq_arrow_app h1 h2 hf ha)))
  | .bex _ _ φ, _, _, hw =>
      exists_congr fun x => by
        simp only [evalPVOmega_rename]
        exact and_congr Iff.rfl
          (by simpa only [pullback_lift] using bmrRealizes_rename_heq (TyRen.lift r) (.cons x ρ) φ hw)
  | .ball _ _ φ, _, _, hw =>
      forall_congr' fun x => by
        simp only [evalPVOmega_rename]
        exact imp_congr Iff.rfl
          (by simpa only [pullback_lift] using bmrRealizes_rename_heq (TyRen.lift r) (.cons x ρ) φ hw)
  | .ex σ φ, w₁, w₂, hw => by
      have h1 := bmrType_rename (TyRen.lift r) φ
      have hx : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl h1 hw)
      have hw2 := heq_prod_snd rfl h1 hw
      simp only [BFIForm.rename, bmrRealizes, hx]
      exact exists_congr fun x => and_congr Iff.rfl
        (by simpa only [pullback_lift] using bmrRealizes_rename_heq (TyRen.lift r) (.cons x ρ) φ hw2)
  | .all σ φ, _, _, hf =>
      let h1 := bmrType_rename (TyRen.lift r) φ
      forall_congr' fun x' => forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl (by
        simpa only [pullback_lift] using
          bmrRealizes_rename_heq (TyRen.lift r) (.cons x ρ) φ
            (heq_arrow_app rfl h1 hf (HEq.rfl (a := x')))))

/-- `bmrRealizes` commutes with variable renaming up to type transport. -/
theorem bmrRealizes_rename {Γ Δ : TyCtx} (r : TyRen Γ Δ) (ρ : TyEnv Δ) (φ : BFIForm Γ)
    (w : Denote (bmrType (φ.rename r))) :
    bmrRealizes ρ (φ.rename r) w ↔
      bmrRealizes (ρ.pullback r) φ (castDenote (bmrType_rename r φ) w) :=
  bmrRealizes_rename_heq r ρ φ (heq_castDenote _ w).symm

/-- `bmrRealizes` commutes with single-variable weakening up to type transport. -/
theorem bmrRealizes_weaken {Γ : TyCtx} {τ : SimpleType} (x : Denote τ) (ρ : TyEnv Γ)
    (φ : BFIForm Γ) (w : Denote (bmrType (φ.weaken (τ := τ)))) :
    bmrRealizes (.cons x ρ) (φ.weaken (τ := τ)) w ↔
      bmrRealizes ρ φ (castDenote (bmrType_weaken (τ := τ) φ) w) := by
  simpa only [BFIForm.weaken, pullback_wk] using
    bmrRealizes_rename (TyRen.wk (Γ := Γ) (τ := τ)) (.cons x ρ) φ w

/-- `bmrRealizes` commutes with simultaneous substitution along heterogeneously equal realizers. -/
theorem bmrRealizes_subst_heq {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) :
    ∀ (φ : BFIForm Γ)
      {w₁ : Denote (bmrType (φ.subst θ))} {w₂ : Denote (bmrType φ)},
      HEq w₁ w₂ → (bmrRealizes ρ (φ.subst θ) w₁ ↔ bmrRealizes (evalSubst θ ρ) φ w₂)
  | .eq _ _, _, _, _ => by simp only [BFIForm.subst, bmrRealizes, evalPVOmega_subst]
  | .maj _ _ _, _, _, _ => by simp only [BFIForm.subst, bmrRealizes, evalPVOmega_subst]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, _, _, hw =>
      and_congr
        (bmrRealizes_subst_heq θ ρ φ (heq_prod_fst (bmrType_subst θ φ) (bmrType_subst θ ψ) hw))
        (bmrRealizes_subst_heq θ ρ ψ (heq_prod_snd (bmrType_subst θ φ) (bmrType_subst θ ψ) hw))
  | .or φ ψ, _, _, hw =>
      or_congr
        (bmrRealizes_subst_heq θ ρ φ (heq_prod_fst (bmrType_subst θ φ) (bmrType_subst θ ψ) hw))
        (bmrRealizes_subst_heq θ ρ ψ (heq_prod_snd (bmrType_subst θ φ) (bmrType_subst θ ψ) hw))
  | .impl φ ψ, _, _, hf =>
      let h1 := bmrType_subst θ φ
      let h2 := bmrType_subst θ ψ
      forall_denote_heq h1 fun _ _ ha =>
        imp_congr (strongMaj_heq_iff h1 ha ha)
          (imp_congr (bmrRealizes_subst_heq θ ρ φ ha)
            (bmrRealizes_subst_heq θ ρ ψ (heq_arrow_app h1 h2 hf ha)))
  | .bex _ _ φ, _, _, hw =>
      exists_congr fun x => by
        simp only [evalPVOmega_subst]
        exact and_congr Iff.rfl
          (by simpa only [evalSubst_lift] using bmrRealizes_subst_heq (TySubst.lift θ) (.cons x ρ) φ hw)
  | .ball _ _ φ, _, _, hw =>
      forall_congr' fun x => by
        simp only [evalPVOmega_subst]
        exact imp_congr Iff.rfl
          (by simpa only [evalSubst_lift] using bmrRealizes_subst_heq (TySubst.lift θ) (.cons x ρ) φ hw)
  | .ex σ φ, w₁, w₂, hw => by
      have h1 := bmrType_subst (TySubst.lift θ) φ
      have hx : w₁.1 = w₂.1 := eq_of_heq (heq_prod_fst rfl h1 hw)
      have hw2 := heq_prod_snd rfl h1 hw
      simp only [BFIForm.subst, bmrRealizes, hx]
      exact exists_congr fun x => and_congr Iff.rfl
        (by simpa only [evalSubst_lift] using bmrRealizes_subst_heq (TySubst.lift θ) (.cons x ρ) φ hw2)
  | .all σ φ, _, _, hf =>
      let h1 := bmrType_subst (TySubst.lift θ) φ
      forall_congr' fun x' => forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl (by
        simpa only [evalSubst_lift] using
          bmrRealizes_subst_heq (TySubst.lift θ) (.cons x ρ) φ
            (heq_arrow_app rfl h1 hf (HEq.rfl (a := x')))))

/-- `bmrRealizes` commutes with simultaneous substitution up to type transport. -/
theorem bmrRealizes_subst {Γ Δ : TyCtx} (θ : TySubst Γ Δ) (ρ : TyEnv Δ) (φ : BFIForm Γ)
    (w : Denote (bmrType (φ.subst θ))) :
    bmrRealizes ρ (φ.subst θ) w ↔
      bmrRealizes (evalSubst θ ρ) φ (castDenote (bmrType_subst θ φ) w) :=
  bmrRealizes_subst_heq θ ρ φ (heq_castDenote _ w).symm

/-- `bmrType` is invariant under single-variable substitution `substOne`. -/
theorem bmrType_substOne {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ)
    (φ : BFIForm (σ :: Γ)) : bmrType (φ.substOne t) = bmrType φ :=
  bmrType_subst (TySubst.one t) φ

/-- `bmrRealizes` commutes with single-variable substitution `substOne` up to type transport. -/
theorem bmrRealizes_substOne {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) (ρ : TyEnv Γ)
    (φ : BFIForm (σ :: Γ)) (w : Denote (bmrType (φ.substOne t))) :
    bmrRealizes ρ (φ.substOne t) w ↔
      bmrRealizes (.cons (evalPVOmega ρ t) ρ) φ (castDenote (bmrType_substOne t φ) w) := by
  simpa only [BFIForm.substOne, evalSubst_one] using bmrRealizes_subst (TySubst.one t) ρ φ w

/-- Intuitionistic higher-type calculus `BMRProof Γ Δ φ` for Ferreira–Oliva ('12) Bounded
Modified Realizability (`BMR`): supports intuitionistic logic, bounded quantifiers, `PV^ω`
conversions, `BFIArithAx`, bounded collection (`bCollection`), bounded choice (`acBoundedNat`,
`acBoundedHigher`), and bounded `PIND` (`pindBounded`), all realized constructively without
`Classical.choice`. -/
inductive BMRProof : (Γ : TyCtx) → List (BFIForm Γ) → BFIForm Γ → Type
  | hyp {Γ Δ φ} (h : MemIdx φ Δ) : BMRProof Γ Δ φ
  | botE {Γ Δ φ} (d : BMRProof Γ Δ .bot) : BMRProof Γ Δ φ
  | andI {Γ Δ φ ψ} (d₁ : BMRProof Γ Δ φ) (d₂ : BMRProof Γ Δ ψ) : BMRProof Γ Δ (.and φ ψ)
  | andEL {Γ Δ φ ψ} (d : BMRProof Γ Δ (.and φ ψ)) : BMRProof Γ Δ φ
  | andER {Γ Δ φ ψ} (d : BMRProof Γ Δ (.and φ ψ)) : BMRProof Γ Δ ψ
  | orIL {Γ Δ φ ψ} (d : BMRProof Γ Δ φ) : BMRProof Γ Δ (.or φ ψ)
  | orIR {Γ Δ φ ψ} (d : BMRProof Γ Δ ψ) : BMRProof Γ Δ (.or φ ψ)
  | orE {Γ Δ φ ψ χ} (d : BMRProof Γ Δ (.or φ ψ))
      (d₁ : BMRProof Γ (φ :: Δ) χ) (d₂ : BMRProof Γ (ψ :: Δ) χ) : BMRProof Γ Δ χ
  | impI {Γ Δ φ ψ} (d : BMRProof Γ (φ :: Δ) ψ) : BMRProof Γ Δ (.impl φ ψ)
  | impE {Γ Δ φ ψ} (d₁ : BMRProof Γ Δ (.impl φ ψ)) (d₂ : BMRProof Γ Δ φ) : BMRProof Γ Δ ψ
  | allI {Γ Δ σ φ} (d : BMRProof (σ :: Γ) (Δ.map BFIForm.weaken) φ) : BMRProof Γ Δ (.all σ φ)
  | allE {Γ Δ σ φ} (d : BMRProof Γ Δ (.all σ φ)) (t : PVOmegaTerm Γ σ) :
      BMRProof Γ Δ (φ.substOne t)
  | exI {Γ Δ σ φ} (t : PVOmegaTerm Γ σ) (d : BMRProof Γ Δ (φ.substOne t)) :
      BMRProof Γ Δ (.ex σ φ)
  | exE {Γ Δ σ φ χ} (d₁ : BMRProof Γ Δ (.ex σ φ))
      (d₂ : BMRProof (σ :: Γ) (φ :: Δ.map BFIForm.weaken) χ.weaken) : BMRProof Γ Δ χ
  | ballI {Γ Δ σ bd φ}
      (d : BMRProof (σ :: Γ) (.maj σ (.var .vz) bd.weaken :: Δ.map BFIForm.weaken) φ) :
      BMRProof Γ Δ (.ball σ bd φ)
  | ballE {Γ Δ σ bd φ} (d : BMRProof Γ Δ (.ball σ bd φ)) (t : PVOmegaTerm Γ σ)
      (hmaj : BMRProof Γ Δ (.maj σ t bd)) : BMRProof Γ Δ (φ.substOne t)
  | bexI {Γ Δ σ bd φ} (t : PVOmegaTerm Γ σ)
      (hmaj : BMRProof Γ Δ (.maj σ t bd)) (d : BMRProof Γ Δ (φ.substOne t)) :
      BMRProof Γ Δ (.bex σ bd φ)
  | bexE {Γ Δ σ bd φ χ} (d₁ : BMRProof Γ Δ (.bex σ bd φ))
      (d₂ : BMRProof (σ :: Γ)
        (.maj σ (.var .vz) bd.weaken :: φ :: Δ.map BFIForm.weaken) χ.weaken) :
      BMRProof Γ Δ χ
  | eqConv {Γ Δ} {s t : PVOmegaTerm Γ .nat} (h : PVOmegaConv s t) : BMRProof Γ Δ (.eq s t)
  | arithAx {Γ Δ φ} (ax : BFIArithAx φ) : BMRProof Γ Δ φ
  | bCollection {Γ Δ} (σ τ : SimpleType) (bd : PVOmegaTerm Γ σ)
      (φ : BFIForm (τ :: σ :: Γ)) :
      BMRProof Γ Δ
        (.impl (.ball σ bd (.ex τ φ))
               (.ex τ (.ball σ bd.weaken
                 (.bex τ (.var (.vs .vz))
                   (φ.rename (TyRen.lift (TyRen.lift TyRen.wk)))))))
  | acBoundedNat {Γ Δ} (τ : SimpleType) (φ : BFIForm (τ :: .nat :: Γ)) :
      BMRProof Γ Δ
        (.impl (.all .nat (.ex τ φ))
               (.ex (.arrow .nat τ) (.all .nat
                 (.bex τ (.app (.var (.vs .vz)) (.var .vz))
                   (φ.subst (acBoundedSubst Γ .nat τ))))))
  | pindBounded {Γ Δ} (φ : BFIForm (.nat :: Γ)) (hb : IsBounded φ = true)
      (hbase : BMRProof Γ Δ (φ.substOne zeroT))
      (hstep : BMRProof (.nat :: Γ) (φ.subst (substHalf Γ) :: Δ.map BFIForm.weaken) φ) :
      BMRProof Γ Δ (.all .nat φ)

/-- Typing context of `BMR` hypothesis realizer variables followed by object variables. -/
abbrev bmrCtx {Γ : TyCtx} (Δ : List (BFIForm Γ)) : TyCtx :=
  Δ.map bmrType ++ Γ

/-- Hypothesis-context satisfaction for `BMR`. -/
def BMRCtx {Γ : TyCtx} (ρ : TyEnv Γ) (Δ : List (BFIForm Γ)) (ws : TyEnv (Δ.map bmrType)) : Prop :=
  ∀ {ψ : BFIForm Γ} (h : MemIdx ψ Δ), bmrRealizes ρ ψ (lookupMapped bmrType ws h)

/-- Packaged self-majorizing `PV^ω` `BMR` realizer together with its constructive soundness proof. -/
structure SoundBMR (Γ : TyCtx) (Δ : List (BFIForm Γ)) (φ : BFIForm Γ) where
  term : PVOmegaTerm (bmrCtx Δ) (bmrType φ)
  mono : IsMonotoneTerm term
  sound : ∀ (ρ ρStar : TyEnv Γ) (ws : TyEnv (Δ.map bmrType)),
    EnvStrongMaj ρ ρStar → EnvStrongMaj ws ws → BMRCtx ρ Δ ws →
    bmrRealizes ρ φ (evalPVOmega (ws.append ρStar) term)

private theorem castEnv_cons_bmr {α₁ α₂ : SimpleType} {L₁ L₂ : TyCtx}
    (hα : α₁ = α₂) (hL : L₁ = L₂) (w : Denote α₂) (ws : TyEnv L₂) :
    castEnv (congrArg₂ List.cons hα hL).symm (.cons w ws) =
      .cons (castDenote hα.symm w) (castEnv hL.symm ws) := by
  cases hα; cases hL; rfl

private theorem bmrCtx_weaken_cast {Γ : TyCtx} {σ : SimpleType} {Δ : List (BFIForm Γ)}
    (ρ : TyEnv Γ) (x : Denote σ) (ws : TyEnv (Δ.map bmrType)) (hΔ : BMRCtx ρ Δ ws) :
    BMRCtx (.cons x ρ) (Δ.map BFIForm.weaken) (castEnv (bmrTypes_map_weaken Δ).symm ws) := by
  intro ψ hm
  induction Δ with
  | nil => cases hm
  | cons φ Δ' ih =>
      have hhd := bmrType_weaken (τ := σ) φ
      have htl := bmrTypes_map_weaken (τ := σ) Δ'
      cases ws with
      | cons w ws' =>
          have hcast := castEnv_cons_bmr hhd htl w ws'
          rw [show (bmrTypes_map_weaken (τ := σ) (φ :: Δ')).symm =
            (congrArg₂ List.cons hhd htl).symm from rfl, hcast]
          cases hm with
          | here =>
              rw [bmrRealizes_weaken]
              simpa only [lookupMapped, castDenote_symm_cancel] using hΔ .here
          | there hm' =>
              exact ih ws' (fun h => hΔ (.there h)) hm'

/-- **Constructive `BMR` Extraction and Soundness (`extractSoundBMR`, `[propext, Quot.sound]`):**
Every `BMRProof Γ Δ φ` constructively extracts a self-majorizing `PV^ω` realizer `term`
satisfying `bmrRealizes` across all `EnvStrongMaj`-related environments, using `maxTerm` for
disjunction elimination (`orE`) with zero `Classical.choice`. -/
def extractSoundBMR : ∀ {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ},
    BMRProof Γ Δ φ → SoundBMR Γ Δ φ
  | _, _, _, .hyp h =>
      { term := .var (memIdxToTyVar bmrType h)
        mono := isMonotoneTerm_var _
        sound := fun ρ ρStar ws _ _ hΔ => by
          rw [evalPVOmega, lookup_append_memIdx]; exact hΔ h }
  | _, _, φ, .botE d =>
      let s := extractSoundBMR d
      { term := defaultTerm (bmrType φ)
        mono := isMonotoneTerm_defaultTerm _
        sound := fun ρ ρStar ws hρ hws hΔ => False.elim (s.sound ρ ρStar ws hρ hws hΔ) }
  | _, _, _, .andI d₁ d₂ =>
      let s₁ := extractSoundBMR d₁; let s₂ := extractSoundBMR d₂
      { term := .pair s₁.term s₂.term
        mono := isMonotoneTerm_pair s₁.mono s₂.mono
        sound := fun ρ ρStar ws hρ hws hΔ =>
          ⟨s₁.sound ρ ρStar ws hρ hws hΔ, s₂.sound ρ ρStar ws hρ hws hΔ⟩ }
  | _, _, _, .andEL d =>
      let s := extractSoundBMR d
      { term := .fst s.term
        mono := isMonotoneTerm_fst s.mono
        sound := fun ρ ρStar ws hρ hws hΔ => (s.sound ρ ρStar ws hρ hws hΔ).1 }
  | _, _, _, .andER d =>
      let s := extractSoundBMR d
      { term := .snd s.term
        mono := isMonotoneTerm_snd s.mono
        sound := fun ρ ρStar ws hρ hws hΔ => (s.sound ρ ρStar ws hρ hws hΔ).2 }
  | _, _, _, .orIL d =>
      let s := extractSoundBMR d
      { term := .pair s.term (defaultTerm _)
        mono := isMonotoneTerm_pair s.mono (isMonotoneTerm_defaultTerm _)
        sound := fun ρ ρStar ws hρ hws hΔ => Or.inl (s.sound ρ ρStar ws hρ hws hΔ) }
  | _, _, _, .orIR d =>
      let s := extractSoundBMR d
      { term := .pair (defaultTerm _) s.term
        mono := isMonotoneTerm_pair (isMonotoneTerm_defaultTerm _) s.mono
        sound := fun ρ ρStar ws hρ hws hΔ => Or.inr (s.sound ρ ρStar ws hρ hws hΔ) }
  | _, _, χ, .orE d d₁ d₂ =>
      let s := extractSoundBMR d
      let s₁ := extractSoundBMR d₁
      let s₂ := extractSoundBMR d₂
      let p₁ := s₁.term.substOne (.fst s.term)
      let p₂ := s₂.term.substOne (.snd s.term)
      have hp1m : IsMonotoneTerm p₁ := isMonotoneTerm_substOne s₁.mono (isMonotoneTerm_fst s.mono)
      have hp2m : IsMonotoneTerm p₂ := isMonotoneTerm_substOne s₂.mono (isMonotoneTerm_snd s.mono)
      { term := maxTerm (bmrType χ) p₁ p₂
        mono := isMonotoneTerm_maxTerm hp1m hp2m
        sound := fun ρ ρStar ws hρ hws hΔ => by
          have hE := envStrongMaj_append hws (envStrongMaj_right_refl hρ)
          have hsm := s.mono hE
          simp only [evalPVOmega_maxTerm]
          rcases s.sound ρ ρStar ws hρ hws hΔ with hL | hR
          · have h1 := s₁.sound ρ ρStar (.cons (evalPVOmega (ws.append ρStar) s.term).1 ws) hρ
              (.cons hsm.1 hws) (fun hm => by cases hm with | here => exact hL | there h => exact hΔ h)
            exact bmrRealizes_mono ρ χ (strongMaj_le_maxVal_left (hp1m hE) (hp2m hE))
              (by simpa only [p₁, evalPVOmega_substOne, evalPVOmega, TyEnv.append] using h1)
          · have h2 := s₂.sound ρ ρStar (.cons (evalPVOmega (ws.append ρStar) s.term).2 ws) hρ
              (.cons hsm.2 hws) (fun hm => by cases hm with | here => exact hR | there h => exact hΔ h)
            exact bmrRealizes_mono ρ χ (strongMaj_le_maxVal_right (hp1m hE) (hp2m hE))
              (by simpa only [p₂, evalPVOmega_substOne, evalPVOmega, TyEnv.append] using h2) }
  | _, _, _, .impI d =>
      let s := extractSoundBMR d
      { term := .lam s.term
        mono := isMonotoneTerm_lam s.mono
        sound := fun ρ ρStar ws hρ hws hΔ a ham ha =>
          s.sound ρ ρStar (.cons a ws) hρ (.cons ham hws)
            (fun hm => by cases hm with | here => exact ha | there h => exact hΔ h) }
  | _, _, _, .impE d₁ d₂ =>
      let s₁ := extractSoundBMR d₁; let s₂ := extractSoundBMR d₂
      { term := .app s₁.term s₂.term
        mono := isMonotoneTerm_app s₁.mono s₂.mono
        sound := fun ρ ρStar ws hρ hws hΔ =>
          s₁.sound ρ ρStar ws hρ hws hΔ _
            (s₂.mono (envStrongMaj_append hws (envStrongMaj_right_refl hρ)))
            (s₂.sound ρ ρStar ws hρ hws hΔ) }
  | Γ, Δ, _, .allI (σ := σ) (φ := φ) d =>
      let s := extractSoundBMR d
      let hwk := bmrTypes_map_weaken (τ := σ) Δ
      let hctx : bmrCtx (Δ.map BFIForm.weaken) = Δ.map bmrType ++ σ :: Γ :=
        congrArg (· ++ σ :: Γ) hwk
      let pBody : PVOmegaTerm (σ :: bmrCtx Δ) (bmrType φ) :=
        (s.term.castCtx hctx).rename (swapToFront (Δ.map bmrType) σ Γ)
      { term := .lam pBody
        mono := isMonotoneTerm_lam (isMonotoneTerm_rename _ (isMonotoneTerm_castCtx _ s.mono))
        sound := fun ρ ρStar ws hρ hws hΔ x' x _ hxx' => by
          have heq : evalPVOmega (.cons x' (ws.append ρStar)) pBody =
              evalPVOmega ((castEnv hwk.symm ws).append (.cons x' ρStar)) s.term := by
            simp only [pBody, evalPVOmega_swapToFront]
            exact evalPVOmega_castCtx_prefix hwk hctx ws (.cons x' ρStar) s.term
          change bmrRealizes (.cons x ρ) φ (evalPVOmega (.cons x' (ws.append ρStar)) pBody)
          rw [heq]
          exact s.sound (.cons x ρ) (.cons x' ρStar) (castEnv hwk.symm ws)
            (.cons hxx' hρ) (envStrongMaj_castEnv _ hws) (bmrCtx_weaken_cast ρ x ws hΔ) }
  | Γ, Δ, _, .allE (σ := σ) (φ := φ) d t =>
      let s := extractSoundBMR d
      let tW : PVOmegaTerm (bmrCtx Δ) σ := (majorizeTerm t).rename (dropPrefixRen (Δ.map bmrType) Γ)
      have hty := bmrType_substOne t φ
      { term := (PVOmegaTerm.app s.term tW).castTy hty.symm
        mono := isMonotoneTerm_castTy _ (isMonotoneTerm_app s.mono
          (isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm t)))
        sound := fun ρ ρStar ws hρ hws hΔ => by
          have htMaj := pvOmega_strong_majorizability t hρ
          have htStar := strongMaj_right_refl htMaj.1
          have htW_eq : evalPVOmega (ws.append ρStar) tW = evalPVOmega ρStar (majorizeTerm t) :=
            evalPVOmega_dropPrefix ws ρStar (majorizeTerm t)
          have hinst := s.sound ρ ρStar ws hρ hws hΔ (evalPVOmega ρStar (majorizeTerm t))
            (evalPVOmega ρ t) htStar htMaj.1
          refine (bmrRealizes_substOne t ρ φ _).mpr ?_
          rw [evalPVOmega_castTy_eq, castDenote_symm_cancel]
          simpa only [evalPVOmega, htW_eq] using hinst }
  | Γ, Δ, _, .exI (σ := σ) (φ := φ) t d =>
      let s := extractSoundBMR d
      let tW : PVOmegaTerm (bmrCtx Δ) σ := (majorizeTerm t).rename (dropPrefixRen (Δ.map bmrType) Γ)
      have hty := bmrType_substOne t φ
      { term := .pair tW (s.term.castTy hty)
        mono := isMonotoneTerm_pair (isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm t))
          (isMonotoneTerm_castTy _ s.mono)
        sound := fun ρ ρStar ws hρ hws hΔ => by
          have htMaj := pvOmega_strong_majorizability t hρ
          have htW_eq : evalPVOmega (ws.append ρStar) tW = evalPVOmega ρStar (majorizeTerm t) :=
            evalPVOmega_dropPrefix ws ρStar (majorizeTerm t)
          have hsub := (bmrRealizes_substOne t ρ φ _).mp (s.sound ρ ρStar ws hρ hws hΔ)
          refine ⟨evalPVOmega ρ t, ?_, ?_⟩
          · simpa only [evalPVOmega, htW_eq] using htMaj.1
          · simpa only [evalPVOmega, evalPVOmega_castTy_eq] using hsub }
  | Γ, Δ, χ, .exE (σ := σ) (φ := φ) d₁ d₂ =>
      let s₁ := extractSoundBMR d₁; let s₂ := extractSoundBMR d₂
      let hwk := bmrTypes_map_weaken (τ := σ) Δ
      let hpw := bmrType_weaken (τ := σ) χ
      let hctx : bmrCtx (φ :: Δ.map BFIForm.weaken) = bmrType φ :: (Δ.map bmrType ++ σ :: Γ) :=
        congrArg (bmrType φ :: ·) (congrArg (· ++ σ :: Γ) hwk)
      let pMoved : PVOmegaTerm (σ :: bmrType φ :: bmrCtx Δ) (bmrType χ) :=
        ((s₂.term.castCtx hctx).castTy hpw).rename
          (swapToFront (bmrType φ :: Δ.map bmrType) σ Γ)
      { term := pMoved.subst (TySubst.two (.fst s₁.term) (.snd s₁.term))
        mono := isMonotoneTerm_subst (fun v => by
          cases v with
          | vz => exact isMonotoneTerm_fst s₁.mono
          | vs v => cases v with
            | vz => exact isMonotoneTerm_snd s₁.mono
            | vs u => exact isMonotoneTerm_var u)
          (isMonotoneTerm_rename _ (isMonotoneTerm_castTy _ (isMonotoneTerm_castCtx _ s₂.mono)))
        sound := fun ρ ρStar ws hρ hws hΔ => by
          have hs1m := s₁.mono (envStrongMaj_append hws (envStrongMaj_right_refl hρ))
          let xStar := (evalPVOmega (ws.append ρStar) s₁.term).1
          let wφStar : Denote (bmrType φ) := (evalPVOmega (ws.append ρStar) s₁.term).2
          rcases s₁.sound ρ ρStar ws hρ hws hΔ with ⟨x, hxx, hφ⟩
          have h₂ := s₂.sound (.cons x ρ) (.cons xStar ρStar)
            (.cons wφStar (castEnv hwk.symm ws))
            (.cons hxx hρ) (.cons hs1m.2 (envStrongMaj_castEnv _ hws))
            (fun hm => by cases hm with
              | here => exact hφ
              | there hm' => exact bmrCtx_weaken_cast ρ x ws hΔ hm')
          have h₂' := (bmrRealizes_weaken x ρ χ _).mp h₂
          have heq : evalPVOmega (ws.append ρStar) (pMoved.subst (TySubst.two (.fst s₁.term) (.snd s₁.term))) =
              castDenote hpw (evalPVOmega ((TyEnv.cons wφStar (castEnv hwk.symm ws)).append (.cons xStar ρStar))
                s₂.term) := by
            simp only [pMoved, evalPVOmega_subst, evalSubst_two, evalPVOmega]
            have hsw := evalPVOmega_swapToFront (L := bmrType φ :: Δ.map bmrType)
              (.cons wφStar ws) xStar ρStar ((s₂.term.castCtx hctx).castTy hpw)
            exact hsw.trans <| (evalPVOmega_castTy_eq hpw _ _).trans <|
              congrArg (castDenote hpw)
                (evalPVOmega_castCtx_cons_prefix hwk hctx wφStar ws (.cons xStar ρStar) s₂.term)
          rw [heq]; exact h₂' }
  | Γ, Δ, _, .ballI (σ := σ) (bd := bd) (φ := φ) d =>
      let s := extractSoundBMR d
      let hwk := bmrTypes_map_weaken (τ := σ) Δ
      let hctx : bmrCtx (.maj σ (.var .vz) bd.weaken :: Δ.map BFIForm.weaken) =
          .unit :: (Δ.map bmrType ++ σ :: Γ) :=
        congrArg (SimpleType.unit :: ·) (congrArg (· ++ σ :: Γ) hwk)
      let bdW : PVOmegaTerm (bmrCtx Δ) σ := (majorizeTerm bd).rename (dropPrefixRen (Δ.map bmrType) Γ)
      let pMoved : PVOmegaTerm (σ :: .unit :: bmrCtx Δ) (bmrType φ) :=
        (s.term.castCtx hctx).rename (swapToFront (.unit :: Δ.map bmrType) σ Γ)
      { term := pMoved.subst (TySubst.two bdW .tt)
        mono := isMonotoneTerm_subst (fun v => by
          cases v with
          | vz => exact isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm bd)
          | vs v => cases v with
            | vz => exact isMonotoneTerm_tt
            | vs u => exact isMonotoneTerm_var u)
          (isMonotoneTerm_rename _ (isMonotoneTerm_castCtx _ s.mono))
        sound := fun ρ ρStar ws hρ hws hΔ x hxb => by
          have hbdMaj := pvOmega_strong_majorizability bd hρ
          have hbdW_eq : evalPVOmega (ws.append ρStar) bdW = evalPVOmega ρStar (majorizeTerm bd) :=
            evalPVOmega_dropPrefix ws ρStar (majorizeTerm bd)
          have heq : evalPVOmega (ws.append ρStar) (pMoved.subst (TySubst.two bdW .tt)) =
              evalPVOmega ((TyEnv.cons PUnit.unit (castEnv hwk.symm ws)).append
                (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)) s.term := by
            simp only [pMoved, evalPVOmega_subst, evalSubst_two, evalPVOmega, hbdW_eq]
            have hsw := evalPVOmega_swapToFront (L := .unit :: Δ.map bmrType)
              (.cons PUnit.unit ws) (evalPVOmega ρStar (majorizeTerm bd)) ρStar (s.term.castCtx hctx)
            exact hsw.trans (evalPVOmega_castCtx_cons_prefix hwk hctx PUnit.unit ws (.cons _ ρStar) s.term)
          rw [heq]
          exact s.sound (.cons x ρ) (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)
            (.cons PUnit.unit (castEnv hwk.symm ws)) (.cons (strongMaj_trans hxb hbdMaj.1) hρ)
            (.cons trivial (envStrongMaj_castEnv _ hws))
            (fun hm => by cases hm with
              | here => simp only [bmrRealizes, evalPVOmega, evalPVOmega_weaken, TyEnv.lookup]; exact hxb
              | there hm' => exact bmrCtx_weaken_cast ρ x ws hΔ hm') }
  | _, _, _, .ballE (φ := φ) d t hmaj =>
      let s := extractSoundBMR d; let sm := extractSoundBMR hmaj
      have hty := bmrType_substOne t φ
      { term := s.term.castTy hty.symm
        mono := isMonotoneTerm_castTy _ s.mono
        sound := fun ρ ρStar ws hρ hws hΔ => by
          refine (bmrRealizes_substOne t ρ φ _).mpr ?_
          rw [evalPVOmega_castTy_eq, castDenote_symm_cancel]
          exact s.sound ρ ρStar ws hρ hws hΔ (evalPVOmega ρ t) (sm.sound ρ ρStar ws hρ hws hΔ) }
  | _, _, _, .bexI (φ := φ) t hmaj d =>
      let sm := extractSoundBMR hmaj; let s := extractSoundBMR d
      have hty := bmrType_substOne t φ
      { term := s.term.castTy hty
        mono := isMonotoneTerm_castTy _ s.mono
        sound := fun ρ ρStar ws hρ hws hΔ => by
          have hd := (bmrRealizes_substOne t ρ φ _).mp (s.sound ρ ρStar ws hρ hws hΔ)
          exact ⟨evalPVOmega ρ t, sm.sound ρ ρStar ws hρ hws hΔ,
            by simpa only [evalPVOmega_castTy_eq] using hd⟩ }
  | Γ, Δ, χ, .bexE (σ := σ) (bd := bd) (φ := φ) d₁ d₂ =>
      let s₁ := extractSoundBMR d₁; let s₂ := extractSoundBMR d₂
      let hwk := bmrTypes_map_weaken (τ := σ) Δ
      let hpw := bmrType_weaken (τ := σ) χ
      let hctx : bmrCtx (.maj σ (.var .vz) bd.weaken :: φ :: Δ.map BFIForm.weaken) =
          .unit :: bmrType φ :: (Δ.map bmrType ++ σ :: Γ) :=
        congrArg (SimpleType.unit :: bmrType φ :: ·) (congrArg (· ++ σ :: Γ) hwk)
      let bdW : PVOmegaTerm (bmrCtx Δ) σ := (majorizeTerm bd).rename (dropPrefixRen (Δ.map bmrType) Γ)
      have hbdWm : IsMonotoneTerm bdW := isMonotoneTerm_rename _ (isMonotoneTerm_majorizeTerm bd)
      let pMoved : PVOmegaTerm (σ :: .unit :: bmrType φ :: bmrCtx Δ) (bmrType χ) :=
        ((s₂.term.castCtx hctx).castTy hpw).rename
          (swapToFront (.unit :: bmrType φ :: Δ.map bmrType) σ Γ)
      let pSub : TySubst (σ :: .unit :: bmrType φ :: bmrCtx Δ) (bmrCtx Δ) :=
        substThree bdW .tt s₁.term
      { term := pMoved.subst pSub
        mono := isMonotoneTerm_subst (isMonotoneTerm_substThree hbdWm isMonotoneTerm_tt s₁.mono)
          (isMonotoneTerm_rename _ (isMonotoneTerm_castTy _ (isMonotoneTerm_castCtx _ s₂.mono)))
        sound := fun ρ ρStar ws hρ hws hΔ => by
          have hs1m := s₁.mono (envStrongMaj_append hws (envStrongMaj_right_refl hρ))
          have hbdMaj := pvOmega_strong_majorizability bd hρ
          have hbdW_eq : evalPVOmega (ws.append ρStar) bdW = evalPVOmega ρStar (majorizeTerm bd) :=
            evalPVOmega_dropPrefix ws ρStar (majorizeTerm bd)
          let wφStar : Denote (bmrType φ) := evalPVOmega (ws.append ρStar) s₁.term
          rcases s₁.sound ρ ρStar ws hρ hws hΔ with ⟨x, hxb, hφ⟩
          have h₂ := s₂.sound (.cons x ρ) (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)
            (.cons PUnit.unit (.cons wφStar (castEnv hwk.symm ws)))
            (.cons (strongMaj_trans hxb hbdMaj.1) hρ)
            (.cons trivial (.cons hs1m (envStrongMaj_castEnv _ hws)))
            (fun hm => by cases hm with
              | here => simp only [bmrRealizes, evalPVOmega, evalPVOmega_weaken, TyEnv.lookup]; exact hxb
              | there hm1 => cases hm1 with
                | here => exact hφ
                | there hm' => exact bmrCtx_weaken_cast ρ x ws hΔ hm')
          have h₂' := (bmrRealizes_weaken x ρ χ _).mp h₂
          have heq : evalPVOmega (ws.append ρStar) (pMoved.subst pSub) =
              castDenote hpw (evalPVOmega ((TyEnv.cons PUnit.unit
                (.cons wφStar (castEnv hwk.symm ws))).append
                (.cons (evalPVOmega ρStar (majorizeTerm bd)) ρStar)) s₂.term) := by
            simp only [pMoved, pSub, evalPVOmega_subst, evalSubst_substThree, evalPVOmega, hbdW_eq]
            have hsw := evalPVOmega_swapToFront (L := .unit :: bmrType φ :: Δ.map bmrType)
              (.cons PUnit.unit (.cons wφStar ws))
              (evalPVOmega ρStar (majorizeTerm bd)) ρStar ((s₂.term.castCtx hctx).castTy hpw)
            exact hsw.trans <| (evalPVOmega_castTy_eq hpw _ _).trans <|
              congrArg (castDenote hpw)
                (evalPVOmega_castCtx_cons2_prefix rfl rfl hwk hctx PUnit.unit wφStar ws (.cons _ ρStar) s₂.term)
          rw [heq]; exact h₂' }
  | _, _, _, .eqConv h =>
      { term := .tt
        mono := isMonotoneTerm_tt
        sound := fun ρ _ _ _ _ _ => evalPVOmega_conv h ρ }
  | _, _, _, .arithAx ax =>
      { term := defaultTerm _
        mono := isMonotoneTerm_defaultTerm _
        sound := fun ρ _ _ _ _ _ =>
          (bmrRealizes_iff_bfiSat_of_bounded ρ (isBounded_bfiArithAx ax) _).mpr (bfiSat_arithAx ax ρ) }
  | Γ, _, _, .bCollection σ τ bd φ =>
      have hty := bmrType_rename (TyRen.lift (TyRen.lift (TyRen.wk (Γ := Γ) (τ := τ)))) φ
      { term := .lam ((PVOmegaTerm.var .vz).castTy (congrArg (SimpleType.prod τ) hty.symm))
        mono := isMonotoneTerm_lam (isMonotoneTerm_castTy _ (isMonotoneTerm_var .vz))
        sound := fun ρ ρStar ws _ _ _ w hwm hw => by
          have hp : evalPVOmega (ws.append ρStar)
              (.lam ((PVOmegaTerm.var .vz).castTy (congrArg (SimpleType.prod τ) hty.symm))) w =
              (w.1, castDenote hty.symm w.2) := by
            simp only [evalPVOmega, evalPVOmega_castTy_eq, TyEnv.lookup]
            exact castDenote_prod_snd hty.symm w
          rw [hp]
          refine ⟨w.1, hwm.1, fun x hx => ?_⟩
          rcases hw x (by simpa only [evalPVOmega_weaken] using hx) with ⟨y, hy, hmat⟩
          refine ⟨y, hy, (bmrRealizes_rename _ (.cons y (.cons x (.cons w.1 ρ))) φ _).mpr ?_⟩
          rw [pullback_lift, pullback_lift, pullback_wk, castDenote_symm_cancel]
          exact hmat }
  | Γ, _, _, .acBoundedNat τ φ =>
      have hty := bmrType_subst (acBoundedSubst Γ .nat τ) φ
      { term := .lam (.pair
          (.lam (.fst (.app (.var (.vs .vz)) (.var .vz))))
          (.lam ((PVOmegaTerm.snd (.app (.var (.vs .vz)) (.var .vz))).castTy hty.symm)))
        mono := isMonotoneTerm_lam (isMonotoneTerm_pair
          (isMonotoneTerm_lam (isMonotoneTerm_fst (isMonotoneTerm_app
            (isMonotoneTerm_var (.vs .vz)) (isMonotoneTerm_var .vz))))
          (isMonotoneTerm_lam (isMonotoneTerm_castTy _ (isMonotoneTerm_snd (isMonotoneTerm_app
            (isMonotoneTerm_var (.vs .vz)) (isMonotoneTerm_var .vz))))))
        sound := fun ρ ρStar ws _ _ _ F hFm hF => by
          refine ⟨fun x => (F x).1, fun a b hab => ⟨(hFm a b hab).1.1, (hFm a b hab).2.1⟩, ?_⟩
          intro x' x _ hxx'
          rcases hF x x (Nat.le_refl x) (Nat.le_refl x) with ⟨y, hy, hmat⟩
          refine ⟨y, hy, (bmrRealizes_subst (acBoundedSubst Γ .nat τ)
            (.cons y (.cons x (.cons (fun n => (F n).1) ρ))) φ _).mpr ?_⟩
          have hsub : evalSubst (acBoundedSubst Γ .nat τ)
              (.cons y (.cons x (.cons (fun n => (F n).1) ρ))) = .cons y (.cons x ρ) :=
            TyEnv.ext fun v => by
              cases v with
              | vz => rfl
              | vs v => cases v with | vz => rfl | vs _ => rw [lookup_evalSubst]; rfl
          rw [hsub]
          simp only [evalPVOmega, evalPVOmega_castTy_eq, TyEnv.lookup, castDenote_symm_cancel]
          exact bmrRealizes_mono (.cons y (.cons x ρ)) φ (hFm x x' hxx').1.2 hmat }
  | Γ, Δ, _, .pindBounded φ hb hbase hstep =>
      let sb := extractSoundBMR hbase; let ss := extractSoundBMR hstep
      { term := defaultTerm (.arrow .nat (bmrType φ))
        mono := isMonotoneTerm_defaultTerm _
        sound := fun ρ ρStar ws hρ hws hΔ _ x _ _ => by
          have hall : ∀ n : Nat, BFISat (.cons n ρ) φ := by
            intro n
            induction n using Nat.strongRecOn with
            | ind n ih =>
                cases n with
                | zero =>
                    have h0 := sb.sound ρ ρStar ws hρ hws hΔ
                    have hb0 : IsBounded (φ.substOne zeroT) = true := by
                      rw [BFIForm.substOne, isBounded_subst]; exact hb
                    exact (bfiSat_substOne ρ φ zeroT).mp ((bmrRealizes_iff_bfiSat_of_bounded ρ hb0 _).mp h0)
                | succ m =>
                    have hhalf := (bfiSat_substHalf (m + 1) ρ φ).mpr (ih ((m + 1) / 2) (by omega))
                    have hhb : IsBounded (φ.subst (substHalf Γ)) = true := by
                      rw [isBounded_subst]; exact hb
                    have hwk := bmrTypes_map_weaken (τ := .nat) Δ
                    have hst := ss.sound (.cons (m + 1) ρ) (.cons (m + 1) ρStar)
                      (.cons (defaultVal _) (castEnv hwk.symm ws)) (.cons (Nat.le_refl _) hρ)
                      (.cons (strongMaj_defaultVal _) (envStrongMaj_castEnv _ hws))
                      (fun hm => by cases hm with
                        | here => exact (bmrRealizes_iff_bfiSat_of_bounded (.cons (m + 1) ρ) hhb _).mpr hhalf
                        | there hm' => exact bmrCtx_weaken_cast ρ (m + 1) ws hΔ hm')
                    exact (bmrRealizes_iff_bfiSat_of_bounded (.cons (m + 1) ρ) hb _).mp hst
          exact (bmrRealizes_iff_bfiSat_of_bounded (.cons x ρ) hb _).mpr (hall x) }

/-- Extracted monotone `PV^ω` `BMR` realizer for any `BMRProof Γ Δ φ`. -/
def extractBMR {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ}
    (π : BMRProof Γ Δ φ) : PVOmegaTerm (bmrCtx Δ) (bmrType φ) :=
  (extractSoundBMR π).term

/-- **Ferreira–Oliva ('12) Bounded Modified Realizability Soundness Theorem
(`bmr_soundness`, `[propext, Quot.sound]`):**
Every `BMRProof Γ Δ φ` constructively extracts a self-majorizing `PV^ω` term `extractBMR π`
satisfying `bmrRealizes` across all `EnvStrongMaj`-related environments. -/
theorem bmr_soundness {Γ : TyCtx} {Δ : List (BFIForm Γ)} {φ : BFIForm Γ}
    (π : BMRProof Γ Δ φ) :
    IsMonotoneTerm (extractBMR π) ∧
    ∀ (ρ ρStar : TyEnv Γ) (ws : TyEnv (Δ.map bmrType)),
      EnvStrongMaj ρ ρStar → EnvStrongMaj ws ws → BMRCtx ρ Δ ws →
      bmrRealizes ρ φ (evalPVOmega (ws.append ρStar) (extractBMR π)) :=
  ⟨(extractSoundBMR π).mono, (extractSoundBMR π).sound⟩

/-- **Constructive `BMR` Extraction of Monotone `PV₁` & `BMPolyTimeFn` Bounds
(`bmr_extracts_monotone_pv1_bound`):**
Every closed `BMRProof [] [] (.all .nat (.ex .nat φ))` with `IsBounded φ = true` constructively
yields a monotone pure Cobham `PV₁` function `f : PV1Func false 1` compiling to `BMPolyTimeFn`
such that `∀ x, ∃ y ≤ evalPV1Pure f (vec1 x), BFISat (.cons y (.cons x .nil)) φ`. -/
theorem bmr_extracts_monotone_pv1_bound (φ : BFIForm [.nat, .nat]) (hb : IsBounded φ = true)
    (π : BMRProof [] [] (.all .nat (.ex .nat φ))) :
    ∃ f : PV1Func false 1,
      (∀ x₁ x₂ : Nat, x₁ ≤ x₂ → evalPV1Pure f (vec1 x₁) ≤ evalPV1Pure f (vec1 x₂)) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
      ∀ x : Nat, ∃ y : Nat, y ≤ evalPV1Pure f (vec1 x) ∧ BFISat (.cons y (.cons x .nil)) φ := by
  let witTerm : PVOmegaTerm [] (.arrow .nat .nat) :=
    .lam (.fst (.app (extractBMR π).weaken (.var .vz)))
  let f : PV1Func false 1 := extractPV1Unary witTerm
  have hbm := bmr_soundness π
  refine ⟨f, fun x₁ x₂ hle => ?_, pv1_unary_to_bmPolyTimeFn f, fun x => ?_⟩
  · rw [pvOmega_first_order_extracts_pv1 witTerm x₁, pvOmega_first_order_extracts_pv1 witTerm x₂]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    exact (hbm.1 EnvStrongMaj.nil x₁ x₂ hle).1.1
  · rw [pvOmega_first_order_extracts_pv1 witTerm x]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    rcases hbm.2 .nil .nil .nil EnvStrongMaj.nil EnvStrongMaj.nil (fun h => nomatch h) x x
      (Nat.le_refl x) (Nat.le_refl x) with ⟨y, hy, hreal⟩
    exact ⟨y, hy, (bmrRealizes_iff_bfiSat_of_bounded (.cons y (.cons x .nil)) hb _).mp hreal⟩

/-! ## Section 2: Weak König's Lemma (`WKL`) for Binary Trees & `BFI` / `BMR` Compactness -/

/-- A binary tree over `{0, 1}` represented by its membership indicator on finite Boolean prefixes. -/
abbrev BinaryTree := List Bool → Bool

/-- A `BinaryTree` is valid when it is non-empty (`T [] = true`) and closed under prefixes. -/
def IsBinaryTree (T : BinaryTree) : Prop :=
  T [] = true ∧ ∀ u v : List Bool, T (u ++ v) = true → T u = true

/-- `T` has at least one node at depth `n`. -/
def HasNodesAtDepth (T : BinaryTree) (n : Nat) : Prop :=
  ∃ u : List Bool, u.length = n ∧ T u = true

/-- A binary tree `T` is infinite when it is valid and contains a node at every depth `n`. -/
def IsInfiniteBinaryTree (T : BinaryTree) : Prop :=
  IsBinaryTree T ∧ ∀ n : Nat, HasNodesAtDepth T n

/-- The length-`n` Boolean prefix of a `{0, 1}`-valued path `α : Nat → Nat`. -/
def pathPrefix (α : Nat → Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => pathPrefix α n ++ [decide (α n = 1)]

/-- `pathPrefix α n` has exact length `n`. -/
@[simp] theorem pathPrefix_length (α : Nat → Nat) : ∀ n : Nat, (pathPrefix α n).length = n
  | 0 => rfl
  | n + 1 => by simp [pathPrefix, pathPrefix_length α n]

/-- `α : Nat → Nat` is an infinite `{0, 1}`-branch of binary tree `T`. -/
def IsInfiniteBranch (T : BinaryTree) (α : Nat → Nat) : Prop :=
  (∀ n : Nat, α n ≤ 1) ∧ ∀ n : Nat, T (pathPrefix α n) = true

/-- The constant-one functional `constOneFunc := fun _ => 1` at type `Nat → Nat`. -/
def constOneFunc : Denote (.arrow .nat .nat) := fun _ => 1

/-- Closed `PV^ω` term denoting `constOneFunc : Nat → Nat`. -/
def constOneTerm {Γ : TyCtx} : PVOmegaTerm Γ (.arrow .nat .nat) := .lam oneT

/-- `constOneTerm` evaluates to `constOneFunc` in every environment. -/
@[simp] theorem evalPVOmega_constOneTerm {Γ : TyCtx} (ρ : TyEnv Γ) :
    evalPVOmega ρ (constOneTerm (Γ := Γ)) = constOneFunc := rfl

/-- **`constOneFunc` Universal Binary-Path Majorization (`strongMaj_binary_path_constOne`):**
Every `{0, 1}`-valued sequence `α : Nat → Nat` (`∀ n, α n ≤ 1`) is strongly majorized by
`constOneFunc`, and `constOneFunc` is strongly monotone. -/
theorem strongMaj_binary_path_constOne {α : Nat → Nat} (hbin : ∀ n : Nat, α n ≤ 1) :
    StrongMaj (.arrow .nat .nat) α constOneFunc ∧
    StrongMaj (.arrow .nat .nat) constOneFunc constOneFunc :=
  ⟨fun a _ _ => ⟨hbin a, Nat.le_refl 1⟩, fun _ _ _ => ⟨Nat.le_refl 1, Nat.le_refl 1⟩⟩

/-- **Constructive `BFI` / `BMR` Binary Compactness (`bfi_binary_compactness_uniform_bound`,
`[propext, Quot.sound]`):**
Every type-2 functional `Φ : (Nat → Nat) → Nat` strongly majorized by `Φ*` is uniformly bounded
across ALL `{0, 1}^ω` paths `α` by the single constant `Φ* constOneFunc`. -/
theorem bfi_binary_compactness_uniform_bound
    {Φ ΦStar : Denote (.arrow (.arrow .nat .nat) .nat)}
    (hmaj : StrongMaj (.arrow (.arrow .nat .nat) .nat) Φ ΦStar) :
    ∀ α : Nat → Nat, (∀ n : Nat, α n ≤ 1) → Φ α ≤ ΦStar constOneFunc :=
  fun _ hbin => (hmaj _ constOneFunc (strongMaj_binary_path_constOne hbin).1).1

/-- **`PV^ω` Binary-Tree Fan Uniform Bound (`bfi_pvOmega_binary_fan_uniform_bound`, choice-free):**
Every closed `PV^ω` type-2 functional `t : PVOmegaTerm [] (.arrow (.arrow .nat .nat) .nat)` is
uniformly bounded across all `{0, 1}^ω` paths by the constant
`evalPVOmega .nil (majorizeTerm t) constOneFunc`. -/
theorem bfi_pvOmega_binary_fan_uniform_bound
    (t : PVOmegaTerm [] (.arrow (.arrow .nat .nat) .nat)) :
    ∀ α : Nat → Nat, (∀ n : Nat, α n ≤ 1) →
      evalPVOmega .nil t α ≤ evalPVOmega .nil (majorizeTerm t) constOneFunc :=
  bfi_binary_compactness_uniform_bound (strongMaj_pvOmega_closed t).1

/-- Subtree rooted at prefix `u` has nodes of arbitrarily large extension length. -/
def HasInfiniteSubtree (T : BinaryTree) (u : List Bool) : Prop :=
  ∀ n : Nat, ∃ v : List Bool, v.length = n ∧ T (u ++ v) = true

private theorem hasInfiniteSubtree_mem {T : BinaryTree} {u : List Bool}
    (h : HasInfiniteSubtree T u) : T u = true := by
  rcases h 0 with ⟨v, hvlen, hv⟩
  cases v with
  | nil => simpa only [List.append_nil] using hv
  | cons _ _ => cases hvlen

private theorem hasInfiniteSubtree_branch {T : BinaryTree} (hT : IsBinaryTree T) {u : List Bool}
    (h : HasInfiniteSubtree T u) :
    HasInfiniteSubtree T (u ++ [false]) ∨ HasInfiniteSubtree T (u ++ [true]) := by
  by_contra hneither
  have hnotL : ¬ HasInfiniteSubtree T (u ++ [false]) := fun hL => hneither (Or.inl hL)
  have hnotR : ¬ HasInfiniteSubtree T (u ++ [true]) := fun hR => hneither (Or.inr hR)
  have ⟨n₀, hn₀⟩ : ∃ n₀ : Nat, ∀ v : List Bool, v.length = n₀ → T (u ++ [false] ++ v) = false := by
    by_contra hall
    apply hnotL
    intro n
    by_contra hno
    apply hall
    refine ⟨n, fun v hv => ?_⟩
    cases hTv : T (u ++ [false] ++ v)
    · rfl
    · exact False.elim (hno ⟨v, hv, hTv⟩)
  have ⟨n₁, hn₁⟩ : ∃ n₁ : Nat, ∀ v : List Bool, v.length = n₁ → T (u ++ [true] ++ v) = false := by
    by_contra hall
    apply hnotR
    intro n
    by_contra hno
    apply hall
    refine ⟨n, fun v hv => ?_⟩
    cases hTv : T (u ++ [true] ++ v)
    · rfl
    · exact False.elim (hno ⟨v, hv, hTv⟩)
  rcases h (Nat.max n₀ n₁ + 1) with ⟨w, hwlen, hTw⟩
  cases w with
  | nil => cases hwlen
  | cons b w' =>
      have hw'len : w'.length = Nat.max n₀ n₁ := by
        simp only [List.length_cons] at hwlen
        omega
      cases b with
      | false =>
          have hle : n₀ ≤ w'.length := by rw [hw'len]; exact Nat.le_max_left _ _
          have hsplit : u ++ (false :: w') = (u ++ [false] ++ w'.take n₀) ++ w'.drop n₀ := by
            rw [List.append_assoc, List.append_assoc, List.singleton_append, List.take_append_drop]
          rw [hsplit] at hTw
          have hpref := hT.2 _ _ hTw
          have hfalse := hn₀ (w'.take n₀) (by rw [List.length_take]; exact Nat.min_eq_left hle)
          rw [hpref] at hfalse
          cases hfalse
      | true =>
          have hle : n₁ ≤ w'.length := by rw [hw'len]; exact Nat.le_max_right _ _
          have hsplit : u ++ (true :: w') = (u ++ [true] ++ w'.take n₁) ++ w'.drop n₁ := by
            rw [List.append_assoc, List.append_assoc, List.singleton_append, List.take_append_drop]
          rw [hsplit] at hTw
          have hpref := hT.2 _ _ hTw
          have hfalse := hn₁ (w'.take n₁) (by rw [List.length_take]; exact Nat.min_eq_left hle)
          rw [hpref] at hfalse
          cases hfalse

/-- Classical leftmost infinite-subtree prefix sequence for Weak König's Lemma. -/
noncomputable def wklPrefix (T : BinaryTree) : Nat → List Bool
  | 0 => []
  | n + 1 =>
      let prev := wklPrefix T n
      if @Decidable.decide (HasInfiniteSubtree T (prev ++ [false])) (Classical.propDecidable _) then
        prev ++ [false]
      else
        prev ++ [true]

/-- Classical leftmost infinite `{0, 1}`-branch bit at index `n`. -/
noncomputable def wklBit (T : BinaryTree) (n : Nat) : Nat :=
  if @Decidable.decide (HasInfiniteSubtree T (wklPrefix T n ++ [false])) (Classical.propDecidable _) then
    0
  else
    1

private theorem pathPrefix_wklBit (T : BinaryTree) :
    ∀ n : Nat, pathPrefix (wklBit T) n = wklPrefix T n
  | 0 => rfl
  | n + 1 => by
      simp only [pathPrefix, wklPrefix, wklBit, pathPrefix_wklBit T n]
      split_ifs <;> rfl

private theorem wklPrefix_infinite {T : BinaryTree} (hT : IsInfiniteBinaryTree T) :
    ∀ n : Nat, HasInfiniteSubtree T (wklPrefix T n)
  | 0 => fun m => by
      rcases hT.2 m with ⟨u, hlen, hTu⟩
      exact ⟨u, hlen, by simpa only [wklPrefix, List.nil_append] using hTu⟩
  | n + 1 => by
      have ih := wklPrefix_infinite hT n
      simp only [wklPrefix]
      split_ifs with h
      · exact @of_decide_eq_true _ (Classical.propDecidable _) h
      · exact (hasInfiniteSubtree_branch hT.1 ih).resolve_left
          (fun hL => h (@decide_eq_true _ (Classical.propDecidable _) hL))

/-- **Weak König's Lemma for Binary Trees (`weak_konigs_lemma_binary_tree`):**
Every infinite prefix-closed `{0, 1}`-branching binary tree `T` has an infinite `{0, 1}`-branch
`α : Nat → Nat` (`IsInfiniteBranch T α`), which is automatically strongly majorized by the
`PV^ω`-definable functional `constOneFunc` (`StrongMaj (.arrow .nat .nat) α constOneFunc`). -/
theorem weak_konigs_lemma_binary_tree (T : BinaryTree) (hT : IsInfiniteBinaryTree T) :
    ∃ α : Nat → Nat, IsInfiniteBranch T α ∧ StrongMaj (.arrow .nat .nat) α constOneFunc := by
  refine ⟨wklBit T, ⟨fun n => ?_, fun n => ?_⟩, ?_⟩
  · unfold wklBit; split_ifs <;> omega
  · rw [pathPrefix_wklBit]
    exact hasInfiniteSubtree_mem (wklPrefix_infinite hT n)
  · exact (strongMaj_binary_path_constOne (fun n => by unfold wklBit; split_ifs <;> omega)).1

/-- **Finite-Tree Fan Principle (`binary_fan_principle`):**
Every valid binary tree `T` with no infinite `{0, 1}`-branch is uniformly finite: there exists
a depth bound `N : Nat` such that `T u = false` for every `u : List Bool` of length `N`. -/
theorem binary_fan_principle (T : BinaryTree) (hT : IsBinaryTree T)
    (hnoBranch : ¬ ∃ α : Nat → Nat, IsInfiniteBranch T α) :
    ∃ N : Nat, ∀ u : List Bool, u.length = N → T u = false := by
  by_contra hinf
  have hAllDepth : ∀ n : Nat, HasNodesAtDepth T n := by
    intro n
    by_contra hnone
    apply hinf
    refine ⟨n, fun u hu => ?_⟩
    cases hTu : T u
    · rfl
    · exact False.elim (hnone ⟨u, hu, hTu⟩)
  obtain ⟨α, hbr, _⟩ := weak_konigs_lemma_binary_tree T ⟨hT, hAllDepth⟩
  exact hnoBranch ⟨α, hbr⟩

/-- **`BFI` / `BMR` Majorizing Functional Realization of `WKL` (`wkl_bfi_realized_by_constOne`):**
For every infinite binary tree `T`, the constant `PV^ω` term `constOneTerm` (`λ _. 1`) is a
monotone strong majorant bounding an infinite branch of `T`, simultaneously yielding the uniform
Fan compactness bound on every strongly majorized type-2 functional `Φ`. -/
theorem wkl_bfi_realized_by_constOne (T : BinaryTree) (hT : IsInfiniteBinaryTree T) :
    IsMonotoneTerm (constOneTerm (Γ := [])) ∧
    (∃ α : Nat → Nat,
      StrongMaj (.arrow .nat .nat) α (evalPVOmega .nil constOneTerm) ∧
      IsInfiniteBranch T α) ∧
    (∀ t : PVOmegaTerm [] (.arrow (.arrow .nat .nat) .nat),
      ∀ α : Nat → Nat, IsInfiniteBranch T α →
        evalPVOmega .nil t α ≤ evalPVOmega .nil (majorizeTerm t) (evalPVOmega .nil constOneTerm)) := by
  obtain ⟨α, hbr, hmaj⟩ := weak_konigs_lemma_binary_tree T hT
  exact ⟨fun _ _ _ _ => ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    ⟨α, hmaj, hbr⟩,
    fun t β hβ => bfi_pvOmega_binary_fan_uniform_bound t β hβ.1⟩

/-! ## Section 3: Monotone `PV^ω` Extraction into `KPTStudentTeacherCore` & Pich Barrier Alignment -/

/-- **Monotone `PV₁` & Clocked `BinaryMachine` Extraction from `BFI`
(`bfi_extracts_monotone_pv1_and_bm_bound`):**
Every closed `BFIProof [] [] (.all .nat (.ex .nat φ))` with `IsBounded φ = true` extracts a
monotone pure Cobham `PV₁` function `f : PV1Func false 1` compiling to a clocked `BinaryMachine`
transducer (`BMPolyTimeFn`) such that `∀ x, ∃ y ≤ evalPV1Pure f (vec1 x), BFISat (.cons y (.cons x .nil)) φ`. -/
theorem bfi_extracts_monotone_pv1_and_bm_bound (φ : BFIForm [.nat, .nat])
    (hb : IsBounded φ = true) (π : BFIProof [] [] (.all .nat (.ex .nat φ))) :
    ∃ f : PV1Func false 1,
      (∀ x₁ x₂ : Nat, x₁ ≤ x₂ → evalPV1Pure f (vec1 x₁) ≤ evalPV1Pure f (vec1 x₂)) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
      ∀ x : Nat, ∃ y : Nat, y ≤ evalPV1Pure f (vec1 x) ∧ BFISat (.cons y (.cons x .nil)) φ := by
  let witTerm : PVOmegaTerm [] (.arrow .nat .nat) :=
    .lam (.fst (.app (extractBFI π).pos.weaken (.var .vz)))
  let f : PV1Func false 1 := extractPV1Unary witTerm
  have hcl := bfi_soundness_closed π
  refine ⟨f, fun x₁ x₂ hle => ?_, pv1_unary_to_bmPolyTimeFn f, fun x => ?_⟩
  · rw [pvOmega_first_order_extracts_pv1 witTerm x₁, pvOmega_first_order_extracts_pv1 witTerm x₂]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    exact (hcl.1 x₁ x₂ hle).1.1
  · rw [pvOmega_first_order_extracts_pv1 witTerm x]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    have hmat := hcl.2 (x, defaultVal _) ⟨Nat.le_refl x, strongMaj_defaultVal _⟩
      x (Nat.le_refl x) (Nat.le_refl x) x (Nat.le_refl x)
    rcases hmat with ⟨y, hy, hsat⟩
    exact ⟨y, hy, (bfiMatrix_iff_bfiSat_of_bounded (.cons y (.cons x .nil)) hb _ _).mp hsat⟩

/-- **Monotone `PV₁` Herbrand / `KPT`-Style Bounding Extraction for `∀x ∃y ∀z, φ`
(`bfi_forall_exists_forall_bounding`):**
Every closed `BFIProof [] [] (.all .nat (.ex .nat (.all .nat φ)))` with `IsBounded φ = true`
extracts a monotone pure `PV₁` witness bound `f : PV1Func false 1` compiling to `BMPolyTimeFn`
such that for every input `x` and every Teacher challenge bound `z₀`, there exists a witness
`y ≤ evalPV1Pure f (vec1 x)` satisfying `∀ z ≤ z₀, BFISat (.cons z (.cons y (.cons x .nil))) φ`. -/
theorem bfi_forall_exists_forall_bounding (φ : BFIForm [.nat, .nat, .nat])
    (hb : IsBounded φ = true) (π : BFIProof [] [] (.all .nat (.ex .nat (.all .nat φ)))) :
    ∃ f : PV1Func false 1,
      (∀ x₁ x₂ : Nat, x₁ ≤ x₂ → evalPV1Pure f (vec1 x₁) ≤ evalPV1Pure f (vec1 x₂)) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) ∧
      ∀ (x z₀ : Nat), ∃ y : Nat, y ≤ evalPV1Pure f (vec1 x) ∧
        ∀ z : Nat, z ≤ z₀ → BFISat (.cons z (.cons y (.cons x .nil))) φ := by
  let witTerm : PVOmegaTerm [] (.arrow .nat .nat) :=
    .lam (.fst (.app (extractBFI π).pos.weaken (.var .vz)))
  let f : PV1Func false 1 := extractPV1Unary witTerm
  have hcl := bfi_soundness_closed π
  refine ⟨f, fun x₁ x₂ hle => ?_, pv1_unary_to_bmPolyTimeFn f, fun x z₀ => ?_⟩
  · rw [pvOmega_first_order_extracts_pv1 witTerm x₁, pvOmega_first_order_extracts_pv1 witTerm x₂]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    exact (hcl.1 x₁ x₂ hle).1.1
  · rw [pvOmega_first_order_extracts_pv1 witTerm x]
    simp only [witTerm, evalPVOmega, evalPVOmega_weaken]
    have hmat := hcl.2 (x, (z₀, defaultVal _))
      ⟨Nat.le_refl x, ⟨Nat.le_refl z₀, strongMaj_defaultVal _⟩⟩
      x (Nat.le_refl x) (Nat.le_refl x) x (Nat.le_refl x)
    rcases hmat with ⟨y, hy, hall⟩
    refine ⟨y, hy, fun z hz => ?_⟩
    exact (bfiMatrix_iff_bfiSat_of_bounded (.cons z (.cons y (.cons x .nil))) hb _ _).mp
      (hall z hz (Nat.le_refl z) z (Nat.le_refl z))

/-- Maximum polynomial bit-length envelope across all `k` rounds of a `PV1StudentStrategy`. -/
def kptStudentMaxPoly {ctx k : Nat} (S : PV1StudentStrategy false ctx k) : PolyBound :=
  maxPolyFin (fun i : Fin k => lenPoly (S.roundFunc i))

/-- Constructive monotone pure `PV₁` majorant bounding EVERY round move of a `k`-round
`PV1StudentStrategy` simultaneously across all rounds `i : Fin k`. -/
def kptStudentMajorant {ctx k : Nat} (S : PV1StudentStrategy false ctx k) :
    PV1Func false (ctx + k) :=
  polyBoundFunc (b := false) (ctx + k) (kptStudentMaxPoly S)

/-- **Monotone `PV₁` Majorant for `KPTStudentTeacherCore` (`kpt_student_has_monotone_pv1_majorant`):**
From any pure `PV₁` proof `π : PV1KPTProof false [] [] [] target` of `∀x̄ ∃y ∀z, target(z, y, x̄)`,
extracts the finite-round clocked `BinaryMachine` `KPT` Student `S` (`kpt_pv1_extracts_bm_student`)
TOGETHER with a single monotone pure Cobham `PV₁` bounding function `M := kptStudentMajorant S`
(compiling to `BMPolyTimeFn`) that strongly majorizes every Student round output `S.roundFunc i`. -/
theorem kpt_student_has_monotone_pv1_majorant {ctx : Nat} {target : PV1QFFormula false (ctx + 2)}
    (π : PV1KPTProof false [] [] [] target) :
    ∃ (k : Nat) (S : PV1StudentStrategy false ctx k) (M : PV1Func false (ctx + k)),
      (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
      (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w)))) ∧
      BMPolyTimeFn (fun w => natToBits (evalPV1Pure M (decodeNatVec w))) ∧
      (∀ (xs ys : Fin (ctx + k) → Nat), (∀ j, xs j ≤ ys j) →
        evalPV1Pure M xs ≤ evalPV1Pure M ys ∧
        ∀ i : Fin k,
          evalPV1Pure (S.roundFunc i) (fun r => xs ⟨r.val, by omega⟩) ≤ evalPV1Pure M ys) := by
  obtain ⟨k, S, hWin, _, hBM⟩ := kpt_pv1_extracts_bm_student π
  refine ⟨k, S, kptStudentMajorant S, hWin, hBM, pv1_to_bmPolyTimeFn (kptStudentMajorant S),
    fun xs ys hxy => ⟨evalPV1_polyBoundFunc_mono defaultOracleFamily _ hxy, fun i => ?_⟩⟩
  let xsPrefix : Fin (ctx + i.val) → Nat := fun r => xs ⟨r.val, by omega⟩
  have hbit : bitLen (evalPV1Pure (S.roundFunc i) xsPrefix) ≤
      (kptStudentMaxPoly S).eval (maxBitLen xs) := by
    have h1 := pv1_poly_bitLen (S.roundFunc i) xsPrefix
    have h2 : maxBitLen xsPrefix ≤ maxBitLen xs :=
      maxBitLen_le fun r => bitLen_le_maxBitLen xs ⟨r.val, by omega⟩
    have h3 := (lenPoly (S.roundFunc i)).eval_mono h2
    have h4 := le_eval_maxPolyFin (fun j : Fin k => lenPoly (S.roundFunc j)) i (maxBitLen xs)
    exact Nat.le_trans h1 (Nat.le_trans h3 h4)
  have hle_xs : evalPV1Pure (S.roundFunc i) xsPrefix ≤ evalPV1Pure (kptStudentMajorant S) xs :=
    le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (kptStudentMaxPoly S) hbit
  exact Nat.le_trans hle_xs (evalPV1_polyBoundFunc_mono defaultOracleFamily _ hxy)

/-- **Barrier Alignment Respecting `PichVTC0AndVNC1Unprovability`
(`bfi_kpt_respects_pich_unprovability_barrier`):**
Pairs monotone `BFI`/`BMR`/`KPT` witness-bounding extraction with the exact unprovability
barriers of `PNP.KPTStudentTeacherCore` and `PNP.PichVTC0AndVNC1Unprovability`:
1. `PV₁` cannot prove any `∀x̄ ∃y ∀z, target` claim lacking an `O(1)`-round `BMPolyTimeFn` Student;
2. `V⁰` unconditionally cannot prove witnessed circuit lower bounds for `(5 * n + 1)`-gate circuits;
3. `VTC⁰` cannot prove circuit lower bounds for `TC0RefutationResistant` functions, and any `VTC⁰`
   witnessed lower bound collapses polynomial-size `BoolCircuitDAG`s into `InTC0`;
4. `VNC¹` cannot prove circuit lower bounds for `NC1RefutationResistant` functions, and any `VNC¹`
   witnessed lower bound collapses polynomial-size `BoolCircuitDAG`s into `InNC1`.
Monotone `PV^ω` bounding-function extraction does NOT circumvent these barriers or claim
provability of superpolynomial circuit lower bounds. -/
theorem bfi_kpt_respects_pich_unprovability_barrier :
    (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 2)},
      (¬ ∃ (k : Nat) (S : PV1StudentStrategy false ctx k),
        (∀ (ρ : Fin ctx → Nat) (zs : Fin k → Nat), S.WinsOnTuple defaultOracleFamily ρ target zs) ∧
        (∀ i : Fin k, BMPolyTimeFn (fun w => natToBits (evalPV1Pure (S.roundFunc i) (decodeNatVec w))))) →
      ¬ PV1KPTProof false [] [] [] target) ∧
    (∀ lenTerm fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)])) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : PNP.NaturalProofsBarrier.Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
      (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
      (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
      (∀ n, 1 ≤ s n) →
      (∀ n (x : PNP.NaturalProofsBarrier.Word),
        satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
      TC0RefutationResistant f s →
      IsEmpty (SecondOrderKPTProof .vtc0
        [(cVar, circuitEncLenTerm nTerm sTerm)]
        [circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : PNP.NaturalProofsBarrier.Word → Bool) (fBit : SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
      (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
      (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
      (∀ n, 1 ≤ s n) →
      (∀ n (x : PNP.NaturalProofsBarrier.Word),
        satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
      NC1RefutationResistant f s →
      IsEmpty (SecondOrderKPTProof .vnc1
        [(cVar, circuitEncLenTerm nTerm sTerm)]
        [circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) :=
  ⟨fun hNo => kpt_pv1_unprovable_of_no_bm_student hNo,
   v0_cannot_prove_witnessed_lb_unconditional,
   fun {_ _ _} hcx hcw hxw {_ _} hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes =>
     vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes,
   fun {_ _ _} hcx hcw hxw {_ _} hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes =>
     vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
       hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes⟩

end PNP.BoundedModifiedRealizabilityAndWKL
