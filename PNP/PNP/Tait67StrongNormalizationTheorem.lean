/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Ackermann
import PNP.Tait67ComputabilityMethodCore

/-!
# Tait's Strong Normalization Theorem (1967), Canonical Forms, and `PR ⊊ System T` Sharpness

This module completes W. W. Tait's 1967 strong-normalization proof for Gödel's System `T`
(*Intensional interpretations of functionals of finite type I*, *Journal of Symbolic Logic*
**32**(2):198–212, `doi:10.2307/2271658`) and establishes its expressive-power and typing
sharpness boundaries.

## Main Results

1. **Fundamental Lemma of Tait's Computability Method (`tait67_fundamental_lemma`):**
   For every well-typed System `T` term `t : Term Γ τ` and every reducible substitution
   `θ : Subst Γ Δ` (`∀ {σ} (x : Var Γ σ), Red σ (θ x)`), the substituted term `subst θ t`
   is reducible (`Red τ (subst θ t)`).
2. **Flagship Theorem 1 — Strong Normalization & Unique Canonical Normal Forms:**
   - `tait67_systemT_strong_normalization`: every well-typed System `T` term `t : Term Γ τ`
     is strongly normalizing (`SN t`) under full non-deterministic `β`+`ι` reduction.
   - `tait67_stlc_strong_normalization`: specialization to the pure Simply Typed `λ`-Calculus
     (`STLC`) fragment (`IsSTLC`), which is closed under reduction (`step_isSTLC`).
   - `tait67_exists_unique_normal_form` and computable `normalize`: every System `T` term
     reduces to a unique normal form.
   - `tait67_canonical_numeral_nf`: every closed term `t : Term [] .nat` reduces uniquely
     to a canonical numeral `numeral k = succ^k zero`.
3. **Flagship Theorem 2 — Expressive Power (`PR ⊊ System T`) & Typing Sharpness (`Ω`):**
   - **Full Embedding of Primitive Recursive Functions (`primrec_implies_systemTDefinable`):**
     Every first-order primitive recursive function `f : Nat → Nat` (`Nat.Primrec f`,
     equivalently `Primrec f`) is represented by a closed System `T` term (`addTerm`,
     `mulTerm`, `predTerm`, `subTerm`, `ifZeroTerm`, `pairTerm`, `sqrtTerm`, `leftTerm`,
     `rightTerm`, and `precTerm`).
   - **Ackermann Function in System `T` (`ackTerm`, `ackTerm_eval_eq_ack`):**
     Gödel's higher-order recursor at arrow type `nat → nat` defines a closed System `T`
     term `ackTerm : Term [] (.arr .nat (.arr .nat .nat))` computing the exact Ackermann
     function (`ack`), together with its diagonal `ackDiagTerm`, proving strict separation
     `PR ⊊ System T` (`tait67_primrec_strict_subset_systemT`, via `not_primrec₂_ack` and
     `not_primrec_ack_self`) while every System `T` term remains strongly normalizing.
   - **Untyped Divergence Sharpness (`omegaTerm`, `omega_self_step`, `omega_not_sn`,
     `omega_untypable`):** Explicit untyped `λ`-term `Ω = (λ x. x x) (λ x. x x)` satisfies
     a one-step self-loop `Ω →β Ω`, fails strong normalization (`¬ USN omegaTerm`), exhibits
     arbitrarily long reductions (`omega_infinite_reduction`), and cannot be the type
     erasure of any well-typed System `T` term (`delta_untypable`, `omega_untypable`).
   - **Kernel-Verified Concrete Reduction Traces (`addTerm_2_3_trace`, `ackTerm_2_2_trace`):**
     Direct kernel-verified `decide` evaluations of `addTerm 2 3 →* 5` and
     `ackTerm 2 2 →* 7`.
-/

namespace PNP.Tait67StrongNormalizationTheorem

open PNP.Tait67SystemTAndReductionCore
open PNP.Tait67ComputabilityMethodCore

/-! ## Section 1: Fundamental Lemma & Flagship Theorem 1 (Strong Normalization) -/

/-- A simultaneous substitution `θ : Subst Γ Δ` is reducible iff it maps every variable
in `Γ` to a reducible term of the same type in `Δ`. -/
def RedSubst {Γ Δ : Ctx} (θ : Subst Γ Δ) : Prop :=
  ∀ {σ : Ty} (x : Var Γ σ), Red σ (θ x)

/-- The identity substitution is reducible (by CR3 on variables). -/
theorem redSubst_id {Γ : Ctx} : RedSubst (substId (Γ := Γ)) :=
  fun x => red_var x

/-- Extending a reducible substitution by a reducible term preserves reducibility. -/
theorem redSubst_cons {Γ Δ : Ctx} {σ : Ty} {u : Term Δ σ} {θ : Subst Γ Δ}
    (hu : Red σ u) (hθ : RedSubst θ) : RedSubst (substCons u θ) := by
  intro α x
  cases x with
  | vz => exact hu
  | vs y => exact hθ y

/-- **Fundamental Lemma of Tait's Computability Method (`tait67_fundamental_lemma`):**
For every well-typed System `T` term `t : Term Γ τ` and every reducible substitution
`θ : Subst Γ Δ`, the substituted term `subst θ t` is reducible at type `τ`. -/
theorem tait67_fundamental_lemma {Γ Δ : Ctx} {τ : Ty} (t : Term Γ τ)
    {θ : Subst Γ Δ} (hθ : RedSubst θ) : Red τ (subst θ t) := by
  induction t generalizing Δ with
  | var x => exact hθ x
  | zero => exact red_zero
  | succ n ih => exact red_succ (ih hθ)
  | app t₁ t₂ ih₁ ih₂ => exact ih₁ hθ (subst θ t₂) (ih₂ hθ)
  | lam b ih =>
      apply red_lam
      intro u hu
      rw [← subst_substCons]
      exact ih (redSubst_cons hu hθ)
  | natRec z s n ihz ihs ihn =>
      exact red_rec (ihz hθ) (ihs hθ) (ihn hθ)

/-- Every well-typed System `T` term is reducible (instantiating the fundamental lemma at
the identity substitution). -/
theorem tait67_systemT_reducible {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : Red τ t := by
  have h := tait67_fundamental_lemma t (redSubst_id (Γ := Γ))
  rwa [subst_id] at h

/-- **Flagship Theorem 1 (Tait's Strong Normalization Theorem for Gödel's System `T`, 1967):**
Every well-typed System `T` term `t : Term Γ τ` is strongly normalizing (`SN t`) under
full non-deterministic small-step `β`+`ι` reduction: every reduction path terminates in
finitely many steps regardless of strategy. -/
theorem tait67_systemT_strong_normalization {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : SN t :=
  red_implies_sn (tait67_systemT_reducible t)

/-- Syntactic predicate identifying the pure Simply Typed `λ`-Calculus (`STLC`) fragment
of System `T` (terms built strictly from `var`, `lam`, and `app` with no `zero`, `succ`,
or `natRec`). -/
def IsSTLC : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → Prop
  | _, _, .var _ => True
  | _, _, .lam b => IsSTLC b
  | _, _, .app t₁ t₂ => IsSTLC t₁ ∧ IsSTLC t₂
  | _, _, .zero => False
  | _, _, .succ _ => False
  | _, _, .natRec _ _ _ => False

/-- Renaming preserves the pure `STLC` fragment. -/
theorem isSTLC_ren {Γ Δ : Ctx} (ρ : Ren Γ Δ) :
    ∀ {τ : Ty} {t : Term Γ τ}, IsSTLC t → IsSTLC (ren ρ t)
  | _, .var _, _ => trivial
  | _, .lam _, hb => isSTLC_ren (renLift ρ) hb
  | _, .app _ _, h => ⟨isSTLC_ren ρ h.1, isSTLC_ren ρ h.2⟩
  | _, .zero, h => False.elim h
  | _, .succ _, h => False.elim h
  | _, .natRec _ _ _, h => False.elim h

/-- Simultaneous substitution preserves the pure `STLC` fragment. -/
theorem isSTLC_subst {Γ Δ : Ctx} {θ : Subst Γ Δ}
    (hθ : ∀ {σ : Ty} (x : Var Γ σ), IsSTLC (θ x)) :
    ∀ {τ : Ty} {t : Term Γ τ}, IsSTLC t → IsSTLC (subst θ t)
  | _, .var x, _ => hθ x
  | _, .lam _, hb => by
      dsimp [subst, IsSTLC] at hb ⊢
      apply isSTLC_subst _ hb
      intro σ x
      cases x with
      | vz => trivial
      | vs y => exact isSTLC_ren renWk (hθ y)
  | _, .app _ _, h => ⟨isSTLC_subst hθ h.1, isSTLC_subst hθ h.2⟩
  | _, .zero, h => False.elim h
  | _, .succ _, h => False.elim h
  | _, .natRec _ _ _, h => False.elim h

/-- Small-step reduction preserves the pure `STLC` fragment (every step is pure `β`). -/
theorem step_isSTLC {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (ht : IsSTLC t) (hst : Step t t') : IsSTLC t' := by
  induction hst with
  | beta _ _ =>
      have hb : IsSTLC _ := ht.1
      have hu : IsSTLC _ := ht.2
      dsimp [IsSTLC] at hb
      apply isSTLC_subst _ hb
      intro σ x
      cases x with
      | vz => exact hu
      | vs _ => trivial
  | iotaZero _ _ => exact False.elim ht
  | iotaSucc _ _ _ => exact False.elim ht
  | lam _ ih => exact ih ht
  | appL _ _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ _ ih => exact ⟨ht.1, ih ht.2⟩
  | succ _ _ => exact False.elim ht
  | natRecZ _ _ _ _ => exact False.elim ht
  | natRecS _ _ _ _ => exact False.elim ht
  | natRecN _ _ _ _ => exact False.elim ht

/-- **Strong Normalization for Simply Typed `λ`-Calculus (`STLC`):**
Every pure `STLC` term is strongly normalizing and remains inside `STLC` throughout
every reduction sequence. -/
theorem tait67_stlc_strong_normalization {Γ : Ctx} {τ : Ty} {t : Term Γ τ}
    (ht : IsSTLC t) :
    SN t ∧ ∀ t' : Term Γ τ, MultiStep t t' → IsSTLC t' := by
  refine ⟨tait67_systemT_strong_normalization t, fun t' hm => ?_⟩
  induction hm with
  | refl _ => exact ht
  | step hst _ ih => exact ih (step_isSTLC ht hst)

/-! ## Section 2: Computable Normalization and Canonical Normal Forms -/

/-- Helper iterating `stepDet` along an `SN` accessibility proof to return a normal form
together with its `MultiStep` derivation and normality certificate. -/
private def normalizeAux {Γ : Ctx} {τ : Ty} :
    ∀ (t : Term Γ τ), SN t → { u : Term Γ τ // MultiStep t u ∧ IsNormal u } :=
  fun _ hsn =>
    hsn.rec (motive := fun x _ => { u : Term Γ τ // MultiStep x u ∧ IsNormal u })
      (fun x _ ih =>
        match h : stepDet x with
        | none => ⟨x, .refl x, isNormal_of_stepDet_none h⟩
        | some x' =>
            let hst : Step x x' := stepDet_sound h
            let res := ih x' hst
            ⟨res.1, .step hst res.2.1, res.2.2⟩)

/-- Computable total normalization function on Gödel's System `T`, justified by
well-founded recursion on `tait67_systemT_strong_normalization`. -/
def normalize {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : Term Γ τ :=
  (normalizeAux t (tait67_systemT_strong_normalization t)).1

/-- Every term `t` multi-step reduces to `normalize t`. -/
theorem normalize_multiStep {Γ : Ctx} {τ : Ty} (t : Term Γ τ) :
    MultiStep t (normalize t) :=
  (normalizeAux t (tait67_systemT_strong_normalization t)).2.1

/-- `normalize t` is always in normal form. -/
theorem normalize_isNormal {Γ : Ctx} {τ : Ty} (t : Term Γ τ) :
    IsNormal (normalize t) :=
  (normalizeAux t (tait67_systemT_strong_normalization t)).2.2

/-- **Existence and Uniqueness of Normal Forms (`tait67_exists_unique_normal_form`):**
Every well-typed System `T` term `t : Term Γ τ` reduces to a unique normal form
(namely `normalize t`). -/
theorem tait67_exists_unique_normal_form {Γ : Ctx} {τ : Ty} (t : Term Γ τ) :
    MultiStep t (normalize t) ∧ IsNormal (normalize t) ∧
    ∀ u : Term Γ τ, MultiStep t u → IsNormal u → u = normalize t :=
  ⟨normalize_multiStep t, normalize_isNormal t,
   fun _ hm hn => tait67_unique_normal_form hm (normalize_multiStep t) hn (normalize_isNormal t)⟩

/-- No closed normal term of Gödel's System `T` can be neutral (`var`, `app`, or `natRec`). -/
theorem closed_normal_not_neutral :
    ∀ {τ : Ty} {t : Term [] τ}, IsNormal t → ¬ IsNeutral t
  | _, .var x, _ => nomatch x
  | _, .lam _, _ => fun h => h
  | _, .zero, _ => fun h => h
  | _, .succ _, _ => fun h => h
  | _, .app t₁ t₂, hn => fun _ => by
      have hn₁ : IsNormal t₁ := fun t₁' h => hn _ (.appL t₂ h)
      have hnn₁ : ¬ IsNeutral t₁ := closed_normal_not_neutral hn₁
      cases t₁ with
      | lam b => exact hn _ (.beta b t₂)
      | var x => exact nomatch x
      | app _ _ => exact hnn₁ trivial
      | natRec _ _ _ => exact hnn₁ trivial
  | _, .natRec z s n, hn => fun _ => by
      have hnn : IsNormal n := fun n' h => hn _ (.natRecN z s h)
      have hnnn : ¬ IsNeutral n := closed_normal_not_neutral hnn
      cases n with
      | zero => exact hn _ (.iotaZero z s)
      | succ m => exact hn _ (.iotaSucc z s m)
      | var x => exact nomatch x
      | app _ _ => exact hnnn trivial
      | natRec _ _ _ => exact hnnn trivial

/-- Every closed normal term of type `nat` is a canonical Peano numeral `numeral k`. -/
theorem closed_normal_nat_is_numeral :
    ∀ {t : Term [] .nat}, IsNormal t → ∃ k : Nat, t = numeral k
  | .zero, _ => ⟨0, rfl⟩
  | .succ m, hn => by
      have hm : IsNormal m := fun m' h => hn _ (.succ h)
      obtain ⟨k, rfl⟩ := closed_normal_nat_is_numeral hm
      exact ⟨k + 1, rfl⟩
  | .var x, _ => nomatch x
  | .app _ _, hn => False.elim (closed_normal_not_neutral hn trivial)
  | .natRec _ _ _, hn => False.elim (closed_normal_not_neutral hn trivial)

/-- Every closed normal term of arrow type `arr σ τ` is a `λ`-abstraction. -/
theorem closed_normal_arr_is_lam {σ τ : Ty} :
    ∀ {t : Term [] (.arr σ τ)}, IsNormal t → ∃ b : Term [σ] τ, t = .lam b
  | .lam b, _ => ⟨b, rfl⟩
  | .var x, _ => nomatch x
  | .app _ _, hn => False.elim (closed_normal_not_neutral hn trivial)
  | .natRec _ _ _, hn => False.elim (closed_normal_not_neutral hn trivial)

/-- **Canonical Numeral Normal Form Theorem (`tait67_canonical_numeral_nf`):**
Every closed System `T` term `t : Term [] .nat` reduces to a unique canonical numeral
`numeral k = succ^k zero`. -/
theorem tait67_canonical_numeral_nf (t : Term [] .nat) :
    ∃ k : Nat, MultiStep t (numeral k) ∧ ∀ m : Nat, MultiStep t (numeral m) → m = k := by
  obtain ⟨k, hk⟩ := closed_normal_nat_is_numeral (normalize_isNormal t)
  have hred : MultiStep t (numeral k) := hk ▸ normalize_multiStep t
  exact ⟨k, hred, fun m hm => multiStep_numeral_unique hm hred⟩

/-- **Canonical Arrow Normal Form Theorem (`tait67_canonical_arrow_nf`):**
Every closed System `T` term `t : Term [] (.arr σ τ)` reduces uniquely to a normal
abstraction `.lam b`. -/
theorem tait67_canonical_arrow_nf {σ τ : Ty} (t : Term [] (.arr σ τ)) :
    ∃ b : Term [σ] τ, MultiStep t (.lam b) ∧ IsNormal (.lam b) := by
  obtain ⟨b, hb⟩ := closed_normal_arr_is_lam (normalize_isNormal t)
  exact ⟨b, hb ▸ normalize_multiStep t, hb ▸ normalize_isNormal t⟩

/-! ## Section 3: Closed-Term Lifting & Representation Framework (`PR ⊆ System T`) -/

/-- Vacuous renaming from the empty context `[]` into any context `Γ`. -/
def renEmpty {Γ : Ctx} : Ren [] Γ
  | _, x => nomatch x

/-- Lift a closed term `t : Term [] τ` into any typing context `Γ`. -/
def liftCtx {Γ : Ctx} {τ : Ty} (t : Term [] τ) : Term Γ τ :=
  ren renEmpty t

/-- Lifting a closed term into the empty context is the identity. -/
theorem liftCtx_nil {τ : Ty} (t : Term [] τ) : liftCtx (Γ := []) t = t := by
  dsimp [liftCtx]
  rw [ren_ext (ρ₂ := renId) (fun {σ} (x : Var [] σ) => nomatch x), ren_id]

/-- Renaming a lifted closed term yields the lifted closed term in the target context. -/
theorem ren_liftCtx {Γ Δ : Ctx} {τ : Ty} (ρ : Ren Γ Δ) (t : Term [] τ) :
    ren ρ (liftCtx (Γ := Γ) t) = liftCtx (Γ := Δ) t := by
  dsimp [liftCtx]
  rw [ren_comp]
  exact ren_ext (fun {σ} (x : Var [] σ) => nomatch x) t

/-- Simultaneous substitution leaves every lifted closed term invariant. -/
theorem subst_liftCtx {Γ Δ : Ctx} {τ : Ty} (θ : Subst Γ Δ) (t : Term [] τ) :
    subst θ (liftCtx (Γ := Γ) t) = liftCtx (Γ := Δ) t := by
  dsimp [liftCtx]
  rw [subst_ren, ← subst_var_ren renEmpty t]
  exact subst_ext (fun {σ} (x : Var [] σ) => nomatch x) t

/-- Single-variable substitution into a lifted closed term in `[σ]` yields the closed term. -/
theorem subst0_liftCtx_nil {σ τ : Ty} (t : Term [] τ) (u : Term [] σ) :
    subst0 (liftCtx (Γ := [σ]) t) u = t := by
  dsimp [subst0]
  rw [subst_liftCtx, liftCtx_nil]

/-- Helper turning a substitution equality `subst0 t u = v` directly into a `β`-step. -/
private theorem step_beta_eq {Γ : Ctx} {σ τ : Ty} {t : Term (σ :: Γ) τ} {u : Term Γ σ}
    {v : Term Γ τ} (h : subst0 t u = v) : Step (.app (.lam t) u) v :=
  h ▸ .beta t u

@[simp] private theorem wk_var {Γ : Ctx} {σ τ : Ty} (x : Var Γ τ) :
    wk (σ := σ) (.var x) = .var (.vs x) := rfl

@[simp] private theorem wk_numeral {Γ : Ctx} {σ : Ty} (k : Nat) :
    wk (σ := σ) (numeral (Γ := Γ) k) = numeral k := ren_numeral renWk k

@[simp] private theorem wk_liftCtx {Γ : Ctx} {σ τ : Ty} (t : Term [] τ) :
    wk (σ := σ) (liftCtx (Γ := Γ) t) = liftCtx (Γ := σ :: Γ) t := ren_liftCtx renWk t

/-- A closed term `t : Term [] (.arr .nat .nat)` represents a unary arithmetic function
`f : Nat → Nat` iff `t (numeral n)` reduces to `numeral (f n)` for every `n : Nat`. -/
def Represents1 (t : Term [] (.arr .nat .nat)) (f : Nat → Nat) : Prop :=
  ∀ n : Nat, MultiStep (.app t (numeral n)) (numeral (f n))

/-- A closed term `t : Term [] (.arr .nat (.arr .nat .nat))` represents a binary
arithmetic function `f : Nat → Nat → Nat` iff `t (numeral m) (numeral n)` reduces to
`numeral (f m n)` for all `m, n : Nat`. -/
def Represents2 (t : Term [] (.arr .nat (.arr .nat .nat))) (f : Nat → Nat → Nat) : Prop :=
  ∀ m n : Nat, MultiStep (.app (.app t (numeral m)) (numeral n)) (numeral (f m n))

/-- A closed term `t : Term [] (.arr .nat (.arr .nat (.arr .nat .nat)))` represents a
ternary arithmetic function `f : Nat → Nat → Nat → Nat`. -/
def Represents3 (t : Term [] (.arr .nat (.arr .nat (.arr .nat .nat))))
    (f : Nat → Nat → Nat → Nat) : Prop :=
  ∀ a b c : Nat,
    MultiStep (.app (.app (.app t (numeral a)) (numeral b)) (numeral c)) (numeral (f a b c))

/-- Unary arithmetic functions definable in Gödel's System `T`. -/
def SystemTDefinable1 (f : Nat → Nat) : Prop :=
  ∃ t : Term [] (.arr .nat .nat), Represents1 t f

/-- Binary arithmetic functions definable in Gödel's System `T`. -/
def SystemTDefinable2 (f : Nat → Nat → Nat) : Prop :=
  ∃ t : Term [] (.arr .nat (.arr .nat .nat)), Represents2 t f

/-- Extensionality for `Represents1`. -/
theorem represents1_of_eq {t : Term [] (.arr .nat .nat)} {f g : Nat → Nat}
    (hf : Represents1 t f) (heq : ∀ n, f n = g n) : Represents1 t g :=
  fun n => heq n ▸ hf n

/-- Constant zero term `λ n. zero`. -/
def zeroTerm : Term [] (.arr .nat .nat) :=
  .lam .zero

/-- `zeroTerm` represents `fun _ => 0`. -/
theorem zeroTerm_represents : Represents1 zeroTerm (fun _ => 0) :=
  fun n => .single (.beta .zero (numeral n))

/-- Successor term `λ n. succ n`. -/
def succTerm : Term [] (.arr .nat .nat) :=
  .lam (.succ (.var .vz))

/-- `succTerm` represents `Nat.succ`. -/
theorem succTerm_represents : Represents1 succTerm Nat.succ :=
  fun n => .single (.beta (.succ (.var .vz)) (numeral n))

/-- Identity term `λ n. n`. -/
def idTerm : Term [] (.arr .nat .nat) :=
  .lam (.var .vz)

/-- `idTerm` represents `id`. -/
theorem idTerm_represents : Represents1 idTerm id :=
  fun n => .single (.beta (.var .vz) (numeral n))

/-- Composition combinator `λ n. f (g n)` in System `T`. -/
def comp1Term (f g : Term [] (.arr .nat .nat)) : Term [] (.arr .nat .nat) :=
  .lam (.app (liftCtx f) (.app (liftCtx g) (.var .vz)))

/-- `comp1Term f g` represents `fun n => F (G n)`. -/
theorem comp1Term_represents {f g : Term [] (.arr .nat .nat)} {F G : Nat → Nat}
    (hf : Represents1 f F) (hg : Represents1 g G) :
    Represents1 (comp1Term f g) (fun n => F (G n)) := by
  intro n
  have h1 : Step (.app (comp1Term f g) (numeral n)) (.app f (.app g (numeral n))) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  exact (MultiStep.step h1 (MultiStep.appR f (hg n))).trans (hf (G n))

/-- Binary application combinator `λ n. h (f n) (g n)` in System `T`. -/
def app2Of1Term (h : Term [] (.arr .nat (.arr .nat .nat)))
    (f g : Term [] (.arr .nat .nat)) : Term [] (.arr .nat .nat) :=
  .lam (.app (.app (liftCtx h) (.app (liftCtx f) (.var .vz))) (.app (liftCtx g) (.var .vz)))

/-- `app2Of1Term h f g` represents `fun n => H (F n) (G n)`. -/
theorem app2Of1Term_represents {h : Term [] (.arr .nat (.arr .nat .nat))}
    {f g : Term [] (.arr .nat .nat)} {H : Nat → Nat → Nat} {F G : Nat → Nat}
    (hh : Represents2 h H) (hf : Represents1 f F) (hg : Represents1 g G) :
    Represents1 (app2Of1Term h f g) (fun n => H (F n) (G n)) := by
  intro n
  have h1 : Step (.app (app2Of1Term h f g) (numeral n))
      (.app (.app h (.app f (numeral n))) (.app g (numeral n))) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  exact (MultiStep.step h1 (MultiStep.app (MultiStep.appR h (hf n)) (hg n))).trans (hh (F n) (G n))

/-- System `T` addition term `addTerm = λ m. λ n. natRec n (λ _ acc. succ acc) m`. -/
def addTerm : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natRec (.var .vz) (.lam (.lam (.succ (.var .vz)))) (.var (.vs .vz))))

/-- `addTerm` represents exact natural-number addition `m + n`. -/
theorem addTerm_eval_eq_add : Represents2 addTerm Nat.add := by
  intro m n
  have h1 : Step (.app addTerm (numeral m))
      (.lam (.natRec (.var .vz) (.lam (.lam (.succ (.var .vz)))) (numeral m))) :=
    step_beta_eq (by simp [subst0, subst, substSingle])
  have h2 : Step (Γ := []) (.app (.lam (.natRec (.var .vz) (.lam (.lam (.succ (.var .vz)))) (numeral m)))
      (numeral n))
      (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (numeral m)) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_numeral])
  have h3 : ∀ k : Nat,
      MultiStep (Γ := []) (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (numeral k))
        (numeral (k + n)) := by
    intro k
    induction k with
    | zero =>
        rw [Nat.zero_add]
        exact MultiStep.single
          (Step.iotaZero (numeral (Γ := []) n) (.lam (.lam (.succ (.var .vz)))))
    | succ k ih =>
        have hiota : Step (Γ := [])
            (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (.succ (numeral k)))
            (.app (.app (.lam (.lam (.succ (.var .vz)))) (numeral k))
              (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (numeral k))) :=
          .iotaSucc _ _ _
        have hb1 : Step (Γ := []) (.app (.lam (.lam (.succ (.var .vz)))) (numeral k))
            (.lam (.succ (.var .vz))) :=
          step_beta_eq (by simp [subst0, subst])
        have hb2 : Step (Γ := []) (.app (.lam (.succ (.var .vz)))
            (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (numeral k)))
            (.succ (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (numeral k))) :=
          step_beta_eq (by simp [subst0, subst, substSingle])
        have hstep : MultiStep (Γ := [])
            (.natRec (numeral n) (.lam (.lam (.succ (.var .vz)))) (.succ (numeral k)))
            (.succ (numeral (k + n))) :=
          MultiStep.step hiota (.step (.appL _ hb1) (.step hb2 (.succ ih)))
        rw [Nat.succ_add]
        exact hstep
  exact MultiStep.step (.appL (numeral n) h1) (.step h2 (h3 m))

/-- System `T` multiplication term `mulTerm = λ m. λ n. natRec 0 (λ _ acc. add acc n) m`. -/
def mulTerm : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natRec .zero
    (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (.var (.vs (.vs .vz))))))
    (.var (.vs .vz))))

/-- `mulTerm` represents exact natural-number multiplication `m * n`. -/
theorem mulTerm_eval_eq_mul : Represents2 mulTerm Nat.mul := by
  intro m n
  have h1 : Step (.app mulTerm (numeral m))
      (.lam (.natRec .zero
        (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (.var (.vs (.vs .vz))))))
        (numeral m))) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx])
  have h2 : Step (Γ := []) (.app (.lam (.natRec .zero
        (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (.var (.vs (.vs .vz))))))
        (numeral m))) (numeral n))
      (.natRec .zero
        (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
        (numeral m)) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx])
  have h3 : ∀ k : Nat,
      MultiStep (Γ := []) (.natRec .zero
        (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
        (numeral k)) (numeral (k * n)) := by
    intro k
    induction k with
    | zero =>
        rw [Nat.zero_mul]
        exact MultiStep.single (Step.iotaZero (Γ := []) .zero
          (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n)))))
    | succ k ih =>
        have hiota : Step (Γ := []) (.natRec .zero
            (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
            (.succ (numeral k)))
            (.app (.app (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
              (numeral k))
              (.natRec .zero
                (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
                (numeral k))) :=
          .iotaSucc _ _ _
        have hb1 : Step (Γ := [])
            (.app (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n)))) (numeral k))
            (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))) :=
          step_beta_eq (by simp [subst0, subst, subst_numeral, subst_liftCtx])
        have hb2 : Step (Γ := []) (.app (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n)))
            (.natRec .zero
              (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
              (numeral k)))
            (.app (.app addTerm
              (.natRec .zero
                (.lam (.lam (.app (.app (liftCtx addTerm) (.var .vz)) (numeral n))))
                (numeral k))) (numeral n)) :=
          step_beta_eq (by
            simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil])
        have hstep :=
          (MultiStep.step hiota (.step (.appL _ hb1) (.step hb2
            (MultiStep.appL (numeral n) (MultiStep.appR addTerm ih))))).trans
            (addTerm_eval_eq_add (k * n) n)
        rw [Nat.succ_mul]
        exact hstep
  exact MultiStep.step (.appL (numeral n) h1) (.step h2 (h3 m))

/-- System `T` predecessor term `predTerm = λ n. natRec 0 (λ k _. k) n`. -/
def predTerm : Term [] (.arr .nat .nat) :=
  .lam (.natRec .zero (.lam (.lam (.var (.vs .vz)))) (.var .vz))

/-- `predTerm` represents `Nat.pred`. -/
theorem predTerm_represents : Represents1 predTerm Nat.pred := by
  intro n
  have h1 : Step (.app predTerm (numeral n))
      (.natRec .zero (.lam (.lam (.var (.vs .vz)))) (numeral n)) :=
    step_beta_eq (by simp [subst0, subst, substSingle])
  cases n with
  | zero =>
      exact .step h1 (.single (.iotaZero _ _))
  | succ k =>
      have hiota : Step (Γ := []) (.natRec .zero (.lam (.lam (.var (.vs .vz)))) (.succ (numeral k)))
          (.app (.app (.lam (.lam (.var (.vs .vz)))) (numeral k))
            (.natRec .zero (.lam (.lam (.var (.vs .vz)))) (numeral k))) :=
        .iotaSucc _ _ _
      have hb1 : Step (Γ := []) (.app (.lam (.lam (σ := .nat) (.var (.vs .vz)))) (numeral k))
          (.lam (σ := .nat) (numeral k)) :=
        step_beta_eq (by simp [subst0, subst, substSingle])
      have hb2 : Step (Γ := []) (.app (.lam (σ := .nat) (numeral k))
          (.natRec .zero (.lam (.lam (.var (.vs .vz)))) (numeral k))) (numeral k) :=
        step_beta_eq (by simp [subst0, subst_numeral])
      exact .step h1 (.step hiota (.step (.appL _ hb1) (.single hb2)))

/-- System `T` truncated subtraction term `subTerm = λ m. λ n. natRec m (λ _ acc. pred acc) n`. -/
def subTerm : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natRec (.var (.vs .vz))
    (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (.var .vz)))

/-- `subTerm` represents exact truncated subtraction `m - n`. -/
theorem subTerm_eval_eq_sub : Represents2 subTerm Nat.sub := by
  intro m n
  have h1 : Step (.app subTerm (numeral m))
      (.lam (.natRec (numeral m)
        (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (.var .vz))) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx])
  have h2 : Step (Γ := []) (.app (.lam (.natRec (numeral m)
        (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (.var .vz))) (numeral n))
      (.natRec (numeral m) (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral n)) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx])
  have h3 : ∀ k : Nat,
      MultiStep (Γ := []) (.natRec (numeral m)
        (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral k))
        (numeral (m - k)) := by
    intro k
    induction k with
    | zero =>
        rw [Nat.sub_zero]
        exact MultiStep.single (Step.iotaZero (numeral (Γ := []) m)
          (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))))
    | succ k ih =>
        have hiota : Step (Γ := []) (.natRec (numeral m)
            (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (.succ (numeral k)))
            (.app (.app (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral k))
              (.natRec (numeral m)
                (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral k))) :=
          .iotaSucc _ _ _
        have hb1 : Step (Γ := [])
            (.app (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral k))
            (.lam (.app (liftCtx predTerm) (.var .vz))) :=
          step_beta_eq (by simp [subst0, subst, subst_liftCtx])
        have hb2 : Step (Γ := []) (.app (.lam (.app (liftCtx predTerm) (.var .vz)))
            (.natRec (numeral m)
              (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral k)))
            (.app predTerm
              (.natRec (numeral m)
                (.lam (.lam (.app (liftCtx predTerm) (.var .vz)))) (numeral k))) :=
          step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
        exact (MultiStep.step hiota
          (.step (.appL _ hb1) (.step hb2 (MultiStep.appR predTerm ih)))).trans
          (predTerm_represents (m - k))
  exact MultiStep.step (.appL (numeral n) h1) (.step h2 (h3 n))

/-- System `T` zero-test conditional `ifZeroTerm = λ c. λ t. λ e. natRec t (λ _ _. e) c`. -/
def ifZeroTerm : Term [] (.arr .nat (.arr .nat (.arr .nat .nat))) :=
  .lam (.lam (.lam (.natRec (.var (.vs .vz)) (.lam (.lam (.var (.vs (.vs .vz)))))
    (.var (.vs (.vs .vz))))))

/-- `ifZeroTerm` represents `fun c t e => if c = 0 then t else e`. -/
theorem ifZeroTerm_represents :
    Represents3 ifZeroTerm (fun c t e => if c = 0 then t else e) := by
  intro c t e
  have h1 : Step (.app ifZeroTerm (numeral c))
      (.lam (.lam (.natRec (.var (.vs .vz)) (.lam (.lam (.var (.vs (.vs .vz))))) (numeral c)))) :=
    step_beta_eq (by simp [subst0, subst, substSingle])
  have h2 : Step (Γ := []) (.app (.lam (.lam (.natRec (.var (.vs .vz))
        (.lam (.lam (.var (.vs (.vs .vz))))) (numeral c)))) (numeral t))
      (.lam (.natRec (numeral t) (.lam (.lam (.var (.vs (.vs .vz))))) (numeral c))) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_numeral])
  have h3 : Step (Γ := []) (.app (.lam (.natRec (numeral t)
        (.lam (.lam (.var (.vs (.vs .vz))))) (numeral c))) (numeral e))
      (.natRec (numeral t) (.lam (.lam (numeral e))) (numeral c)) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_numeral])
  have hprep : MultiStep (Γ := []) (.app (.app (.app ifZeroTerm (numeral c)) (numeral t)) (numeral e))
      (.natRec (numeral t) (.lam (.lam (numeral e))) (numeral c)) :=
    .step (.appL _ (.appL _ h1)) (.step (.appL _ h2) (.single h3))
  cases c with
  | zero =>
      simpa using hprep.trans (.single (.iotaZero _ _))
  | succ k =>
      have hiota : Step (Γ := []) (.natRec (numeral t) (.lam (.lam (numeral e))) (.succ (numeral k)))
          (.app (.app (.lam (.lam (numeral e))) (numeral k))
            (.natRec (numeral t) (.lam (.lam (numeral e))) (numeral k))) :=
        .iotaSucc _ _ _
      have hb1 : Step (Γ := []) (.app (.lam (.lam (σ := .nat) (numeral e))) (numeral k))
          (.lam (σ := .nat) (numeral e)) :=
        step_beta_eq (by simp [subst0, subst, subst_numeral])
      have hb2 : Step (Γ := []) (.app (.lam (σ := .nat) (numeral e))
          (.natRec (numeral t) (.lam (.lam (numeral e))) (numeral k))) (numeral e) :=
        step_beta_eq (by simp [subst0, subst_numeral])
      simpa using hprep.trans (.step hiota (.step (.appL _ hb1) (.single hb2)))

/-- System `T` Cantor–Szudzik pairing term representing `Nat.pair a b`. -/
def pairTerm : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam
    (.app
      (.app
        (.app (liftCtx ifZeroTerm)
          (.app (.app (liftCtx subTerm) (.succ (.var (.vs .vz)))) (.var .vz)))
        (.app (.app (liftCtx addTerm)
            (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))
          (.var (.vs .vz))))
      (.app (.app (liftCtx addTerm)
          (.app (.app (liftCtx addTerm)
              (.app (.app (liftCtx mulTerm) (.var (.vs .vz))) (.var (.vs .vz))))
            (.var (.vs .vz))))
        (.var .vz))))

/-- `pairTerm` represents Mathlib's `Nat.pair`. -/
theorem pairTerm_represents : Represents2 pairTerm Nat.pair := by
  intro a b
  have h1 : Step (.app pairTerm (numeral a))
      (.lam
        (.app
          (.app
            (.app (liftCtx ifZeroTerm)
              (.app (.app (liftCtx subTerm) (.succ (numeral a))) (.var .vz)))
            (.app (.app (liftCtx addTerm)
                (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))
              (numeral a)))
          (.app (.app (liftCtx addTerm)
              (.app (.app (liftCtx addTerm)
                  (.app (.app (liftCtx mulTerm) (numeral a)) (numeral a)))
                (numeral a)))
            (.var .vz)))) :=
    step_beta_eq (by simp [subst0, subst, substSingle, wk, ren_numeral, subst_liftCtx])
  have h2 : Step (.app (.lam
        (.app
          (.app
            (.app (liftCtx ifZeroTerm)
              (.app (.app (liftCtx subTerm) (.succ (numeral a))) (.var .vz)))
            (.app (.app (liftCtx addTerm)
                (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))
              (numeral a)))
          (.app (.app (liftCtx addTerm)
              (.app (.app (liftCtx addTerm)
                  (.app (.app (liftCtx mulTerm) (numeral a)) (numeral a)))
                (numeral a)))
            (.var .vz)))) (numeral b))
      (.app
        (.app
          (.app ifZeroTerm (.app (.app subTerm (numeral (a + 1))) (numeral b)))
          (.app (.app addTerm (.app (.app mulTerm (numeral b)) (numeral b))) (numeral a)))
        (.app (.app addTerm
            (.app (.app addTerm (.app (.app mulTerm (numeral a)) (numeral a))) (numeral a)))
          (numeral b))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil, numeral])
  have hc : MultiStep (.app (.app subTerm (numeral (a + 1))) (numeral b))
      (numeral ((a + 1) - b)) := subTerm_eval_eq_sub (a + 1) b
  have ht : MultiStep (.app (.app addTerm (.app (.app mulTerm (numeral b)) (numeral b))) (numeral a))
      (numeral (b * b + a)) :=
    (MultiStep.appL (numeral a) (MultiStep.appR addTerm (mulTerm_eval_eq_mul b b))).trans
      (addTerm_eval_eq_add (b * b) a)
  have he : MultiStep (.app (.app addTerm
      (.app (.app addTerm (.app (.app mulTerm (numeral a)) (numeral a))) (numeral a))) (numeral b))
      (numeral (a * a + a + b)) :=
    (MultiStep.appL (numeral b) (MultiStep.appR addTerm
      ((MultiStep.appL (numeral a) (MultiStep.appR addTerm (mulTerm_eval_eq_mul a a))).trans
        (addTerm_eval_eq_add (a * a) a)))).trans
      (addTerm_eval_eq_add (a * a + a) b)
  have hred :=
    (MultiStep.step (.appL (numeral b) h1) (.step h2
      (MultiStep.app (MultiStep.app (MultiStep.appR ifZeroTerm hc) ht) he))).trans
      (ifZeroTerm_represents ((a + 1) - b) (b * b + a) (a * a + a + b))
  dsimp only at hred
  have hcond : ((a + 1) - b = 0) ↔ (a < b) := by omega
  have heq : (if (a + 1) - b = 0 then b * b + a else a * a + a + b) = Nat.pair a b := by
    dsimp [Nat.pair]
    by_cases h : a < b
    · simp [h, hcond.mpr h]
    · simp [h, mt hcond.mp h]
  rwa [heq] at hred

/-- Primitive-recursion step for `Nat.sqrt`: `Nat.sqrt (k + 1)` increments `Nat.sqrt k`
iff `(Nat.sqrt k + 1)^2 ≤ k + 1`. -/
private theorem nat_sqrt_succ_eq (k : Nat) :
    Nat.sqrt (k + 1) =
      if (Nat.sqrt k + 1) * (Nat.sqrt k + 1) - (k + 1) = 0 then
        Nat.sqrt k + 1
      else
        Nat.sqrt k := by
  have hle : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hlt : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  by_cases h : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ≤ k + 1
  · have hsub : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) - (k + 1) = 0 := by omega
    simp only [hsub, ↓reduceIte]
    have heq : k + 1 = (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by omega
    rw [heq, Nat.sqrt_eq]
  · have hsub : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) - (k + 1) ≠ 0 := by omega
    simp only [hsub, ↓reduceIte]
    have h1 : Nat.sqrt k ≤ Nat.sqrt (k + 1) := Nat.sqrt_le_sqrt (Nat.le_succ k)
    have h2 : Nat.sqrt (k + 1) < Nat.sqrt k + 1 :=
      Nat.sqrt_lt'.mpr (by rw [Nat.pow_two]; exact Nat.lt_of_not_ge h)
    omega

/-- System `T` integer square-root term representing `Nat.sqrt`. -/
def sqrtTerm : Term [] (.arr .nat .nat) :=
  .lam (.natRec .zero
    (.lam (.lam
      (.app
        (.app
          (.app (liftCtx ifZeroTerm)
            (.app (.app (liftCtx subTerm)
                (.app (.app (liftCtx mulTerm) (.succ (.var .vz))) (.succ (.var .vz))))
              (.succ (.var (.vs .vz)))))
          (.succ (.var .vz)))
        (.var .vz))))
    (.var .vz))

/-- `sqrtTerm` represents `Nat.sqrt`. -/
theorem sqrtTerm_represents : Represents1 sqrtTerm Nat.sqrt := by
  let stepFn : Term [] (.arr .nat (.arr .nat .nat)) :=
    .lam (.lam
      (.app
        (.app
          (.app (liftCtx ifZeroTerm)
            (.app (.app (liftCtx subTerm)
                (.app (.app (liftCtx mulTerm) (.succ (.var .vz))) (.succ (.var .vz))))
              (.succ (.var (.vs .vz)))))
          (.succ (.var .vz)))
        (.var .vz)))
  intro n
  have h1 : Step (.app sqrtTerm (numeral n)) (.natRec .zero stepFn (numeral n)) :=
    step_beta_eq (by simp [stepFn, subst0, subst, substSingle, subst_liftCtx])
  have hrec : ∀ k : Nat, MultiStep (.natRec .zero stepFn (numeral k)) (numeral (Nat.sqrt k)) := by
    intro k
    induction k with
    | zero =>
        exact MultiStep.single (Step.iotaZero .zero stepFn)
    | succ k ih =>
        have hiota : Step (.natRec .zero stepFn (.succ (numeral k)))
            (.app (.app stepFn (numeral k)) (.natRec .zero stepFn (numeral k))) :=
          .iotaSucc _ _ _
        have hstepFn : ∀ a : Nat, MultiStep (.app (.app stepFn (numeral k)) (numeral a))
            (numeral (if (a + 1) * (a + 1) - (k + 1) = 0 then a + 1 else a)) := by
          intro a
          have hb1 : Step (.app stepFn (numeral k))
              (.lam
                (.app
                  (.app
                    (.app (liftCtx ifZeroTerm)
                      (.app (.app (liftCtx subTerm)
                          (.app (.app (liftCtx mulTerm) (.succ (.var .vz))) (.succ (.var .vz))))
                        (.succ (numeral k))))
                    (.succ (.var .vz)))
                  (.var .vz))) :=
            step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx])
          have hb2 : Step (Γ := []) (.app (.lam
                (.app
                  (.app
                    (.app (liftCtx ifZeroTerm)
                      (.app (.app (liftCtx subTerm)
                          (.app (.app (liftCtx mulTerm) (.succ (.var .vz))) (.succ (.var .vz))))
                        (.succ (numeral k))))
                    (.succ (.var .vz)))
                  (.var .vz))) (numeral a))
              (.app
                (.app
                  (.app ifZeroTerm
                    (.app (.app subTerm
                        (.app (.app mulTerm (numeral (a + 1))) (numeral (a + 1))))
                      (numeral (k + 1))))
                  (numeral (a + 1)))
                (numeral a)) :=
            step_beta_eq (by
              simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil, numeral])
          have hcond : MultiStep
              (.app (.app subTerm (.app (.app mulTerm (numeral (a + 1))) (numeral (a + 1))))
                (numeral (k + 1)))
              (numeral ((a + 1) * (a + 1) - (k + 1))) :=
            (MultiStep.appL (numeral (k + 1))
              (MultiStep.appR subTerm (mulTerm_eval_eq_mul (a + 1) (a + 1)))).trans
              (subTerm_eval_eq_sub ((a + 1) * (a + 1)) (k + 1))
          exact (MultiStep.step (.appL (numeral a) hb1) (.step hb2
            (MultiStep.appL (numeral a) (MultiStep.appL (numeral (a + 1))
              (MultiStep.appR ifZeroTerm hcond))))).trans
            (ifZeroTerm_represents ((a + 1) * (a + 1) - (k + 1)) (a + 1) a)
        have hgo := (MultiStep.step hiota (MultiStep.appR _ ih)).trans (hstepFn (Nat.sqrt k))
        rw [nat_sqrt_succ_eq k]
        exact hgo
  exact .step h1 (hrec n)

/-- System `T` unpair-left term representing `fun n => (Nat.unpair n).1`. -/
def leftTerm : Term [] (.arr .nat .nat) :=
  .lam
    (.app
      (.lam
        (.app
          (.lam
            (.app
              (.app
                (.app (liftCtx ifZeroTerm)
                  (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (.var (.vs .vz))))
                (.var .vz))
              (.var (.vs .vz))))
          (.app (.app (liftCtx subTerm) (.var (.vs .vz)))
            (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))))
      (.app (liftCtx sqrtTerm) (.var .vz)))

/-- `leftTerm` represents `fun n => (Nat.unpair n).1`. -/
theorem leftTerm_represents : Represents1 leftTerm (fun n => (Nat.unpair n).1) := by
  intro n
  let s := Nat.sqrt n
  let r := n - s * s
  have h1 : Step (.app leftTerm (numeral n))
      (.app
        (.lam
          (.app
            (.lam
              (.app
                (.app
                  (.app (liftCtx ifZeroTerm)
                    (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (.var (.vs .vz))))
                  (.var .vz))
                (.var (.vs .vz))))
            (.app (.app (liftCtx subTerm) (numeral n))
              (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))))
        (.app sqrtTerm (numeral n))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  have h2 : Step (Γ := []) (.app
        (.lam
          (.app
            (.lam
              (.app
                (.app
                  (.app (liftCtx ifZeroTerm)
                    (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (.var (.vs .vz))))
                  (.var .vz))
                (.var (.vs .vz))))
            (.app (.app (liftCtx subTerm) (numeral n))
              (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))))
        (numeral s))
      (.app
        (.lam
          (.app
            (.app
              (.app (liftCtx ifZeroTerm)
                (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (numeral s)))
              (.var .vz))
            (numeral s)))
        (.app (.app subTerm (numeral n)) (.app (.app mulTerm (numeral s)) (numeral s)))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil])
  have hr : MultiStep (.app (.app subTerm (numeral n))
      (.app (.app mulTerm (numeral s)) (numeral s))) (numeral r) :=
    (MultiStep.appR (.app subTerm (numeral n)) (mulTerm_eval_eq_mul s s)).trans
      (subTerm_eval_eq_sub n (s * s))
  have h3 : Step (Γ := []) (.app
        (.lam
          (.app
            (.app
              (.app (liftCtx ifZeroTerm)
                (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (numeral s)))
              (.var .vz))
            (numeral s)))
        (numeral r))
      (.app (.app (.app ifZeroTerm (.app (.app subTerm (numeral (r + 1))) (numeral s)))
        (numeral r)) (numeral s)) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil, numeral])
  have hred :=
    (MultiStep.step h1 ((MultiStep.appR _ (sqrtTerm_represents n)).trans
      (.step h2 ((MultiStep.appR _ hr).trans
        (.step h3 (MultiStep.appL (numeral s) (MultiStep.appL (numeral r)
          (MultiStep.appR ifZeroTerm (subTerm_eval_eq_sub (r + 1) s))))))))).trans
      (ifZeroTerm_represents ((r + 1) - s) r s)
  dsimp only at hred
  have hcond : ((r + 1) - s = 0) ↔ (r < s) := by omega
  have heq : (if (r + 1) - s = 0 then r else s) = (Nat.unpair n).1 := by
    dsimp [Nat.unpair]
    change (if (r + 1) - s = 0 then r else s) = (if r < s then (r, s) else (s, r - s)).1
    by_cases h : r < s
    · simp [h, hcond.mpr h]
    · simp [h, mt hcond.mp h]
  rwa [heq] at hred

/-- System `T` unpair-right term representing `fun n => (Nat.unpair n).2`. -/
def rightTerm : Term [] (.arr .nat .nat) :=
  .lam
    (.app
      (.lam
        (.app
          (.lam
            (.app
              (.app
                (.app (liftCtx ifZeroTerm)
                  (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (.var (.vs .vz))))
                (.var (.vs .vz)))
              (.app (.app (liftCtx subTerm) (.var .vz)) (.var (.vs .vz)))))
          (.app (.app (liftCtx subTerm) (.var (.vs .vz)))
            (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))))
      (.app (liftCtx sqrtTerm) (.var .vz)))

/-- `rightTerm` represents `fun n => (Nat.unpair n).2`. -/
theorem rightTerm_represents : Represents1 rightTerm (fun n => (Nat.unpair n).2) := by
  intro n
  let s := Nat.sqrt n
  let r := n - s * s
  have h1 : Step (.app rightTerm (numeral n))
      (.app
        (.lam
          (.app
            (.lam
              (.app
                (.app
                  (.app (liftCtx ifZeroTerm)
                    (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (.var (.vs .vz))))
                  (.var (.vs .vz)))
                (.app (.app (liftCtx subTerm) (.var .vz)) (.var (.vs .vz)))))
            (.app (.app (liftCtx subTerm) (numeral n))
              (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))))
        (.app sqrtTerm (numeral n))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  have h2 : Step (Γ := []) (.app
        (.lam
          (.app
            (.lam
              (.app
                (.app
                  (.app (liftCtx ifZeroTerm)
                    (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (.var (.vs .vz))))
                  (.var (.vs .vz)))
                (.app (.app (liftCtx subTerm) (.var .vz)) (.var (.vs .vz)))))
            (.app (.app (liftCtx subTerm) (numeral n))
              (.app (.app (liftCtx mulTerm) (.var .vz)) (.var .vz)))))
        (numeral s))
      (.app
        (.lam
          (.app
            (.app
              (.app (liftCtx ifZeroTerm)
                (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (numeral s)))
              (numeral s))
            (.app (.app (liftCtx subTerm) (.var .vz)) (numeral s))))
        (.app (.app subTerm (numeral n)) (.app (.app mulTerm (numeral s)) (numeral s)))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil])
  have hr : MultiStep (.app (.app subTerm (numeral n))
      (.app (.app mulTerm (numeral s)) (numeral s))) (numeral r) :=
    (MultiStep.appR (.app subTerm (numeral n)) (mulTerm_eval_eq_mul s s)).trans
      (subTerm_eval_eq_sub n (s * s))
  have h3 : Step (Γ := []) (.app
        (.lam
          (.app
            (.app
              (.app (liftCtx ifZeroTerm)
                (.app (.app (liftCtx subTerm) (.succ (.var .vz))) (numeral s)))
              (numeral s))
            (.app (.app (liftCtx subTerm) (.var .vz)) (numeral s))))
        (numeral r))
      (.app (.app (.app ifZeroTerm (.app (.app subTerm (numeral (r + 1))) (numeral s)))
        (numeral s)) (.app (.app subTerm (numeral r)) (numeral s))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil, numeral])
  have hred :=
    (MultiStep.step h1 ((MultiStep.appR _ (sqrtTerm_represents n)).trans
      (.step h2 ((MultiStep.appR _ hr).trans
        (.step h3 (MultiStep.app
          (MultiStep.appL (numeral s) (MultiStep.appR ifZeroTerm (subTerm_eval_eq_sub (r + 1) s)))
          (subTerm_eval_eq_sub r s))))))).trans
      (ifZeroTerm_represents ((r + 1) - s) s (r - s))
  dsimp only at hred
  have hcond : ((r + 1) - s = 0) ↔ (r < s) := by omega
  have heq : (if (r + 1) - s = 0 then s else r - s) = (Nat.unpair n).2 := by
    dsimp [Nat.unpair]
    change (if (r + 1) - s = 0 then s else r - s) = (if r < s then (r, s) else (s, r - s)).2
    by_cases h : r < s
    · simp [h, hcond.mpr h]
    · simp [h, mt hcond.mp h]
  rwa [heq] at hred

/-- System `T` primitive-recursion combinator representing `Nat.Primrec.prec`. -/
def precTerm (f g : Term [] (.arr .nat .nat)) : Term [] (.arr .nat .nat) :=
  .lam
    (.app
      (.lam
        (.natRec
          (.app (liftCtx f) (.var .vz))
          (.lam (.lam
            (.app (liftCtx g)
              (.app (.app (liftCtx pairTerm) (.var (.vs (.vs .vz))))
                (.app (.app (liftCtx pairTerm) (.var (.vs .vz))) (.var .vz))))))
          (.app (liftCtx rightTerm) (.var (.vs .vz)))))
      (.app (liftCtx leftTerm) (.var .vz)))

/-- `precTerm f g` represents `Nat.Primrec.prec` applied to `F` and `G`. -/
theorem precTerm_represents {f g : Term [] (.arr .nat .nat)} {F G : Nat → Nat}
    (hf : Represents1 f F) (hg : Represents1 g G) :
    Represents1 (precTerm f g)
      (Nat.unpaired fun z n => n.rec (F z) fun y IH => G (Nat.pair z (Nat.pair y IH))) := by
  intro p
  let z := (Nat.unpair p).1
  let n := (Nat.unpair p).2
  have h1 : Step (.app (precTerm f g) (numeral p))
      (.app
        (.lam
          (.natRec
            (.app (liftCtx f) (.var .vz))
            (.lam (.lam
              (.app (liftCtx g)
                (.app (.app (liftCtx pairTerm) (.var (.vs (.vs .vz))))
                  (.app (.app (liftCtx pairTerm) (.var (.vs .vz))) (.var .vz))))))
            (.app (liftCtx rightTerm) (numeral p))))
        (.app leftTerm (numeral p))) :=
    step_beta_eq (by
      simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  let stepFn : Term [] (.arr .nat (.arr .nat .nat)) :=
    .lam (.lam
      (.app (liftCtx g)
        (.app (.app (liftCtx pairTerm) (numeral z))
          (.app (.app (liftCtx pairTerm) (.var (.vs .vz))) (.var .vz)))))
  have h2 : Step (Γ := []) (.app
        (.lam
          (.natRec
            (.app (liftCtx f) (.var .vz))
            (.lam (.lam
              (.app (liftCtx g)
                (.app (.app (liftCtx pairTerm) (.var (.vs (.vs .vz))))
                  (.app (.app (liftCtx pairTerm) (.var (.vs .vz))) (.var .vz))))))
            (.app (liftCtx rightTerm) (numeral p))))
        (numeral z))
      (.natRec (.app f (numeral z)) stepFn (.app rightTerm (numeral p))) :=
    step_beta_eq (by
      simp [stepFn, subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil])
  have hrec : ∀ k : Nat,
      MultiStep (.natRec (.app f (numeral z)) stepFn (numeral k))
        (numeral (Nat.rec (motive := fun _ => Nat) (F z)
          (fun y IH => G (Nat.pair z (Nat.pair y IH))) k)) := by
    intro k
    induction k with
    | zero =>
        exact .step (.iotaZero _ _) (hf z)
    | succ k ih =>
        have hiota : Step (.natRec (.app f (numeral z)) stepFn (.succ (numeral k)))
            (.app (.app stepFn (numeral k)) (.natRec (.app f (numeral z)) stepFn (numeral k))) :=
          .iotaSucc _ _ _
        let ihVal : Nat :=
          Nat.rec (motive := fun _ => Nat) (F z) (fun y IH => G (Nat.pair z (Nat.pair y IH))) k
        have hb1 : Step (.app stepFn (numeral k))
            (.lam
              (.app (liftCtx g)
                (.app (.app (liftCtx pairTerm) (numeral z))
                  (.app (.app (liftCtx pairTerm) (numeral k)) (.var .vz))))) :=
          step_beta_eq (by
            simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx])
        have hb2 : Step (Γ := []) (.app (.lam
              (.app (liftCtx g)
                (.app (.app (liftCtx pairTerm) (numeral z))
                  (.app (.app (liftCtx pairTerm) (numeral k)) (.var .vz)))))
              (numeral ihVal))
            (.app g (.app (.app pairTerm (numeral z))
              (.app (.app pairTerm (numeral k)) (numeral ihVal)))) :=
          step_beta_eq (by
            simp [subst0, subst, substSingle, subst_numeral, subst_liftCtx, liftCtx_nil])
        have hpair : MultiStep
            (.app (.app pairTerm (numeral z))
              (.app (.app pairTerm (numeral k)) (numeral ihVal)))
            (numeral (Nat.pair z (Nat.pair k ihVal))) :=
          (MultiStep.appR (.app pairTerm (numeral z)) (pairTerm_represents k ihVal)).trans
            (pairTerm_represents z (Nat.pair k ihVal))
        exact (MultiStep.step hiota (MultiStep.appR _ ih)).trans
          (.step (.appL (numeral ihVal) hb1) (.step hb2
            ((MultiStep.appR g hpair).trans (hg (Nat.pair z (Nat.pair k ihVal))))))
  exact (MultiStep.step h1 (MultiStep.appR _ (leftTerm_represents p))).trans
    (.step h2 ((MultiStep.natRecN _ _ (rightTerm_represents p)).trans (hrec n)))

/-- **Every Primitive Recursive Function is Definable in Gödel's System `T`
(`primrec_implies_systemTDefinable`):** Every `Nat.Primrec` function `f : Nat → Nat`
is represented by a closed (and hence strongly normalizing) System `T` term. -/
theorem primrec_implies_systemTDefinable {f : Nat → Nat} (hf : Nat.Primrec f) :
    SystemTDefinable1 f := by
  induction hf with
  | zero => exact ⟨zeroTerm, zeroTerm_represents⟩
  | succ => exact ⟨succTerm, succTerm_represents⟩
  | left => exact ⟨leftTerm, leftTerm_represents⟩
  | right => exact ⟨rightTerm, rightTerm_represents⟩
  | pair _ _ ihf ihg =>
      obtain ⟨tf, htf⟩ := ihf
      obtain ⟨tg, htg⟩ := ihg
      exact ⟨app2Of1Term pairTerm tf tg, app2Of1Term_represents pairTerm_represents htf htg⟩
  | comp _ _ ihf ihg =>
      obtain ⟨tf, htf⟩ := ihf
      obtain ⟨tg, htg⟩ := ihg
      exact ⟨comp1Term tf tg, comp1Term_represents htf htg⟩
  | prec _ _ ihf ihg =>
      obtain ⟨tf, htf⟩ := ihf
      obtain ⟨tg, htg⟩ := ihg
      exact ⟨precTerm tf tg, precTerm_represents htf htg⟩

/-- Equivalence bridge for Mathlib's `Primrec` on `Nat → Nat`. -/
theorem mathlib_primrec_implies_systemTDefinable {f : Nat → Nat} (hf : Primrec f) :
    SystemTDefinable1 f :=
  primrec_implies_systemTDefinable (Primrec.nat_iff.mp hf)

/-! ## Section 4: Flagship Theorem 2 — Ackermann in System `T` (`PR ⊊ System T`) -/

/-- Base function `ack 0 = λ n. succ n` for Gödel's higher-order System `T` Ackermann
definition. -/
def ackBase : Term [] (.arr .nat .nat) :=
  .lam (.succ (.var .vz))

/-- Higher-order iterator functional `ackIter : (nat → nat) → (nat → nat)` defined by
`ackIter f = λ n. natRec (f 1) (λ _ acc. f acc) n`, turning `ack m` into `ack (m + 1)`. -/
def ackIter : Term [] (.arr (.arr .nat .nat) (.arr .nat .nat)) :=
  .lam (.lam (.natRec
    (.app (.var (.vs .vz)) (.succ .zero))
    (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz))))
    (.var .vz)))

/-- Step functional `ackStep : nat → (nat → nat) → (nat → nat)` ignoring the index and
applying `ackIter`. -/
def ackStep : Term [] (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat))) :=
  .lam (liftCtx ackIter)

/-- **Gödel's Higher-Order System `T` Ackermann Term (`ackTerm`):**
Uses primitive recursion at arrow type `.arr .nat .nat` (`natRec ackBase ackStep m`),
representing the exact Ackermann–Péter function `ack : Nat → Nat → Nat`. -/
def ackTerm : Term [] (.arr .nat (.arr .nat .nat)) :=
  .lam (.natRec (liftCtx ackBase) (liftCtx ackStep) (.var .vz))

/-- Diagonal Ackermann term `ackDiagTerm = λ n. ackTerm n n` representing `n ↦ ack n n`. -/
def ackDiagTerm : Term [] (.arr .nat .nat) :=
  .lam (.app (.app (liftCtx ackTerm) (.var .vz)) (.var .vz))

/-- Evaluation lemma for the higher-order iterator `ackIter`: if `f : Term [] (.arr .nat .nat)`
represents `g : Nat → Nat`, then `ackIter f` represents `Nat.rec (g 1) (fun _ acc => g acc)`. -/
theorem ackIter_represents {f : Term [] (.arr .nat .nat)} {g : Nat → Nat}
    (hf : Represents1 f g) :
    ∀ n : Nat,
      MultiStep (.app (.app ackIter f) (numeral n))
        (numeral (Nat.rec (g 1) (fun _ acc => g acc) n)) := by
  intro n
  let recBody : Term [.nat] .nat :=
    .natRec (.app (liftCtx f) (.succ .zero))
      (.lam (.lam (.app (liftCtx f) (.var .vz)))) (.var .vz)
  have hwk1 : wk (σ := .nat) f = liftCtx (Γ := [.nat]) f := by
    dsimp [wk, liftCtx]
    exact ren_ext (fun {α} (x : Var [] α) => nomatch x) f
  have hb1 : Step (.app ackIter f) (.lam recBody) :=
    step_beta_eq (by
      simp [recBody, subst0, subst, substSingle, hwk1])
  have hb2 : Step (.app (.lam recBody) (numeral n))
      (.natRec (.app f (.succ .zero)) (.lam (.lam (.app (liftCtx f) (.var .vz)))) (numeral n)) :=
    step_beta_eq (by simp [recBody, subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  have hrec : ∀ k : Nat,
      MultiStep
        (.natRec (.app f (.succ .zero)) (.lam (.lam (.app (liftCtx f) (.var .vz)))) (numeral k))
        (numeral (Nat.rec (g 1) (fun _ acc => g acc) k)) := by
    intro k
    induction k with
    | zero =>
        exact .step (.iotaZero _ _) (hf 1)
    | succ k ih =>
        let rTerm :=
          Term.natRec (.app f (.succ .zero)) (.lam (.lam (.app (liftCtx f) (.var .vz)))) (numeral k)
        have hiota : Step (.natRec (.app f (.succ .zero))
            (.lam (.lam (.app (liftCtx f) (.var .vz)))) (.succ (numeral k)))
            (.app (.app (.lam (.lam (.app (liftCtx f) (.var .vz)))) (numeral k)) rTerm) :=
          .iotaSucc _ _ _
        have hs1 : Step (Γ := []) (.app (.lam (.lam (.app (liftCtx f) (.var .vz)))) (numeral k))
            (.lam (.app (liftCtx f) (.var .vz))) :=
          step_beta_eq (by simp [subst0, subst, subst_liftCtx])
        have hs2 : Step (.app (.lam (.app (liftCtx f) (.var .vz))) rTerm) (.app f rTerm) :=
          step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
        exact (MultiStep.step hiota
          (.step (.appL rTerm hs1) (.step hs2 (MultiStep.appR f ih)))).trans
          (hf (Nat.rec (g 1) (fun _ acc => g acc) k))
  exact .step (.appL (numeral n) hb1) (.step hb2 (hrec n))

/-- Exact Ackermann-function evaluation theorem for `natRec ackBase ackStep (numeral m)`. -/
private theorem ackFun_represents :
    ∀ m : Nat, Represents1 (.natRec ackBase ackStep (numeral m)) (ack m)
  | 0 => fun n => by
      have hiota : Step (.natRec ackBase ackStep .zero) ackBase := .iotaZero _ _
      have hb : Step (.app ackBase (numeral n)) (.succ (numeral n)) := .beta _ _
      simpa [ack, numeral] using MultiStep.step (.appL (numeral n) hiota) (.single hb)
  | m + 1 => fun n => by
      have ih : Represents1 (.natRec ackBase ackStep (numeral m)) (ack m) := ackFun_represents m
      have hiota : Step (.natRec ackBase ackStep (.succ (numeral m)))
          (.app (.app ackStep (numeral m)) (.natRec ackBase ackStep (numeral m))) :=
        .iotaSucc _ _ _
      have hstep : Step (.app ackStep (numeral m)) ackIter :=
        step_beta_eq (subst0_liftCtx_nil ackIter (numeral m))
      have hrecEq : ∀ k : Nat, Nat.rec (ack m 1) (fun _ acc => ack m acc) k = ack (m + 1) k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk => simp [ihk]
      have hiter := ackIter_represents ih n
      rw [hrecEq n] at hiter
      exact .step (.appL (numeral n) hiota) (.step (.appL (numeral n) (.appL _ hstep)) hiter)

/-- **Ackermann Representation Theorem (`ackTerm_eval_eq_ack`):**
Gödel's higher-order System `T` term `ackTerm` evaluates on every pair of numerals
`(numeral m, numeral n)` to `numeral (ack m n)` under full small-step `β`+`ι` reduction. -/
theorem ackTerm_eval_eq_ack : Represents2 ackTerm ack := by
  intro m n
  have h1 : Step (.app ackTerm (numeral m)) (.natRec ackBase ackStep (numeral m)) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  exact .step (.appL (numeral n) h1) (ackFun_represents m n)

/-- `ackDiagTerm` represents the diagonal Ackermann function `n ↦ ack n n`. -/
theorem ackDiagTerm_eval_eq_ack_self : Represents1 ackDiagTerm (fun n => ack n n) := by
  intro n
  have h1 : Step (.app ackDiagTerm (numeral n))
      (.app (.app ackTerm (numeral n)) (numeral n)) :=
    step_beta_eq (by simp [subst0, subst, substSingle, subst_liftCtx, liftCtx_nil])
  exact .step h1 (ackTerm_eval_eq_ack n n)

/-- **Strict Expressive-Power Separation (`tait67_primrec_strict_subset_systemT`,
`PR ⊊ System T` with Universal Strong Normalization):**
1. Every primitive recursive function `f : Nat → Nat` is System `T`-definable.
2. Both `ack` (binary) and `n ↦ ack n n` (unary) are System `T`-definable via strongly
   normalizing terms `ackTerm` and `ackDiagTerm`.
3. Neither `ack` nor `n ↦ ack n n` is primitive recursive (`¬ Primrec₂ ack`,
   `¬ Primrec (fun n => ack n n)`), and every primitive recursive function is strictly
   dominated by `ack m` for some `m`. -/
theorem tait67_primrec_strict_subset_systemT :
    (∀ f : Nat → Nat, Primrec f → SystemTDefinable1 f) ∧
    (SystemTDefinable2 ack ∧ ¬ Primrec₂ ack) ∧
    (SystemTDefinable1 (fun n => ack n n) ∧ ¬ Primrec (fun n => ack n n)) ∧
    (SN ackTerm ∧ SN ackDiagTerm ∧
      ∀ m n : Nat, SN (.app (.app ackTerm (numeral m)) (numeral n))) ∧
    (∀ f : Nat → Nat, Nat.Primrec f → ∃ m : Nat, ∀ n : Nat, f n < ack m n) :=
  ⟨fun _ hf => mathlib_primrec_implies_systemTDefinable hf,
   ⟨⟨ackTerm, ackTerm_eval_eq_ack⟩, not_primrec₂_ack⟩,
   ⟨⟨ackDiagTerm, ackDiagTerm_eval_eq_ack_self⟩, not_primrec_ack_self⟩,
   ⟨tait67_systemT_strong_normalization ackTerm,
    tait67_systemT_strong_normalization ackDiagTerm,
    fun m n => tait67_systemT_strong_normalization (.app (.app ackTerm (numeral m)) (numeral n))⟩,
   fun _ hf => exists_lt_ack_of_nat_primrec hf⟩

/-! ## Section 5: Untyped Divergence Sharpness (`Ω = (λ x. x x) (λ x. x x)`) -/

/-- Untyped de Bruijn `λ`-calculus terms (extended with numeral/recursor erasure targets
so type erasure from System `T` is total). -/
inductive UTerm : Type where
  | var : Nat → UTerm
  | lam : UTerm → UTerm
  | app : UTerm → UTerm → UTerm
  | zero : UTerm
  | succ : UTerm → UTerm
  | natRec : UTerm → UTerm → UTerm → UTerm
  deriving DecidableEq, Repr

/-- Capture-avoiding de Bruijn index shift `uShift d c t` for untyped terms. -/
def uShift (d c : Nat) : UTerm → UTerm
  | .var k => if k < c then .var k else .var (k + d)
  | .lam t => .lam (uShift d (c + 1) t)
  | .app t₁ t₂ => .app (uShift d c t₁) (uShift d c t₂)
  | .zero => .zero
  | .succ t => .succ (uShift d c t)
  | .natRec z s n => .natRec (uShift d c z) (uShift d c s) (uShift d c n)

/-- Capture-avoiding single-variable substitution `uSubst j s t` replacing de Bruijn
index `j` with `s` and decrementing indices strictly above `j`. -/
def uSubst (j : Nat) (s : UTerm) : UTerm → UTerm
  | .var k =>
      if k = j then s
      else if j < k then .var (k - 1)
      else .var k
  | .lam t => .lam (uSubst (j + 1) (uShift 1 0 s) t)
  | .app t₁ t₂ => .app (uSubst j s t₁) (uSubst j s t₂)
  | .zero => .zero
  | .succ t => .succ (uSubst j s t)
  | .natRec z f n => .natRec (uSubst j s z) (uSubst j s f) (uSubst j s n)

/-- Small-step `β`-reduction on untyped `λ`-terms. -/
inductive UStep : UTerm → UTerm → Prop where
  | beta (t u : UTerm) : UStep (.app (.lam t) u) (uSubst 0 u t)
  | lam {t t' : UTerm} : UStep t t' → UStep (.lam t) (.lam t')
  | appL {t₁ t₁' : UTerm} (t₂ : UTerm) : UStep t₁ t₁' → UStep (.app t₁ t₂) (.app t₁' t₂)
  | appR (t₁ : UTerm) {t₂ t₂' : UTerm} : UStep t₂ t₂' → UStep (.app t₁ t₂) (.app t₁ t₂')

/-- Strong normalization predicate for the untyped `λ`-calculus. -/
def USN (t : UTerm) : Prop :=
  Acc (fun t' t => UStep t t') t

/-- Exact `k`-step reduction relation in the untyped `λ`-calculus. -/
inductive UMultiStepN : Nat → UTerm → UTerm → Prop where
  | zero (t : UTerm) : UMultiStepN 0 t t
  | succ {k : Nat} {t₁ t₂ t₃ : UTerm} :
      UStep t₁ t₂ → UMultiStepN k t₂ t₃ → UMultiStepN (k + 1) t₁ t₃

/-- The self-application combinator `δ = λ x. x x` in untyped de Bruijn syntax. -/
def deltaTerm : UTerm :=
  .lam (.app (.var 0) (.var 0))

/-- The canonical diverging untyped `λ`-term `Ω = (λ x. x x) (λ x. x x)`. -/
def omegaTerm : UTerm :=
  .app deltaTerm deltaTerm

/-- **`Ω` Self-Loop (`omega_self_step`):** `Ω` reduces in one `β`-step back to itself. -/
theorem omega_self_step : UStep omegaTerm omegaTerm := by
  change UStep (.app (.lam (.app (.var 0) (.var 0))) deltaTerm)
    (uSubst 0 deltaTerm (.app (.var 0) (.var 0)))
  exact UStep.beta (.app (.var 0) (.var 0)) deltaTerm

/-- **`Ω` Fails Strong Normalization (`omega_not_sn`):** Because `Ω →β Ω`, `Ω` is not
strongly normalizing in the untyped `λ`-calculus. -/
theorem omega_not_sn : ¬ USN omegaTerm := by
  intro h
  suffices ∀ t : UTerm, USN t → t ≠ omegaTerm from this omegaTerm h rfl
  intro t ht
  induction ht with
  | intro x _ ih =>
      intro hx
      subst hx
      exact ih omegaTerm omega_self_step rfl

/-- **`Ω` Exhibits Arbitrarily Long Reductions (`omega_infinite_reduction`):**
For every `k : Nat`, there is a `k`-step `β`-reduction sequence from `Ω` to `Ω`. -/
theorem omega_infinite_reduction : ∀ k : Nat, UMultiStepN k omegaTerm omegaTerm
  | 0 => .zero omegaTerm
  | k + 1 => .succ omega_self_step (omega_infinite_reduction k)

/-- Convert a typed de Bruijn variable `Var Γ τ` to its raw `Nat` index. -/
def varToNat : ∀ {Γ : Ctx} {τ : Ty}, Var Γ τ → Nat
  | _, _, .vz => 0
  | _, _, .vs x => varToNat x + 1

/-- Injectivity of `varToNat` at equal context: two variables in the same context with the
same de Bruijn index necessarily have the same finite type. -/
theorem var_ty_eq_of_varToNat_eq {Γ : Ctx} :
    ∀ {τ₁ τ₂ : Ty} {x : Var Γ τ₁} {y : Var Γ τ₂},
      varToNat x = varToNat y → τ₁ = τ₂
  | _, _, .vz, .vz, _ => rfl
  | _, _, .vz, .vs _, h => Nat.noConfusion h
  | _, _, .vs _, .vz, h => Nat.noConfusion h
  | _, _, .vs _, .vs _, h => var_ty_eq_of_varToNat_eq (Nat.succ.inj h)

/-- Type erasure from intrinsically-typed System `T` terms to untyped `UTerm`. -/
def erase : ∀ {Γ : Ctx} {τ : Ty}, Term Γ τ → UTerm
  | _, _, .var x => .var (varToNat x)
  | _, _, .lam b => .lam (erase b)
  | _, _, .app t₁ t₂ => .app (erase t₁) (erase t₂)
  | _, _, .zero => .zero
  | _, _, .succ n => .succ (erase n)
  | _, _, .natRec z s n => .natRec (erase z) (erase s) (erase n)

/-- **Simple Untypability of `δ = λ x. x x` (`delta_untypable`):**
No well-typed System `T` term `t : Term Γ τ` erases to `deltaTerm = λ x. x x` (since
typing `x x` requires `σ = arr σ α`, contradicting `ty_ne_arr_left`). -/
theorem delta_untypable {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : erase t ≠ deltaTerm := by
  intro h
  cases t with
  | lam b =>
      dsimp [erase, deltaTerm] at h
      injection h with hb
      cases b with
      | app t₁ t₂ =>
          dsimp [erase] at hb
          injection hb with h₁ h₂
          cases t₁ with
          | var x =>
              cases t₂ with
              | var y =>
                  dsimp [erase] at h₁ h₂
                  injection h₁ with hx
                  injection h₂ with hy
                  have hty := var_ty_eq_of_varToNat_eq (hx.trans hy.symm)
                  exact ty_ne_arr_left _ _ hty.symm
              | lam _ | app _ _ | zero | succ _ | natRec _ _ _ => exact nomatch h₂
          | lam _ | app _ _ | natRec _ _ _ => exact nomatch h₁
      | var _ | lam _ | zero | succ _ | natRec _ _ _ => exact nomatch hb
  | var _ | app _ _ | zero | succ _ | natRec _ _ _ => exact nomatch h

/-- **Simple Untypability of `Ω = (λ x. x x) (λ x. x x)` (`omega_untypable`):**
No well-typed System `T` term `t : Term Γ τ` erases to `omegaTerm`. -/
theorem omega_untypable {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : erase t ≠ omegaTerm := by
  intro h
  cases t with
  | app t₁ _ =>
      dsimp [erase, omegaTerm] at h
      injection h with h₁ _
      exact delta_untypable t₁ h₁
  | var _ | lam _ | zero | succ _ | natRec _ _ _ => exact nomatch h

/-! ## Section 6: Kernel-Verified Concrete Reduction Traces (`decide`) -/

/-- Kernel-verified reduction trace: `addTerm (numeral 2) (numeral 3)` evaluates to
`numeral 5` in at most `20` leftmost-outermost steps. -/
theorem addTerm_2_3_trace :
    evalSteps 20 (.app (.app addTerm (numeral 2)) (numeral 3)) = numeral 5 := by
  decide

/-- Sound `MultiStep` corollary from `addTerm_2_3_trace`. -/
theorem addTerm_2_3_multiStep :
    MultiStep (.app (.app addTerm (numeral 2)) (numeral 3)) (numeral 5) :=
  addTerm_2_3_trace ▸ evalSteps_multiStep 20 (.app (.app addTerm (numeral 2)) (numeral 3))

/-- Kernel-verified reduction trace: `ackTerm (numeral 2) (numeral 2)` evaluates to
`numeral 7` in at most `200` leftmost-outermost steps. -/
theorem ackTerm_2_2_trace :
    evalSteps 200 (.app (.app ackTerm (numeral 2)) (numeral 2)) = numeral 7 := by
  decide

/-- Sound `MultiStep` corollary from `ackTerm_2_2_trace`. -/
theorem ackTerm_2_2_multiStep :
    MultiStep (.app (.app ackTerm (numeral 2)) (numeral 2)) (numeral 7) :=
  ackTerm_2_2_trace ▸ evalSteps_multiStep 200 (.app (.app ackTerm (numeral 2)) (numeral 2))

/-- **Flagship Combined Theorem (`tait67_strong_normalization_and_sharpness`):**
Unites Tait's Strong Normalization Theorem for System `T` and `STLC`, unique canonical
numeral normal forms, the strict `PR ⊊ System T` separation via Gödel's higher-order
Ackermann term, untyped `Ω` divergence and untypability sharpness, and the kernel-verified
concrete traces `addTerm 2 3 = 5` and `ackTerm 2 2 = 7`. -/
theorem tait67_strong_normalization_and_sharpness :
    (∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), SN t) ∧
    (∀ (t : Term [] .nat),
      ∃ k : Nat, MultiStep t (numeral k) ∧ ∀ m : Nat, MultiStep t (numeral m) → m = k) ∧
    (∀ f : Nat → Nat, Primrec f → SystemTDefinable1 f) ∧
    (Represents2 ackTerm ack ∧ ¬ Primrec₂ ack) ∧
    (UStep omegaTerm omegaTerm ∧ ¬ USN omegaTerm ∧
      ∀ {Γ : Ctx} {τ : Ty} (t : Term Γ τ), erase t ≠ omegaTerm) ∧
    (evalSteps 20 (.app (.app addTerm (numeral 2)) (numeral 3)) = numeral 5 ∧
      evalSteps 200 (.app (.app ackTerm (numeral 2)) (numeral 2)) = numeral 7) :=
  ⟨fun t => tait67_systemT_strong_normalization t,
   tait67_canonical_numeral_nf,
   fun _ hf => mathlib_primrec_implies_systemTDefinable hf,
   ⟨ackTerm_eval_eq_ack, not_primrec₂_ack⟩,
   ⟨omega_self_step, omega_not_sn, fun t => omega_untypable t⟩,
   ⟨addTerm_2_3_trace, ackTerm_2_2_trace⟩⟩

end PNP.Tait67StrongNormalizationTheorem
