/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tait67SystemTAndReductionCore

/-!
# Tait's Computability Method: Strong Normalization Predicate, CR1–CR3, and `red_lam`/`red_rec`

This module formalizes W. W. Tait's logical-relation / reducibility method (Tait 1967,
*Intensional interpretations of functionals of finite type I*, *Journal of Symbolic Logic*
**32**(2):198–212, `doi:10.2307/2271658`) for Gödel's System `T` on top of the full
non-deterministic `β`+`ι` reduction calculus in `PNP.Tait67SystemTAndReductionCore`.

## Main Definitions

1. **Strong Normalization (`SN`):**
   - `SN t := Acc (fun t' t => Step t t') t`, capturing that EVERY reduction sequence
     starting from `t` terminates in finitely many steps regardless of reduction strategy.
   - Structural closure and inversion lemmas: `sn_of_step`, `sn_of_multiStep`, `sn_rename`,
     `sn_of_rename`, `sn_of_subst`, `sn_app_left`, `sn_app_right`, `sn_lam_inv`, `sn_lam`,
     `sn_succ_inv`, `sn_succ`, `sn_natRec_z`, `sn_natRec_s`, `sn_natRec_n`.
2. **Neutral Terms (`IsNeutral`):**
   - `IsNeutral`: elimination forms (`var`, `app`, `natRec`) that cannot introduce a top-level
     `β`-redex when placed in function position of an application.
3. **Tait's Reducibility Predicate (`Red τ t`):**
   - Defined by structural recursion on finite types `τ : Ty`:
     - `Red .nat t := SN t`,
     - `Red (.arr σ τ) t := ∀ u, Red σ u → Red τ (.app t u)`.
4. **Natural-Number Subterm-Reduction Order (`NatOrder`):**
   - `NatOrder`: well-founded combination of `Step` and immediate `succ`-subterm on
     strongly normalizing `nat` terms (`acc_natOrder_of_sn`), driving the nested induction
     for Gödel's higher-order recursor `red_rec`.

## Main Theorems

- **Tait's Three CR Properties (CR1–CR3):**
  - **CR1 (`red_implies_sn`):** `Red τ t → SN t`.
  - **CR2 (`red_step_closed`, `red_multiStep_closed`):** `Red τ t → Step t t' → Red τ t'`.
  - **CR3 (`red_of_neutral_steps`):** `IsNeutral t → (∀ t', Step t t' → Red τ t') → Red τ t`,
    yielding `red_var : Red τ (.var x)`.
- **Abstraction Reducibility (`red_lam`):** If `subst0 t u` is reducible for every
  reducible argument `u`, then `.lam t` is reducible (proved by nested well-founded
  induction on `SN t` and `SN u`).
- **Higher-Order Recursor Reducibility (`red_rec`):** For EVERY finite type `τ`, if `z`,
  `s`, and `n` are reducible, then `.natRec z s n` is reducible (proved by triple nested
  well-founded induction on `Acc NatOrder n`, `SN z`, and `SN s`).
-/

namespace PNP.Tait67ComputabilityMethodCore

open PNP.Tait67SystemTAndReductionCore

/-! ## Section 1: Strong Normalization (`SN`) and Structural Closure Lemmas -/

/-- Strong normalization predicate for Gödel's System `T`: `SN t` holds iff `t` is
accessible under the converse of full non-deterministic small-step `β`+`ι` reduction,
meaning every reduction path from `t` terminates in finitely many steps. -/
def SN {Γ : Ctx} {τ : Ty} (t : Term Γ τ) : Prop :=
  Acc (fun t' t => Step t t') t

/-- Introduction rule for `SN`: a term is strongly normalizing if all its one-step
reducts are strongly normalizing. -/
theorem sn_intro {Γ : Ctx} {τ : Ty} {t : Term Γ τ}
    (h : ∀ t' : Term Γ τ, Step t t' → SN t') : SN t :=
  Acc.intro t h

/-- Forward step closure of `SN`: every one-step reduct of a strongly normalizing term
is strongly normalizing. -/
theorem sn_of_step {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (ht : SN t) (hst : Step t t') : SN t' :=
  Acc.inv ht hst

/-- Forward multi-step closure of `SN`. -/
theorem sn_of_multiStep {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (ht : SN t) (hm : MultiStep t t') : SN t' := by
  induction hm with
  | refl _ => exact ht
  | step hst _ ih => exact ih (sn_of_step ht hst)

/-- Every normal form is strongly normalizing. -/
theorem sn_of_isNormal {Γ : Ctx} {τ : Ty} {t : Term Γ τ} (hn : IsNormal t) : SN t :=
  sn_intro fun t' hst => False.elim (hn t' hst)

/-- Every variable is strongly normalizing. -/
theorem sn_var {Γ : Ctx} {τ : Ty} (x : Var Γ τ) : SN (.var x) :=
  sn_of_isNormal (isNormal_var x)

/-- `zero` is strongly normalizing. -/
theorem sn_zero {Γ : Ctx} : SN (.zero (Γ := Γ)) :=
  sn_of_isNormal isNormal_zero

/-- Every canonical numeral `numeral k` is strongly normalizing. -/
theorem sn_numeral {Γ : Ctx} (k : Nat) : SN (numeral (Γ := Γ) k) :=
  sn_of_isNormal (isNormal_numeral k)

/-- General pullback of `SN` along any map `f` that preserves `Step`. -/
private theorem sn_pullback {Γ₁ Γ₂ : Ctx} {τ₁ τ₂ : Ty}
    (f : Term Γ₁ τ₁ → Term Γ₂ τ₂)
    (hf : ∀ {a b : Term Γ₁ τ₁}, Step a b → Step (f a) (f b))
    {t : Term Γ₁ τ₁} (h : SN (f t)) : SN t := by
  suffices ∀ (v : Term Γ₂ τ₂), SN v → ∀ (a : Term Γ₁ τ₁), f a = v → SN a from
    this (f t) h t rfl
  intro v hv
  induction hv with
  | intro x _ ih =>
      intro a ha
      apply sn_intro
      intro a' hst
      subst ha
      exact ih (f a') (hf hst) a' rfl

/-- Strong normalization is reflected by simultaneous substitution: if `subst θ t` is
strongly normalizing, then `t` is strongly normalizing. -/
theorem sn_of_subst {Γ Δ : Ctx} {τ : Ty} {θ : Subst Γ Δ} {t : Term Γ τ}
    (h : SN (subst θ t)) : SN t :=
  sn_pullback (subst θ) (step_subst θ) h

/-- Strong normalization is reflected by renaming: if `ren ρ t` is strongly normalizing,
then `t` is strongly normalizing. -/
theorem sn_of_rename {Γ Δ : Ctx} {τ : Ty} {ρ : Ren Γ Δ} {t : Term Γ τ}
    (h : SN (ren ρ t)) : SN t :=
  sn_pullback (ren ρ) (step_ren ρ) h

/-- Strong normalization is preserved by arbitrary renaming: if `t` is strongly
normalizing, then `ren ρ t` is strongly normalizing. -/
theorem sn_rename {Γ Δ : Ctx} {τ : Ty} (ρ : Ren Γ Δ) {t : Term Γ τ}
    (h : SN t) : SN (ren ρ t) := by
  induction h with
  | intro a _ ih =>
      apply sn_intro
      intro u hu
      obtain ⟨a', ha', rfl⟩ := step_ren_inv ρ hu
      exact ih a' ha'

/-- Weakening preserves strong normalization. -/
theorem sn_wk {Γ : Ctx} {σ τ : Ty} {t : Term Γ τ} (h : SN t) : SN (wk (σ := σ) t) :=
  sn_rename renWk h

/-- Left subterm inversion of `SN` for applications: `SN (.app t u) → SN t`. -/
theorem sn_app_left {Γ : Ctx} {σ τ : Ty} {t : Term Γ (.arr σ τ)} {u : Term Γ σ}
    (h : SN (.app t u)) : SN t :=
  sn_pullback (fun x => .app x u) (fun hst => .appL u hst) h

/-- Right subterm inversion of `SN` for applications: `SN (.app t u) → SN u`. -/
theorem sn_app_right {Γ : Ctx} {σ τ : Ty} {t : Term Γ (.arr σ τ)} {u : Term Γ σ}
    (h : SN (.app t u)) : SN u :=
  sn_pullback (fun x => .app t x) (fun hst => .appR t hst) h

/-- Body inversion of `SN` for abstractions: `SN (.lam t) → SN t`. -/
theorem sn_lam_inv {Γ : Ctx} {σ τ : Ty} {t : Term (σ :: Γ) τ}
    (h : SN (.lam t)) : SN t :=
  sn_pullback Term.lam Step.lam h

/-- Abstraction introduction for `SN`: `SN t → SN (.lam t)`. -/
theorem sn_lam {Γ : Ctx} {σ τ : Ty} {t : Term (σ :: Γ) τ}
    (h : SN t) : SN (.lam t) := by
  induction h with
  | intro b _ ih =>
      apply sn_intro
      intro v hv
      cases hv with
      | lam hb' => exact ih _ hb'

/-- Subterm inversion of `SN` for `succ`: `SN (.succ n) → SN n`. -/
theorem sn_succ_inv {Γ : Ctx} {n : Term Γ .nat} (h : SN (.succ n)) : SN n :=
  sn_pullback Term.succ Step.succ h

/-- Successor introduction for `SN`: `SN n → SN (.succ n)`. -/
theorem sn_succ {Γ : Ctx} {n : Term Γ .nat} (h : SN n) : SN (.succ n) := by
  induction h with
  | intro m _ ih =>
      apply sn_intro
      intro v hv
      cases hv with
      | succ hm' => exact ih _ hm'

/-- Zero-branch inversion of `SN` for `natRec`. -/
theorem sn_natRec_z {Γ : Ctx} {τ : Ty} {z : Term Γ τ}
    {s : Term Γ (.arr .nat (.arr τ τ))} {n : Term Γ .nat}
    (h : SN (.natRec z s n)) : SN z :=
  sn_pullback (fun x => .natRec x s n) (fun hst => .natRecZ s n hst) h

/-- Successor-branch inversion of `SN` for `natRec`. -/
theorem sn_natRec_s {Γ : Ctx} {τ : Ty} {z : Term Γ τ}
    {s : Term Γ (.arr .nat (.arr τ τ))} {n : Term Γ .nat}
    (h : SN (.natRec z s n)) : SN s :=
  sn_pullback (fun x => .natRec z x n) (fun hst => .natRecS z n hst) h

/-- Target-numeral inversion of `SN` for `natRec`. -/
theorem sn_natRec_n {Γ : Ctx} {τ : Ty} {z : Term Γ τ}
    {s : Term Γ (.arr .nat (.arr τ τ))} {n : Term Γ .nat}
    (h : SN (.natRec z s n)) : SN n :=
  sn_pullback (fun x => .natRec z s x) (fun hst => .natRecN z s hst) h

/-! ## Section 2: Neutral Terms and Tait's Logical Relation (`Red`) -/

/-- Neutral terms in Gödel's System `T`: elimination forms (`var`, `app`, `natRec`) that
are not value introduction forms (`lam`, `zero`, `succ`). Crucially, a neutral term of
arrow type cannot be a `λ`-abstraction, so applying it to an argument creates no top-level
`β`-redex. -/
def IsNeutral {Γ : Ctx} {τ : Ty} : Term Γ τ → Prop
  | .var _ => True
  | .app _ _ => True
  | .natRec _ _ _ => True
  | .lam _ => False
  | .zero => False
  | .succ _ => False

/-- Variables are neutral. -/
theorem isNeutral_var {Γ : Ctx} {τ : Ty} (x : Var Γ τ) : IsNeutral (.var x) := trivial

/-- Applications are neutral. -/
theorem isNeutral_app {Γ : Ctx} {σ τ : Ty} (t : Term Γ (.arr σ τ)) (u : Term Γ σ) :
    IsNeutral (.app t u) := trivial

/-- Recursors are neutral. -/
theorem isNeutral_natRec {Γ : Ctx} {τ : Ty} (z : Term Γ τ)
    (s : Term Γ (.arr .nat (.arr τ τ))) (n : Term Γ .nat) :
    IsNeutral (.natRec z s n) := trivial

/-- Tait's computability / reducibility predicate `Red τ t` defined by structural
recursion on the finite type `τ : Ty`:
- At base type `nat`: `Red .nat t := SN t`.
- At function type `arr σ τ`: `Red (.arr σ τ) t := ∀ u, Red σ u → Red τ (.app t u)`. -/
def Red {Γ : Ctx} : ∀ (τ : Ty), Term Γ τ → Prop
  | .nat, t => SN t
  | .arr σ τ, t => ∀ u : Term Γ σ, Red σ u → Red τ (.app t u)

/-! ## Section 3: Tait's Three CR Properties (CR1–CR3) -/

/-- Simultaneous induction on `τ : Ty` proving Tait's three computability properties
CR1 (`Red → SN`), CR2 (step closure), CR3 (neutral expansion), and type inhabitation
by a reducible term in every context `Γ`. -/
private theorem tait_cr_pack : ∀ (τ : Ty),
    (∀ {Γ : Ctx} {t : Term Γ τ}, Red τ t → SN t) ∧
    (∀ {Γ : Ctx} {t t' : Term Γ τ}, Red τ t → Step t t' → Red τ t') ∧
    (∀ {Γ : Ctx} {t : Term Γ τ}, IsNeutral t → (∀ t', Step t t' → Red τ t') → Red τ t) ∧
    (∀ {Γ : Ctx}, ∃ u : Term Γ τ, Red τ u)
  | .nat =>
      ⟨fun h => h,
       fun h hst => sn_of_step h hst,
       fun _ hstep => sn_intro hstep,
       fun {_} => ⟨.zero, sn_zero⟩⟩
  | .arr σ τ => by
      obtain ⟨cr1_σ, cr2_σ, _, inh_σ⟩ := tait_cr_pack σ
      obtain ⟨cr1_τ, cr2_τ, cr3_τ, inh_τ⟩ := tait_cr_pack τ
      have cr1 : ∀ {Γ : Ctx} {t : Term Γ (.arr σ τ)}, Red (.arr σ τ) t → SN t := by
        intro Γ t ht
        obtain ⟨u, hu⟩ := inh_σ (Γ := Γ)
        exact sn_app_left (cr1_τ (ht u hu))
      have cr2 : ∀ {Γ : Ctx} {t t' : Term Γ (.arr σ τ)},
          Red (.arr σ τ) t → Step t t' → Red (.arr σ τ) t' := by
        intro Γ t t' ht hst u hu
        exact cr2_τ (ht u hu) (.appL u hst)
      have cr3 : ∀ {Γ : Ctx} {t : Term Γ (.arr σ τ)},
          IsNeutral t → (∀ t', Step t t' → Red (.arr σ τ) t') → Red (.arr σ τ) t := by
        intro Γ t hn hstep u hu
        have hu_sn : SN u := cr1_σ hu
        induction hu_sn with
        | intro u₀ _ ih =>
            apply cr3_τ (isNeutral_app t u₀)
            intro v hv
            cases hv with
            | beta _ _ => exact False.elim hn
            | appL _ hst => exact hstep _ hst u₀ hu
            | appR _ hst => exact ih _ hst (cr2_σ hu hst)
      have inh : ∀ {Γ : Ctx}, ∃ u : Term Γ (.arr σ τ), Red (.arr σ τ) u := by
        intro Γ
        obtain ⟨w, hw⟩ := inh_τ (Γ := Γ)
        refine ⟨.lam (wk w), ?_⟩
        intro a ha
        have aux : ∀ (w₀ : Term Γ τ), SN w₀ → Red τ w₀ →
            ∀ (a₀ : Term Γ σ), SN a₀ → Red σ a₀ → Red τ (.app (.lam (wk w₀)) a₀) := by
          intro w₀ hw₀_sn
          induction hw₀_sn with
          | intro w₁ _ ih_w =>
              intro hw₁ a₀ ha₀_sn
              induction ha₀_sn with
              | intro a₁ _ ih_a =>
                  intro ha₁
                  apply cr3_τ (isNeutral_app _ _)
                  intro v hv
                  cases hv with
                  | beta _ _ =>
                      rw [subst0_wk]
                      exact hw₁
                  | appL _ hlam =>
                      cases hlam with
                      | lam hb =>
                          obtain ⟨w', hw', rfl⟩ := step_ren_inv renWk hb
                          exact ih_w w' hw' (cr2_τ hw₁ hw') a₁ (cr1_σ ha₁) ha₁
                  | appR _ ha' =>
                      exact ih_a _ ha' (cr2_σ ha₁ ha')
        exact aux w (cr1_τ hw) hw a (cr1_σ ha) ha
      exact ⟨cr1, cr2, cr3, inh⟩

/-- **Tait CR1 (`red_implies_sn`):** Every reducible term of any finite type `τ` is
strongly normalizing. -/
theorem red_implies_sn {Γ : Ctx} {τ : Ty} {t : Term Γ τ} (h : Red τ t) : SN t :=
  (tait_cr_pack τ).1 h

/-- **Tait CR2 (`red_step_closed`):** Reducibility is preserved by small-step `β`+`ι`
reduction. -/
theorem red_step_closed {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (h : Red τ t) (hst : Step t t') : Red τ t' :=
  (tait_cr_pack τ).2.1 h hst

/-- Multi-step closure of reducibility (iterated CR2). -/
theorem red_multiStep_closed {Γ : Ctx} {τ : Ty} {t t' : Term Γ τ}
    (h : Red τ t) (hm : MultiStep t t') : Red τ t' := by
  induction hm with
  | refl _ => exact h
  | step hst _ ih => exact ih (red_step_closed h hst)

/-- **Tait CR3 (`red_of_neutral_steps`):** A neutral term is reducible whenever every
one-step reduct of it is reducible. -/
theorem red_of_neutral_steps {Γ : Ctx} {τ : Ty} {t : Term Γ τ}
    (hn : IsNeutral t) (hstep : ∀ t' : Term Γ τ, Step t t' → Red τ t') : Red τ t :=
  (tait_cr_pack τ).2.2.1 hn hstep

/-- Every finite type `τ` is inhabited by a reducible term in every context `Γ`. -/
theorem red_inhabited {Γ : Ctx} (τ : Ty) : ∃ u : Term Γ τ, Red τ u :=
  (tait_cr_pack τ).2.2.2

/-- Every variable is reducible (immediate from CR3 since variables are neutral and normal). -/
theorem red_var {Γ : Ctx} {τ : Ty} (x : Var Γ τ) : Red τ (.var x) :=
  red_of_neutral_steps (isNeutral_var x) fun _ h => nomatch h

/-- `zero` is reducible at type `nat`. -/
theorem red_zero {Γ : Ctx} : Red .nat (.zero (Γ := Γ)) :=
  sn_zero

/-- `succ` preserves reducibility at type `nat`. -/
theorem red_succ {Γ : Ctx} {n : Term Γ .nat} (hn : Red .nat n) : Red .nat (.succ n) :=
  sn_succ hn

/-- Every canonical numeral `numeral k` is reducible at type `nat`. -/
theorem red_numeral {Γ : Ctx} (k : Nat) : Red .nat (numeral (Γ := Γ) k) :=
  sn_numeral k

/-! ## Section 4: Abstraction Reducibility (`red_lam`) -/

/-- **Abstraction Reducibility Lemma (`red_lam`):** If substituting any reducible
argument `u : Term Γ σ` into `t : Term (σ :: Γ) τ` yields a reducible term `subst0 t u`,
then the abstraction `.lam t` is reducible at `.arr σ τ`. Proved by nested well-founded
induction on `SN t` and `SN u` via CR1–CR3. -/
theorem red_lam {Γ : Ctx} {σ τ : Ty} {t : Term (σ :: Γ) τ}
    (hsub : ∀ u : Term Γ σ, Red σ u → Red τ (subst0 t u)) :
    Red (.arr σ τ) (.lam t) := by
  obtain ⟨u₀, hu₀⟩ := red_inhabited (Γ := Γ) σ
  have ht_sn : SN t := sn_of_subst (red_implies_sn (hsub u₀ hu₀))
  have aux : ∀ (b : Term (σ :: Γ) τ), SN b →
      (∀ v : Term Γ σ, Red σ v → Red τ (subst0 b v)) →
      ∀ (u : Term Γ σ), SN u → Red σ u → Red τ (.app (.lam b) u) := by
    intro b hb_sn
    induction hb_sn with
    | intro b₁ _ ih_b =>
        intro hsub₁ u hu_sn
        induction hu_sn with
        | intro u₁ _ ih_u =>
            intro hu₁
            apply red_of_neutral_steps (isNeutral_app _ _)
            intro w hw
            cases hw with
            | beta _ _ => exact hsub₁ u₁ hu₁
            | appL _ hlam =>
                cases hlam with
                | lam hb' =>
                    have hsub' : ∀ v : Term Γ σ, Red σ v → Red τ (subst0 _ v) :=
                      fun v hv => red_step_closed (hsub₁ v hv) (step_subst (substSingle v) hb')
                    exact ih_b _ hb' hsub' u₁ (red_implies_sn hu₁) hu₁
            | appR _ hu' =>
                exact ih_u _ hu' (red_step_closed hu₁ hu')
  intro u hu
  exact aux t ht_sn hsub u (red_implies_sn hu) hu

/-! ## Section 5: Higher-Order Recursor Reducibility (`red_rec`) -/

/-- Well-founded ordering on strongly normalizing `nat` terms combining single-step
reduction (`Step n n'`) with immediate `succ`-subterm descent (`m ≺ succ m`).
This order makes both `natRecN` steps and `iotaSucc` unfoldings strictly descend
in a single unified induction. -/
inductive NatOrder {Γ : Ctx} : Term Γ .nat → Term Γ .nat → Prop where
  | step {n n' : Term Γ .nat} : Step n n' → NatOrder n' n
  | succ {m : Term Γ .nat} : NatOrder m (.succ m)

/-- Structural helper proving `Acc NatOrder n` whenever all `Step`-reducts of `n` are
`NatOrder`-accessible. -/
private theorem acc_natOrder_aux {Γ : Ctx} :
    ∀ (n : Term Γ .nat), (∀ n' : Term Γ .nat, Step n n' → Acc NatOrder n') → Acc NatOrder n
  | .succ m, ih =>
      Acc.intro (Term.succ m) fun y hy => by
        cases hy with
        | step hst => exact ih y hst
        | succ =>
            apply acc_natOrder_aux m
            intro m' hm'
            exact (ih (.succ m') (.succ hm')).inv .succ
  | .var x, ih =>
      Acc.intro (Term.var x) fun y hy => by
        cases hy with
        | step hst => exact ih y hst
  | .app t₁ t₂, ih =>
      Acc.intro (Term.app t₁ t₂) fun y hy => by
        cases hy with
        | step hst => exact ih y hst
  | .zero, ih =>
      Acc.intro Term.zero fun y hy => by
        cases hy with
        | step hst => exact ih y hst
  | .natRec z s n, ih =>
      Acc.intro (Term.natRec z s n) fun y hy => by
        cases hy with
        | step hst => exact ih y hst

/-- Every strongly normalizing term of type `nat` is accessible under `NatOrder`. -/
theorem acc_natOrder_of_sn {Γ : Ctx} {n : Term Γ .nat} (h : SN n) : Acc NatOrder n :=
  h.rec fun _ _ ih => acc_natOrder_aux _ ih

/-- Every `NatOrder`-accessible term of type `nat` is strongly normalizing. -/
theorem sn_of_acc_natOrder {Γ : Ctx} {n : Term Γ .nat} (h : Acc NatOrder n) : SN n := by
  induction h with
  | intro x _ ih =>
      exact sn_intro fun x' hst => ih x' (.step hst)

/-- **Higher-Order Recursor Reducibility Lemma (`red_rec`):** For EVERY finite type `τ`,
if `z : Term Γ τ`, `s : Term Γ (.arr .nat (.arr τ τ))`, and `n : Term Γ .nat` are
reducible, then `.natRec z s n` is reducible at `τ`. Proved by triple nested well-founded
induction on `Acc NatOrder n`, `SN z`, and `SN s` via Tait's CR1–CR3. -/
theorem red_rec {Γ : Ctx} {τ : Ty} {z : Term Γ τ}
    {s : Term Γ (.arr .nat (.arr τ τ))} {n : Term Γ .nat}
    (hz : Red τ z) (hs : Red (.arr .nat (.arr τ τ)) s) (hn : Red .nat n) :
    Red τ (.natRec z s n) := by
  have aux : ∀ (n₀ : Term Γ .nat), Acc NatOrder n₀ →
      ∀ (z₀ : Term Γ τ), SN z₀ → Red τ z₀ →
      ∀ (s₀ : Term Γ (.arr .nat (.arr τ τ))), SN s₀ → Red (.arr .nat (.arr τ τ)) s₀ →
      Red τ (.natRec z₀ s₀ n₀) := by
    intro n₀ hn₀_acc
    induction hn₀_acc with
    | intro n₁ hn₁_inv ih_n =>
        intro z₀ hz₀_sn
        induction hz₀_sn with
        | intro z₁ _ ih_z =>
            intro hz₁ s₀ hs₀_sn
            induction hs₀_sn with
            | intro s₁ _ ih_s =>
                intro hs₁
                apply red_of_neutral_steps (isNeutral_natRec z₁ s₁ n₁)
                intro v hv
                cases hv with
                | iotaZero _ _ => exact hz₁
                | iotaSucc _ _ m =>
                    have hm_acc : Acc NatOrder m := hn₁_inv m .succ
                    have hm_red : Red .nat m := sn_of_acc_natOrder hm_acc
                    have hrec_red : Red τ (.natRec z₁ s₁ m) :=
                      ih_n m .succ z₁ (red_implies_sn hz₁) hz₁ s₁ (red_implies_sn hs₁) hs₁
                    exact hs₁ m hm_red (.natRec z₁ s₁ m) hrec_red
                | natRecZ _ _ hz' =>
                    exact ih_z _ hz' (red_step_closed hz₁ hz') s₁ (red_implies_sn hs₁) hs₁
                | natRecS _ _ hs' =>
                    exact ih_s _ hs' (red_step_closed hs₁ hs')
                | natRecN _ _ hn' =>
                    exact ih_n _ (.step hn') z₁ (red_implies_sn hz₁) hz₁ s₁ (red_implies_sn hs₁) hs₁
  exact aux n (acc_natOrder_of_sn hn) z (red_implies_sn hz) hz s (red_implies_sn hs) hs

end PNP.Tait67ComputabilityMethodCore
