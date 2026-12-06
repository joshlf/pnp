/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GP02AlphaEquivAndAbstractionCore

/-!
# Freshness Induction, Nominal Structural Recursion, Substitution Algebra, and Sharpness (Gabbay & Pitts 2002)

This module proves the three flagship theorems of Murdoch J. Gabbay and Andrew M. Pitts's
*"A New Approach to Abstract Syntax with Variable Binding"*, *Formal Aspects of Computing*
**13**(3–5):341–363 (July 2002), `doi:10.1007/s001650200016`, over the nominal `λ`-calculus
`NomLam` constructed in `PNP.GP02AlphaEquivAndAbstractionCore`:

1. **Flagship Theorem 1 — Freshness Structural Induction & Nominal Structural Recursion
   (`nomLam_fresh_ind`, `nomLam_fresh_ind_ctx`, `nomRec`, `gp02_nominal_recursion_and_induction`):**
   - Proves α-structural induction avoiding any finite atom set `C : Finset Atom` (or any nominal
     context `ctx : X` via `C := supp ctx`).
   - Proves the Gabbay–Pitts Nominal Structural Recursion Theorem: any `S`-supported algebra
     `(fvar, fapp, flam)` into a nominal set `Y` satisfying the Freshness Condition for Binders
     (`∀ a ∉ S, ∀ t y, a #ₐ flam a t y`) determines a unique `S`-supported recursor `nomRec : NomLam → Y`
     respecting α-equivalence.
   - Instantiates `nomRec` to define canonical capture-avoiding substitution `subst t x u` on
     `NomLam`, and proves it agrees with a kernel-computable raw implementation `rawSubst` on
     `RawLam` (`mk_rawSubst_eq_subst`).
2. **Flagship Theorem 2 — Substitution Algebra & Freshness Laws
   (`subst_fresh`, `subst_act`, `subst_swap`, `subst_comp`, `gp02_substitution_algebra`):**
   - Vacuous freshness cancellation `x #ₐ t → subst t x u = t`, identity `subst t x (.var x) = t`,
     equivariance `π •ₐ subst t x u = subst (π •ₐ t) (π x) (π •ₐ u)` (and swap specialization),
     renaming `b #ₐ t → subst t a (.var b) = (b a) •ₐ t`, freshness preservation
     (`fv_subst_subset`, `fresh_subst`, `fresh_subst_of_eq`), and Barendregt's substitution
     composition lemma `x ≠ y → x #ₐ v → subst (subst t x u) y v = subst (subst t y v) x (subst u y v)`.
3. **Flagship Theorem 3 — Finite-Support Sharpness Counterexample & Kernel-Checked Witnesses
   (`gp02_finite_support_sharpness`, `gp02_concrete_nomLam_witnesses`):**
   - Constructs `evenAtoms : Set Atom := {a | a % 2 = 0}` inside `PermSet (Set Atom)` and proves
     it has *no* finite support (`evenAtoms_no_fin_supp`) and *no* fresh atom (`evenAtoms_no_fresh`),
     and shows that `evenPred a := (a % 2 = 0)` falsifies both Some–Any equivalence
     (`evenPred_fails_some_any`) and `И` self-duality (`evenPred_fails_newQuant_self_duality`).
   - Provides kernel-checked `decide` witnesses for α-equivalence (`λx. x ∼ λy. y`,
     `λx. λy. x ∼ λz. λw. z`), non-α-equivalence (`λx. λy. x ≁ λx. λy. y`), and capture-avoiding
     substitution (`(λx. y)[y := x] = λz. x ≠ λx. x`, plus nested binder capture avoidance).

## Prior Art

Freshness induction, nominal structural recursion under the Freshness Condition for Binders, and
capture-avoiding substitution laws are due to M. J. Gabbay and A. M. Pitts (LICS 1999; FAC 2002)
and A. M. Pitts (*Nominal Sets*, CUP 2013; *Alpha-Structural Recursion and Induction*, JACM 2006),
with influential mechanizations in Isabelle/HOL (Urban & Tasson 2005; Urban 2008), Coq, Agda, and
Lean.
-/

namespace PNP.GP02FreshnessInductionAndSharpnessTheorem

open PNP.GP02NominalSetAndSupportCore
open PNP.GP02NominalSetAndSupportCore.AtomPerm
open PNP.GP02AlphaEquivAndAbstractionCore

/-! ## 1. Flagship Theorem 1: Freshness Induction & Nominal Structural Recursion -/

/-- Auxiliary size-indexed induction proving `nomLam_fresh_ind` on raw representatives. -/
private theorem nomLam_fresh_ind_aux (C : Finset Atom) {P : NomLam → Prop}
    (hvar : ∀ a : Atom, P (.var a))
    (happ : ∀ t u : NomLam, P t → P u → P (.app t u))
    (hlam : ∀ (a : Atom) (t : NomLam), a ∉ C → P t → P (.lam a t)) :
    ∀ n : ℕ, ∀ r : RawLam, rawSize r ≤ n → P (.mk r) := by
  intro n
  induction n with
  | zero =>
    intro r hsz
    cases r <;> simp [rawSize] at hsz
  | succ n ih =>
    intro r hsz
    cases r with
    | var a => exact hvar a
    | app r₁ r₂ =>
      simp only [rawSize] at hsz
      exact happ (.mk r₁) (.mk r₂) (ih r₁ (by omega)) (ih r₂ (by omega))
    | lam a body =>
      simp only [rawSize] at hsz
      let b : Atom := freshAtom (C ∪ freeVars body)
      have hbC : b ∉ C := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
      have hb_body : b #ₐ NomLam.mk body :=
        (NomLam.fresh_iff_not_mem_fv b (.mk body)).mpr
          (fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h))
      have heq : NomLam.mk (.lam a body) = NomLam.lam b (.mk (swap b a •ₐ body)) := by
        rw [← NomLam.lam_mk, NomLam.lam_swap_fresh hb_body, NomLam.act_mk]
      rw [heq]
      exact hlam b (.mk (swap b a •ₐ body)) hbC (ih (swap b a •ₐ body) (by rw [rawSize_act]; omega))

/-- **Freshness Structural Induction (Avoiding a Finite Atom Set `C` — Gabbay & Pitts 2002):**
To prove `P t` for all `t : NomLam`, it suffices to prove the `var` and `app` cases, and the
`lam a t` case only for binders `a ∉ C`. -/
theorem nomLam_fresh_ind (C : Finset Atom) {P : NomLam → Prop}
    (hvar : ∀ a : Atom, P (.var a))
    (happ : ∀ t u : NomLam, P t → P u → P (.app t u))
    (hlam : ∀ (a : Atom) (t : NomLam), a ∉ C → P t → P (.lam a t))
    (t : NomLam) : P t := by
  induction t using NomLam.ind with
  | _ r => exact nomLam_fresh_ind_aux C hvar happ hlam (rawSize r) r (le_refl _)

/-- **Context-Avoiding Freshness Structural Induction:**
For any element `ctx` of a nominal set `X`, induction on `NomLam` may assume the bound variable
`a` is fresh for `ctx` (`a #ₐ ctx`). -/
theorem nomLam_fresh_ind_ctx {X : Type*} [NominalSet X] (ctx : X) {P : NomLam → Prop}
    (hvar : ∀ a : Atom, P (.var a))
    (happ : ∀ t u : NomLam, P t → P u → P (.app t u))
    (hlam : ∀ (a : Atom) (t : NomLam), a #ₐ ctx → P t → P (.lam a t))
    (t : NomLam) : P t :=
  nomLam_fresh_ind (supp ctx) hvar happ
    (fun a u ha hu => hlam a u ((fresh_iff_not_mem_supp a ctx).mpr ha) hu) t

/-- Specification of a finitely supported nominal recursor into a nominal set `Y`, satisfying
the Gabbay–Pitts / Pitts **Freshness Condition for Binders (FCB)**. -/
structure NomRecSpec (Y : Type*) [NominalSet Y] where
  -- Finite set of atoms supporting the recursion data.
  suppSet : Finset Atom
  -- Variable branch.
  fvar : Atom → Y
  -- Application branch (full recursor receiving subterms and recursive values).
  fapp : NomLam → NomLam → Y → Y → Y
  -- Abstraction branch (receiving binder atom, body, and recursive value).
  flam : Atom → NomLam → Y → Y
  -- `suppSet`-equivariance of `fvar`.
  fvar_equiv : ∀ π : AtomPerm, (∀ c ∈ suppSet, π c = c) → ∀ a : Atom, π •ₐ fvar a = fvar (π a)
  -- `suppSet`-equivariance of `fapp`.
  fapp_equiv : ∀ π : AtomPerm, (∀ c ∈ suppSet, π c = c) →
    ∀ (t u : NomLam) (yt yu : Y),
      π •ₐ fapp t u yt yu = fapp (π •ₐ t) (π •ₐ u) (π •ₐ yt) (π •ₐ yu)
  -- `suppSet`-equivariance of `flam`.
  flam_equiv : ∀ π : AtomPerm, (∀ c ∈ suppSet, π c = c) →
    ∀ (a : Atom) (t : NomLam) (yt : Y),
      π •ₐ flam a t yt = flam (π a) (π •ₐ t) (π •ₐ yt)
  -- Freshness Condition for Binders (FCB): for every atom `a ∉ suppSet`, `a` is fresh for
  -- the output of the binder branch `flam a t yt`.
  flam_fcb : ∀ a : Atom, a ∉ suppSet → ∀ (t : NomLam) (yt : Y), a #ₐ flam a t yt

/-- Well-founded raw recursor implementing `NomRecSpec` by renaming binders away from `suppSet`
and the term's free variables. -/
def nomRecRaw {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) : RawLam → Y
  | .var a => spec.fvar a
  | .app t u => spec.fapp (.mk t) (.mk u) (nomRecRaw spec t) (nomRecRaw spec u)
  | .lam a body =>
    let c := freshAtom (spec.suppSet ∪ freeVars (.lam a body))
    spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body))
termination_by r => rawSize r
decreasing_by
  · simp [rawSize]; omega
  · simp [rawSize]; omega
  · simp [rawSize]

/-- Auxiliary simultaneous strong induction proving `suppSet`-equivariance and `AlphaEq`-invariance
of `nomRecRaw`. -/
private theorem nomRecRaw_equiv_and_alpha {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) :
    ∀ n : ℕ, ∀ r : RawLam, rawSize r ≤ n →
      (∀ π : AtomPerm, (∀ c ∈ spec.suppSet, π c = c) →
        π •ₐ nomRecRaw spec r = nomRecRaw spec (π •ₐ r)) ∧
      (∀ r' : RawLam, AlphaEq r r' → nomRecRaw spec r = nomRecRaw spec r') := by
  intro n
  induction n with
  | zero =>
    intro r hsz
    cases r <;> simp [rawSize] at hsz
  | succ n ih =>
    have hbind_indep : ∀ (a c₁ c₂ : Atom) (body : RawLam), rawSize body ≤ n →
        c₁ ∉ spec.suppSet → c₁ ∉ freeVars (.lam a body) →
        c₂ ∉ spec.suppSet → c₂ ∉ freeVars (.lam a body) →
        spec.flam c₁ (.mk (swap c₁ a •ₐ body)) (nomRecRaw spec (swap c₁ a •ₐ body)) =
        spec.flam c₂ (.mk (swap c₂ a •ₐ body)) (nomRecRaw spec (swap c₂ a •ₐ body)) := by
      intro a c₁ c₂ body hbody hc₁S hc₁f hc₂S hc₂f
      let y₁ : Y := spec.flam c₁ (.mk (swap c₁ a •ₐ body)) (nomRecRaw spec (swap c₁ a •ₐ body))
      let y₂ : Y := spec.flam c₂ (.mk (swap c₂ a •ₐ body)) (nomRecRaw spec (swap c₂ a •ₐ body))
      let d : Atom := freshAtom (spec.suppSet ∪ freeVars (.lam a body) ∪ supp y₁ ∪ supp y₂)
      have hd_not : d ∉ spec.suppSet ∪ freeVars (.lam a body) ∪ supp y₁ ∪ supp y₂ :=
        freshAtom_not_mem _
      have hdS : d ∉ spec.suppSet := fun h =>
        hd_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hdf : d ∉ freeVars (.lam a body) := fun h =>
        hd_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hdy₁ : d #ₐ y₁ := (fresh_iff_not_mem_supp d y₁).mpr (fun h =>
        hd_not (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hdy₂ : d #ₐ y₂ := (fresh_iff_not_mem_supp d y₂).mpr (fun h =>
        hd_not (Finset.mem_union_right _ h))
      have hstep : ∀ (c : Atom) (hcS : c ∉ spec.suppSet) (hcf : c ∉ freeVars (.lam a body)),
          d #ₐ spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body)) →
          spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body)) =
            spec.flam d (.mk (swap d a •ₐ body)) (nomRecRaw spec (swap d a •ₐ body)) := by
        intro c hcS hcf hdy
        have hcy : c #ₐ spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body)) :=
          spec.flam_fcb c hcS _ _
        have hfix_S : ∀ z ∈ spec.suppSet, swap d c z = z := fun z hz =>
          swap_apply_of_ne (fun h => hdS (h ▸ hz)) (fun h => hcS (h ▸ hz))
        have halpha : AlphaEq (swap d c •ₐ (swap c a •ₐ body)) (swap d a •ₐ body) :=
          alphaEq_swap_swap hcf hdf
        have hih_body := ih (swap c a •ₐ body) (by rw [rawSize_act]; exact hbody)
        have hih_swap := ih (swap d c •ₐ (swap c a •ₐ body)) (by rw [rawSize_act, rawSize_act]; exact hbody)
        calc
          spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body))
            = swap d c •ₐ spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body)) :=
              (swap_act_eq_of_fresh hdy hcy).symm
          _ = spec.flam (swap d c c) (swap d c •ₐ .mk (swap c a •ₐ body))
                (swap d c •ₐ nomRecRaw spec (swap c a •ₐ body)) :=
              spec.flam_equiv (swap d c) hfix_S c _ _
          _ = spec.flam d (.mk (swap d c •ₐ (swap c a •ₐ body)))
                (nomRecRaw spec (swap d c •ₐ (swap c a •ₐ body))) := by
              rw [swap_apply_right, NomLam.act_mk, hih_body.1 (swap d c) hfix_S]
          _ = spec.flam d (.mk (swap d a •ₐ body)) (nomRecRaw spec (swap d a •ₐ body)) := by
              rw [(NomLam.mk_eq_iff _ _).mpr halpha, hih_swap.2 _ halpha]
      exact (hstep c₁ hc₁S hc₁f hdy₁).trans (hstep c₂ hc₂S hc₂f hdy₂).symm
    have hlam_eval : ∀ (a c : Atom) (body : RawLam), rawSize body ≤ n →
        c ∉ spec.suppSet → c ∉ freeVars (.lam a body) →
        nomRecRaw spec (.lam a body) =
          spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body)) := by
      intro a c body hbody hcS hcf
      rw [nomRecRaw]
      let c₀ := freshAtom (spec.suppSet ∪ freeVars (.lam a body))
      have hc₀S : c₀ ∉ spec.suppSet := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
      have hc₀f : c₀ ∉ freeVars (.lam a body) := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
      exact hbind_indep a c₀ c body hbody hc₀S hc₀f hcS hcf
    intro r hsz
    cases r with
    | var a =>
      constructor
      · intro π hπ
        rw [actRaw_var, nomRecRaw, nomRecRaw]
        exact spec.fvar_equiv π hπ a
      · intro r' hr'
        cases hr'
        rfl
    | app r₁ r₂ =>
      simp only [rawSize] at hsz
      have ih₁ := ih r₁ (by omega)
      have ih₂ := ih r₂ (by omega)
      constructor
      · intro π hπ
        rw [actRaw_app, nomRecRaw, nomRecRaw, spec.fapp_equiv π hπ,
          NomLam.act_mk, NomLam.act_mk, ih₁.1 π hπ, ih₂.1 π hπ]
      · intro r' hr'
        cases hr' with
        | app h₁ h₂ =>
          rw [nomRecRaw, nomRecRaw, (NomLam.mk_eq_iff _ _).mpr h₁,
            (NomLam.mk_eq_iff _ _).mpr h₂, ih₁.2 _ h₁, ih₂.2 _ h₂]
    | lam a body =>
      simp only [rawSize] at hsz
      have hbody : rawSize body ≤ n := by omega
      constructor
      · intro π hπ
        let c : Atom := freshAtom (spec.suppSet ∪ freeVars (.lam a body))
        have hcS : c ∉ spec.suppSet := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
        have hcf : c ∉ freeVars (.lam a body) := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
        have hπcS : π c ∉ spec.suppSet := fun h => by
          have hfix : π (π c) = π c := hπ (π c) h
          exact hcS (π.injective hfix ▸ h)
        have hπcf : π c ∉ freeVars (.lam (π a) (π •ₐ body)) := by
          rw [← actRaw_lam, freeVars_act, act_mem_act_finsetAtom]
          exact hcf
        rw [actRaw_lam, hlam_eval a c body hbody hcS hcf,
          hlam_eval (π a) (π c) (π •ₐ body) (by rw [rawSize_act]; exact hbody) hπcS hπcf,
          spec.flam_equiv π hπ, NomLam.act_mk,
          (ih (swap c a •ₐ body) (by rw [rawSize_act]; exact hbody)).1 π hπ, act_swap_act]
      · intro r' hr'
        cases hr' with
        | @lam _ b _ body' c₀ hcf hcf' hα =>
          let d : Atom := freshAtom (spec.suppSet ∪ freeVars (.lam a body) ∪ freeVars (.lam b body'))
          have hd_not : d ∉ spec.suppSet ∪ freeVars (.lam a body) ∪ freeVars (.lam b body') :=
            freshAtom_not_mem _
          have hdS : d ∉ spec.suppSet := fun h =>
            hd_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hdf : d ∉ freeVars (.lam a body) := fun h =>
            hd_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hdf' : d ∉ freeVars (.lam b body') := fun h =>
            hd_not (Finset.mem_union_right _ h)
          have hbody' : rawSize body' ≤ n := by
            have := alphaEq_rawSize hα
            simp only [rawSize_act] at this
            omega
          have hαd : AlphaEq (swap d a •ₐ body) (swap d b •ₐ body') :=
            (alphaEq_lam_iff_forall a b body body').mp (AlphaEq.lam c₀ hcf hcf' hα) d hdf hdf'
          rw [hlam_eval a d body hbody hdS hdf, hlam_eval b d body' hbody' hdS hdf',
            (NomLam.mk_eq_iff _ _).mpr hαd,
            (ih (swap d a •ₐ body) (by rw [rawSize_act]; exact hbody)).2 _ hαd]

/-- Binder-choice evaluation lemma for `nomRecRaw`: any atom `c` avoiding `spec.suppSet` and
`freeVars (.lam a body)` may be used to evaluate `nomRecRaw spec (.lam a body)`. -/
theorem nomRecRaw_lam_fresh {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y)
    {a c : Atom} {body : RawLam} (hcS : c ∉ spec.suppSet) (hcf : c ∉ freeVars (.lam a body)) :
    nomRecRaw spec (.lam a body) =
      spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body)) := by
  rw [nomRecRaw]
  let c₀ := freshAtom (spec.suppSet ∪ freeVars (.lam a body))
  have hc₀S : c₀ ∉ spec.suppSet := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
  have hc₀f : c₀ ∉ freeVars (.lam a body) := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
  let y₁ := spec.flam c₀ (.mk (swap c₀ a •ₐ body)) (nomRecRaw spec (swap c₀ a •ₐ body))
  let y₂ := spec.flam c (.mk (swap c a •ₐ body)) (nomRecRaw spec (swap c a •ₐ body))
  let d : Atom := freshAtom (spec.suppSet ∪ freeVars (.lam a body) ∪ supp y₁ ∪ supp y₂)
  have hd_not : d ∉ spec.suppSet ∪ freeVars (.lam a body) ∪ supp y₁ ∪ supp y₂ :=
    freshAtom_not_mem _
  have hdS : d ∉ spec.suppSet := fun h =>
    hd_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hdf : d ∉ freeVars (.lam a body) := fun h =>
    hd_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hdy₁ : d #ₐ y₁ := (fresh_iff_not_mem_supp d y₁).mpr (fun h =>
    hd_not (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hdy₂ : d #ₐ y₂ := (fresh_iff_not_mem_supp d y₂).mpr (fun h =>
    hd_not (Finset.mem_union_right _ h))
  have hstep : ∀ (x : Atom) (hxS : x ∉ spec.suppSet) (hxf : x ∉ freeVars (.lam a body)),
      d #ₐ spec.flam x (.mk (swap x a •ₐ body)) (nomRecRaw spec (swap x a •ₐ body)) →
      spec.flam x (.mk (swap x a •ₐ body)) (nomRecRaw spec (swap x a •ₐ body)) =
        spec.flam d (.mk (swap d a •ₐ body)) (nomRecRaw spec (swap d a •ₐ body)) := by
    intro x hxS hxf hdx
    have hxy : x #ₐ spec.flam x (.mk (swap x a •ₐ body)) (nomRecRaw spec (swap x a •ₐ body)) :=
      spec.flam_fcb x hxS _ _
    have hfix_S : ∀ z ∈ spec.suppSet, swap d x z = z := fun z hz =>
      swap_apply_of_ne (fun h => hdS (h ▸ hz)) (fun h => hxS (h ▸ hz))
    have halpha : AlphaEq (swap d x •ₐ (swap x a •ₐ body)) (swap d a •ₐ body) :=
      alphaEq_swap_swap hxf hdf
    have heq1 := (nomRecRaw_equiv_and_alpha spec _ (swap x a •ₐ body) (le_refl _)).1 (swap d x) hfix_S
    have heq2 := (nomRecRaw_equiv_and_alpha spec _ (swap d x •ₐ (swap x a •ₐ body)) (le_refl _)).2 _ halpha
    calc
      spec.flam x (.mk (swap x a •ₐ body)) (nomRecRaw spec (swap x a •ₐ body))
        = swap d x •ₐ spec.flam x (.mk (swap x a •ₐ body)) (nomRecRaw spec (swap x a •ₐ body)) :=
          (swap_act_eq_of_fresh hdx hxy).symm
      _ = spec.flam (swap d x x) (swap d x •ₐ .mk (swap x a •ₐ body))
            (swap d x •ₐ nomRecRaw spec (swap x a •ₐ body)) :=
          spec.flam_equiv (swap d x) hfix_S x _ _
      _ = spec.flam d (.mk (swap d x •ₐ (swap x a •ₐ body)))
            (nomRecRaw spec (swap d x •ₐ (swap x a •ₐ body))) := by
          rw [swap_apply_right, NomLam.act_mk, heq1]
      _ = spec.flam d (.mk (swap d a •ₐ body)) (nomRecRaw spec (swap d a •ₐ body)) := by
          rw [(NomLam.mk_eq_iff _ _).mpr halpha, heq2]
  exact (hstep c₀ hc₀S hc₀f hdy₁).trans (hstep c hcS hcf hdy₂).symm

/-- **Nominal Structural Recursor (`nomRec` — Gabbay & Pitts 2002, §6):**
Lifts `nomRecRaw` cleanly to the α-equivalence quotient `NomLam`. -/
def nomRec {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) : NomLam → Y :=
  Quotient.lift (nomRecRaw spec)
    (fun _ _ (h : AlphaEq _ _) => (nomRecRaw_equiv_and_alpha spec _ _ (le_refl _)).2 _ h)

/-- Variable computation law for `nomRec`. -/
@[simp] theorem nomRec_var {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) (a : Atom) :
    nomRec spec (.var a) = spec.fvar a := by
  change nomRecRaw spec (.var a) = spec.fvar a
  rw [nomRecRaw]

/-- Application computation law for `nomRec`. -/
@[simp] theorem nomRec_app {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) (t u : NomLam) :
    nomRec spec (.app t u) = spec.fapp t u (nomRec spec t) (nomRec spec u) := by
  induction t, u using NomLam.ind₂ with
  | _ r s =>
    change nomRecRaw spec (.app r s) = spec.fapp (.mk r) (.mk s) (nomRecRaw spec r) (nomRecRaw spec s)
    rw [nomRecRaw]

/-- Binder computation law for `nomRec` when the binder atom avoids `spec.suppSet`. -/
theorem nomRec_lam_fresh {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y)
    {a : Atom} (ha : a ∉ spec.suppSet) (t : NomLam) :
    nomRec spec (.lam a t) = spec.flam a t (nomRec spec t) := by
  induction t using NomLam.ind with
  | _ r =>
    change nomRecRaw spec (.lam a r) = spec.flam a (.mk r) (nomRecRaw spec r)
    have h := nomRecRaw_lam_fresh spec (a := a) (c := a) (body := r) ha (Finset.notMem_erase a _)
    simpa using h

/-- `nomRec spec` is supported by `spec.suppSet` (i.e. `spec.suppSet`-equivariant). -/
theorem nomRec_supports {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) :
    Supports spec.suppSet (nomRec spec) := by
  intro π hπ
  funext t
  induction t using NomLam.ind with
  | _ r =>
    change π •ₐ nomRecRaw spec (π⁻¹ •ₐ r) = nomRecRaw spec r
    have h1 := (nomRecRaw_equiv_and_alpha spec _ (π⁻¹ •ₐ r) (le_refl _)).1 π hπ
    simpa using h1

/-- Uniqueness of `nomRec spec`: any map satisfying the three recursion equations on binders
outside `spec.suppSet` agrees everywhere with `nomRec spec`. -/
theorem nomRec_unique {Y : Type*} [NominalSet Y] (spec : NomRecSpec Y) (g : NomLam → Y)
    (hvar : ∀ a : Atom, g (.var a) = spec.fvar a)
    (happ : ∀ t u : NomLam, g (.app t u) = spec.fapp t u (g t) (g u))
    (hlam : ∀ (a : Atom), a ∉ spec.suppSet → ∀ t : NomLam, g (.lam a t) = spec.flam a t (g t)) :
    g = nomRec spec := by
  funext t
  refine nomLam_fresh_ind spec.suppSet (P := fun t => g t = nomRec spec t)
    (fun a => by rw [hvar, nomRec_var])
    (fun u v ihu ihv => by rw [happ, nomRec_app, ihu, ihv])
    (fun a u ha ihu => by rw [hlam a ha u, nomRec_lam_fresh spec ha u, ihu]) t

/-- **Flagship Theorem 1 (Gabbay–Pitts Nominal Structural Recursion & Freshness Induction):**
Unites context-avoiding freshness induction (`nomLam_fresh_ind_ctx`) with existence and uniqueness
of the finitely supported nominal recursor `nomRec` satisfying the Freshness Condition for
Binders. -/
theorem gp02_nominal_recursion_and_induction :
    (∀ {X : Type} [NominalSet X] (ctx : X) (P : NomLam → Prop),
      (∀ a : Atom, P (.var a)) →
      (∀ t u : NomLam, P t → P u → P (.app t u)) →
      (∀ (a : Atom) (t : NomLam), a #ₐ ctx → P t → P (.lam a t)) →
      ∀ t : NomLam, P t) ∧
    (∀ {Y : Type} [NominalSet Y] (spec : NomRecSpec Y),
      ∃! f : NomLam → Y,
        Supports spec.suppSet f ∧
        (∀ a : Atom, f (.var a) = spec.fvar a) ∧
        (∀ t u : NomLam, f (.app t u) = spec.fapp t u (f t) (f u)) ∧
        (∀ a : Atom, a ∉ spec.suppSet → ∀ t : NomLam, f (.lam a t) = spec.flam a t (f t))) := by
  refine ⟨fun ctx _ hv ha hl t => nomLam_fresh_ind_ctx ctx hv ha hl t, fun spec => ?_⟩
  refine ⟨nomRec spec,
    ⟨nomRec_supports spec, nomRec_var spec, nomRec_app spec,
     fun a ha t => nomRec_lam_fresh spec ha t⟩, ?_⟩
  rintro g ⟨_, hv, ha, hl⟩
  exact nomRec_unique spec g hv ha hl

/-! ## 2. Capture-Avoiding Substitution on `NomLam` and Flagship Theorem 2 -/

/-- Nominal recursion specification defining capture-avoiding substitution `t[x := u]`. -/
def substSpec (x : Atom) (u : NomLam) : NomRecSpec NomLam where
  suppSet := insert x u.fv
  fvar a := if a = x then u else .var a
  fapp _ _ r₁ r₂ := .app r₁ r₂
  flam a _ r := .lam a r
  fvar_equiv π hπ a := by
    have hπx : π x = x := hπ x (Finset.mem_insert_self x _)
    have hπu : π •ₐ u = u := NomLam.supports_fv u π (fun c hc => hπ c (Finset.mem_insert_of_mem hc))
    by_cases hax : a = x
    · subst hax; simp [hπx, hπu]
    · have hπax : π a ≠ x := fun h => hax (π.injective (h.trans hπx.symm))
      simp [hax, hπax]
  fapp_equiv π _ _ _ r₁ r₂ := NomLam.act_app π r₁ r₂
  flam_equiv π _ a _ r := NomLam.act_lam π a r
  flam_fcb a _ _ r := NomLam.fresh_lam_self a r

/-- **Capture-Avoiding Substitution on `NomLam` (`subst t x u`):**
Defined canonically via the Gabbay–Pitts nominal structural recursor `nomRec (substSpec x u)`. -/
def subst (t : NomLam) (x : Atom) (u : NomLam) : NomLam :=
  nomRec (substSpec x u) t

/-- Substitution on a matching variable returns the substituted term `u`. -/
@[simp] theorem subst_var_eq (x : Atom) (u : NomLam) : subst (.var x) x u = u := by
  simp [subst, substSpec]

/-- Substitution on a distinct variable leaves it unchanged. -/
@[simp] theorem subst_var_ne {a x : Atom} (h : a ≠ x) (u : NomLam) :
    subst (.var a) x u = .var a := by
  simp [subst, substSpec, h]

/-- Substitution distributes over application. -/
@[simp] theorem subst_app (t₁ t₂ : NomLam) (x : Atom) (u : NomLam) :
    subst (.app t₁ t₂) x u = .app (subst t₁ x u) (subst t₂ x u) := by
  simp [subst, substSpec]

/-- Capture-avoiding binder rule: when `a ≠ x` and `a #ₐ u`, substitution passes directly under `λa`. -/
theorem subst_lam_fresh {a x : Atom} {t u : NomLam} (hax : a ≠ x) (hau : a #ₐ u) :
    subst (.lam a t) x u = .lam a (subst t x u) := by
  have haS : a ∉ (substSpec x u).suppSet := by
    simp only [substSpec, Finset.mem_insert, not_or]
    exact ⟨hax, (NomLam.fresh_iff_not_mem_fv a u).mp hau⟩
  exact nomRec_lam_fresh (substSpec x u) haS t

/-- **Freshness Cancellation Law:** Substituting for an atom fresh for `t` leaves `t` unchanged:
`x #ₐ t → subst t x u = t`. -/
theorem subst_fresh {x : Atom} {t u : NomLam} (hx : x #ₐ t) : subst t x u = t := by
  refine nomLam_fresh_ind (insert x u.fv) (P := fun t => x #ₐ t → subst t x u = t)
    (fun a hxa => ?_) (fun t₁ t₂ ih₁ ih₂ hxa => ?_) (fun a body ha ih hxa => ?_) t hx
  · exact subst_var_ne ((NomLam.fresh_var_iff x a).mp hxa).symm u
  · rcases (NomLam.fresh_app_iff x t₁ t₂).mp hxa with ⟨h1, h2⟩
    rw [subst_app, ih₁ h1, ih₂ h2]
  · simp only [Finset.mem_insert, not_or] at ha
    have hau : a #ₐ u := (NomLam.fresh_iff_not_mem_fv a u).mpr ha.2
    rw [subst_lam_fresh ha.1 hau]
    rcases (NomLam.fresh_lam_iff x a body).mp hxa with hxeq | hxbody
    · exact absurd hxeq.symm ha.1
    · rw [ih hxbody]

/-- Substitution for a variable bound at the top level leaves the abstraction unchanged. -/
@[simp] theorem subst_lam_self (x : Atom) (t u : NomLam) :
    subst (.lam x t) x u = .lam x t :=
  subst_fresh (NomLam.fresh_lam_self x t)

/-- Identity substitution law: `subst t x (.var x) = t`. -/
@[simp] theorem subst_self (t : NomLam) (x : Atom) : subst t x (.var x) = t := by
  refine nomLam_fresh_ind {x} (P := fun t => subst t x (.var x) = t)
    (fun a => ?_) (fun t₁ t₂ ih₁ ih₂ => ?_) (fun a body ha ih => ?_) t
  · by_cases hax : a = x
    · subst hax; simp
    · simp [hax]
  · rw [subst_app, ih₁, ih₂]
  · have hax : a ≠ x := fun h => ha (Finset.mem_singleton.mpr h)
    rw [subst_lam_fresh hax ((NomLam.fresh_var_iff a x).mpr hax), ih]

/-- **Equivariance of Capture-Avoiding Substitution:**
`π •ₐ subst t x u = subst (π •ₐ t) (π x) (π •ₐ u)`. -/
theorem subst_act (π : AtomPerm) (t : NomLam) (x : Atom) (u : NomLam) :
    π •ₐ subst t x u = subst (π •ₐ t) (π x) (π •ₐ u) := by
  refine nomLam_fresh_ind (insert x u.fv)
    (P := fun t => π •ₐ subst t x u = subst (π •ₐ t) (π x) (π •ₐ u))
    (fun a => ?_) (fun t₁ t₂ ih₁ ih₂ => ?_) (fun a body ha ih => ?_) t
  · by_cases hax : a = x
    · subst hax; simp
    · have hπne : π a ≠ π x := fun h => hax (π.injective h)
      simp [hax, hπne]
  · rw [subst_app, NomLam.act_app, NomLam.act_app, subst_app, ih₁, ih₂]
  · simp only [Finset.mem_insert, not_or] at ha
    have hau : a #ₐ u := (NomLam.fresh_iff_not_mem_fv a u).mpr ha.2
    have hπax : π a ≠ π x := fun h => ha.1 (π.injective h)
    have hπau : π a #ₐ (π •ₐ u) := hau.act π
    rw [subst_lam_fresh ha.1 hau, NomLam.act_lam, NomLam.act_lam,
      subst_lam_fresh hπax hπau, ih]

/-- **Transposition Equivariance of Substitution:**
`(a b) •ₐ subst t c u = subst ((a b) •ₐ t) ((a b) c) ((a b) •ₐ u)`. -/
theorem subst_swap (a b c : Atom) (t u : NomLam) :
    swap a b •ₐ subst t c u = subst (swap a b •ₐ t) (swap a b c) (swap a b •ₐ u) :=
  subst_act (swap a b) t c u

/-- **Renaming-via-Substitution Law:** If `b #ₐ t`, then substituting `var b` for `a` equals
swapping `(b a)` across `t`. -/
theorem subst_rename_var {a b : Atom} {t : NomLam} (hb : b #ₐ t) :
    subst t a (.var b) = swap b a •ₐ t := by
  refine nomLam_fresh_ind {a, b} (P := fun t => b #ₐ t → subst t a (.var b) = swap b a •ₐ t)
    (fun c hbc => ?_) (fun t₁ t₂ ih₁ ih₂ hbt => ?_) (fun c body hc ih hbc => ?_) t hb
  · have hcb : c ≠ b := ((NomLam.fresh_var_iff b c).mp hbc).symm
    by_cases hca : c = a
    · subst hca; simp
    · rw [subst_var_ne hca, NomLam.act_var, swap_apply_of_ne hcb hca]
  · rcases (NomLam.fresh_app_iff b t₁ t₂).mp hbt with ⟨h1, h2⟩
    rw [subst_app, NomLam.act_app, ih₁ h1, ih₂ h2]
  · have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have hcb_var : c #ₐ NomLam.var b := (NomLam.fresh_var_iff c b).mpr hcb
    rw [subst_lam_fresh hca hcb_var, NomLam.act_lam, swap_apply_of_ne hcb hca]
    rcases (NomLam.fresh_lam_iff b c body).mp hbc with rfl | hbody
    · exact absurd rfl hcb
    · rw [ih hbody]

/-- Free-variable inclusion for substitution: `fv (subst t x u) ⊆ (fv t).erase x ∪ fv u`. -/
theorem fv_subst_subset (t : NomLam) (x : Atom) (u : NomLam) :
    (subst t x u).fv ⊆ t.fv.erase x ∪ u.fv := by
  refine nomLam_fresh_ind (insert x u.fv) (P := fun t => (subst t x u).fv ⊆ t.fv.erase x ∪ u.fv)
    (fun a => ?_) (fun t₁ t₂ ih₁ ih₂ => ?_) (fun a body ha ih => ?_) t
  · by_cases hax : a = x
    · subst hax
      rw [subst_var_eq]
      exact Finset.subset_union_right
    · rw [subst_var_ne hax]
      intro z hz
      rw [NomLam.fv_var, Finset.mem_singleton] at hz
      rw [hz]
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hax, Finset.mem_singleton_self a⟩)
  · intro z hz
    rw [subst_app, NomLam.fv_app, Finset.mem_union] at hz
    rw [NomLam.fv_app]
    rcases hz with h1 | h2
    · rcases Finset.mem_union.mp (ih₁ h1) with h1' | hu
      · rcases Finset.mem_erase.mp h1' with ⟨hzx, hzt₁⟩
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, Finset.mem_union_left _ hzt₁⟩)
      · exact Finset.mem_union_right _ hu
    · rcases Finset.mem_union.mp (ih₂ h2) with h2' | hu
      · rcases Finset.mem_erase.mp h2' with ⟨hzx, hzt₂⟩
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, Finset.mem_union_right _ hzt₂⟩)
      · exact Finset.mem_union_right _ hu
  · simp only [Finset.mem_insert, not_or] at ha
    have hau : a #ₐ u := (NomLam.fresh_iff_not_mem_fv a u).mpr ha.2
    rw [subst_lam_fresh ha.1 hau]
    intro z hz
    rw [NomLam.fv_lam, Finset.mem_erase] at hz
    rw [NomLam.fv_lam]
    rcases Finset.mem_union.mp (ih hz.2) with hbody | hu
    · rcases Finset.mem_erase.mp hbody with ⟨hzx, hzb⟩
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hz.1, hzb⟩⟩)
    · exact Finset.mem_union_right _ hu

/-- Simultaneous freshness is preserved by capture-avoiding substitution. -/
theorem fresh_subst {z x : Atom} {t u : NomLam} (ht : z #ₐ t) (hu : z #ₐ u) :
    z #ₐ subst t x u := by
  rw [NomLam.fresh_iff_not_mem_fv] at ht hu ⊢
  intro hmem
  rcases Finset.mem_union.mp (fv_subst_subset t x u hmem) with h1 | h2
  · exact ht (Finset.mem_of_mem_erase h1)
  · exact hu h2

/-- If `x #ₐ u`, then `x` is fresh for `subst t x u`. -/
theorem fresh_subst_target {x : Atom} {t u : NomLam} (hu : x #ₐ u) :
    x #ₐ subst t x u := by
  rw [NomLam.fresh_iff_not_mem_fv] at hu ⊢
  intro hmem
  rcases Finset.mem_union.mp (fv_subst_subset t x u hmem) with h1 | h2
  · exact (Finset.mem_erase.mp h1).1 rfl
  · exact hu h2

/-- **Barendregt Substitution Composition Lemma on `NomLam`:**
If `x ≠ y` and `x #ₐ v`, then `(t[x := u])[y := v] = (t[y := v])[x := u[y := v]]`. -/
theorem subst_comp {x y : Atom} {t u v : NomLam} (hxy : x ≠ y) (hxv : x #ₐ v) :
    subst (subst t x u) y v = subst (subst t y v) x (subst u y v) := by
  refine nomLam_fresh_ind ({x, y} ∪ u.fv ∪ v.fv)
    (P := fun t => subst (subst t x u) y v = subst (subst t y v) x (subst u y v))
    (fun a => ?_) (fun t₁ t₂ ih₁ ih₂ => ?_) (fun a body ha ih => ?_) t
  · by_cases hax : a = x
    · subst hax
      rw [subst_var_eq, subst_var_ne hxy, subst_var_eq]
    · by_cases hay : a = y
      · subst hay
        rw [subst_var_ne (Ne.symm hxy), subst_var_eq, subst_fresh hxv]
      · rw [subst_var_ne hax, subst_var_ne hay, subst_var_ne hax]
  · rw [subst_app, subst_app, subst_app, subst_app, ih₁, ih₂]
  · have hax : a ≠ x := fun h => ha (by simp [h])
    have hay : a ≠ y := fun h => ha (by simp [h])
    have hau : a #ₐ u := (NomLam.fresh_iff_not_mem_fv a u).mpr (fun h => ha (by simp [h]))
    have hav : a #ₐ v := (NomLam.fresh_iff_not_mem_fv a v).mpr (fun h => ha (by simp [h]))
    have hauv : a #ₐ subst u y v := fresh_subst hau hav
    rw [subst_lam_fresh hax hau, subst_lam_fresh hay hav,
      subst_lam_fresh hay hav, subst_lam_fresh hax hauv, ih]

/-- Chained renaming and substitution: if `y #ₐ t`, then `(t[x := y])[y := u] = t[x := u]`. -/
theorem subst_chain {x y : Atom} {t u : NomLam} (hy : y #ₐ t) :
    subst (subst t x (.var y)) y u = subst t x u := by
  by_cases hxy : x = y
  · subst hxy; simp
  · refine nomLam_fresh_ind ({x, y} ∪ u.fv)
      (P := fun t => y #ₐ t → subst (subst t x (.var y)) y u = subst t x u)
      (fun a hya => ?_) (fun t₁ t₂ ih₁ ih₂ hyt => ?_) (fun a body ha ih hyb => ?_) t hy
    · have hay : a ≠ y := ((NomLam.fresh_var_iff y a).mp hya).symm
      by_cases hax : a = x
      · subst hax; simp
      · rw [subst_var_ne hax, subst_var_ne hay, subst_var_ne hax]
    · rcases (NomLam.fresh_app_iff y t₁ t₂).mp hyt with ⟨h1, h2⟩
      rw [subst_app, subst_app, subst_app, ih₁ h1, ih₂ h2]
    · have hax : a ≠ x := fun h => ha (by simp [h])
      have hay : a ≠ y := fun h => ha (by simp [h])
      have hau : a #ₐ u := (NomLam.fresh_iff_not_mem_fv a u).mpr (fun h => ha (by simp [h]))
      have hay_var : a #ₐ NomLam.var y := (NomLam.fresh_var_iff a y).mpr hay
      rw [subst_lam_fresh hax hay_var, subst_lam_fresh hay hau, subst_lam_fresh hax hau]
      rcases (NomLam.fresh_lam_iff y a body).mp hyb with rfl | hbody
      · exact absurd rfl hay
      · rw [ih hbody]

/-- **Flagship Theorem 2 (Substitution Algebra & Freshness Laws on `NomLam`):**
Packages freshness cancellation, equivariance (general and transposition), renaming, freshness
preservation, and Barendregt's substitution composition lemma. -/
theorem gp02_substitution_algebra :
    (∀ (x : Atom) (t u : NomLam), x #ₐ t → subst t x u = t) ∧
    (∀ (π : AtomPerm) (t : NomLam) (x : Atom) (u : NomLam),
      π •ₐ subst t x u = subst (π •ₐ t) (π x) (π •ₐ u)) ∧
    (∀ (a b c : Atom) (t u : NomLam),
      swap a b •ₐ subst t c u = subst (swap a b •ₐ t) (swap a b c) (swap a b •ₐ u)) ∧
    (∀ (x y : Atom) (t u v : NomLam), x ≠ y → x #ₐ v →
      subst (subst t x u) y v = subst (subst t y v) x (subst u y v)) ∧
    (∀ (z x : Atom) (t u : NomLam), z #ₐ t → z #ₐ u → z #ₐ subst t x u) :=
  ⟨fun _ _ _ h => subst_fresh h,
   subst_act,
   subst_swap,
   fun _ _ _ _ _ hxy hxv => subst_comp hxy hxv,
   fun _ _ _ _ ht hu => fresh_subst ht hu⟩

/-! ### Computable Capture-Avoiding Substitution on `RawLam` -/

/-- Kernel-computable capture-avoiding substitution on raw λ-terms, renaming binders via
`freshAtom` away from `x`, `freeVars u`, and `freeVars (.lam a body)`. -/
def rawSubst (t : RawLam) (x : Atom) (u : RawLam) : RawLam :=
  match t with
  | .var a => if a = x then u else .var a
  | .app t₁ t₂ => .app (rawSubst t₁ x u) (rawSubst t₂ x u)
  | .lam a body =>
    let c := freshAtom (insert x (freeVars u ∪ freeVars (.lam a body)))
    .lam c (rawSubst (swap c a •ₐ body) x u)
termination_by rawSize t
decreasing_by
  · simp [rawSize]; omega
  · simp [rawSize]; omega
  · simp [rawSize]

/-- Auxiliary size-indexed proof that `rawSubst` computes `subst` on `NomLam`. -/
private theorem mk_rawSubst_eq_subst_aux :
    ∀ n : ℕ, ∀ (t : RawLam) (x : Atom) (u : RawLam), rawSize t ≤ n →
      NomLam.mk (rawSubst t x u) = subst (.mk t) x (.mk u) := by
  intro n
  induction n with
  | zero =>
    intro t _ _ hsz
    cases t <;> simp [rawSize] at hsz
  | succ n ih =>
    intro t x u hsz
    cases t with
    | var a =>
      rw [rawSubst]
      by_cases hax : a = x
      · subst hax
        simp only [ite_true]
        exact (subst_var_eq a (.mk u)).symm
      · simp only [hax, ite_false]
        exact (subst_var_ne hax (.mk u)).symm
    | app t₁ t₂ =>
      simp only [rawSize] at hsz
      rw [rawSubst, ← NomLam.app_mk, ← NomLam.app_mk, subst_app,
        ih t₁ x u (by omega), ih t₂ x u (by omega)]
    | lam a body =>
      simp only [rawSize] at hsz
      rw [rawSubst]
      let c : Atom := freshAtom (insert x (freeVars u ∪ freeVars (.lam a body)))
      have hc_not : c ∉ insert x (freeVars u ∪ freeVars (.lam a body)) := freshAtom_not_mem _
      have hcx : c ≠ x := fun h => hc_not (Finset.mem_insert.mpr (Or.inl h))
      have hcu : c #ₐ NomLam.mk u :=
        (NomLam.fresh_iff_not_mem_fv c (.mk u)).mpr (fun h =>
          hc_not (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
      have hclam : c #ₐ NomLam.lam a (.mk body) :=
        (NomLam.fresh_iff_not_mem_fv c (.lam a (.mk body))).mpr (fun h =>
          hc_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
      have hrename : NomLam.mk (.lam a body) = NomLam.lam c (.mk (swap c a •ₐ body)) := by
        rw [← NomLam.lam_mk]
        rcases (NomLam.fresh_lam_iff c a (.mk body)).mp hclam with hca | hcbody
        · rw [hca]; simp
        · rw [NomLam.lam_swap_fresh hcbody, NomLam.act_mk]
      rw [hrename, subst_lam_fresh hcx hcu, ← NomLam.lam_mk,
        ih (swap c a •ₐ body) x u (by rw [rawSize_act]; omega)]

/-- `rawSubst` implements `NomLam` capture-avoiding substitution exactly on the quotient. -/
theorem mk_rawSubst_eq_subst (t : RawLam) (x : Atom) (u : RawLam) :
    NomLam.mk (rawSubst t x u) = subst (.mk t) x (.mk u) :=
  mk_rawSubst_eq_subst_aux (rawSize t) t x u (le_refl _)

/-- `rawSubst` respects `AlphaEq` in both term arguments. -/
theorem rawSubst_alphaEq {t₁ t₂ u₁ u₂ : RawLam} (x : Atom)
    (ht : AlphaEq t₁ t₂) (hu : AlphaEq u₁ u₂) :
    AlphaEq (rawSubst t₁ x u₁) (rawSubst t₂ x u₂) := by
  rw [← NomLam.mk_eq_iff, mk_rawSubst_eq_subst, mk_rawSubst_eq_subst,
    (NomLam.mk_eq_iff t₁ t₂).mpr ht, (NomLam.mk_eq_iff u₁ u₂).mpr hu]

/-! ## 3. Flagship Theorem 3: Finite-Support Sharpness & Kernel-Checked Witnesses -/

/-- The infinite/co-infinite set of even atoms `{2k | k ∈ ℕ}` inside the permutation set `Set Atom`. -/
def evenAtoms : Set Atom := { a : Atom | a % 2 = 0 }

/-- No finite atom set supports `evenAtoms` under the direct-image permutation action on `Set Atom`. -/
theorem evenAtoms_not_supports (S : Finset Atom) : ¬ Supports S evenAtoms := by
  intro hS
  let m : ℕ := freshAtom S
  let e : ℕ := 2 * (m + 1)
  let o : ℕ := 2 * (m + 1) + 1
  have heS : e ∉ S := not_mem_of_ge_freshAtom (by change m ≤ 2 * (m + 1); omega)
  have hoS : o ∉ S := not_mem_of_ge_freshAtom (by change m ≤ 2 * (m + 1) + 1; omega)
  have hfix : swap e o •ₐ evenAtoms = evenAtoms := (supports_iff_swap.mp hS) e o heS hoS
  have ho_in : o ∈ swap e o •ₐ evenAtoms := by
    rw [mem_act_set, swap_inv, atom_act_def, swap_apply_right]
    change (2 * (m + 1)) % 2 = 0
    omega
  rw [hfix] at ho_in
  have ho_even : (2 * (m + 1) + 1) % 2 = 0 := ho_in
  omega

/-- `evenAtoms` has no finite support in `Set Atom`. -/
theorem evenAtoms_no_fin_supp : ¬ HasFinSupp evenAtoms := by
  rintro ⟨S, hS⟩
  exact evenAtoms_not_supports S hS

/-- No atom is fresh for `evenAtoms` (freshness collapses to the empty relation without finite
support). -/
theorem evenAtoms_no_fresh (a : Atom) : ¬ (a #ₐ evenAtoms) := by
  rintro ⟨S, hS, _⟩
  exact evenAtoms_not_supports S hS

/-- `Set Atom` fails the finite-support axiom of nominal sets. -/
theorem set_atom_not_all_fin_supp : ¬ (∀ A : Set Atom, HasFinSupp A) :=
  fun h => evenAtoms_no_fin_supp (h evenAtoms)

/-- Non-finitely-supported parity predicate on atoms: `evenPred a ↔ a % 2 = 0`. -/
def evenPred (a : Atom) : Prop := a % 2 = 0

/-- No finite atom set supports `evenPred` under the conjugation action on `Atom → Prop`. -/
theorem evenPred_not_supports (S : Finset Atom) : ¬ Supports S evenPred := by
  intro hS
  let m : ℕ := freshAtom S
  let e : ℕ := 2 * (m + 1)
  let o : ℕ := 2 * (m + 1) + 1
  have heS : e ∉ S := not_mem_of_ge_freshAtom (by change m ≤ 2 * (m + 1); omega)
  have hoS : o ∉ S := not_mem_of_ge_freshAtom (by change m ≤ 2 * (m + 1) + 1; omega)
  have hfix : swap e o •ₐ evenPred = evenPred := (supports_iff_swap.mp hS) e o heS hoS
  have ho_eq : evenPred e = evenPred o := by
    have := congrFun hfix o
    simpa [fun_act_apply] using this
  have he_true : evenPred e := by change (2 * (m + 1)) % 2 = 0; omega
  have ho_true : evenPred o := ho_eq ▸ he_true
  have ho_mod : (2 * (m + 1) + 1) % 2 = 0 := ho_true
  omega

/-- **Failure of Some–Any Equivalence Without Finite Support / Equivariance:**
`evenPred` holds for some atom fresh for `0` (`a = 2`), yet fails for another atom fresh for `0`
(`a = 1`). -/
theorem evenPred_fails_some_any :
    (∃ a : Atom, a #ₐ (0 : Atom) ∧ evenPred a) ∧
    ¬ (∀ a : Atom, a #ₐ (0 : Atom) → evenPred a) := by
  constructor
  · exact ⟨2, (fresh_atom_iff 2 0).mpr (by decide), by show 2 % 2 = 0; decide⟩
  · intro hall
    have h1 : evenPred 1 := hall 1 ((fresh_atom_iff 1 0).mpr (by decide))
    exact absurd h1 (by show ¬ (1 % 2 = 0); decide)

/-- **Failure of `И` Self-Duality Without Finite Support:**
Neither `И a. evenPred a` nor `И a. ¬ evenPred a` holds, demonstrating that `NewQuant`
self-duality (`newQuant_not_iff_of_supports`) strictly requires finite support. -/
theorem evenPred_fails_newQuant_self_duality :
    ¬ NewQuant evenPred ∧ ¬ NewQuant (fun a => ¬ evenPred a) := by
  constructor
  · rintro ⟨S, hS⟩
    let m : ℕ := freshAtom S
    let o : ℕ := 2 * (m + 1) + 1
    have hoS : o ∉ S := not_mem_of_ge_freshAtom (by change m ≤ 2 * (m + 1) + 1; omega)
    have ho : (2 * (m + 1) + 1) % 2 = 0 := hS o hoS
    omega
  · rintro ⟨S, hS⟩
    let m : ℕ := freshAtom S
    let e : ℕ := 2 * (m + 1)
    have heS : e ∉ S := not_mem_of_ge_freshAtom (by change m ≤ 2 * (m + 1); omega)
    exact hS e heS (by change (2 * (m + 1)) % 2 = 0; omega)

/-- **Flagship Theorem 3a (Finite-Support Sharpness Counterexample):**
Proves that the finite-support axiom is strictly necessary both for freshness and for the
Some–Any / `И` self-duality theorems. -/
theorem gp02_finite_support_sharpness :
    (¬ HasFinSupp evenAtoms) ∧
    (∀ a : Atom, ¬ (a #ₐ evenAtoms)) ∧
    (∀ S : Finset Atom, ¬ Supports S evenPred) ∧
    ((∃ a : Atom, a #ₐ (0 : Atom) ∧ evenPred a) ∧
      ¬ (∀ a : Atom, a #ₐ (0 : Atom) → evenPred a)) ∧
    (¬ NewQuant evenPred ∧ ¬ NewQuant (fun a => ¬ evenPred a)) :=
  ⟨evenAtoms_no_fin_supp, evenAtoms_no_fresh, evenPred_not_supports,
   evenPred_fails_some_any, evenPred_fails_newQuant_self_duality⟩

/-! ### Kernel-Reducible (`rfl`/`decide`) α-Equivalence & Capture-Avoiding Substitution Executors -/

/-- Pure list-based maximum over atoms, reducible by kernel `rfl`/`decide`. -/
def listMaxAtom : List Atom → Atom
  | [] => 0
  | a :: l => max a (listMaxAtom l)

/-- Every atom in `l` is at most `listMaxAtom l`. -/
theorem le_listMaxAtom {l : List Atom} {a : Atom} (ha : a ∈ l) : a ≤ listMaxAtom l := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.le_max_left a (listMaxAtom l)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right b (listMaxAtom l))

/-- Pure list-based fresh atom strictly exceeding every element of `l`. -/
def freshAtomList (l : List Atom) : Atom := listMaxAtom l + 1

/-- `freshAtomList l` is never a member of `l`. -/
theorem freshAtomList_not_mem (l : List Atom) : freshAtomList l ∉ l := by
  intro hmem
  have hle : listMaxAtom l + 1 ≤ listMaxAtom l := le_listMaxAtom hmem
  exact Nat.not_succ_le_self _ hle

/-- Pure list-based collector of all atoms (free or bound) in a raw λ-term, kernel-reducible. -/
def rawAtomsList : RawLam → List Atom
  | .var a => [a]
  | .app t u => rawAtomsList t ++ rawAtomsList u
  | .lam a t => a :: rawAtomsList t

/-- Every free variable of `t` occurs in `rawAtomsList t`. -/
theorem mem_rawAtomsList_of_mem_freeVars {t : RawLam} {a : Atom} (ha : a ∈ freeVars t) :
    a ∈ rawAtomsList t := by
  induction t with
  | var b =>
    simp only [freeVars_var, Finset.mem_singleton] at ha
    subst ha; simp [rawAtomsList]
  | app t u iht ihu =>
    simp only [freeVars_app, Finset.mem_union] at ha
    rcases ha with h1 | h2
    · exact List.mem_append_left _ (iht h1)
    · exact List.mem_append_right _ (ihu h2)
  | lam b t iht =>
    simp only [freeVars_lam, Finset.mem_erase] at ha
    exact List.mem_cons_of_mem b (iht ha.2)

/-- Pure kernel-reducible atom transposition on `RawLam`. -/
def swapRaw (a b : Atom) : RawLam → RawLam
  | .var c => .var (swapFun a b c)
  | .app t u => .app (swapRaw a b t) (swapRaw a b u)
  | .lam c t => .lam (swapFun a b c) (swapRaw a b t)

/-- `swapRaw a b t` equals the permutation action `swap a b •ₐ t`. -/
theorem swapRaw_eq_act (a b : Atom) (t : RawLam) : swapRaw a b t = swap a b •ₐ t := by
  induction t with
  | var _ => rfl
  | app t u iht ihu => exact congrArg₂ RawLam.app iht ihu
  | lam c t iht => exact congrArg (RawLam.lam (swapFun a b c)) iht

/-- Pure fuel-bounded, kernel-reducible α-equivalence decider on `RawLam`. -/
def alphaEqExec : ℕ → RawLam → RawLam → Bool
  | 0, _, _ => false
  | _ + 1, .var a, .var b => a == b
  | fuel + 1, .app t₁ u₁, .app t₂ u₂ => alphaEqExec fuel t₁ t₂ && alphaEqExec fuel u₁ u₂
  | fuel + 1, .lam a t, .lam b u =>
    let c := freshAtomList (rawAtomsList (.lam a t) ++ rawAtomsList (.lam b u))
    alphaEqExec fuel (swapRaw c a t) (swapRaw c b u)
  | _ + 1, _, _ => false

/-- `alphaEqExec` with fuel at least `rawSize t` is sound and complete for `AlphaEq`. -/
theorem alphaEqExec_eq_true_iff :
    ∀ fuel : ℕ, ∀ t u : RawLam, rawSize t ≤ fuel → (alphaEqExec fuel t u = true ↔ AlphaEq t u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _ hsz
    cases t <;> simp [rawSize] at hsz
  | succ fuel ih =>
    intro t u hsz
    cases t with
    | var a =>
      cases u with
      | var b =>
        simp only [alphaEqExec, beq_iff_eq]
        exact ⟨fun h => h ▸ AlphaEq.var a, fun h => by cases h; rfl⟩
      | app _ _ => simp [alphaEqExec]; intro h; cases h
      | lam _ _ => simp [alphaEqExec]; intro h; cases h
    | app t₁ t₂ =>
      cases u with
      | var _ => simp [alphaEqExec]; intro h; cases h
      | app u₁ u₂ =>
        simp only [rawSize] at hsz
        simp only [alphaEqExec, Bool.and_eq_true, ih t₁ u₁ (by omega), ih t₂ u₂ (by omega)]
        exact ⟨fun ⟨h1, h2⟩ => AlphaEq.app h1 h2,
          fun h => by cases h with | app h1 h2 => exact ⟨h1, h2⟩⟩
      | lam _ _ => simp [alphaEqExec]; intro h; cases h
    | lam a t =>
      cases u with
      | var _ => simp [alphaEqExec]; intro h; cases h
      | app _ _ => simp [alphaEqExec]; intro h; cases h
      | lam b u =>
        simp only [rawSize] at hsz
        simp only [alphaEqExec, swapRaw_eq_act]
        let c := freshAtomList (rawAtomsList (.lam a t) ++ rawAtomsList (.lam b u))
        have hct : c ∉ freeVars (.lam a t) := fun h =>
          freshAtomList_not_mem _ (List.mem_append_left _ (mem_rawAtomsList_of_mem_freeVars h))
        have hcu : c ∉ freeVars (.lam b u) := fun h =>
          freshAtomList_not_mem _ (List.mem_append_right _ (mem_rawAtomsList_of_mem_freeVars h))
        rw [ih (swap c a •ₐ t) (swap c b •ₐ u) (by rw [rawSize_act]; omega)]
        constructor
        · intro h; exact AlphaEq.lam c hct hcu h
        · intro h; exact (alphaEq_lam_iff_forall a b t u).mp h c hct hcu

/-- Pure fuel-bounded, kernel-reducible capture-avoiding substitution on `RawLam`. -/
def rawSubstExec : ℕ → RawLam → Atom → RawLam → RawLam
  | 0, t, _, _ => t
  | _ + 1, .var a, x, u => if a == x then u else .var a
  | fuel + 1, .app t₁ t₂, x, u => .app (rawSubstExec fuel t₁ x u) (rawSubstExec fuel t₂ x u)
  | fuel + 1, .lam a body, x, u =>
    let c := freshAtomList (x :: (rawAtomsList u ++ rawAtomsList (.lam a body)))
    .lam c (rawSubstExec fuel (swapRaw c a body) x u)

/-- `rawSubstExec` with fuel at least `rawSize t` computes `subst` exactly on `NomLam`. -/
theorem mk_rawSubstExec_eq_subst :
    ∀ fuel : ℕ, ∀ (t : RawLam) (x : Atom) (u : RawLam), rawSize t ≤ fuel →
      NomLam.mk (rawSubstExec fuel t x u) = subst (.mk t) x (.mk u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _ _ hsz
    cases t <;> simp [rawSize] at hsz
  | succ fuel ih =>
    intro t x u hsz
    cases t with
    | var a =>
      simp only [rawSubstExec, beq_iff_eq]
      by_cases hax : a = x
      · subst hax
        simp only [ite_true]
        exact (subst_var_eq a (.mk u)).symm
      · simp only [hax, ite_false]
        exact (subst_var_ne hax (.mk u)).symm
    | app t₁ t₂ =>
      simp only [rawSize] at hsz
      rw [rawSubstExec, ← NomLam.app_mk, ← NomLam.app_mk, subst_app,
        ih t₁ x u (by omega), ih t₂ x u (by omega)]
    | lam a body =>
      simp only [rawSize] at hsz
      simp only [rawSubstExec, swapRaw_eq_act]
      let c := freshAtomList (x :: (rawAtomsList u ++ rawAtomsList (.lam a body)))
      have hc_not : c ∉ x :: (rawAtomsList u ++ rawAtomsList (.lam a body)) :=
        freshAtomList_not_mem _
      have hcx : c ≠ x := fun h => hc_not (List.mem_cons_self .. |> (h ▸ ·))
      have hcu : c #ₐ NomLam.mk u :=
        (NomLam.fresh_iff_not_mem_fv c (.mk u)).mpr (fun h =>
          hc_not (List.mem_cons_of_mem x (List.mem_append_left _ (mem_rawAtomsList_of_mem_freeVars h))))
      have hclam : c #ₐ NomLam.lam a (.mk body) :=
        (NomLam.fresh_iff_not_mem_fv c (.lam a (.mk body))).mpr (fun h =>
          hc_not (List.mem_cons_of_mem x (List.mem_append_right _ (mem_rawAtomsList_of_mem_freeVars h))))
      have hrename : NomLam.mk (.lam a body) = NomLam.lam c (.mk (swap c a •ₐ body)) := by
        rw [← NomLam.lam_mk]
        rcases (NomLam.fresh_lam_iff c a (.mk body)).mp hclam with hca | hcbody
        · rw [hca]; simp
        · rw [NomLam.lam_swap_fresh hcbody, NomLam.act_mk]
      rw [hrename, subst_lam_fresh hcx hcu, ← NomLam.lam_mk,
        ih (swap c a •ₐ body) x u (by rw [rawSize_act]; omega)]

/-- Kernel-checked `rfl` witness: `λx₀. x₀ ∼ λx₁. x₁`. -/
theorem witness_alpha_id :
    alphaEqExec 4 (.lam 0 (.var 0)) (.lam 1 (.var 1)) = true := rfl

/-- Kernel-checked `rfl` witness: `λx₀. λx₁. x₀ ∼ λx₂. λx₃. x₂`. -/
theorem witness_alpha_const :
    alphaEqExec 6 (.lam 0 (.lam 1 (.var 0))) (.lam 2 (.lam 3 (.var 2))) = true := rfl

/-- Kernel-checked `rfl` witness: `λx₀. λx₁. x₀ ≁ λx₀. λx₁. x₁` (K ≠ KI). -/
theorem witness_alpha_k_ne_ki :
    alphaEqExec 6 (.lam 0 (.lam 1 (.var 0))) (.lam 0 (.lam 1 (.var 1))) = false := rfl

/-- Kernel-checked `rfl` witness: capture-avoiding `(λx₀. x₁)[x₁ := x₀] ∼ λx₂. x₀`. -/
theorem witness_capture_avoid_bool :
    alphaEqExec 6 (rawSubstExec 6 (.lam 0 (.var 1)) 1 (.var 0)) (.lam 2 (.var 0)) = true := rfl

/-- Kernel-checked `rfl` witness: capture is genuinely avoided (`(λx₀. x₁)[x₁ := x₀] ≁ λx₀. x₀`). -/
theorem witness_capture_avoid_not_captured_bool :
    alphaEqExec 6 (rawSubstExec 6 (.lam 0 (.var 1)) 1 (.var 0)) (.lam 0 (.var 0)) = false := rfl

/-- Kernel-checked `rfl` witness: nested binder capture avoidance
`(λx₀. λx₂. x₀ x₁)[x₁ := x₀ x₂] ∼ λx₃. λx₄. x₃ (x₀ x₂)`. -/
theorem witness_nested_capture_avoid_bool :
    alphaEqExec 10
      (rawSubstExec 10 (.lam 0 (.lam 2 (.app (.var 0) (.var 1)))) 1 (.app (.var 0) (.var 2)))
      (.lam 3 (.lam 4 (.app (.var 3) (.app (.var 0) (.var 2))))) = true := rfl

/-- Kernel-checked `decide` witness: transposition composition `(0 1) * (1 2)` acts as the
3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem witness_swap_three_cycle :
    (swap 0 1 * swap 1 2) 0 = 1 ∧
    (swap 0 1 * swap 1 2) 1 = 2 ∧
    (swap 0 1 * swap 1 2) 2 = 0 := by decide

/-- **Flagship Theorem 3b (Concrete Quotient Witnesses on `NomLam`):**
Lifts the `rfl`-checked raw witnesses to concrete equalities and disequalities on `NomLam`. -/
theorem gp02_concrete_nomLam_witnesses :
    (NomLam.lam 0 (.var 0) = NomLam.lam 1 (.var 1)) ∧
    (NomLam.lam 0 (.lam 1 (.var 0)) = NomLam.lam 2 (.lam 3 (.var 2))) ∧
    (NomLam.lam 0 (.lam 1 (.var 0)) ≠ NomLam.lam 0 (.lam 1 (.var 1))) ∧
    (subst (NomLam.lam 0 (.var 1)) 1 (.var 0) = NomLam.lam 2 (.var 0)) ∧
    (subst (NomLam.lam 0 (.var 1)) 1 (.var 0) ≠ NomLam.lam 0 (.var 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (NomLam.mk_eq_iff _ _).mpr
      ((alphaEqExec_eq_true_iff 4 _ _ (by decide)).mp witness_alpha_id)
  · exact (NomLam.mk_eq_iff _ _).mpr
      ((alphaEqExec_eq_true_iff 6 _ _ (by decide)).mp witness_alpha_const)
  · intro h
    have hα := (alphaEqExec_eq_true_iff 6 _ _ (by decide)).mpr ((NomLam.mk_eq_iff _ _).mp h)
    rw [witness_alpha_k_ne_ki] at hα
    exact Bool.false_ne_true hα
  · change subst (.mk (.lam 0 (.var 1))) 1 (.mk (.var 0)) = .mk (.lam 2 (.var 0))
    rw [← mk_rawSubstExec_eq_subst 6 (.lam 0 (.var 1)) 1 (.var 0) (by decide)]
    exact (NomLam.mk_eq_iff _ _).mpr
      ((alphaEqExec_eq_true_iff 6 _ _ (by decide)).mp witness_capture_avoid_bool)
  · intro h
    change subst (.mk (.lam 0 (.var 1))) 1 (.mk (.var 0)) = .mk (.lam 0 (.var 0)) at h
    rw [← mk_rawSubstExec_eq_subst 6 (.lam 0 (.var 1)) 1 (.var 0) (by decide)] at h
    have hα := (alphaEqExec_eq_true_iff 6 _ _ (by decide)).mpr ((NomLam.mk_eq_iff _ _).mp h)
    rw [witness_capture_avoid_not_captured_bool] at hα
    exact Bool.false_ne_true hα

end PNP.GP02FreshnessInductionAndSharpnessTheorem
