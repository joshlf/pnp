/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookUrquhartPVOmegaCore

/-!
# Howard–Bezem Strong Majorizability `≤*` Over Higher-Type Feasible Functionals `PV^ω`

This module formalizes Howard–Bezem strong majorizability `≤*` over the finite-type feasible
functional calculus `PV^ω` (`PNP.CookUrquhartPVOmegaCore`, following Cook and Urquhart,
*Ann. Pure Appl. Logic* 63(2):103–200, 1993, `doi:10.1016/0168-0072(93)90044-E`), laying the
order-theoretic and syntactic foundation for the Bounded Functional Interpretation (`BFI`,
Fernando Ferreira and Paulo Oliva, *Ann. Pure Appl. Logic* 135(1–3):73–112, 2005,
`doi:10.1016/j.apal.2004.11.001`) and Bounded Modified Realizability (`BMR`, Gilda Ferreira and
Paulo Oliva, *Ann. Pure Appl. Logic* 163(8):1030–1049, 2012,
`doi:10.1016/j.apal.2011.12.025`).

## Prior-Art Credit and Scope

Formalizations of Gödel's Dialectica interpretation exist in `mathlib4` (`Dialectica/*`) and in
`https://github.com/google-deepmind/formal-papers` (`DialecticaMajorizability.lean`, which targets
unbounded System `T` and `WE-PA^ω`). The present development addresses the complementary bounded
arithmetic regime: finite-type feasible functionals `PV^ω`, syntactic Cobham `PV₁` polynomial
majorants via `polyBoundFunc`, monotone `max*` join terms, and their application to bounded
arithmetic (`S¹₂`, `KPT`) and binary-tree compactness (`WKL`).

## Contents

1. **Section 1 — Howard–Bezem Strong Majorizability `≤*` & Monotone Joins (`maxVal`, `maxTerm`):**
   - Defines `StrongMaj σ x y` (`x ≤* y`) recursively over `CookUrquhartPVOmega.SimpleType`:
     at `.arrow σ τ`, `f ≤* g` requires `∀ a b, a ≤* b → f a ≤* g b ∧ g a ≤* g b`, guaranteeing
     both right-reflexivity (`strongMaj_right_refl : x ≤* y → y ≤* y`) and full transitivity
     (`strongMaj_trans : x ≤* y → y ≤* z → x ≤* z`) without `Classical.choice`.
   - Defines semantic and syntactic monotone joins (`maxVal`, `maxT`, `maxTerm`) and proves
     preservation under application, lambda abstraction, pairing/projections, conditionals, and
     bounded limited recursion on binary notation (`evalLRN`).
2. **Section 2 — Syntactic `PV^ω` Majorizability Theorem (`majorizeTerm`, `pvOmega_strong_majorizability`):**
   - Maps every `PVOmegaTerm Γ σ` to an explicit self-majorizing `PV^ω` term `majorizeTerm t`
     using `PV1BoundedArithmetic.polyBoundFunc` on base `PV₁` subterms, `maxTerm` on higher-type
     conditionals, and `maxT base* (bd*.substOne x*)` on `lrnTerm`.
   - Proves `pvOmega_strong_majorizability` constructively (`[propext, Quot.sound]`): under any
     `EnvStrongMaj ρ₁ ρ₂`, `evalPVOmega ρ₁ t ≤* evalPVOmega ρ₂ (majorizeTerm t)` and
     `majorizeTerm t` is monotone (`IsMonotoneTerm`).
   - Extracts monotone pure Cobham `PV₁` functions and clocked `BinaryMachine` `BMPolyTimeFn`
     transducers from closed first-order `PV^ω` majorants
     (`strongMaj_pvOmega_first_order_extracts_monotone_pv1`).
3. **Section 3 — Concrete Separations (`PointwiseLe`, `HowardMaj`, and `StrongMaj`):**
   - Separates strong majorizability `≤*` from naive pointwise `≤` at type `(Nat → Nat) → Nat`
     (`pointwiseLe_not_implies_strongMaj_type2`) and from Howard majorizability at type `Nat → Nat`
     (`howardMaj_not_implies_strongMaj_type1`), backed by finite-domain `decide` certificates
     (`fin_type2_pointwise_separates_strongMaj_decide`,
     `fin_type1_howard_separates_strongMaj_decide`).
-/

namespace PNP.StrongMajorizabilityPVOmega

open PNP.CookUrquhartPVOmega
open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Howard–Bezem Strong Majorizability `≤*` & Monotone Joins -/

/-- Howard–Bezem strong majorizability `x ≤* y` at every finite simple type `σ` of `PV^ω`.
At function types `.arrow σ τ`, `f ≤* g` requires `∀ a b, a ≤* b → f a ≤* g b ∧ g a ≤* g b`,
enforcing monotonicity of `g` so that `≤*` is transitive and right-reflexive across all types. -/
def StrongMaj : (σ : SimpleType) → Denote σ → Denote σ → Prop
  | .unit, _, _ => True
  | .nat, x, y => x ≤ y
  | .prod σ τ, x, y => StrongMaj σ x.1 y.1 ∧ StrongMaj τ x.2 y.2
  | .arrow σ τ, f, g =>
      ∀ a b : Denote σ, StrongMaj σ a b → StrongMaj τ (f a) (g b) ∧ StrongMaj τ (g a) (g b)

/-- A functional `y : Denote σ` is strongly monotone (self-majorizing) when `StrongMaj σ y y`. -/
def IsMonotone (σ : SimpleType) (y : Denote σ) : Prop :=
  StrongMaj σ y y

/-- Right-reflexivity of Howard–Bezem strong majorizability: any strong majorant `y` of `x` is
itself strongly monotone (`y ≤* y`). -/
theorem strongMaj_right_refl : ∀ {σ : SimpleType} {x y : Denote σ},
    StrongMaj σ x y → StrongMaj σ y y
  | .unit, _, _, _ => trivial
  | .nat, _, y, _ => Nat.le_refl y
  | .prod _ _, _, _, ⟨h1, h2⟩ => ⟨strongMaj_right_refl h1, strongMaj_right_refl h2⟩
  | .arrow _ _, _, _, h => fun a b hab => ⟨(h a b hab).2, (h a b hab).2⟩

/-- Transitivity of Howard–Bezem strong majorizability at every finite simple type `σ`. -/
theorem strongMaj_trans : ∀ {σ : SimpleType} {x y z : Denote σ},
    StrongMaj σ x y → StrongMaj σ y z → StrongMaj σ x z
  | .unit, _, _, _, _, _ => trivial
  | .nat, _, _, _, hxy, hyz => Nat.le_trans hxy hyz
  | .prod _ _, _, _, _, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩ =>
      ⟨strongMaj_trans hx1 hy1, strongMaj_trans hx2 hy2⟩
  | .arrow _ _, _, _, _, hxy, hyz => fun a b hab =>
      have hb : StrongMaj _ b b := strongMaj_right_refl hab
      have h1 := (hxy a b hab).1
      have h2 := (hyz b b hb).1
      have h3 := (hyz a b hab).2
      ⟨strongMaj_trans h1 h2, h3⟩

/-- Downward closure of strong majorizability: if `x ≤* y`, then `y` strongly majorizes every
`z ≤* x` (the strict `≤*` monotonicity guard required by `BFI` and `BMR`). -/
theorem strongMaj_downward_closed {σ : SimpleType} {x y : Denote σ}
    (hxy : StrongMaj σ x y) : ∀ z : Denote σ, StrongMaj σ z x → StrongMaj σ z y :=
  fun _ hzx => strongMaj_trans hzx hxy

/-- The canonical default inhabitant `defaultVal σ` is strongly monotone at every type `σ`. -/
theorem strongMaj_defaultVal : ∀ σ : SimpleType, StrongMaj σ (defaultVal σ) (defaultVal σ)
  | .unit => trivial
  | .nat => Nat.le_refl 0
  | .prod σ τ => ⟨strongMaj_defaultVal σ, strongMaj_defaultVal τ⟩
  | .arrow _ τ => fun _ _ _ => ⟨strongMaj_defaultVal τ, strongMaj_defaultVal τ⟩

/-- Strong majorizability is preserved by pairing. -/
theorem strongMaj_pair {σ τ : SimpleType} {a₁ a₂ : Denote σ} {b₁ b₂ : Denote τ}
    (ha : StrongMaj σ a₁ a₂) (hb : StrongMaj τ b₁ b₂) :
    StrongMaj (.prod σ τ) (a₁, b₁) (a₂, b₂) :=
  ⟨ha, hb⟩

/-- Strong majorizability is preserved by first projection. -/
theorem strongMaj_fst {σ τ : SimpleType} {p q : Denote (.prod σ τ)}
    (h : StrongMaj (.prod σ τ) p q) : StrongMaj σ p.1 q.1 :=
  h.1

/-- Strong majorizability is preserved by second projection. -/
theorem strongMaj_snd {σ τ : SimpleType} {p q : Denote (.prod σ τ)}
    (h : StrongMaj (.prod σ τ) p q) : StrongMaj τ p.2 q.2 :=
  h.2

/-- Strong majorizability is preserved by higher-type application. -/
theorem strongMaj_app {σ τ : SimpleType} {f g : Denote (.arrow σ τ)} {a b : Denote σ}
    (hf : StrongMaj (.arrow σ τ) f g) (ha : StrongMaj σ a b) :
    StrongMaj τ (f a) (g b) :=
  (hf a b ha).1

/-- Introduction principle for strong majorizability of lambda abstractions. -/
theorem strongMaj_lam {σ τ : SimpleType} {f g : Denote σ → Denote τ}
    (h : ∀ a b : Denote σ, StrongMaj σ a b → StrongMaj τ (f a) (g b) ∧ StrongMaj τ (g a) (g b)) :
    StrongMaj (.arrow σ τ) f g :=
  h

/-- Pointwise higher-type maximum `maxVal σ x y`, serving as the monotone `max*` join operator
on every finite simple type `σ`. -/
def maxVal : (σ : SimpleType) → Denote σ → Denote σ → Denote σ
  | .unit, _, _ => PUnit.unit
  | .nat, x, y => Nat.max x y
  | .prod σ τ, x, y => (maxVal σ x.1 y.1, maxVal τ x.2 y.2)
  | .arrow _ τ, f, g => fun a => maxVal τ (f a) (g a)

/-- `maxVal` preserves `StrongMaj` simultaneously in both arguments. -/
theorem strongMaj_maxVal_both : ∀ {σ : SimpleType} {x₁ y₁ x₂ y₂ : Denote σ},
    StrongMaj σ x₁ y₁ → StrongMaj σ x₂ y₂ →
    StrongMaj σ (maxVal σ x₁ x₂) (maxVal σ y₁ y₂)
  | .unit, _, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, h1, h2 => Nat.max_le.mpr
      ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  | .prod _ _, _, _, _, _, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩ =>
      ⟨strongMaj_maxVal_both hx1 hy1, strongMaj_maxVal_both hx2 hy2⟩
  | .arrow _ _, _, _, _, _, h1, h2 => fun a b hab =>
      ⟨strongMaj_maxVal_both (h1 a b hab).1 (h2 a b hab).1,
       strongMaj_maxVal_both (h1 a b hab).2 (h2 a b hab).2⟩

/-- Left upper-bound property of `maxVal`: if `x ≤* y₁` and `y₂` is monotone, then
`x ≤* maxVal σ y₁ y₂`. -/
theorem strongMaj_le_maxVal_left : ∀ {σ : SimpleType} {x y₁ y₂ : Denote σ},
    StrongMaj σ x y₁ → StrongMaj σ y₂ y₂ → StrongMaj σ x (maxVal σ y₁ y₂)
  | .unit, _, _, _, _, _ => trivial
  | .nat, _, _, _, h1, _ => Nat.le_trans h1 (Nat.le_max_left _ _)
  | .prod _ _, _, _, _, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ =>
      ⟨strongMaj_le_maxVal_left h1a h2a, strongMaj_le_maxVal_left h1b h2b⟩
  | .arrow _ _, _, _, _, h1, h2 => fun a b hab =>
      have hb : StrongMaj _ b b := strongMaj_right_refl hab
      ⟨strongMaj_le_maxVal_left (h1 a b hab).1 (h2 b b hb).1,
       strongMaj_maxVal_both (h1 a b hab).2 (h2 a b hab).2⟩

/-- Right upper-bound property of `maxVal`: if `y₁` is monotone and `x ≤* y₂`, then
`x ≤* maxVal σ y₁ y₂`. -/
theorem strongMaj_le_maxVal_right : ∀ {σ : SimpleType} {x y₁ y₂ : Denote σ},
    StrongMaj σ y₁ y₁ → StrongMaj σ x y₂ → StrongMaj σ x (maxVal σ y₁ y₂)
  | .unit, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, h2 => Nat.le_trans h2 (Nat.le_max_right _ _)
  | .prod _ _, _, _, _, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ =>
      ⟨strongMaj_le_maxVal_right h1a h2a, strongMaj_le_maxVal_right h1b h2b⟩
  | .arrow _ _, _, _, _, h1, h2 => fun a b hab =>
      have hb : StrongMaj _ b b := strongMaj_right_refl hab
      ⟨strongMaj_le_maxVal_right (h1 b b hb).1 (h2 a b hab).1,
       strongMaj_maxVal_both (h1 a b hab).2 (h2 a b hab).2⟩

/-- The monotone join `maxVal σ y₁ y₂` of two monotone functionals is monotone. -/
theorem strongMaj_maxVal_self {σ : SimpleType} {y₁ y₂ : Denote σ}
    (h1 : StrongMaj σ y₁ y₁) (h2 : StrongMaj σ y₂ y₂) :
    StrongMaj σ (maxVal σ y₁ y₂) (maxVal σ y₁ y₂) :=
  strongMaj_maxVal_both h1 h2

/-- Higher-type conditional `condVal σ c t₁ e₁` is strongly majorized by `maxVal σ t₂ e₂`
uniformly in the branch condition `c : Nat`. -/
theorem strongMaj_condVal_max {σ : SimpleType} (c : Nat) {t₁ t₂ e₁ e₂ : Denote σ}
    (ht : StrongMaj σ t₁ t₂) (he : StrongMaj σ e₁ e₂) :
    StrongMaj σ (condVal σ c t₁ e₁) (maxVal σ t₂ e₂) := by
  rw [condVal_eq_ite]
  split_ifs
  · exact strongMaj_le_maxVal_right (strongMaj_right_refl ht) he
  · exact strongMaj_le_maxVal_left ht (strongMaj_right_refl he)

/-- Base-type maximum combinator `maxT s t` in `PV^ω`, returning `t` if `s ≤ t` else `s`. -/
def maxT {Γ : TyCtx} (s t : PVOmegaTerm Γ .nat) : PVOmegaTerm Γ .nat :=
  condT (leBT s t) t s

/-- Standard evaluation of `maxT s t` equals `Nat.max (eval s) (eval t)`. -/
@[simp] theorem evalPVOmega_maxT {Γ : TyCtx} (ρ : TyEnv Γ) (s t : PVOmegaTerm Γ .nat) :
    evalPVOmega ρ (maxT s t) = Nat.max (evalPVOmega ρ s) (evalPVOmega ρ t) := by
  simp only [maxT, evalPVOmega_condT, evalPVOmega_leBT]
  by_cases h : evalPVOmega ρ s ≤ evalPVOmega ρ t
  · simp only [h, ↓reduceIte, Nat.one_ne_zero, Nat.max_eq_right h]
  · simp only [h, ↓reduceIte, Nat.max_eq_left (Nat.le_of_not_ge h)]

/-- Higher-type syntactic monotone join `maxTerm σ s t` in `PV^ω`, implementing `maxVal σ`
uniformly across all finite simple types `σ`. -/
def maxTerm {Γ : TyCtx} : (σ : SimpleType) →
    PVOmegaTerm Γ σ → PVOmegaTerm Γ σ → PVOmegaTerm Γ σ
  | .unit, _, _ => .tt
  | .nat, s, t => maxT s t
  | .prod σ τ, s, t => .pair (maxTerm σ (.fst s) (.fst t)) (maxTerm τ (.snd s) (.snd t))
  | .arrow _ τ, f, g => .lam (maxTerm τ (.app f.weaken (.var .vz)) (.app g.weaken (.var .vz)))

/-- Standard evaluation of `maxTerm σ s t` agrees identically with `maxVal σ`. -/
@[simp] theorem evalPVOmega_maxTerm {Γ : TyCtx} (ρ : TyEnv Γ) :
    ∀ (σ : SimpleType) (s t : PVOmegaTerm Γ σ),
      evalPVOmega ρ (maxTerm σ s t) = maxVal σ (evalPVOmega ρ s) (evalPVOmega ρ t)
  | .unit, _, _ => rfl
  | .nat, s, t => evalPVOmega_maxT ρ s t
  | .prod σ τ, s, t =>
      Prod.ext (evalPVOmega_maxTerm ρ σ (.fst s) (.fst t))
        (evalPVOmega_maxTerm ρ τ (.snd s) (.snd t))
  | .arrow _ τ, f, g => funext fun a => by
      simp only [maxTerm, maxVal, evalPVOmega]
      rw [evalPVOmega_maxTerm (.cons a ρ) τ]
      simp only [evalPVOmega, evalPVOmega_weaken, TyEnv.lookup]

/-- Strong majorizability bound for Cobham limited recursion on binary notation (`evalLRN`):
whenever `base ≤ base*` and `bd` is strongly majorized by `bd*`, `evalLRN base s0 s1 bd x` is
bounded by `Nat.max base* (bd* x*)` for every `x ≤ x*`. -/
theorem strongMaj_evalLRN_bound {base base' : Nat} {s0 s1 : Nat → Nat → Nat}
    {bd bd' : Nat → Nat} {x x' : Nat}
    (hbase : base ≤ base')
    (hbd : StrongMaj (.arrow .nat .nat) bd bd')
    (hx : x ≤ x') :
    evalLRN base s0 s1 bd x ≤ Nat.max base' (bd' x') := by
  cases x with
  | zero =>
      rw [evalLRN]
      exact Nat.le_trans hbase (Nat.le_max_left _ _)
  | succ m =>
      rw [evalLRN_succ]
      exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (hbd (m + 1) x' hx).1 (Nat.le_max_right _ _))

/-- Monotonicity of `evalLRN` under monotone step and bound functions: if `base₁ ≤ base₂`,
`s0₁, s1₁` are bounded by monotone `s0₂, s1₂`, and `bd₁ ≤ bd₂` pointwise with `bd₂` monotone,
then `evalLRN` preserves `≤` at every fixed input `x`. -/
theorem evalLRN_mono_pointwise {base₁ base₂ : Nat}
    {s0₁ s1₁ s0₂ s1₂ : Nat → Nat → Nat} {bd₁ bd₂ : Nat → Nat}
    (hbase : base₁ ≤ base₂)
    (hs0 : ∀ c p₁ p₂, p₁ ≤ p₂ → s0₁ c p₁ ≤ s0₂ c p₂)
    (hs1 : ∀ c p₁ p₂, p₁ ≤ p₂ → s1₁ c p₁ ≤ s1₂ c p₂)
    (hbd : ∀ c, bd₁ c ≤ bd₂ c) :
    ∀ x : Nat, evalLRN base₁ s0₁ s1₁ bd₁ x ≤ evalLRN base₂ s0₂ s1₂ bd₂ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalLRN, evalLRN]; exact hbase
      | succ m =>
          rw [evalLRN_succ, evalLRN_succ]
          have hprev := ih ((m + 1) / 2) (by omega)
          have hraw : (if (m + 1) % 2 = 0 then s0₁ (m + 1) (evalLRN base₁ s0₁ s1₁ bd₁ ((m + 1) / 2))
              else s1₁ (m + 1) (evalLRN base₁ s0₁ s1₁ bd₁ ((m + 1) / 2))) ≤
              (if (m + 1) % 2 = 0 then s0₂ (m + 1) (evalLRN base₂ s0₂ s1₂ bd₂ ((m + 1) / 2))
              else s1₂ (m + 1) (evalLRN base₂ s0₂ s1₂ bd₂ ((m + 1) / 2))) := by
            split_ifs
            · exact hs0 (m + 1) _ _ hprev
            · exact hs1 (m + 1) _ _ hprev
          exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hraw,
            Nat.le_trans (Nat.min_le_right _ _) (hbd (m + 1))⟩

/-! ## Section 2: Environment Majorizability & Syntactic `PV^ω` Majorizability Theorem -/

/-- Pointwise lifting of `StrongMaj` to heterogeneous `PV^ω` valuation environments `TyEnv Γ`. -/
inductive EnvStrongMaj : ∀ {Γ : TyCtx}, TyEnv Γ → TyEnv Γ → Prop
  | nil : EnvStrongMaj .nil .nil
  | cons {Γ : TyCtx} {σ : SimpleType} {v₁ v₂ : Denote σ} {ρ₁ ρ₂ : TyEnv Γ} :
      StrongMaj σ v₁ v₂ → EnvStrongMaj ρ₁ ρ₂ → EnvStrongMaj (.cons v₁ ρ₁) (.cons v₂ ρ₂)

/-- Right-reflexivity of `EnvStrongMaj`: every majorizing environment is self-majorizing. -/
theorem envStrongMaj_right_refl : ∀ {Γ : TyCtx} {ρ₁ ρ₂ : TyEnv Γ},
    EnvStrongMaj ρ₁ ρ₂ → EnvStrongMaj ρ₂ ρ₂
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons hv hρ => .cons (strongMaj_right_refl hv) (envStrongMaj_right_refl hρ)

/-- Transitivity of `EnvStrongMaj`. -/
theorem envStrongMaj_trans : ∀ {Γ : TyCtx} {ρ₁ ρ₂ ρ₃ : TyEnv Γ},
    EnvStrongMaj ρ₁ ρ₂ → EnvStrongMaj ρ₂ ρ₃ → EnvStrongMaj ρ₁ ρ₃
  | [], _, _, _, .nil, .nil => .nil
  | _ :: _, _, _, _, .cons h1 hr1, .cons h2 hr2 =>
      .cons (strongMaj_trans h1 h2) (envStrongMaj_trans hr1 hr2)

/-- Variable lookup preserves `EnvStrongMaj`. -/
theorem envStrongMaj_lookup : ∀ {Γ : TyCtx} {σ : SimpleType} {ρ₁ ρ₂ : TyEnv Γ},
    EnvStrongMaj ρ₁ ρ₂ → (v : TyVar Γ σ) → StrongMaj σ (ρ₁.lookup v) (ρ₂.lookup v)
  | _ :: _, _, _, _, .cons hv _, .vz => hv
  | _ :: _, _, _, _, .cons _ hρ, .vs i => envStrongMaj_lookup hρ i

/-- Environment concatenation preserves `EnvStrongMaj`. -/
theorem envStrongMaj_append : ∀ {Γ₁ Γ₂ : TyCtx} {ws₁ ws₂ : TyEnv Γ₁} {ρ₁ ρ₂ : TyEnv Γ₂},
    EnvStrongMaj ws₁ ws₂ → EnvStrongMaj ρ₁ ρ₂ → EnvStrongMaj (ws₁.append ρ₁) (ws₂.append ρ₂)
  | [], _, _, _, _, _, .nil, hρ => hρ
  | _ :: _, _, _, _, _, _, .cons hw hws, hρ => .cons hw (envStrongMaj_append hws hρ)

/-- Environment pullback along a renaming preserves `EnvStrongMaj`. -/
theorem envStrongMaj_pullback : ∀ {Γ Δ : TyCtx} (r : TyRen Γ Δ) {ρ₁ ρ₂ : TyEnv Δ},
    EnvStrongMaj ρ₁ ρ₂ → EnvStrongMaj (ρ₁.pullback r) (ρ₂.pullback r)
  | [], _, _, _, _, _ => .nil
  | _ :: _, _, r, _, _, hρ =>
      .cons (envStrongMaj_lookup hρ (r .vz)) (envStrongMaj_pullback (fun v => r (.vs v)) hρ)

/-- Every pure Cobham `PV₁` function `f : PV1Func false k` is strongly majorized by the
monotone polynomial-bound `PV₁` function `polyBoundFunc k (lenPoly f)`. -/
theorem strongMaj_pv1_polyBoundFunc {k : Nat} (f : PV1Func false k)
    {xs ys : Fin k → Nat} (h : ∀ j : Fin k, xs j ≤ ys j) :
    evalPV1Pure f xs ≤ evalPV1Pure (polyBoundFunc (b := false) k (lenPoly f)) ys ∧
    evalPV1Pure (polyBoundFunc (b := false) k (lenPoly f)) xs ≤
      evalPV1Pure (polyBoundFunc (b := false) k (lenPoly f)) ys := by
  have hbound : evalPV1Pure f xs ≤ evalPV1Pure (polyBoundFunc (b := false) k (lenPoly f)) xs :=
    le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily (lenPoly f) (pv1_poly_bitLen f xs)
  have hmono : evalPV1Pure (polyBoundFunc (b := false) k (lenPoly f)) xs ≤
      evalPV1Pure (polyBoundFunc (b := false) k (lenPoly f)) ys :=
    evalPV1_polyBoundFunc_mono defaultOracleFamily (lenPoly f) h
  exact ⟨Nat.le_trans hbound hmono, hmono⟩

/-- Syntactic Howard–Bezem strong majorant `majorizeTerm t` for any `PV^ω` term `t`:
replaces base `PV₁` symbols by their monotone `polyBoundFunc` envelopes, higher-type conditionals
by `maxTerm`, and `lrnTerm` recursions by `maxT base* (bd*.substOne x*)`. -/
def majorizeTerm : ∀ {Γ : TyCtx} {σ : SimpleType}, PVOmegaTerm Γ σ → PVOmegaTerm Γ σ
  | _, _, .var v => .var v
  | _, _, .tt => .tt
  | _, _, .pv1 f args =>
      .pv1 (polyBoundFunc (b := false) _ (lenPoly f)) (fun j => majorizeTerm (args j))
  | _, _, .pair a b => .pair (majorizeTerm a) (majorizeTerm b)
  | _, _, .fst p => .fst (majorizeTerm p)
  | _, _, .snd p => .snd (majorizeTerm p)
  | _, _, .lam body => .lam (majorizeTerm body)
  | _, _, .app f a => .app (majorizeTerm f) (majorizeTerm a)
  | _, σ, .condTy _ t e => maxTerm σ (majorizeTerm t) (majorizeTerm e)
  | _, _, .lrnTerm base _ _ bd x =>
      maxT (majorizeTerm base) ((majorizeTerm bd).substOne (majorizeTerm x))

/-- **Howard–Bezem Strong Majorizability Theorem for `PV^ω` (`pvOmega_strong_majorizability`):**
Every `PV^ω` term `t` is strongly majorized by its syntactic majorant `majorizeTerm t`, and
`majorizeTerm t` is itself strongly monotone across all `EnvStrongMaj`-related environments.
Proved constructively (`[propext, Quot.sound]`, zero `Classical.choice`). -/
theorem pvOmega_strong_majorizability :
    ∀ {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) {ρ₁ ρ₂ : TyEnv Γ},
      EnvStrongMaj ρ₁ ρ₂ →
      StrongMaj σ (evalPVOmega ρ₁ t) (evalPVOmega ρ₂ (majorizeTerm t)) ∧
      StrongMaj σ (evalPVOmega ρ₁ (majorizeTerm t)) (evalPVOmega ρ₂ (majorizeTerm t))
  | _, _, .var v, _, _, hρ =>
      ⟨envStrongMaj_lookup hρ v, envStrongMaj_lookup hρ v⟩
  | _, _, .tt, _, _, _ => ⟨trivial, trivial⟩
  | _, _, .pv1 f args, ρ₁, ρ₂, hρ => by
      have harg1 : ∀ j, evalPVOmega ρ₁ (args j) ≤ evalPVOmega ρ₂ (majorizeTerm (args j)) :=
        fun j => (pvOmega_strong_majorizability (args j) hρ).1
      have harg2 : ∀ j, evalPVOmega ρ₁ (majorizeTerm (args j)) ≤
          evalPVOmega ρ₂ (majorizeTerm (args j)) :=
        fun j => (pvOmega_strong_majorizability (args j) hρ).2
      exact ⟨(strongMaj_pv1_polyBoundFunc f harg1).1,
        (strongMaj_pv1_polyBoundFunc f harg2).2⟩
  | _, _, .pair a b, _, _, hρ =>
      let ha := pvOmega_strong_majorizability a hρ
      let hb := pvOmega_strong_majorizability b hρ
      ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  | _, _, .fst p, _, _, hρ =>
      let hp := pvOmega_strong_majorizability p hρ
      ⟨hp.1.1, hp.2.1⟩
  | _, _, .snd p, _, _, hρ =>
      let hp := pvOmega_strong_majorizability p hρ
      ⟨hp.1.2, hp.2.2⟩
  | _, _, .lam body, ρ₁, ρ₂, hρ => by
      have hρ₂ : EnvStrongMaj ρ₂ ρ₂ := envStrongMaj_right_refl hρ
      refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
      · exact ⟨(pvOmega_strong_majorizability body (.cons hab hρ)).1,
          (pvOmega_strong_majorizability body (.cons hab hρ₂)).2⟩
      · exact ⟨(pvOmega_strong_majorizability body (.cons hab hρ)).2,
          (pvOmega_strong_majorizability body (.cons hab hρ₂)).2⟩
  | _, _, .app f a, _, _, hρ =>
      let hf := pvOmega_strong_majorizability f hρ
      let ha := pvOmega_strong_majorizability a hρ
      ⟨strongMaj_app hf.1 ha.1, strongMaj_app hf.2 ha.2⟩
  | _, σ, .condTy c t e, ρ₁, ρ₂, hρ => by
      have ht := pvOmega_strong_majorizability t hρ
      have he := pvOmega_strong_majorizability e hρ
      simp only [majorizeTerm, evalPVOmega, evalPVOmega_maxTerm]
      exact ⟨strongMaj_condVal_max (evalPVOmega ρ₁ c) ht.1 he.1,
        strongMaj_maxVal_both ht.2 he.2⟩
  | _, _, .lrnTerm base s0 s1 bd x, ρ₁, ρ₂, hρ => by
      have hbase := pvOmega_strong_majorizability base hρ
      have hx := pvOmega_strong_majorizability x hρ
      have hρ₂ : EnvStrongMaj ρ₂ ρ₂ := envStrongMaj_right_refl hρ
      have hbd_arrow : StrongMaj (.arrow .nat .nat)
          (fun cur => evalPVOmega (.cons cur ρ₁) bd)
          (fun cur => evalPVOmega (.cons cur ρ₂) (majorizeTerm bd)) :=
        fun cur₁ cur₂ hcur =>
          ⟨(pvOmega_strong_majorizability bd (.cons hcur hρ)).1,
           (pvOmega_strong_majorizability bd (.cons hcur hρ₂)).2⟩
      have hbd_mono : evalPVOmega (.cons (evalPVOmega ρ₁ (majorizeTerm x)) ρ₁) (majorizeTerm bd) ≤
          evalPVOmega (.cons (evalPVOmega ρ₂ (majorizeTerm x)) ρ₂) (majorizeTerm bd) :=
        (pvOmega_strong_majorizability bd (.cons hx.2 hρ)).2
      simp only [majorizeTerm, evalPVOmega, evalPVOmega_maxT, evalPVOmega_substOne]
      refine ⟨strongMaj_evalLRN_bound hbase.1 hbd_arrow hx.1, ?_⟩
      exact Nat.max_le.mpr
        ⟨Nat.le_trans hbase.2 (Nat.le_max_left _ _),
         Nat.le_trans hbd_mono (Nat.le_max_right _ _)⟩

/-- Every closed `PV^ω` term `t : PVOmegaTerm [] σ` is strongly majorized by its syntactic
majorant `majorizeTerm t`. -/
theorem strongMaj_pvOmega_closed {σ : SimpleType} (t : PVOmegaTerm [] σ) :
    StrongMaj σ (evalPVOmega .nil t) (evalPVOmega .nil (majorizeTerm t)) ∧
    StrongMaj σ (evalPVOmega .nil (majorizeTerm t)) (evalPVOmega .nil (majorizeTerm t)) :=
  pvOmega_strong_majorizability t EnvStrongMaj.nil

/-- Predicate expressing that a `PV^ω` term `t : PVOmegaTerm Γ σ` is semantically self-majorizing
(monotone) across all `EnvStrongMaj`-related environments. -/
def IsMonotoneTerm {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) : Prop :=
  ∀ {ρ₁ ρ₂ : TyEnv Γ}, EnvStrongMaj ρ₁ ρ₂ →
    StrongMaj σ (evalPVOmega ρ₁ t) (evalPVOmega ρ₂ t)

/-- Every syntactic majorant `majorizeTerm t` is a monotone `PV^ω` term. -/
theorem isMonotoneTerm_majorizeTerm {Γ : TyCtx} {σ : SimpleType} (t : PVOmegaTerm Γ σ) :
    IsMonotoneTerm (majorizeTerm t) :=
  fun hρ => (pvOmega_strong_majorizability t hρ).2

/-- Variables are monotone `PV^ω` terms. -/
theorem isMonotoneTerm_var {Γ : TyCtx} {σ : SimpleType} (v : TyVar Γ σ) :
    IsMonotoneTerm (.var v) :=
  fun hρ => envStrongMaj_lookup hρ v

/-- The unit constant `.tt` is a monotone `PV^ω` term. -/
theorem isMonotoneTerm_tt {Γ : TyCtx} : IsMonotoneTerm (.tt (Γ := Γ)) :=
  fun _ => trivial

/-- `defaultTerm σ` is a monotone `PV^ω` term at every simple type `σ`. -/
theorem isMonotoneTerm_defaultTerm {Γ : TyCtx} :
    ∀ σ : SimpleType, IsMonotoneTerm (defaultTerm (Γ := Γ) σ)
  | .unit => fun _ => trivial
  | .nat => fun _ => Nat.le_refl 0
  | .prod σ τ => fun hρ => ⟨isMonotoneTerm_defaultTerm σ hρ, isMonotoneTerm_defaultTerm τ hρ⟩
  | .arrow _ τ => fun hρ _ _ hab =>
      ⟨isMonotoneTerm_defaultTerm τ (.cons hab hρ),
       isMonotoneTerm_defaultTerm τ (.cons hab (envStrongMaj_right_refl hρ))⟩

/-- Pairing preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_pair {Γ : TyCtx} {σ τ : SimpleType}
    {a : PVOmegaTerm Γ σ} {b : PVOmegaTerm Γ τ}
    (ha : IsMonotoneTerm a) (hb : IsMonotoneTerm b) :
    IsMonotoneTerm (.pair a b) :=
  fun hρ => ⟨ha hρ, hb hρ⟩

/-- First projection preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_fst {Γ : TyCtx} {σ τ : SimpleType}
    {p : PVOmegaTerm Γ (.prod σ τ)} (hp : IsMonotoneTerm p) :
    IsMonotoneTerm (.fst p) :=
  fun hρ => (hp hρ).1

/-- Second projection preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_snd {Γ : TyCtx} {σ τ : SimpleType}
    {p : PVOmegaTerm Γ (.prod σ τ)} (hp : IsMonotoneTerm p) :
    IsMonotoneTerm (.snd p) :=
  fun hρ => (hp hρ).2

/-- Lambda abstraction preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_lam {Γ : TyCtx} {σ τ : SimpleType}
    {body : PVOmegaTerm (σ :: Γ) τ} (hb : IsMonotoneTerm body) :
    IsMonotoneTerm (.lam body) :=
  fun hρ _ _ hab => ⟨hb (.cons hab hρ), hb (.cons hab (envStrongMaj_right_refl hρ))⟩

/-- Application preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_app {Γ : TyCtx} {σ τ : SimpleType}
    {f : PVOmegaTerm Γ (.arrow σ τ)} {a : PVOmegaTerm Γ σ}
    (hf : IsMonotoneTerm f) (ha : IsMonotoneTerm a) :
    IsMonotoneTerm (.app f a) :=
  fun hρ => strongMaj_app (hf hρ) (ha hρ)

/-- Monotone join `maxTerm` preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_maxTerm {Γ : TyCtx} {σ : SimpleType}
    {s t : PVOmegaTerm Γ σ} (hs : IsMonotoneTerm s) (ht : IsMonotoneTerm t) :
    IsMonotoneTerm (maxTerm σ s t) :=
  fun hρ => by
    simp only [evalPVOmega_maxTerm]
    exact strongMaj_maxVal_both (hs hρ) (ht hρ)

/-- Context renaming preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_rename {Γ Δ : TyCtx} {σ : SimpleType}
    (r : TyRen Γ Δ) {t : PVOmegaTerm Γ σ} (ht : IsMonotoneTerm t) :
    IsMonotoneTerm (t.rename r) :=
  fun hρ => by
    rw [evalPVOmega_rename, evalPVOmega_rename]
    exact ht (envStrongMaj_pullback r hρ)

/-- Context weakening preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_weaken {Γ : TyCtx} {σ τ : SimpleType}
    {t : PVOmegaTerm Γ σ} (ht : IsMonotoneTerm t) :
    IsMonotoneTerm (t.weaken (τ := τ)) :=
  isMonotoneTerm_rename TyRen.wk ht

/-- Simultaneous substitution of monotone terms preserves `IsMonotoneTerm`. -/
theorem isMonotoneTerm_subst {Γ Δ : TyCtx} {σ : SimpleType}
    {θ : TySubst Γ Δ} (hθ : ∀ {α} (v : TyVar Γ α), IsMonotoneTerm (θ v))
    {t : PVOmegaTerm Γ σ} (ht : IsMonotoneTerm t) :
    IsMonotoneTerm (t.subst θ) := by
  intro ρ₁ ρ₂ hρ
  rw [evalPVOmega_subst, evalPVOmega_subst]
  have heval : ∀ {Γ' : TyCtx} (θ' : TySubst Γ' Δ),
      (∀ {α} (v : TyVar Γ' α), IsMonotoneTerm (θ' v)) →
      EnvStrongMaj (evalSubst θ' ρ₁) (evalSubst θ' ρ₂) := by
    intro Γ'
    induction Γ' with
    | nil => intro _ _; exact .nil
    | cons α Γ'' ih =>
        intro θ' hθ'
        exact .cons (hθ' .vz hρ) (ih (fun v => θ' (.vs v)) (fun v => hθ' (.vs v)))
  exact ht (heval θ hθ)

/-- Single-variable substitution of a monotone term into a monotone term is monotone. -/
theorem isMonotoneTerm_substOne {Γ : TyCtx} {α σ : SimpleType}
    {t : PVOmegaTerm (α :: Γ) σ} {s : PVOmegaTerm Γ α}
    (ht : IsMonotoneTerm t) (hs : IsMonotoneTerm s) :
    IsMonotoneTerm (t.substOne s) :=
  isMonotoneTerm_subst (fun v => by cases v with | vz => exact hs | vs u => exact isMonotoneTerm_var u) ht

/-- **First-Order Monotone `PV₁` & Clocked `BinaryMachine` Extraction
(`strongMaj_pvOmega_first_order_extracts_monotone_pv1`):**
Every closed unary `PV^ω` functional `t : PVOmegaTerm [] (.arrow .nat .nat)` yields an explicit
pure Cobham `PV₁` function `f := extractPV1Unary (majorizeTerm t)` that is monotone, strongly
majorizes `evalPVOmega .nil t`, and compiles directly to a polynomial-time clocked `BinaryMachine`
transducer (`BMPolyTimeFn`). -/
theorem strongMaj_pvOmega_first_order_extracts_monotone_pv1
    (t : PVOmegaTerm [] (.arrow .nat .nat)) :
    let f : PV1Func false 1 := extractPV1Unary (majorizeTerm t)
    (∀ x y : Nat, x ≤ y →
      evalPVOmega .nil t x ≤ evalPV1Pure f (vec1 y) ∧
      evalPV1Pure f (vec1 x) ≤ evalPV1Pure f (vec1 y)) ∧
    BMPolyTimeFn (fun w => natToBits (evalPV1Pure f (vec1 (bitsToNat w)))) := by
  intro f
  refine ⟨fun x y hxy => ?_, pv1_unary_to_bmPolyTimeFn f⟩
  have hmaj := (strongMaj_pvOmega_closed t).1 x y hxy
  rw [pvOmega_first_order_extracts_pv1 (majorizeTerm t) x,
    pvOmega_first_order_extracts_pv1 (majorizeTerm t) y]
  exact hmaj

/-! ## Section 3: Concrete Separations Between `PointwiseLe`, `HowardMaj`, and `StrongMaj` -/

/-- Naive pointwise ordering `PointwiseLe σ x y` on finite types (reflexive at every type,
failing the higher-type monotonicity guard required by Howard–Bezem strong majorizability). -/
def PointwiseLe : (σ : SimpleType) → Denote σ → Denote σ → Prop
  | .unit, _, _ => True
  | .nat, x, y => x ≤ y
  | .prod σ τ, x, y => PointwiseLe σ x.1 y.1 ∧ PointwiseLe τ x.2 y.2
  | .arrow σ τ, f, g => ∀ a : Denote σ, PointwiseLe τ (f a) (g a)

/-- Howard's original (non-strong) majorizability `HowardMaj σ x y`: omits the self-monotonicity
conjunct `g a ≤* g b` at arrow types. -/
def HowardMaj : (σ : SimpleType) → Denote σ → Denote σ → Prop
  | .unit, _, _ => True
  | .nat, x, y => x ≤ y
  | .prod σ τ, x, y => HowardMaj σ x.1 y.1 ∧ HowardMaj τ x.2 y.2
  | .arrow σ τ, f, g => ∀ a b : Denote σ, HowardMaj σ a b → HowardMaj τ (f a) (g b)

/-- Strong majorizability implies pointwise ordering on every monotone argument (at base and
first-order arrow types). -/
theorem strongMaj_implies_pointwiseLe_type1 {f g : Denote (.arrow .nat .nat)}
    (h : StrongMaj (.arrow .nat .nat) f g) :
    PointwiseLe (.arrow .nat .nat) f g :=
  fun a => (h a a (Nat.le_refl a)).1

/-- At type `Nat → Nat`, Howard majorizability is strictly weaker than Bezem strong
majorizability: `f₁ := fun _ => 0` is Howard-majorized by the non-monotone function
`g₁ n := if n = 0 then 1 else 0`, yet `¬ StrongMaj (.arrow .nat .nat) f₁ g₁`. -/
theorem howardMaj_not_implies_strongMaj_type1 :
    let f₁ : Denote (.arrow .nat .nat) := fun _ => 0
    let g₁ : Denote (.arrow .nat .nat) := fun n => if n = 0 then 1 else 0
    HowardMaj (.arrow .nat .nat) f₁ g₁ ∧ ¬ StrongMaj (.arrow .nat .nat) f₁ g₁ := by
  refine ⟨fun _ _ _ => Nat.zero_le _, fun h => ?_⟩
  have h01 := (h 0 1 (Nat.zero_le 1)).2
  have hbad : ¬ (1 ≤ 0) := by decide
  exact hbad h01

/-- Concrete type-2 functional `f₂ : (Nat → Nat) → Nat` separating naive pointwise `≤` from
Howard–Bezem strong majorizability `≤*`: evaluates to `5` when `h 0 = 0`, else `0`. -/
def sepType2F : Denote (.arrow (.arrow .nat .nat) .nat) :=
  fun h => if h 0 = 0 then 5 else 0

/-- Concrete type-2 functional `g₂ : (Nat → Nat) → Nat` pointwise above `sepType2F`:
evaluates to `6` when `h 0 = 0`, else `1`. -/
def sepType2G : Denote (.arrow (.arrow .nat .nat) .nat) :=
  fun h => if h 0 = 0 then 6 else 1

/-- **Type-2 Separation (`pointwiseLe_not_implies_strongMaj_type2`):**
At type `(Nat → Nat) → Nat`, `sepType2F` and `sepType2G` satisfy naive pointwise ordering
`PointwiseLe (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G`, yet fail both
Howard–Bezem strong majorizability `StrongMaj` and Howard majorizability `HowardMaj`
(witnessed on `h_a := fun _ => 0 ≤* fun _ => 1 =: h_b`, where `5 > 1`). -/
theorem pointwiseLe_not_implies_strongMaj_type2 :
    PointwiseLe (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G ∧
    ¬ StrongMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G ∧
    ¬ HowardMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G := by
  have hpw : PointwiseLe (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G := by
    intro h
    unfold sepType2F sepType2G
    by_cases h0 : h 0 = 0
    · simp only [PointwiseLe, h0, ↓reduceIte]; decide
    · simp only [PointwiseLe, h0, ↓reduceIte]; decide
  have ha_le_b_strong : StrongMaj (.arrow .nat .nat) (fun _ => 0) (fun _ => 1) :=
    fun _ _ _ => ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  have ha_le_b_howard : HowardMaj (.arrow .nat .nat) (fun _ => 0) (fun _ => 1) :=
    fun _ _ _ => Nat.zero_le 1
  have hnot_strong : ¬ StrongMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G := by
    intro h
    have h51 : (5 : Nat) ≤ 1 := (h (fun _ => 0) (fun _ => 1) ha_le_b_strong).1
    exact absurd h51 (by decide)
  have hnot_howard : ¬ HowardMaj (.arrow (.arrow .nat .nat) .nat) sepType2F sepType2G := by
    intro h
    have h51 : (5 : Nat) ≤ 1 := h (fun _ => 0) (fun _ => 1) ha_le_b_howard
    exact absurd h51 (by decide)
  exact ⟨hpw, hnot_strong, hnot_howard⟩

/-- Finite-domain Boolean strong majorizability on `Fin 2 → Fin 2` (decidable). -/
def finStrongMaj1 (a b : Fin 2 → Fin 2) : Bool :=
  (List.finRange 2).all fun i =>
    (List.finRange 2).all fun j =>
      if i.val ≤ j.val then decide (a i ≤ b j) && decide (b i ≤ b j) else true

/-- Finite-domain Boolean Howard majorizability on `Fin 2 → Fin 2` (decidable). -/
def finHowardMaj1 (a b : Fin 2 → Fin 2) : Bool :=
  (List.finRange 2).all fun i =>
    (List.finRange 2).all fun j =>
      if i.val ≤ j.val then decide (a i ≤ b j) else true

/-- Exhaustive list of all `4` functions `Fin 2 → Fin 2`. -/
def allFin2Funcs : List (Fin 2 → Fin 2) :=
  [fun _ => 0, fun i => if i.val = 0 then 0 else 1,
   fun i => if i.val = 0 then 1 else 0, fun _ => 1]

/-- Finite-domain Boolean pointwise ordering on type-2 functionals `(Fin 2 → Fin 2) → Nat`. -/
def finPointwiseLe2 (F G : (Fin 2 → Fin 2) → Nat) : Bool :=
  allFin2Funcs.all fun h => decide (F h ≤ G h)

/-- Finite-domain Boolean strong majorizability on type-2 functionals `(Fin 2 → Fin 2) → Nat`. -/
def finStrongMaj2 (F G : (Fin 2 → Fin 2) → Nat) : Bool :=
  allFin2Funcs.all fun a =>
    allFin2Funcs.all fun b =>
      if finStrongMaj1 a b then decide (F a ≤ G b) && decide (G a ≤ G b) else true

/-- **`decide`-Certified Type-2 Separation (`fin_type2_pointwise_separates_strongMaj_decide`):**
On the finite type-2 domain `(Fin 2 → Fin 2) → Nat`, `F h := if (h 0).val = 0 then 5 else 0`
and `G h := if (h 0).val = 0 then 6 else 1` satisfy `finPointwiseLe2 F G = true` yet
`finStrongMaj2 F G = false`, verified exhaustively by kernel `decide`. -/
theorem fin_type2_pointwise_separates_strongMaj_decide :
    let F : (Fin 2 → Fin 2) → Nat := fun h => if (h 0).val = 0 then 5 else 0
    let G : (Fin 2 → Fin 2) → Nat := fun h => if (h 0).val = 0 then 6 else 1
    finPointwiseLe2 F G = true ∧ finStrongMaj2 F G = false := by
  decide

/-- **`decide`-Certified Type-1 Howard-vs-Bezem Separation
(`fin_type1_howard_separates_strongMaj_decide`):**
On `Fin 2 → Fin 2`, `a := fun _ => 0` and `b i := if i.val = 0 then 1 else 0` satisfy
`finHowardMaj1 a b = true` yet `finStrongMaj1 a b = false`, verified by kernel `decide`. -/
theorem fin_type1_howard_separates_strongMaj_decide :
    let a : Fin 2 → Fin 2 := fun _ => 0
    let b : Fin 2 → Fin 2 := fun i => if i.val = 0 then 1 else 0
    finHowardMaj1 a b = true ∧ finStrongMaj1 a b = false := by
  decide

end PNP.StrongMajorizabilityPVOmega
