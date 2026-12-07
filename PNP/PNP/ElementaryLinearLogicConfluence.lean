/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ElementaryLinearLogicCore

/-!
# Church–Rosser Confluence and Unique Normal Forms for `ELL2`

This module establishes full Church–Rosser confluence (`ellStep_confluent`) and uniqueness of
normal forms (`ellStep_unique_nf`) for second-order Elementary Linear Logic (`ELL2`, Girard 1998;
Danos–Joinet 2003), building on `PNP.ElementaryLinearLogicCore`.

For comparison with prior mechanizations of standard Linear Logic (without elementary-time box-depth
stratification or Turing-machine simulation), see Olivier Laurent's Coq `Yalla` library.

## Architecture

1. **Part 1a — Takahashi Parallel `β`-Reduction (`ELLParBeta`):**
   - Defines simultaneous parallel `β`-reduction `ELLParBeta` and complete `β`-development
     `devBeta`, proving the Takahashi triangle property (`ellParBeta_triangle`), the diamond
     property (`ellParBeta_diamond`), and confluence of `ELLBetaStep` (`ellBetaStep_confluent`) on
     all `BoxScoped` terms.
2. **Part 1b — Termination and Confluence of `ELLCommStep` (Constructive Newman's Lemma):**
   - Proves `ellCommStep_decreases_commPotAll` and local confluence across all five nested-`letBang`
     critical pairs (`ellCommStep_locally_confluent`), yielding `ellCommStep_confluent` via
     constructive strong induction on `commPotAll`.
3. **Part 1c — Strong Commutation and Hindley–Rosen Confluence (`ellStep_confluent`):**
   - Proves `parBeta_comm_swap` and Hindley–Rosen confluence on all `BoxScoped` terms
     (`ellStep_confluent_scoped`), instantiating to all well-typed `ELL2` terms (`ellStep_confluent`)
     and deriving Unique Normal Forms (`ellStep_unique_nf`).

All definitions and theorems in this module are constructive over `[propext, Quot.sound]` without
`Classical.choice`.
-/

namespace PNP.ElementaryLinearLogic

/-! ## Section 1: Church–Rosser Confluence and Unique Normal Forms -/

/-! ### Helper Corollaries for Single Substitutions -/

private theorem renLin_substLin0 (ξ : Nat → Nat) (u t : ELLTerm) :
    renLin ξ (substLin0 u t) = substLin0 (renLin ξ u) (renLin (liftRen ξ) t) := by
  simp only [substLin0, renLin_substLin, substLin_renLin]
  congr 1; funext i; cases i <;> rfl

private theorem renLin_substLin01 (ξ : Nat → Nat) (u v t : ELLTerm) :
    renLin ξ (substLin01 u v t) =
      substLin01 (renLin ξ u) (renLin ξ v) (renLin (liftRen (liftRen ξ)) t) := by
  simp only [substLin01, renLin_substLin, substLin_renLin]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem renLin_substBang0 (ξ : Nat → Nat) (xs : List Nat) (body t : ELLTerm) :
    renLin ξ (substBang0 xs body t) = substBang0 xs body (renLin ξ t) :=
  (substBangPar_renLin ξ (substBang0Env xs body) t).symm

private theorem renBang_substLin0 (ξ : Nat → Nat) (u t : ELLTerm) :
    renBang ξ (substLin0 u t) = substLin0 (renBang ξ u) (renBang ξ t) := by
  simp only [substLin0, renBang_substLin]
  congr 1; funext i; cases i <;> rfl

private theorem renBang_substLin01 (ξ : Nat → Nat) (u v t : ELLTerm) :
    renBang ξ (substLin01 u v t) = substLin01 (renBang ξ u) (renBang ξ v) (renBang ξ t) := by
  simp only [substLin01, renBang_substLin]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem renBang_substBang0 (ξ : Nat → Nat) (xs : List Nat) (body t : ELLTerm) :
    renBang ξ (substBang0 xs body t) = substBang0 (xs.map ξ) body (renBang (liftRen ξ) t) := by
  simp only [substBang0, renBang_substBangPar, substBangPar_renBang]
  congr 1; funext k; cases k <;> rfl

private theorem substLin_substLin0 (ρ : Nat → ELLTerm) (u t : ELLTerm) :
    substLin ρ (substLin0 u t) = substLin0 (substLin ρ u) (substLin (liftLinSubst ρ) t) := by
  simp only [substLin0, substLin_substLin]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ k =>
      simp only [substLin0Env, liftLinSubst, substLin_renLin]
      exact (substLin_var (ρ k)).symm

private theorem substLin_substLin01 (ρ : Nat → ELLTerm) (u v t : ELLTerm) :
    substLin ρ (substLin01 u v t) =
      substLin01 (substLin ρ u) (substLin ρ v) (substLin (liftLinSubst2 ρ) t) := by
  simp only [substLin01, substLin_substLin]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
          simp only [substLin01Env, liftLinSubst2, liftLinSubst, renLin_renLin, substLin_renLin]
          exact (substLin_var (ρ j)).symm

private theorem substLin_substBang0 {ρ : Nat → ELLTerm} (hρ : ∀ i, BoxScoped (ρ i))
    (xs : List Nat) (body t : ELLTerm) :
    substLin ρ (substBang0 xs body t) = substBang0 xs body (substLin (shiftBangLinSubst ρ) t) := by
  rw [substBang0, substBang0, substBangPar_substLin]
  congr 1; funext i
  exact (substBang0_renBang_shift xs body (hρ i)).symm

private theorem substBangPar_substLin0 (θ : Nat → Sum Nat (List Nat × ELLTerm)) (u t : ELLTerm) :
    substBangPar θ (substLin0 u t) = substLin0 (substBangPar θ u) (substBangPar θ t) := by
  simp only [substLin0, substBangPar_substLin]
  congr 1; funext i; cases i <;> rfl

private theorem substBangPar_substLin01 (θ : Nat → Sum Nat (List Nat × ELLTerm)) (u v t : ELLTerm) :
    substBangPar θ (substLin01 u v t) =
      substLin01 (substBangPar θ u) (substBangPar θ v) (substBangPar θ t) := by
  simp only [substLin01, substBangPar_substLin]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem expandBangListAux_substBang0_shift (xs' : List Nat) (body' : ELLTerm) :
    ∀ (off : Nat) (xs : List Nat),
      let r := expandBangListAux (substBang0Env xs' body') off (xs.map (· + 1))
      r.1 = xs ∧ ∀ i < xs.length, listToLinSubst r.2.1 i = .var (off + i)
  | _, [] => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | off, x :: xs => by
      simp only [List.map_cons, expandBangListAux, substBang0Env]
      have ih := expandBangListAux_substBang0_shift xs' body' (off + 1) xs
      refine ⟨congrArg (x :: ·) ih.1, fun i hi => ?_⟩
      cases i with
      | zero => simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      | succ k =>
          have hk : k < xs.length := by simp only [List.length_cons] at hi; omega
          have hlen := (expandBangListAux_lengths (substBang0Env xs' body') (off + 1)
            (xs.map (· + 1))).1
          simp only [List.length_map] at hlen
          have hih := ih.2 k hk
          simp only [listToLinSubst, List.getElem?_cons_succ]
          cases hg : (expandBangListAux (substBang0Env xs' body') (off + 1)
              (xs.map (· + 1))).2.1[k]? with
          | none =>
              exfalso; have := List.getElem?_eq_none_iff.mp hg; rw [hlen] at this; omega
          | some t =>
              simp only [listToLinSubst, hg, Option.getD_some] at hih ⊢
              rw [hih]; congr 1; omega

private theorem substBangPar_substBang0 {θ : Nat → Sum Nat (List Nat × ELLTerm)}
    (hθ : BangSubstScoped θ) {xs : List Nat} {body t : ELLTerm}
    (hl : LinScoped xs.length body) (hb : BoxScoped body) (ht : BoxScoped t) :
    substBangPar θ (substBang0 xs body t) =
      let (xs', σ, _) := expandBangListAux θ 0 xs
      substBang0 xs' (substLin (listToLinSubst σ) body) (substBangPar (liftBangSubst θ) t) := by
  have hsc : BangSubstScoped (substBang0Env xs body) := by
    intro k xs0 b0 hk
    cases k with
    | zero =>
        injection hk with hp; injection hp with hxs hbe; subst hxs; subst hbe; exact ⟨hl, hb⟩
    | succ _ => cases hk
  rw [substBang0, substBangPar_substBangPar hsc ht]
  rcases hr : expandBangListAux θ 0 xs with ⟨xs', σ, off'⟩
  dsimp only
  rw [substBang0, substBangPar_substBangPar hθ.lift ht]
  congr 1; funext k
  cases k with
  | zero => simp only [compBangSubst, substBang0Env, liftBangSubst, hr]
  | succ j =>
      simp only [compBangSubst, substBang0Env, liftBangSubst]
      cases hθj : θ j with
      | inl _ => rfl
      | inr p =>
          rcases p with ⟨xs1, b1⟩
          dsimp only
          have h1 := expandBangListAux_substBang0_shift xs' (substLin (listToLinSubst σ) body) 0 xs1
          have hb1_sc := (hθ j xs1 b1 hθj).1
          rcases hr1 : expandBangListAux (substBang0Env xs' (substLin (listToLinSubst σ) body)) 0
              (xs1.map (· + 1)) with ⟨a1, b1s, c1⟩
          rw [hr1] at h1
          dsimp only at h1 ⊢
          rw [h1.1]
          congr 1; congr 1
          rw [substLin_congr_scoped hb1_sc (ρ₂ := .var)
            (fun i hi => by rw [h1.2 i hi, Nat.zero_add]), substLin_var]

/-! ### Part 1a: Takahashi Parallel `β`-Reduction (`ELLParBeta`) -/

/-- Parallel `β`-reduction relation (`ELLParBeta`) simultaneously contracting any subset of
`β_⊸`, `β_⊗`, `β_1`, `β_∀`, and `β_!` redexes (including inside `box` bodies). -/
inductive ELLParBeta : ELLTerm → ELLTerm → Prop where
  -- Reflexive linear variable.
  | var (i : Nat) : ELLParBeta (.var i) (.var i)
  -- Reflexive unit.
  | unit : ELLParBeta .unit .unit
  -- Congruence under `lam`.
  | lam {t t' : ELLTerm} : ELLParBeta t t' → ELLParBeta (.lam t) (.lam t')
  -- Congruence under `app`.
  | app {t t' u u' : ELLTerm} :
      ELLParBeta t t' → ELLParBeta u u' → ELLParBeta (.app t u) (.app t' u')
  -- Congruence under `pair`.
  | pair {t t' u u' : ELLTerm} :
      ELLParBeta t t' → ELLParBeta u u' → ELLParBeta (.pair t u) (.pair t' u')
  -- Congruence under `letPair`.
  | letPair {p p' t t' : ELLTerm} :
      ELLParBeta p p' → ELLParBeta t t' → ELLParBeta (.letPair p t) (.letPair p' t')
  -- Congruence under `letUnit`.
  | letUnit {u u' t t' : ELLTerm} :
      ELLParBeta u u' → ELLParBeta t t' → ELLParBeta (.letUnit u t) (.letUnit u' t')
  -- Congruence under `tlam`.
  | tlam {t t' : ELLTerm} : ELLParBeta t t' → ELLParBeta (.tlam t) (.tlam t')
  -- Congruence under `tapp`.
  | tapp {t t' : ELLTerm} : ELLParBeta t t' → ELLParBeta (.tapp t) (.tapp t')
  -- Congruence under `box` (capture list `xs` is fixed).
  | box (xs : List Nat) {body body' : ELLTerm} :
      ELLParBeta body body' → ELLParBeta (.box xs body) (.box xs body')
  -- Congruence under `letBang`.
  | letBang {e e' t t' : ELLTerm} :
      ELLParBeta e e' → ELLParBeta t t' → ELLParBeta (.letBang e t) (.letBang e' t')
  -- Parallel `β_⊸` contraction.
  | betaLam {t t' u u' : ELLTerm} :
      ELLParBeta t t' → ELLParBeta u u' → ELLParBeta (.app (.lam t) u) (substLin0 u' t')
  -- Parallel `β_⊗` contraction.
  | betaPair {u u' v v' t t' : ELLTerm} :
      ELLParBeta u u' → ELLParBeta v v' → ELLParBeta t t' →
      ELLParBeta (.letPair (.pair u v) t) (substLin01 u' v' t')
  -- Parallel `β_1` contraction.
  | betaUnit {t t' : ELLTerm} : ELLParBeta t t' → ELLParBeta (.letUnit .unit t) t'
  -- Parallel `β_∀` contraction.
  | betaForall {t t' : ELLTerm} : ELLParBeta t t' → ELLParBeta (.tapp (.tlam t)) t'
  -- Parallel `β_!` contraction.
  | betaBang (xs : List Nat) {body body' t t' : ELLTerm} :
      ELLParBeta body body' → ELLParBeta t t' →
      ELLParBeta (.letBang (.box xs body) t) (substBang0 xs body' t')

/-- Reflexivity of `ELLParBeta`. -/
theorem ELLParBeta.refl : ∀ t : ELLTerm, ELLParBeta t t
  | .var i => .var i
  | .unit => .unit
  | .lam t => .lam (refl t)
  | .app t u => .app (refl t) (refl u)
  | .pair t u => .pair (refl t) (refl u)
  | .letPair p t => .letPair (refl p) (refl t)
  | .letUnit u t => .letUnit (refl u) (refl t)
  | .tlam t => .tlam (refl t)
  | .tapp t => .tapp (refl t)
  | .box xs body => .box xs (refl body)
  | .letBang e t => .letBang (refl e) (refl t)

/-- Every single-step `ELLBetaStep` is contained in `ELLParBeta`. -/
theorem ELLParBeta.of_betaStep {t t' : ELLTerm} (h : ELLBetaStep t t') : ELLParBeta t t' := by
  induction h with
  | betaLam t u => exact .betaLam (.refl t) (.refl u)
  | betaPair u v t => exact .betaPair (.refl u) (.refl v) (.refl t)
  | betaUnit t => exact .betaUnit (.refl t)
  | betaForall t => exact .betaForall (.refl t)
  | betaBang xs body t => exact .betaBang xs (.refl body) (.refl t)
  | lam _ ih => exact .lam ih
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih
  | pairL _ ih => exact .pair ih (.refl _)
  | pairR _ ih => exact .pair (.refl _) ih
  | letPairL _ ih => exact .letPair ih (.refl _)
  | letPairR _ ih => exact .letPair (.refl _) ih
  | letUnitL _ ih => exact .letUnit ih (.refl _)
  | letUnitR _ ih => exact .letUnit (.refl _) ih
  | tlam _ ih => exact .tlam ih
  | tapp _ ih => exact .tapp ih
  | boxBody _ ih => exact .box _ ih
  | letBangL _ ih => exact .letBang ih (.refl _)
  | letBangR _ ih => exact .letBang (.refl _) ih

private theorem star_congr1 {R : ELLTerm → ELLTerm → Prop} (f : ELLTerm → ELLTerm)
    {a b : ELLTerm} (h : Star R a b) (hf : ∀ {x y}, R x y → R (f x) (f y)) :
    Star R (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | head h1 _ ih => exact .head (hf h1) ih

private theorem star_congr2 {R : ELLTerm → ELLTerm → Prop} (f : ELLTerm → ELLTerm → ELLTerm)
    {a a' b b' : ELLTerm} (ha : Star R a a') (hb : Star R b b')
    (hfL : ∀ {x x' y}, R x x' → R (f x y) (f x' y))
    (hfR : ∀ {x y y'}, R y y' → R (f x y) (f x y')) :
    Star R (f a b) (f a' b') :=
  (star_congr1 (fun x => f x b) ha (fun h => hfL h)).trans
    (star_congr1 (fun y => f a' y) hb (fun h => hfR h))

/-- Every `ELLParBeta` step expands to a multi-step `Star ELLBetaStep` sequence. -/
theorem ELLParBeta.to_betaSteps {t t' : ELLTerm} (h : ELLParBeta t t') :
    Star ELLBetaStep t t' := by
  induction h with
  | var _ | unit => exact .refl _
  | lam _ ih => exact star_congr1 .lam ih ELLBetaStep.lam
  | app _ _ ih1 ih2 => exact star_congr2 .app ih1 ih2 ELLBetaStep.appL ELLBetaStep.appR
  | pair _ _ ih1 ih2 => exact star_congr2 .pair ih1 ih2 ELLBetaStep.pairL ELLBetaStep.pairR
  | letPair _ _ ih1 ih2 =>
      exact star_congr2 .letPair ih1 ih2 ELLBetaStep.letPairL ELLBetaStep.letPairR
  | letUnit _ _ ih1 ih2 =>
      exact star_congr2 .letUnit ih1 ih2 ELLBetaStep.letUnitL ELLBetaStep.letUnitR
  | tlam _ ih => exact star_congr1 .tlam ih ELLBetaStep.tlam
  | tapp _ ih => exact star_congr1 .tapp ih ELLBetaStep.tapp
  | box xs _ ih => exact star_congr1 (.box xs) ih ELLBetaStep.boxBody
  | letBang _ _ ih1 ih2 =>
      exact star_congr2 .letBang ih1 ih2 ELLBetaStep.letBangL ELLBetaStep.letBangR
  | betaLam _ _ ih1 ih2 =>
      exact (star_congr2 .app (star_congr1 .lam ih1 ELLBetaStep.lam) ih2
        ELLBetaStep.appL ELLBetaStep.appR).trans (.single (.betaLam _ _))
  | betaPair _ _ _ ih1 ih2 ih3 =>
      exact (star_congr2 .letPair
        (star_congr2 .pair ih1 ih2 ELLBetaStep.pairL ELLBetaStep.pairR) ih3
        ELLBetaStep.letPairL ELLBetaStep.letPairR).trans (.single (.betaPair _ _ _))
  | betaUnit _ ih =>
      exact (star_congr1 (.letUnit .unit) ih ELLBetaStep.letUnitR).trans (.single (.betaUnit _))
  | betaForall _ ih =>
      exact (star_congr1 (fun x => .tapp (.tlam x)) ih
        (fun h => ELLBetaStep.tapp (ELLBetaStep.tlam h))).trans (.single (.betaForall _))
  | betaBang xs _ _ ih1 ih2 =>
      exact (star_congr2 .letBang (star_congr1 (.box xs) ih1 ELLBetaStep.boxBody) ih2
        ELLBetaStep.letBangL ELLBetaStep.letBangR).trans (.single (.betaBang xs _ _))

/-- `ELLParBeta` is preserved by linear renaming `renLin`. -/
theorem parBeta_renLin {t t' : ELLTerm} (h : ELLParBeta t t') (ξ : Nat → Nat) :
    ELLParBeta (renLin ξ t) (renLin ξ t') := by
  induction h generalizing ξ with
  | var _ => exact .var _
  | unit => exact .unit
  | lam _ ih => exact .lam (ih (liftRen ξ))
  | app _ _ ih1 ih2 => exact .app (ih1 ξ) (ih2 ξ)
  | pair _ _ ih1 ih2 => exact .pair (ih1 ξ) (ih2 ξ)
  | letPair _ _ ih1 ih2 => exact .letPair (ih1 ξ) (ih2 (liftRen (liftRen ξ)))
  | letUnit _ _ ih1 ih2 => exact .letUnit (ih1 ξ) (ih2 ξ)
  | tlam _ ih => exact .tlam (ih ξ)
  | tapp _ ih => exact .tapp (ih ξ)
  | box xs hbody _ => exact .box xs hbody
  | letBang _ _ ih1 ih2 => exact .letBang (ih1 ξ) (ih2 ξ)
  | betaLam _ _ ih1 ih2 =>
      simp only [renLin_substLin0]
      exact .betaLam (ih1 (liftRen ξ)) (ih2 ξ)
  | betaPair _ _ _ ih1 ih2 ih3 =>
      simp only [renLin_substLin01]
      exact .betaPair (ih1 ξ) (ih2 ξ) (ih3 (liftRen (liftRen ξ)))
  | betaUnit _ ih => exact .betaUnit (ih ξ)
  | betaForall _ ih => exact .betaForall (ih ξ)
  | betaBang xs hbody _ _ ih2 =>
      simp only [renLin_substBang0]
      exact .betaBang xs hbody (ih2 ξ)

/-- `ELLParBeta` is preserved by exponential renaming `renBang`. -/
theorem parBeta_renBang {t t' : ELLTerm} (h : ELLParBeta t t') (ξ : Nat → Nat) :
    ELLParBeta (renBang ξ t) (renBang ξ t') := by
  induction h generalizing ξ with
  | var _ => exact .var _
  | unit => exact .unit
  | lam _ ih => exact .lam (ih ξ)
  | app _ _ ih1 ih2 => exact .app (ih1 ξ) (ih2 ξ)
  | pair _ _ ih1 ih2 => exact .pair (ih1 ξ) (ih2 ξ)
  | letPair _ _ ih1 ih2 => exact .letPair (ih1 ξ) (ih2 ξ)
  | letUnit _ _ ih1 ih2 => exact .letUnit (ih1 ξ) (ih2 ξ)
  | tlam _ ih => exact .tlam (ih ξ)
  | tapp _ ih => exact .tapp (ih ξ)
  | box xs hbody _ => exact .box (xs.map ξ) hbody
  | letBang _ _ ih1 ih2 => exact .letBang (ih1 ξ) (ih2 (liftRen ξ))
  | betaLam _ _ ih1 ih2 =>
      simp only [renBang_substLin0]
      exact .betaLam (ih1 ξ) (ih2 ξ)
  | betaPair _ _ _ ih1 ih2 ih3 =>
      simp only [renBang_substLin01]
      exact .betaPair (ih1 ξ) (ih2 ξ) (ih3 ξ)
  | betaUnit _ ih => exact .betaUnit (ih ξ)
  | betaForall _ ih => exact .betaForall (ih ξ)
  | betaBang xs hbody _ _ ih2 =>
      simp only [renBang_substBang0]
      exact .betaBang (xs.map ξ) hbody (ih2 (liftRen ξ))

/-- `ELLParBeta` is preserved under simultaneous parallel linear substitution `substLin`. -/
theorem parBeta_substLin {t t' : ELLTerm} (h : ELLParBeta t t') :
    ∀ {ρ ρ' : Nat → ELLTerm},
      (∀ i, BoxScoped (ρ' i)) → (∀ i, ELLParBeta (ρ i) (ρ' i)) →
      ELLParBeta (substLin ρ t) (substLin ρ' t') := by
  induction h with
  | var i => intro _ _ _ hρ; exact hρ i
  | unit => intro _ _ _ _; exact .unit
  | lam _ ih =>
      intro _ _ hsc hρ
      refine .lam (ih (fun i => by
        cases i with | zero => trivial | succ k => exact renLin_boxScoped (hsc k)) fun i => ?_)
      cases i with
      | zero => exact .var 0
      | succ k => exact parBeta_renLin (hρ k) (· + 1)
  | app _ _ ih1 ih2 => intro _ _ hsc hρ; exact .app (ih1 hsc hρ) (ih2 hsc hρ)
  | pair _ _ ih1 ih2 => intro _ _ hsc hρ; exact .pair (ih1 hsc hρ) (ih2 hsc hρ)
  | letPair _ _ ih1 ih2 =>
      intro _ _ hsc hρ
      refine .letPair (ih1 hsc hρ) (ih2 (fun i => by
        cases i with
        | zero => trivial
        | succ k => cases k with
          | zero => trivial
          | succ j => exact renLin_boxScoped (renLin_boxScoped (hsc j))) fun i => ?_)
      cases i with
      | zero => exact .var 0
      | succ k =>
          cases k with
          | zero => exact .var 1
          | succ j => exact parBeta_renLin (parBeta_renLin (hρ j) (· + 1)) (· + 1)
  | letUnit _ _ ih1 ih2 => intro _ _ hsc hρ; exact .letUnit (ih1 hsc hρ) (ih2 hsc hρ)
  | tlam _ ih => intro _ _ hsc hρ; exact .tlam (ih hsc hρ)
  | tapp _ ih => intro _ _ hsc hρ; exact .tapp (ih hsc hρ)
  | box xs hbody _ => intro _ _ _ _; exact .box xs hbody
  | letBang _ _ ih1 ih2 =>
      intro _ _ hsc hρ
      exact .letBang (ih1 hsc hρ)
        (ih2 (fun i => renBang_boxScoped (hsc i)) fun i => parBeta_renBang (hρ i) (· + 1))
  | betaLam _ _ ih1 ih2 =>
      intro ρ ρ' hsc hρ
      rw [substLin_substLin0]
      refine .betaLam (ih1 (fun i => by
        cases i with | zero => trivial | succ k => exact renLin_boxScoped (hsc k)) fun i => ?_)
        (ih2 hsc hρ)
      cases i with
      | zero => exact .var 0
      | succ k => exact parBeta_renLin (hρ k) (· + 1)
  | betaPair _ _ _ ih1 ih2 ih3 =>
      intro ρ ρ' hsc hρ
      rw [substLin_substLin01]
      refine .betaPair (ih1 hsc hρ) (ih2 hsc hρ) (ih3 (fun i => by
        cases i with
        | zero => trivial
        | succ k => cases k with
          | zero => trivial
          | succ j => exact renLin_boxScoped (renLin_boxScoped (hsc j))) fun i => ?_)
      cases i with
      | zero => exact .var 0
      | succ k =>
          cases k with
          | zero => exact .var 1
          | succ j => exact parBeta_renLin (parBeta_renLin (hρ j) (· + 1)) (· + 1)
  | betaUnit _ ih => intro _ _ hsc hρ; exact .betaUnit (ih hsc hρ)
  | betaForall _ ih => intro _ _ hsc hρ; exact .betaForall (ih hsc hρ)
  | betaBang xs hbody _ _ ih2 =>
      intro ρ ρ' hsc hρ
      rw [substLin_substBang0 hsc]
      exact .betaBang xs hbody
        (ih2 (fun i => renBang_boxScoped (hsc i)) fun i => parBeta_renBang (hρ i) (· + 1))

/-- Pointwise `ELLParBeta` relation on parallel exponential substitutions (with identical capture
lists). -/
def BangSubstParBeta (θ θ' : Nat → Sum Nat (List Nat × ELLTerm)) : Prop :=
  ∀ k, match θ k, θ' k with
    | .inl y, .inl y' => y = y'
    | .inr (xs, b), .inr (xs', b') => xs = xs' ∧ ELLParBeta b b'
    | _, _ => False

/-- `liftBangSubst` preserves `BangSubstParBeta`. -/
theorem BangSubstParBeta.lift {θ θ' : Nat → Sum Nat (List Nat × ELLTerm)}
    (h : BangSubstParBeta θ θ') : BangSubstParBeta (liftBangSubst θ) (liftBangSubst θ') := by
  intro k
  cases k with
  | zero => exact rfl
  | succ j =>
      have hj := h j
      simp only [liftBangSubst]
      cases h1 : θ j with
      | inl y =>
          cases h2 : θ' j with
          | inl y' => rw [h1, h2] at hj; exact congrArg (· + 1) hj
          | inr _ => rw [h1, h2] at hj; exact False.elim hj
      | inr p =>
          cases h2 : θ' j with
          | inl _ => rw [h1, h2] at hj; exact False.elim hj
          | inr p' =>
              rw [h1, h2] at hj
              exact ⟨congrArg (List.map (· + 1)) hj.1, hj.2⟩

private theorem expandBangListAux_parBeta {θ θ' : Nat → Sum Nat (List Nat × ELLTerm)}
    (hθ : BangSubstParBeta θ θ') :
    ∀ (off : Nat) (ys : List Nat),
      let r := expandBangListAux θ off ys
      let r' := expandBangListAux θ' off ys
      r.1 = r'.1 ∧ r.2.2 = r'.2.2 ∧
      ∀ i, ELLParBeta (listToLinSubst r.2.1 i) (listToLinSubst r'.2.1 i)
  | off, [] => ⟨rfl, rfl, fun i => .var i⟩
  | off, y :: ys => by
      simp only [expandBangListAux]
      have hy := hθ y
      cases h1 : θ y with
      | inl y1 =>
          cases h2 : θ' y with
          | inl y2 =>
              rw [h1, h2] at hy; subst hy
              dsimp only
              have ih := expandBangListAux_parBeta hθ (off + 1) ys
              refine ⟨congrArg (y1 :: ·) ih.1, ih.2.1, fun i => ?_⟩
              cases i with
              | zero => exact .var off
              | succ k =>
                  have hk := ih.2.2 k
                  simp only [listToLinSubst, List.getElem?_cons_succ]
                  have hlen : (expandBangListAux θ (off + 1) ys).2.1.length =
                      (expandBangListAux θ' (off + 1) ys).2.1.length := by
                    rw [(expandBangListAux_lengths θ _ _).1, (expandBangListAux_lengths θ' _ _).1]
                  cases hg1 : (expandBangListAux θ (off + 1) ys).2.1[k]? with
                  | none =>
                      have hge := List.getElem?_eq_none_iff.mp hg1
                      rw [hlen] at hge
                      rw [List.getElem?_eq_none hge]; exact .var (k + 1)
                  | some t1 =>
                      cases hg2 : (expandBangListAux θ' (off + 1) ys).2.1[k]? with
                      | none =>
                          have hge := List.getElem?_eq_none_iff.mp hg2
                          rw [← hlen] at hge
                          rw [List.getElem?_eq_none hge] at hg1; cases hg1
                      | some t2 =>
                          simp only [listToLinSubst, hg1, hg2, Option.getD_some] at hk ⊢
                          exact hk
          | inr _ => rw [h1, h2] at hy; exact False.elim hy
      | inr p1 =>
          cases h2 : θ' y with
          | inl _ => rw [h1, h2] at hy; exact False.elim hy
          | inr p2 =>
              rcases p1 with ⟨xs1, b1⟩; rcases p2 with ⟨xs2, b2⟩
              rw [h1, h2] at hy
              obtain ⟨hxs, hb⟩ := hy; subst hxs
              dsimp only
              have ih := expandBangListAux_parBeta hθ (off + xs1.length) ys
              refine ⟨congrArg (xs1 ++ ·) ih.1, ih.2.1, fun i => ?_⟩
              cases i with
              | zero => exact parBeta_renLin hb (· + off)
              | succ k =>
                  have hk := ih.2.2 k
                  simp only [listToLinSubst, List.getElem?_cons_succ]
                  have hlen : (expandBangListAux θ (off + xs1.length) ys).2.1.length =
                      (expandBangListAux θ' (off + xs1.length) ys).2.1.length := by
                    rw [(expandBangListAux_lengths θ _ _).1, (expandBangListAux_lengths θ' _ _).1]
                  cases hg1 : (expandBangListAux θ (off + xs1.length) ys).2.1[k]? with
                  | none =>
                      have hge := List.getElem?_eq_none_iff.mp hg1
                      rw [hlen] at hge
                      rw [List.getElem?_eq_none hge]; exact .var (k + 1)
                  | some t1 =>
                      cases hg2 : (expandBangListAux θ' (off + xs1.length) ys).2.1[k]? with
                      | none =>
                          have hge := List.getElem?_eq_none_iff.mp hg2
                          rw [← hlen] at hge
                          rw [List.getElem?_eq_none hge] at hg1; cases hg1
                      | some t2 =>
                          simp only [listToLinSubst, hg1, hg2, Option.getD_some] at hk ⊢
                          exact hk

/-- `ELLParBeta` preserves linear scoping `LinScoped n`. -/
theorem ELLParBeta.preserves_linScoped {t t' : ELLTerm} (h : ELLParBeta t t') :
    ∀ {n : Nat}, LinScoped n t → LinScoped n t' := by
  induction h with
  | var _ | unit => intro _ hs; exact hs
  | lam _ ih => intro _ hs; exact ih hs
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pair _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letPair _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letUnit _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | tlam _ ih => intro _ hs; exact ih hs
  | tapp _ ih => intro _ hs; exact ih hs
  | box _ _ _ => intro _ _; trivial
  | letBang _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | betaLam _ _ ih1 ih2 =>
      intro n ⟨h1, h2⟩
      exact substLin_linScoped (fun i hi => by
        cases i with
        | zero => exact ih2 h2
        | succ k => simp only [substLin0Env, LinScoped]; omega) (ih1 h1)
  | betaPair _ _ _ ih1 ih2 ih3 =>
      intro n ⟨⟨h1, h2⟩, h3⟩
      exact substLin_linScoped (fun i hi => by
        cases i with
        | zero => exact ih1 h1
        | succ k =>
            cases k with
            | zero => exact ih2 h2
            | succ j => simp only [substLin01Env, LinScoped]; omega) (ih3 h3)
  | betaUnit _ ih => intro _ ⟨_, h2⟩; exact ih h2
  | betaForall _ ih => intro _ hs; exact ih hs
  | betaBang _ _ _ _ ih2 => intro _ ⟨_, h2⟩; exact substBangPar_linScoped (ih2 h2)

/-- `ELLParBeta` preserves `BoxScoped`. -/
theorem ELLParBeta.preserves_boxScoped {t t' : ELLTerm} (h : ELLParBeta t t') :
    BoxScoped t → BoxScoped t' := by
  induction h with
  | var _ | unit => intro _; trivial
  | lam _ ih => exact ih
  | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pair _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letPair _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letUnit _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | tlam _ ih => exact ih
  | tapp _ ih => exact ih
  | box _ hbody ih => intro ⟨hl, hb⟩; exact ⟨hbody.preserves_linScoped hl, ih hb⟩
  | letBang _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | betaLam _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩
      exact substLin_boxScoped (fun i => by
        cases i with
        | zero => exact ih2 h2
        | succ _ => trivial) (ih1 h1)
  | betaPair _ _ _ ih1 ih2 ih3 =>
      intro ⟨⟨h1, h2⟩, h3⟩
      exact substLin_boxScoped (fun i => by
        cases i with
        | zero => exact ih1 h1
        | succ k => cases k with | zero => exact ih2 h2 | succ _ => trivial) (ih3 h3)
  | betaUnit _ ih => intro ⟨_, h2⟩; exact ih h2
  | betaForall _ ih => exact ih
  | betaBang xs hbody _ ih1 ih2 =>
      intro ⟨⟨hl, hb⟩, h2⟩
      refine substBangPar_boxScoped (fun k xs0 b0 hk => ?_) (ih2 h2)
      cases k with
      | zero =>
          injection hk with hp; injection hp with hxs hbe; subst hxs; subst hbe
          exact ⟨hbody.preserves_linScoped hl, ih1 hb⟩
      | succ _ => cases hk

/-- `ELLParBeta` is preserved under simultaneous parallel exponential substitution `substBangPar`
on `BoxScoped` terms. -/
theorem parBeta_substBangPar {t t' : ELLTerm} (h : ELLParBeta t t') :
    ∀ {θ θ' : Nat → Sum Nat (List Nat × ELLTerm)},
      BangSubstScoped θ' → BangSubstParBeta θ θ' → BoxScoped t →
      ELLParBeta (substBangPar θ t) (substBangPar θ' t') := by
  induction h with
  | var _ => intro _ _ _ _ _; exact .var _
  | unit => intro _ _ _ _ _; exact .unit
  | lam _ ih => intro _ _ hsc hθ hbt; exact .lam (ih hsc hθ hbt)
  | app _ _ ih1 ih2 => intro _ _ hsc hθ ⟨h1, h2⟩; exact .app (ih1 hsc hθ h1) (ih2 hsc hθ h2)
  | pair _ _ ih1 ih2 => intro _ _ hsc hθ ⟨h1, h2⟩; exact .pair (ih1 hsc hθ h1) (ih2 hsc hθ h2)
  | letPair _ _ ih1 ih2 =>
      intro _ _ hsc hθ ⟨h1, h2⟩; exact .letPair (ih1 hsc hθ h1) (ih2 hsc hθ h2)
  | letUnit _ _ ih1 ih2 =>
      intro _ _ hsc hθ ⟨h1, h2⟩; exact .letUnit (ih1 hsc hθ h1) (ih2 hsc hθ h2)
  | tlam _ ih => intro _ _ hsc hθ hbt; exact .tlam (ih hsc hθ hbt)
  | tapp _ ih => intro _ _ hsc hθ hbt; exact .tapp (ih hsc hθ hbt)
  | box xs hbody _ =>
      intro θ θ' hsc hθ _
      simp only [substBangPar]
      have hexp := expandBangListAux_parBeta hθ 0 xs
      have hsc_list : ∀ i, BoxScoped (listToLinSubst (expandBangListAux θ' 0 xs).2.1 i) := by
        intro i
        by_cases hi : i < xs.length
        · exact (expandBangListAux_scoped hsc 0 xs i hi).2
        · have hge : (expandBangListAux θ' 0 xs).2.1.length ≤ i := by
            rw [(expandBangListAux_lengths θ' 0 xs).1]; omega
          simp only [listToLinSubst, List.getElem?_eq_none hge, Option.getD_none, BoxScoped]
      rw [hexp.1]
      exact .box _ (parBeta_substLin hbody hsc_list hexp.2.2)
  | letBang _ _ ih1 ih2 =>
      intro _ _ hsc hθ ⟨h1, h2⟩
      exact .letBang (ih1 hsc hθ h1) (ih2 hsc.lift hθ.lift h2)
  | betaLam _ _ ih1 ih2 =>
      intro θ θ' hsc hθ ⟨h1, h2⟩
      rw [substBangPar_substLin0]
      exact .betaLam (ih1 hsc hθ h1) (ih2 hsc hθ h2)
  | betaPair _ _ _ ih1 ih2 ih3 =>
      intro θ θ' hsc hθ ⟨⟨h1, h2⟩, h3⟩
      rw [substBangPar_substLin01]
      exact .betaPair (ih1 hsc hθ h1) (ih2 hsc hθ h2) (ih3 hsc hθ h3)
  | betaUnit _ ih => intro _ _ hsc hθ ⟨_, h2⟩; exact .betaUnit (ih hsc hθ h2)
  | betaForall _ ih => intro _ _ hsc hθ hbt; exact .betaForall (ih hsc hθ hbt)
  | betaBang xs hbody ht _ ih2 =>
      intro θ θ' hsc hθ ⟨⟨hl, hb⟩, h2⟩
      have hsc_b' : LinScoped xs.length _ ∧ BoxScoped _ :=
        ⟨hbody.preserves_linScoped hl, hbody.preserves_boxScoped hb⟩
      have hbt' : BoxScoped _ := ht.preserves_boxScoped h2
      rw [substBangPar_substBang0 hsc hsc_b'.1 hsc_b'.2 hbt']
      simp only [substBangPar]
      have hexp := expandBangListAux_parBeta hθ 0 xs
      have hsc_list : ∀ i, BoxScoped (listToLinSubst (expandBangListAux θ' 0 xs).2.1 i) := by
        intro i
        by_cases hi : i < xs.length
        · exact (expandBangListAux_scoped hsc 0 xs i hi).2
        · have hge : (expandBangListAux θ' 0 xs).2.1.length ≤ i := by
            rw [(expandBangListAux_lengths θ' 0 xs).1]; omega
          simp only [listToLinSubst, List.getElem?_eq_none hge, Option.getD_none, BoxScoped]
      rw [hexp.1]
      exact .betaBang _ (parBeta_substLin hbody hsc_list hexp.2.2) (ih2 hsc.lift hθ.lift h2)

/-- Complete `β`-development `devBeta t` contracting all `β`-redexes currently present in `t`. -/
def devBeta : ELLTerm → ELLTerm
  | .var i => .var i
  | .unit => .unit
  | .lam t => .lam (devBeta t)
  | .app (.lam t) u => substLin0 (devBeta u) (devBeta t)
  | .app t u => .app (devBeta t) (devBeta u)
  | .pair t u => .pair (devBeta t) (devBeta u)
  | .letPair (.pair u v) t => substLin01 (devBeta u) (devBeta v) (devBeta t)
  | .letPair p t => .letPair (devBeta p) (devBeta t)
  | .letUnit .unit t => devBeta t
  | .letUnit u t => .letUnit (devBeta u) (devBeta t)
  | .tlam t => .tlam (devBeta t)
  | .tapp (.tlam t) => devBeta t
  | .tapp t => .tapp (devBeta t)
  | .box xs body => .box xs (devBeta body)
  | .letBang (.box xs body) t => substBang0 xs (devBeta body) (devBeta t)
  | .letBang e t => .letBang (devBeta e) (devBeta t)

/-- **Takahashi Triangle Property (`ellParBeta_triangle`):**
Every `ELLParBeta t t'` on a `BoxScoped` term `t` advances to `devBeta t` in one `ELLParBeta`
step. -/
theorem ellParBeta_triangle {t t' : ELLTerm} (h : ELLParBeta t t') (hs : BoxScoped t) :
    ELLParBeta t' (devBeta t) := by
  induction h with
  | var _ => exact .var _
  | unit => exact .unit
  | lam _ ih => exact .lam (ih hs)
  | app h1 h2 ih1 ih2 =>
      rcases hs with ⟨hs1, hs2⟩
      cases h1 with
      | lam hbody =>
          cases ih1 hs1 with
          | lam ihb => exact .betaLam ihb (ih2 hs2)
      | var _ | unit | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | tlam _ | tapp _
      | box _ _ | letBang _ _ | betaLam _ _ | betaPair _ _ _ | betaUnit _ | betaForall _
      | betaBang _ _ _ => exact .app (ih1 hs1) (ih2 hs2)
  | pair _ _ ih1 ih2 => exact .pair (ih1 hs.1) (ih2 hs.2)
  | letPair h1 h2 ih1 ih2 =>
      rcases hs with ⟨hs1, hs2⟩
      cases h1 with
      | pair hu hv =>
          cases ih1 hs1 with
          | pair ihu ihv => exact .betaPair ihu ihv (ih2 hs2)
      | var _ | unit | lam _ | app _ _ | letPair _ _ | letUnit _ _ | tlam _ | tapp _
      | box _ _ | letBang _ _ | betaLam _ _ | betaPair _ _ _ | betaUnit _ | betaForall _
      | betaBang _ _ _ => exact .letPair (ih1 hs1) (ih2 hs2)
  | letUnit h1 h2 ih1 ih2 =>
      rcases hs with ⟨hs1, hs2⟩
      cases h1 with
      | unit => exact .betaUnit (ih2 hs2)
      | var _ | lam _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | tlam _ | tapp _
      | box _ _ | letBang _ _ | betaLam _ _ | betaPair _ _ _ | betaUnit _ | betaForall _
      | betaBang _ _ _ => exact .letUnit (ih1 hs1) (ih2 hs2)
  | tlam _ ih => exact .tlam (ih hs)
  | tapp h1 ih =>
      cases h1 with
      | tlam hb =>
          cases ih hs with
          | tlam ihb => exact .betaForall ihb
      | var _ | unit | lam _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | tapp _
      | box _ _ | letBang _ _ | betaLam _ _ | betaPair _ _ _ | betaUnit _ | betaForall _
      | betaBang _ _ _ => exact .tapp (ih hs)
  | box xs _ ih => exact .box xs (ih hs.2)
  | letBang h1 h2 ih1 ih2 =>
      rcases hs with ⟨hs1, hs2⟩
      cases h1 with
      | box xs hb =>
          cases ih1 hs1 with
          | box _ ihb => exact .betaBang xs ihb (ih2 hs2)
      | var _ | unit | lam _ | app _ _ | pair _ _ | letPair _ _ | letUnit _ _ | tlam _ | tapp _
      | letBang _ _ | betaLam _ _ | betaPair _ _ _ | betaUnit _ | betaForall _
      | betaBang _ _ _ => exact .letBang (ih1 hs1) (ih2 hs2)
  | betaLam _ hu ih1 ih2 =>
      have hdu : BoxScoped (devBeta _) := (ih2 hs.2).preserves_boxScoped (hu.preserves_boxScoped hs.2)
      exact parBeta_substLin (ih1 hs.1)
        (fun i => by cases i with | zero => exact hdu | succ _ => trivial)
        (fun i => by cases i with | zero => exact ih2 hs.2 | succ k => exact .var k)
  | betaPair hu hv _ ih1 ih2 ih3 =>
      have hdu : BoxScoped (devBeta _) :=
        (ih1 hs.1.1).preserves_boxScoped (hu.preserves_boxScoped hs.1.1)
      have hdv : BoxScoped (devBeta _) :=
        (ih2 hs.1.2).preserves_boxScoped (hv.preserves_boxScoped hs.1.2)
      exact parBeta_substLin (ih3 hs.2)
        (fun i => by
          cases i with
          | zero => exact hdu
          | succ k => cases k with | zero => exact hdv | succ _ => trivial)
        (fun i => by
          cases i with
          | zero => exact ih1 hs.1.1
          | succ k => cases k with | zero => exact ih2 hs.1.2 | succ j => exact .var j)
  | betaUnit _ ih => exact ih hs.2
  | betaForall _ ih => exact ih hs
  | @betaBang xs body _ _ _ hbody ht ih1 ih2 =>
      rcases hs with ⟨⟨hl, hb⟩, h2⟩
      have hdev_sc : LinScoped xs.length (devBeta body) ∧ BoxScoped (devBeta body) := by
        have htri := ih1 hb
        exact ⟨htri.preserves_linScoped (hbody.preserves_linScoped hl),
          htri.preserves_boxScoped (hbody.preserves_boxScoped hb)⟩
      refine parBeta_substBangPar (ih2 h2) ?_ ?_ (ht.preserves_boxScoped h2)
      · intro k xs0 b0 hk
        cases k with
        | zero =>
            injection hk with hp; injection hp with hxs hbe; subst hxs; subst hbe
            exact hdev_sc
        | succ _ => cases hk
      · intro k
        cases k with
        | zero => exact ⟨rfl, ih1 hb⟩
        | succ _ => exact rfl

/-- Diamond property of `ELLParBeta` on `BoxScoped` terms. -/
theorem ellParBeta_diamond {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : ELLParBeta a b) (hac : ELLParBeta a c) :
    ∃ d, ELLParBeta b d ∧ ELLParBeta c d :=
  ⟨devBeta a, ellParBeta_triangle hab hs, ellParBeta_triangle hac hs⟩

private theorem star_parBeta_strip {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : Star ELLParBeta a b) (hac : ELLParBeta a c) :
    ∃ d, ELLParBeta b d ∧ Star ELLParBeta c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl c⟩
  | head h1 _ ih =>
      obtain ⟨d1, hbd1, hcd1⟩ := ellParBeta_diamond hs h1 hac
      obtain ⟨d, hbd, hd1d⟩ := ih (h1.preserves_boxScoped hs) hbd1
      exact ⟨d, hbd, .head hcd1 hd1d⟩

private theorem star_parBeta_confluent {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : Star ELLParBeta a b) (hac : Star ELLParBeta a c) :
    ∃ d, Star ELLParBeta b d ∧ Star ELLParBeta c d := by
  induction hac generalizing b with
  | refl => exact ⟨b, .refl b, hab⟩
  | head h1 _ ih =>
      obtain ⟨d1, hbd1, hcd1⟩ := star_parBeta_strip hs hab h1
      obtain ⟨d, hd1d, hcd⟩ := ih (h1.preserves_boxScoped hs) hcd1
      exact ⟨d, .head hbd1 hd1d, hcd⟩

/-- **Confluence of `ELLBetaStep` (`ellBetaStep_confluent`):**
`ELLBetaStep` is Church–Rosser confluent on all `BoxScoped` terms. -/
theorem ellBetaStep_confluent {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : Star ELLBetaStep a b) (hac : Star ELLBetaStep a c) :
    ∃ d, Star ELLBetaStep b d ∧ Star ELLBetaStep c d := by
  obtain ⟨d, hbd, hcd⟩ := star_parBeta_confluent hs
    (hab.mono ELLParBeta.of_betaStep) (hac.mono ELLParBeta.of_betaStep)
  have collapse : ∀ {x y}, Star ELLParBeta x y → Star ELLBetaStep x y := by
    intro x y h; induction h with
    | refl => exact .refl _
    | head h1 _ ih => exact h1.to_betaSteps.trans ih
  exact ⟨d, collapse hbd, collapse hcd⟩

/-! ### Part 1b: Termination and Confluence of `ELLCommStep` (Constructive Newman's Lemma) -/

/-- `ELLCommStep` preserves `LinScoped n`. -/
theorem ELLCommStep.preserves_linScoped {t t' : ELLTerm} (h : ELLCommStep t t') :
    ∀ {n : Nat}, LinScoped n t → LinScoped n t' := by
  induction h with
  | commApp _ _ _ => intro _ ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2, renBang_linScoped h3⟩⟩
  | commLetPair _ _ _ => intro _ ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2, renBang_linScoped h3⟩⟩
  | commLetUnit _ _ _ => intro _ ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2, renBang_linScoped h3⟩⟩
  | commTApp _ _ => intro _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  | commLetBang _ _ _ => intro _ ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2, renBang_linScoped h3⟩⟩
  | lam _ ih => intro _ hs; exact ih hs
  | appL _ ih => intro _ ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | appR _ ih => intro _ ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | pairL _ ih => intro _ ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | pairR _ ih => intro _ ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | letPairL _ ih => intro _ ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | letPairR _ ih => intro _ ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | letUnitL _ ih => intro _ ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | letUnitR _ ih => intro _ ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | tlam _ ih => intro _ hs; exact ih hs
  | tapp _ ih => intro _ hs; exact ih hs
  | boxBody _ _ => intro _ _; trivial
  | letBangL _ ih => intro _ ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | letBangR _ ih => intro _ ⟨h1, h2⟩; exact ⟨h1, ih h2⟩

/-- `ELLCommStep` preserves `BoxScoped`. -/
theorem ELLCommStep.preserves_boxScoped {t t' : ELLTerm} (h : ELLCommStep t t') :
    BoxScoped t → BoxScoped t' := by
  induction h with
  | commApp _ _ _ | commLetPair _ _ _ | commLetUnit _ _ _ | commLetBang _ _ _ =>
      intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2, renBang_boxScoped h3⟩⟩
  | commTApp _ _ => intro ⟨h1, h2⟩; exact ⟨h1, h2⟩
  | lam _ ih | tlam _ ih | tapp _ ih => exact ih
  | appL _ ih | pairL _ ih | letPairL _ ih | letUnitL _ ih | letBangL _ ih =>
      intro ⟨h1, h2⟩; exact ⟨ih h1, h2⟩
  | appR _ ih | pairR _ ih | letPairR _ ih | letUnitR _ ih | letBangR _ ih =>
      intro ⟨h1, h2⟩; exact ⟨h1, ih h2⟩
  | boxBody hc ih => intro ⟨hl, hb⟩; exact ⟨hc.preserves_linScoped hl, ih hb⟩

/-- `ELLCommStep` preserves `lbCount0` identically. -/
theorem ellCommStep_preserves_lbCount0 {t t' : ELLTerm} (h : ELLCommStep t t') :
    lbCount0 t' = lbCount0 t := by
  induction h with
  | commApp _ _ _ | commLetPair _ _ _ | commLetUnit _ _ _ | commLetBang _ _ _ =>
      simp only [lbCount0, lbCount0_renBang]; omega
  | commTApp _ _ => simp only [lbCount0]
  | lam _ ih | tlam _ ih | tapp _ ih => exact ih
  | appL _ ih | appR _ ih | pairL _ ih | pairR _ ih | letPairL _ ih | letPairR _ ih
  | letUnitL _ ih | letUnitR _ ih | letBangL _ ih | letBangR _ ih =>
      simp only [lbCount0]; omega
  | boxBody _ _ => rfl

/-- `ELLCommStep` strictly decreases `commPotAll` (constructive termination of commuting
conversions). -/
theorem ellCommStep_decreases_commPotAll {t t' : ELLTerm} (h : ELLCommStep t t') :
    commPotAll t' < commPotAll t := by
  induction h with
  | commApp _ _ _ | commLetPair _ _ _ | commLetUnit _ _ _ | commLetBang _ _ _ =>
      simp only [commPotAll, commPotAll_renBang, lbCount0]; omega
  | commTApp _ _ => simp only [commPotAll, lbCount0]; omega
  | lam _ ih | tlam _ ih | boxBody _ ih => exact ih
  | tapp h ih =>
      have hl := ellCommStep_preserves_lbCount0 h
      simp only [commPotAll]; omega
  | appL h ih | letPairL h ih | letUnitL h ih | letBangL h ih =>
      have hl := ellCommStep_preserves_lbCount0 h
      simp only [commPotAll]; omega
  | appR _ ih | pairL _ ih | pairR _ ih | letPairR _ ih | letUnitR _ ih | letBangR _ ih =>
      simp only [commPotAll]; omega

/-- `ELLCommStep` is preserved under `renBang`. -/
theorem commStep_renBang {t t' : ELLTerm} (h : ELLCommStep t t') (ξ : Nat → Nat) :
    ELLCommStep (renBang ξ t) (renBang ξ t') := by
  induction h generalizing ξ with
  | commApp e t u =>
      simp only [renBang, renBang_renBang]
      have hf : (fun i => liftRen ξ (i + 1)) = (fun i => ξ i + 1) := funext fun _ => rfl
      rw [hf, ← renBang_renBang ξ (· + 1)]
      exact .commApp (renBang ξ e) (renBang (liftRen ξ) t) (renBang ξ u)
  | commLetPair e t b =>
      simp only [renBang, renBang_renBang]
      have hf : (fun i => liftRen ξ (i + 1)) = (fun i => ξ i + 1) := funext fun _ => rfl
      rw [hf, ← renBang_renBang ξ (· + 1)]
      exact .commLetPair (renBang ξ e) (renBang (liftRen ξ) t) (renBang ξ b)
  | commLetUnit e t b =>
      simp only [renBang, renBang_renBang]
      have hf : (fun i => liftRen ξ (i + 1)) = (fun i => ξ i + 1) := funext fun _ => rfl
      rw [hf, ← renBang_renBang ξ (· + 1)]
      exact .commLetUnit (renBang ξ e) (renBang (liftRen ξ) t) (renBang ξ b)
  | commTApp e t => exact .commTApp (renBang ξ e) (renBang (liftRen ξ) t)
  | commLetBang e t b =>
      simp only [renBang, renBang_renBang]
      have hf : (fun i => liftRen (liftRen ξ) (liftRen (· + 1) i)) =
          (fun i => liftRen (· + 1) (liftRen ξ i)) := by
        funext i; cases i <;> rfl
      rw [hf, ← renBang_renBang (liftRen ξ) (liftRen (· + 1))]
      exact .commLetBang (renBang ξ e) (renBang (liftRen ξ) t) (renBang (liftRen ξ) b)
  | lam _ ih => exact .lam (ih ξ)
  | appL _ ih => exact .appL (ih ξ)
  | appR _ ih => exact .appR (ih ξ)
  | pairL _ ih => exact .pairL (ih ξ)
  | pairR _ ih => exact .pairR (ih ξ)
  | letPairL _ ih => exact .letPairL (ih ξ)
  | letPairR _ ih => exact .letPairR (ih ξ)
  | letUnitL _ ih => exact .letUnitL (ih ξ)
  | letUnitR _ ih => exact .letUnitR (ih ξ)
  | tlam _ ih => exact .tlam (ih ξ)
  | tapp _ ih => exact .tapp (ih ξ)
  | boxBody hbody _ => exact .boxBody hbody
  | letBangL _ ih => exact .letBangL (ih ξ)
  | letBangR _ ih => exact .letBangR (ih (liftRen ξ))

/-- `ELLCommStep` is preserved under `renLin`. -/
theorem commStep_renLin {t t' : ELLTerm} (h : ELLCommStep t t') (ξ : Nat → Nat) :
    ELLCommStep (renLin ξ t) (renLin ξ t') := by
  induction h generalizing ξ with
  | commApp e t u =>
      simp only [renLin, renLin_renBang]
      exact .commApp (renLin ξ e) (renLin ξ t) (renLin ξ u)
  | commLetPair e t b =>
      simp only [renLin, renLin_renBang]
      exact .commLetPair (renLin ξ e) (renLin ξ t) (renLin (liftRen (liftRen ξ)) b)
  | commLetUnit e t b =>
      simp only [renLin, renLin_renBang]
      exact .commLetUnit (renLin ξ e) (renLin ξ t) (renLin ξ b)
  | commTApp e t => exact .commTApp (renLin ξ e) (renLin ξ t)
  | commLetBang e t b =>
      simp only [renLin, renLin_renBang]
      exact .commLetBang (renLin ξ e) (renLin ξ t) (renLin ξ b)
  | lam _ ih => exact .lam (ih (liftRen ξ))
  | appL _ ih => exact .appL (ih ξ)
  | appR _ ih => exact .appR (ih ξ)
  | pairL _ ih => exact .pairL (ih ξ)
  | pairR _ ih => exact .pairR (ih ξ)
  | letPairL _ ih => exact .letPairL (ih ξ)
  | letPairR _ ih => exact .letPairR (ih (liftRen (liftRen ξ)))
  | letUnitL _ ih => exact .letUnitL (ih ξ)
  | letUnitR _ ih => exact .letUnitR (ih ξ)
  | tlam _ ih => exact .tlam (ih ξ)
  | tapp _ ih => exact .tapp (ih ξ)
  | boxBody hbody _ => exact .boxBody hbody
  | letBangL _ ih => exact .letBangL (ih ξ)
  | letBangR _ ih => exact .letBangR (ih ξ)

private theorem star_comm_renBang (ξ : Nat → Nat) {t t' : ELLTerm} (h : Star ELLCommStep t t') :
    Star ELLCommStep (renBang ξ t) (renBang ξ t') :=
  star_congr1 (renBang ξ) h (fun h1 => commStep_renBang h1 ξ)

private theorem star_comm_renLin (ξ : Nat → Nat) {t t' : ELLTerm} (h : Star ELLCommStep t t') :
    Star ELLCommStep (renLin ξ t) (renLin ξ t') :=
  star_congr1 (renLin ξ) h (fun h1 => commStep_renLin h1 ξ)

private theorem renBang_shift_comm (t : ELLTerm) :
    renBang (liftRen (· + 1)) (renBang (· + 1) t) = renBang (· + 1) (renBang (· + 1) t) := by
  simp only [renBang_renBang]; rfl

private theorem renBang_lift_comm (t : ELLTerm) :
    renBang (liftRen (liftRen (· + 1))) (renBang (liftRen (· + 1)) t) =
      renBang (liftRen (· + 1)) (renBang (liftRen (· + 1)) t) := by
  simp only [renBang_renBang]
  congr 1; funext i; cases i <;> rfl

/-- Local confluence of `ELLCommStep` (all 5 nested-`letBang` critical pairs join cleanly). -/
theorem ellCommStep_locally_confluent {a b c : ELLTerm}
    (hab : ELLCommStep a b) (hac : ELLCommStep a c) :
    ∃ d, Star ELLCommStep b d ∧ Star ELLCommStep c d := by
  induction hab generalizing c with
  | commApp e t u =>
      cases hac with
      | commApp => exact ⟨_, .refl _, .refl _⟩
      | appL h1 =>
          cases h1 with
          | commLetBang e1 t1 _ =>
              refine ⟨.letBang e1 (.letBang t1 (.app (renBang (liftRen (· + 1)) t)
                (renBang (· + 1) (renBang (· + 1) u)))), ?_, ?_⟩
              · rw [← renBang_shift_comm u]
                exact .single (.commLetBang e1 t1 (.app t (renBang (· + 1) u)))
              · exact .head (.commApp e1 _ u) (.single (.letBangR (.commApp t1 _ _)))
          | letBangL he =>
              exact ⟨_, .single (.letBangL he), .single (.commApp _ _ _)⟩
          | letBangR ht =>
              exact ⟨_, .single (.letBangR (.appL ht)), .single (.commApp _ _ _)⟩
      | appR hu =>
          exact ⟨_, .single (.letBangR (.appR (commStep_renBang hu (· + 1)))),
            .single (.commApp _ _ _)⟩
  | commLetPair e t b =>
      cases hac with
      | commLetPair => exact ⟨_, .refl _, .refl _⟩
      | letPairL h1 =>
          cases h1 with
          | commLetBang e1 t1 _ =>
              refine ⟨.letBang e1 (.letBang t1 (.letPair (renBang (liftRen (· + 1)) t)
                (renBang (· + 1) (renBang (· + 1) b)))), ?_, ?_⟩
              · rw [← renBang_shift_comm b]
                exact .single (.commLetBang e1 t1 (.letPair t (renBang (· + 1) b)))
              · exact .head (.commLetPair e1 _ b) (.single (.letBangR (.commLetPair t1 _ _)))
          | letBangL he =>
              exact ⟨_, .single (.letBangL he), .single (.commLetPair _ _ _)⟩
          | letBangR ht =>
              exact ⟨_, .single (.letBangR (.letPairL ht)), .single (.commLetPair _ _ _)⟩
      | letPairR hb =>
          exact ⟨_, .single (.letBangR (.letPairR (commStep_renBang hb (· + 1)))),
            .single (.commLetPair _ _ _)⟩
  | commLetUnit e t b =>
      cases hac with
      | commLetUnit => exact ⟨_, .refl _, .refl _⟩
      | letUnitL h1 =>
          cases h1 with
          | commLetBang e1 t1 _ =>
              refine ⟨.letBang e1 (.letBang t1 (.letUnit (renBang (liftRen (· + 1)) t)
                (renBang (· + 1) (renBang (· + 1) b)))), ?_, ?_⟩
              · rw [← renBang_shift_comm b]
                exact .single (.commLetBang e1 t1 (.letUnit t (renBang (· + 1) b)))
              · exact .head (.commLetUnit e1 _ b) (.single (.letBangR (.commLetUnit t1 _ _)))
          | letBangL he =>
              exact ⟨_, .single (.letBangL he), .single (.commLetUnit _ _ _)⟩
          | letBangR ht =>
              exact ⟨_, .single (.letBangR (.letUnitL ht)), .single (.commLetUnit _ _ _)⟩
      | letUnitR hb =>
          exact ⟨_, .single (.letBangR (.letUnitR (commStep_renBang hb (· + 1)))),
            .single (.commLetUnit _ _ _)⟩
  | commTApp e t =>
      cases hac with
      | commTApp => exact ⟨_, .refl _, .refl _⟩
      | tapp h1 =>
          cases h1 with
          | commLetBang e1 t1 _ =>
              refine ⟨.letBang e1 (.letBang t1 (.tapp (renBang (liftRen (· + 1)) t))), ?_, ?_⟩
              · exact .single (.commLetBang e1 t1 (.tapp t))
              · exact .head (.commTApp e1 _) (.single (.letBangR (.commTApp t1 _)))
          | letBangL he => exact ⟨_, .single (.letBangL he), .single (.commTApp _ _)⟩
          | letBangR ht => exact ⟨_, .single (.letBangR (.tapp ht)), .single (.commTApp _ _)⟩
  | commLetBang e t b =>
      cases hac with
      | commLetBang => exact ⟨_, .refl _, .refl _⟩
      | letBangL h1 =>
          cases h1 with
          | commLetBang e1 t1 _ =>
              refine ⟨.letBang e1 (.letBang t1 (.letBang (renBang (liftRen (· + 1)) t)
                (renBang (liftRen (· + 1)) (renBang (liftRen (· + 1)) b)))), ?_, ?_⟩
              · rw [← renBang_lift_comm b]
                exact .single (.commLetBang e1 t1 (.letBang t (renBang (liftRen (· + 1)) b)))
              · exact .head (.commLetBang e1 _ b) (.single (.letBangR (.commLetBang t1 _ _)))
          | letBangL he =>
              exact ⟨_, .single (.letBangL he), .single (.commLetBang _ _ _)⟩
          | letBangR ht =>
              exact ⟨_, .single (.letBangR (.letBangL ht)), .single (.commLetBang _ _ _)⟩
      | letBangR hb =>
          exact ⟨_, .single (.letBangR (.letBangR (commStep_renBang hb (liftRen (· + 1))))),
            .single (.commLetBang _ _ _)⟩
  | lam _ ih =>
      cases hac with
      | lam hc =>
          obtain ⟨d, h1, h2⟩ := ih hc
          exact ⟨.lam d, star_congr1 .lam h1 ELLCommStep.lam, star_congr1 .lam h2 ELLCommStep.lam⟩
  | @appL _ _ u h1 ih =>
      cases hac with
      | commApp _ t1 _ =>
          cases h1 with
          | commLetBang e0 t0 _ =>
              refine ⟨.letBang e0 (.letBang t0 (.app (renBang (liftRen (· + 1)) t1)
                (renBang (· + 1) (renBang (· + 1) u)))), ?_, ?_⟩
              · exact .head (.commApp e0 _ u) (.single (.letBangR (.commApp t0 _ _)))
              · rw [← renBang_shift_comm u]
                exact .single (.commLetBang e0 t0 (.app t1 (renBang (· + 1) u)))
          | letBangL he => exact ⟨_, .single (.commApp _ _ _), .single (.letBangL he)⟩
          | letBangR ht => exact ⟨_, .single (.commApp _ _ _), .single (.letBangR (.appL ht))⟩
      | appL hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.app d _, star_congr1 (fun x => .app x _) hd1 ELLCommStep.appL,
            star_congr1 (fun x => .app x _) hd2 ELLCommStep.appL⟩
      | appR hc => exact ⟨_, .single (.appR hc), .single (.appL h1)⟩
  | appR h1 ih =>
      cases hac with
      | commApp _ _ _ =>
          exact ⟨_, .single (.commApp _ _ _),
            .single (.letBangR (.appR (commStep_renBang h1 (· + 1))))⟩
      | appL hc => exact ⟨_, .single (.appL hc), .single (.appR h1)⟩
      | appR hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.app _ d, star_congr1 (.app _) hd1 ELLCommStep.appR,
            star_congr1 (.app _) hd2 ELLCommStep.appR⟩
  | pairL h1 ih =>
      cases hac with
      | pairL hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.pair d _, star_congr1 (fun x => .pair x _) hd1 ELLCommStep.pairL,
            star_congr1 (fun x => .pair x _) hd2 ELLCommStep.pairL⟩
      | pairR hc => exact ⟨_, .single (.pairR hc), .single (.pairL h1)⟩
  | pairR h1 ih =>
      cases hac with
      | pairL hc => exact ⟨_, .single (.pairL hc), .single (.pairR h1)⟩
      | pairR hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.pair _ d, star_congr1 (.pair _) hd1 ELLCommStep.pairR,
            star_congr1 (.pair _) hd2 ELLCommStep.pairR⟩
  | @letPairL _ _ b h1 ih =>
      cases hac with
      | commLetPair _ t1 _ =>
          cases h1 with
          | commLetBang e0 t0 _ =>
              refine ⟨.letBang e0 (.letBang t0 (.letPair (renBang (liftRen (· + 1)) t1)
                (renBang (· + 1) (renBang (· + 1) b)))), ?_, ?_⟩
              · exact .head (.commLetPair e0 _ b) (.single (.letBangR (.commLetPair t0 _ _)))
              · rw [← renBang_shift_comm b]
                exact .single (.commLetBang e0 t0 (.letPair t1 (renBang (· + 1) b)))
          | letBangL he => exact ⟨_, .single (.commLetPair _ _ _), .single (.letBangL he)⟩
          | letBangR ht =>
              exact ⟨_, .single (.commLetPair _ _ _), .single (.letBangR (.letPairL ht))⟩
      | letPairL hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.letPair d _, star_congr1 (fun x => .letPair x _) hd1 ELLCommStep.letPairL,
            star_congr1 (fun x => .letPair x _) hd2 ELLCommStep.letPairL⟩
      | letPairR hc => exact ⟨_, .single (.letPairR hc), .single (.letPairL h1)⟩
  | letPairR h1 ih =>
      cases hac with
      | commLetPair _ _ _ =>
          exact ⟨_, .single (.commLetPair _ _ _),
            .single (.letBangR (.letPairR (commStep_renBang h1 (· + 1))))⟩
      | letPairL hc => exact ⟨_, .single (.letPairL hc), .single (.letPairR h1)⟩
      | letPairR hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.letPair _ d, star_congr1 (.letPair _) hd1 ELLCommStep.letPairR,
            star_congr1 (.letPair _) hd2 ELLCommStep.letPairR⟩
  | @letUnitL _ _ b h1 ih =>
      cases hac with
      | commLetUnit _ t1 _ =>
          cases h1 with
          | commLetBang e0 t0 _ =>
              refine ⟨.letBang e0 (.letBang t0 (.letUnit (renBang (liftRen (· + 1)) t1)
                (renBang (· + 1) (renBang (· + 1) b)))), ?_, ?_⟩
              · exact .head (.commLetUnit e0 _ b) (.single (.letBangR (.commLetUnit t0 _ _)))
              · rw [← renBang_shift_comm b]
                exact .single (.commLetBang e0 t0 (.letUnit t1 (renBang (· + 1) b)))
          | letBangL he => exact ⟨_, .single (.commLetUnit _ _ _), .single (.letBangL he)⟩
          | letBangR ht =>
              exact ⟨_, .single (.commLetUnit _ _ _), .single (.letBangR (.letUnitL ht))⟩
      | letUnitL hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.letUnit d _, star_congr1 (fun x => .letUnit x _) hd1 ELLCommStep.letUnitL,
            star_congr1 (fun x => .letUnit x _) hd2 ELLCommStep.letUnitL⟩
      | letUnitR hc => exact ⟨_, .single (.letUnitR hc), .single (.letUnitL h1)⟩
  | letUnitR h1 ih =>
      cases hac with
      | commLetUnit _ _ _ =>
          exact ⟨_, .single (.commLetUnit _ _ _),
            .single (.letBangR (.letUnitR (commStep_renBang h1 (· + 1))))⟩
      | letUnitL hc => exact ⟨_, .single (.letUnitL hc), .single (.letUnitR h1)⟩
      | letUnitR hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.letUnit _ d, star_congr1 (.letUnit _) hd1 ELLCommStep.letUnitR,
            star_congr1 (.letUnit _) hd2 ELLCommStep.letUnitR⟩
  | tlam _ ih =>
      cases hac with
      | tlam hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.tlam d, star_congr1 .tlam hd1 ELLCommStep.tlam,
            star_congr1 .tlam hd2 ELLCommStep.tlam⟩
  | tapp h1 ih =>
      cases hac with
      | commTApp _ t1 =>
          cases h1 with
          | commLetBang e0 t0 _ =>
              refine ⟨.letBang e0 (.letBang t0 (.tapp (renBang (liftRen (· + 1)) t1))), ?_, ?_⟩
              · exact .head (.commTApp e0 _) (.single (.letBangR (.commTApp t0 _)))
              · exact .single (.commLetBang e0 t0 (.tapp t1))
          | letBangL he => exact ⟨_, .single (.commTApp _ _), .single (.letBangL he)⟩
          | letBangR ht => exact ⟨_, .single (.commTApp _ _), .single (.letBangR (.tapp ht))⟩
      | tapp hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.tapp d, star_congr1 .tapp hd1 ELLCommStep.tapp,
            star_congr1 .tapp hd2 ELLCommStep.tapp⟩
  | boxBody _ ih =>
      cases hac with
      | boxBody hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.box _ d, star_congr1 (.box _) hd1 ELLCommStep.boxBody,
            star_congr1 (.box _) hd2 ELLCommStep.boxBody⟩
  | @letBangL _ _ b h1 ih =>
      cases hac with
      | commLetBang _ t1 _ =>
          cases h1 with
          | commLetBang e0 t0 _ =>
              refine ⟨.letBang e0 (.letBang t0 (.letBang (renBang (liftRen (· + 1)) t1)
                (renBang (liftRen (· + 1)) (renBang (liftRen (· + 1)) b)))), ?_, ?_⟩
              · exact .head (.commLetBang e0 _ b) (.single (.letBangR (.commLetBang t0 _ _)))
              · rw [← renBang_lift_comm b]
                exact .single (.commLetBang e0 t0 (.letBang t1 (renBang (liftRen (· + 1)) b)))
          | letBangL he => exact ⟨_, .single (.commLetBang _ _ _), .single (.letBangL he)⟩
          | letBangR ht =>
              exact ⟨_, .single (.commLetBang _ _ _), .single (.letBangR (.letBangL ht))⟩
      | letBangL hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.letBang d _, star_congr1 (fun x => .letBang x _) hd1 ELLCommStep.letBangL,
            star_congr1 (fun x => .letBang x _) hd2 ELLCommStep.letBangL⟩
      | letBangR hc => exact ⟨_, .single (.letBangR hc), .single (.letBangL h1)⟩
  | letBangR h1 ih =>
      cases hac with
      | commLetBang _ _ _ =>
          exact ⟨_, .single (.commLetBang _ _ _),
            .single (.letBangR (.letBangR (commStep_renBang h1 (liftRen (· + 1)))))⟩
      | letBangL hc => exact ⟨_, .single (.letBangL hc), .single (.letBangR h1)⟩
      | letBangR hc =>
          obtain ⟨d, hd1, hd2⟩ := ih hc
          exact ⟨.letBang _ d, star_congr1 (.letBang _) hd1 ELLCommStep.letBangR,
            star_congr1 (.letBang _) hd2 ELLCommStep.letBangR⟩

/-- **Confluence of `ELLCommStep` (`ellCommStep_confluent`):**
Constructive Newman's Lemma via strong induction on `commPotAll a`. -/
theorem ellCommStep_confluent :
    ∀ {a b c : ELLTerm}, Star ELLCommStep a b → Star ELLCommStep a c →
      ∃ d, Star ELLCommStep b d ∧ Star ELLCommStep c d := by
  suffices h : ∀ (n : Nat) (a b c : ELLTerm), commPotAll a ≤ n →
      Star ELLCommStep a b → Star ELLCommStep a c →
      ∃ d, Star ELLCommStep b d ∧ Star ELLCommStep c d by
    intro a b c hab hac; exact h (commPotAll a) a b c (Nat.le_refl _) hab hac
  intro n
  induction n with
  | zero =>
      intro a b c hle hab hac
      cases hab with
      | refl => exact ⟨c, hac, .refl c⟩
      | head h1 _ => have := ellCommStep_decreases_commPotAll h1; omega
  | succ k ih =>
      intro a b c hle hab hac
      cases hab with
      | refl => exact ⟨c, hac, .refl c⟩
      | @head _ b1 _ ha1 h1b =>
          cases hac with
          | refl => exact ⟨b, .refl b, .head ha1 h1b⟩
          | @head _ b2 _ ha2 h2c =>
              have hk1 : commPotAll b1 ≤ k := by
                have := ellCommStep_decreases_commPotAll ha1; omega
              have hk2 : commPotAll b2 ≤ k := by
                have := ellCommStep_decreases_commPotAll ha2; omega
              obtain ⟨m, h1m, h2m⟩ := ellCommStep_locally_confluent ha1 ha2
              obtain ⟨d1, hbd1, hmd1⟩ := ih b1 b m hk1 h1b h1m
              obtain ⟨d2, hd1d2, hcd2⟩ := ih b2 d1 c hk2 (h2m.trans hmd1) h2c
              exact ⟨d2, hbd1.trans hd1d2, hcd2⟩

/-! ### Part 1c: Strong Commutation and Hindley–Rosen Confluence of `ELLStep` -/

/-- `ELLCommStep` is preserved under `substLin` on the target term. -/
theorem commStep_substLin_right {t t' : ELLTerm} (h : ELLCommStep t t') (ρ : Nat → ELLTerm) :
    ELLCommStep (substLin ρ t) (substLin ρ t') := by
  induction h generalizing ρ with
  | commApp e t u =>
      simp only [substLin]
      have hsb : substLin (shiftBangLinSubst ρ) (renBang (· + 1) u) =
          renBang (· + 1) (substLin ρ u) := (renBang_substLin ρ (· + 1) u).symm
      rw [hsb]
      exact .commApp (substLin ρ e) (substLin (shiftBangLinSubst ρ) t) (substLin ρ u)
  | commLetPair e t b =>
      simp only [substLin]
      have hl : liftLinSubst2 (shiftBangLinSubst ρ) = shiftBangLinSubst (liftLinSubst2 ρ) := by
        funext i
        cases i with
        | zero => rfl
        | succ k =>
            cases k with
            | zero => rfl
            | succ j => simp only [shiftBangLinSubst, liftLinSubst2, liftLinSubst, renLin_renBang]
      have hsb : substLin (shiftBangLinSubst (liftLinSubst2 ρ)) (renBang (· + 1) b) =
          renBang (· + 1) (substLin (liftLinSubst2 ρ) b) :=
        (renBang_substLin (liftLinSubst2 ρ) (· + 1) b).symm
      rw [hl, hsb]
      exact .commLetPair (substLin ρ e) (substLin (shiftBangLinSubst ρ) t)
        (substLin (liftLinSubst2 ρ) b)
  | commLetUnit e t b =>
      simp only [substLin]
      have hsb : substLin (shiftBangLinSubst ρ) (renBang (· + 1) b) =
          renBang (· + 1) (substLin ρ b) := (renBang_substLin ρ (· + 1) b).symm
      rw [hsb]
      exact .commLetUnit (substLin ρ e) (substLin (shiftBangLinSubst ρ) t) (substLin ρ b)
  | commTApp e t => exact .commTApp (substLin ρ e) (substLin (shiftBangLinSubst ρ) t)
  | commLetBang e t b =>
      simp only [substLin]
      have hl : shiftBangLinSubst (shiftBangLinSubst ρ) =
          (fun i => renBang (liftRen (· + 1)) (shiftBangLinSubst ρ i)) := by
        funext i; simp only [shiftBangLinSubst, renBang_renBang]; rfl
      rw [hl, ← renBang_substLin]
      exact .commLetBang (substLin ρ e) (substLin (shiftBangLinSubst ρ) t)
        (substLin (shiftBangLinSubst ρ) b)
  | lam _ ih => exact .lam (ih (liftLinSubst ρ))
  | appL _ ih => exact .appL (ih ρ)
  | appR _ ih => exact .appR (ih ρ)
  | pairL _ ih => exact .pairL (ih ρ)
  | pairR _ ih => exact .pairR (ih ρ)
  | letPairL _ ih => exact .letPairL (ih ρ)
  | letPairR _ ih => exact .letPairR (ih (liftLinSubst2 ρ))
  | letUnitL _ ih => exact .letUnitL (ih ρ)
  | letUnitR _ ih => exact .letUnitR (ih ρ)
  | tlam _ ih => exact .tlam (ih ρ)
  | tapp _ ih => exact .tapp (ih ρ)
  | boxBody hbody _ => exact .boxBody hbody
  | letBangL _ ih => exact .letBangL (ih ρ)
  | letBangR _ ih => exact .letBangR (ih (shiftBangLinSubst ρ))

private theorem star_comm_substLin_left :
    ∀ (t : ELLTerm) {ρ ρ' : Nat → ELLTerm},
      (∀ i, Star ELLCommStep (ρ i) (ρ' i)) →
      Star ELLCommStep (substLin ρ t) (substLin ρ' t)
  | .var i, _, _, hρ => hρ i
  | .unit, _, _, _ | .box _ _, _, _, _ => .refl _
  | .lam t, _, _, hρ =>
      star_congr1 .lam
        (star_comm_substLin_left t fun i => by
          cases i with | zero => exact .refl _ | succ k => exact star_comm_renLin (· + 1) (hρ k))
        ELLCommStep.lam
  | .app t u, _, _, hρ =>
      star_congr2 .app (star_comm_substLin_left t hρ) (star_comm_substLin_left u hρ)
        ELLCommStep.appL ELLCommStep.appR
  | .pair t u, _, _, hρ =>
      star_congr2 .pair (star_comm_substLin_left t hρ) (star_comm_substLin_left u hρ)
        ELLCommStep.pairL ELLCommStep.pairR
  | .letPair p t, _, _, hρ =>
      star_congr2 .letPair (star_comm_substLin_left p hρ)
        (star_comm_substLin_left t fun i => by
          cases i with
          | zero => exact .refl _
          | succ k =>
              cases k with
              | zero => exact .refl _
              | succ j => exact star_comm_renLin (· + 1) (star_comm_renLin (· + 1) (hρ j)))
        ELLCommStep.letPairL ELLCommStep.letPairR
  | .letUnit u t, _, _, hρ =>
      star_congr2 .letUnit (star_comm_substLin_left u hρ) (star_comm_substLin_left t hρ)
        ELLCommStep.letUnitL ELLCommStep.letUnitR
  | .tlam t, _, _, hρ => star_congr1 .tlam (star_comm_substLin_left t hρ) ELLCommStep.tlam
  | .tapp t, _, _, hρ => star_congr1 .tapp (star_comm_substLin_left t hρ) ELLCommStep.tapp
  | .letBang e t, _, _, hρ =>
      star_congr2 .letBang (star_comm_substLin_left e hρ)
        (star_comm_substLin_left t fun i => star_comm_renBang (· + 1) (hρ i))
        ELLCommStep.letBangL ELLCommStep.letBangR

/-- `ELLCommStep` is preserved under `substBangPar` on the target term. -/
theorem commStep_substBangPar_right {t t' : ELLTerm} (h : ELLCommStep t t')
    (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ELLCommStep (substBangPar θ t) (substBangPar θ t') := by
  induction h generalizing θ with
  | commApp e t u =>
      simp only [substBangPar, substBangPar_renBang]
      have hf : (fun k => liftBangSubst θ (k + 1)) = renBangSubstOut (· + 1) θ := by
        funext k; cases θ k <;> rfl
      rw [hf, ← renBang_substBangPar]
      exact .commApp (substBangPar θ e) (substBangPar (liftBangSubst θ) t) (substBangPar θ u)
  | commLetPair e t b =>
      simp only [substBangPar, substBangPar_renBang]
      have hf : (fun k => liftBangSubst θ (k + 1)) = renBangSubstOut (· + 1) θ := by
        funext k; cases θ k <;> rfl
      rw [hf, ← renBang_substBangPar]
      exact .commLetPair (substBangPar θ e) (substBangPar (liftBangSubst θ) t) (substBangPar θ b)
  | commLetUnit e t b =>
      simp only [substBangPar, substBangPar_renBang]
      have hf : (fun k => liftBangSubst θ (k + 1)) = renBangSubstOut (· + 1) θ := by
        funext k; cases θ k <;> rfl
      rw [hf, ← renBang_substBangPar]
      exact .commLetUnit (substBangPar θ e) (substBangPar (liftBangSubst θ) t) (substBangPar θ b)
  | commTApp e t => exact .commTApp (substBangPar θ e) (substBangPar (liftBangSubst θ) t)
  | commLetBang e t b =>
      simp only [substBangPar, substBangPar_renBang]
      have hf : (fun k => liftBangSubst (liftBangSubst θ) (liftRen (· + 1) k)) =
          renBangSubstOut (liftRen (· + 1)) (liftBangSubst θ) := by
        funext k
        cases k with
        | zero => rfl
        | succ j =>
            simp only [liftRen, liftBangSubst, renBangSubstOut]
            cases θ j with
            | inl _ => rfl
            | inr p =>
                rcases p with ⟨xs, body⟩
                simp only [List.map_map]; rfl
      rw [hf, ← renBang_substBangPar]
      exact .commLetBang (substBangPar θ e) (substBangPar (liftBangSubst θ) t)
        (substBangPar (liftBangSubst θ) b)
  | lam _ ih => exact .lam (ih θ)
  | appL _ ih => exact .appL (ih θ)
  | appR _ ih => exact .appR (ih θ)
  | pairL _ ih => exact .pairL (ih θ)
  | pairR _ ih => exact .pairR (ih θ)
  | letPairL _ ih => exact .letPairL (ih θ)
  | letPairR _ ih => exact .letPairR (ih θ)
  | letUnitL _ ih => exact .letUnitL (ih θ)
  | letUnitR _ ih => exact .letUnitR (ih θ)
  | tlam _ ih => exact .tlam (ih θ)
  | tapp _ ih => exact .tapp (ih θ)
  | boxBody hbody _ => exact .boxBody (commStep_substLin_right hbody _)
  | letBangL _ ih => exact .letBangL (ih θ)
  | letBangR _ ih => exact .letBangR (ih (liftBangSubst θ))

private def BangSubstStarComm (θ θ' : Nat → Sum Nat (List Nat × ELLTerm)) : Prop :=
  ∀ k, match θ k, θ' k with
    | .inl y, .inl y' => y = y'
    | .inr (xs, b), .inr (xs', b') => xs = xs' ∧ Star ELLCommStep b b'
    | _, _ => False

private theorem BangSubstStarComm.lift {θ θ' : Nat → Sum Nat (List Nat × ELLTerm)}
    (h : BangSubstStarComm θ θ') : BangSubstStarComm (liftBangSubst θ) (liftBangSubst θ') := by
  intro k
  cases k with
  | zero => exact rfl
  | succ j =>
      have hj := h j
      simp only [liftBangSubst]
      cases h1 : θ j with
      | inl _ =>
          cases h2 : θ' j with
          | inl _ => rw [h1, h2] at hj; exact congrArg (· + 1) hj
          | inr _ => rw [h1, h2] at hj; exact False.elim hj
      | inr _ =>
          cases h2 : θ' j with
          | inl _ => rw [h1, h2] at hj; exact False.elim hj
          | inr _ => rw [h1, h2] at hj; exact ⟨congrArg (List.map (· + 1)) hj.1, hj.2⟩

private theorem expandBangListAux_starComm {θ θ' : Nat → Sum Nat (List Nat × ELLTerm)}
    (hθ : BangSubstStarComm θ θ') :
    ∀ (off : Nat) (ys : List Nat),
      let r := expandBangListAux θ off ys
      let r' := expandBangListAux θ' off ys
      r.1 = r'.1 ∧
      ∀ i, Star ELLCommStep (listToLinSubst r.2.1 i) (listToLinSubst r'.2.1 i)
  | _, [] => ⟨rfl, fun _ => .refl _⟩
  | off, y :: ys => by
      simp only [expandBangListAux]
      have hy := hθ y
      cases h1 : θ y with
      | inl y1 =>
          cases h2 : θ' y with
          | inl y2 =>
              rw [h1, h2] at hy; subst hy; dsimp only
              have ih := expandBangListAux_starComm hθ (off + 1) ys
              refine ⟨congrArg (y1 :: ·) ih.1, fun i => ?_⟩
              cases i with
              | zero => exact .refl _
              | succ k =>
                  have hk := ih.2 k
                  simp only [listToLinSubst, List.getElem?_cons_succ]
                  have hlen : (expandBangListAux θ (off + 1) ys).2.1.length =
                      (expandBangListAux θ' (off + 1) ys).2.1.length := by
                    rw [(expandBangListAux_lengths θ _ _).1, (expandBangListAux_lengths θ' _ _).1]
                  cases hg1 : (expandBangListAux θ (off + 1) ys).2.1[k]? with
                  | none =>
                      have hge := List.getElem?_eq_none_iff.mp hg1
                      rw [hlen] at hge; rw [List.getElem?_eq_none hge]; exact .refl _
                  | some t1 =>
                      cases hg2 : (expandBangListAux θ' (off + 1) ys).2.1[k]? with
                      | none =>
                          have hge := List.getElem?_eq_none_iff.mp hg2
                          rw [← hlen] at hge; rw [List.getElem?_eq_none hge] at hg1; cases hg1
                      | some t2 =>
                          simp only [listToLinSubst, hg1, hg2, Option.getD_some] at hk ⊢; exact hk
          | inr _ => rw [h1, h2] at hy; exact False.elim hy
      | inr p1 =>
          cases h2 : θ' y with
          | inl _ => rw [h1, h2] at hy; exact False.elim hy
          | inr p2 =>
              rcases p1 with ⟨xs1, b1⟩; rcases p2 with ⟨xs2, b2⟩
              rw [h1, h2] at hy; obtain ⟨hxs, hb⟩ := hy; subst hxs; dsimp only
              have ih := expandBangListAux_starComm hθ (off + xs1.length) ys
              refine ⟨congrArg (xs1 ++ ·) ih.1, fun i => ?_⟩
              cases i with
              | zero => exact star_comm_renLin (· + off) hb
              | succ k =>
                  have hk := ih.2 k
                  simp only [listToLinSubst, List.getElem?_cons_succ]
                  have hlen : (expandBangListAux θ (off + xs1.length) ys).2.1.length =
                      (expandBangListAux θ' (off + xs1.length) ys).2.1.length := by
                    rw [(expandBangListAux_lengths θ _ _).1, (expandBangListAux_lengths θ' _ _).1]
                  cases hg1 : (expandBangListAux θ (off + xs1.length) ys).2.1[k]? with
                  | none =>
                      have hge := List.getElem?_eq_none_iff.mp hg1
                      rw [hlen] at hge; rw [List.getElem?_eq_none hge]; exact .refl _
                  | some t1 =>
                      cases hg2 : (expandBangListAux θ' (off + xs1.length) ys).2.1[k]? with
                      | none =>
                          have hge := List.getElem?_eq_none_iff.mp hg2
                          rw [← hlen] at hge; rw [List.getElem?_eq_none hge] at hg1; cases hg1
                      | some t2 =>
                          simp only [listToLinSubst, hg1, hg2, Option.getD_some] at hk ⊢; exact hk

private theorem star_comm_substBangPar_left :
    ∀ (t : ELLTerm) {θ θ' : Nat → Sum Nat (List Nat × ELLTerm)},
      BangSubstStarComm θ θ' → Star ELLCommStep (substBangPar θ t) (substBangPar θ' t)
  | .var _, _, _, _ | .unit, _, _, _ => .refl _
  | .lam t, _, _, hθ => star_congr1 .lam (star_comm_substBangPar_left t hθ) ELLCommStep.lam
  | .app t u, _, _, hθ =>
      star_congr2 .app (star_comm_substBangPar_left t hθ) (star_comm_substBangPar_left u hθ)
        ELLCommStep.appL ELLCommStep.appR
  | .pair t u, _, _, hθ =>
      star_congr2 .pair (star_comm_substBangPar_left t hθ) (star_comm_substBangPar_left u hθ)
        ELLCommStep.pairL ELLCommStep.pairR
  | .letPair p t, _, _, hθ =>
      star_congr2 .letPair (star_comm_substBangPar_left p hθ) (star_comm_substBangPar_left t hθ)
        ELLCommStep.letPairL ELLCommStep.letPairR
  | .letUnit u t, _, _, hθ =>
      star_congr2 .letUnit (star_comm_substBangPar_left u hθ) (star_comm_substBangPar_left t hθ)
        ELLCommStep.letUnitL ELLCommStep.letUnitR
  | .tlam t, _, _, hθ => star_congr1 .tlam (star_comm_substBangPar_left t hθ) ELLCommStep.tlam
  | .tapp t, _, _, hθ => star_congr1 .tapp (star_comm_substBangPar_left t hθ) ELLCommStep.tapp
  | .box ys body, _, _, hθ => by
      simp only [substBangPar]
      have hexp := expandBangListAux_starComm hθ 0 ys
      rw [hexp.1]
      exact star_congr1 (.box _) (star_comm_substLin_left body hexp.2) ELLCommStep.boxBody
  | .letBang e t, _, _, hθ =>
      star_congr2 .letBang (star_comm_substBangPar_left e hθ)
        (star_comm_substBangPar_left t hθ.lift) ELLCommStep.letBangL ELLCommStep.letBangR

private theorem substBang0_lift_renBang_lift (xs : List Nat) (body b : ELLTerm)
    (hb : BoxScoped b) :
    substBangPar (liftBangSubst (substBang0Env xs body)) (renBang (liftRen (· + 1)) b) = b := by
  rw [substBangPar_renBang]
  have hf : (fun k => liftBangSubst (substBang0Env xs body) (liftRen (· + 1) k)) = Sum.inl := by
    funext k; cases k <;> rfl
  rw [hf]
  exact substBangPar_inl hb

private theorem starComm_lam_inv {x d : ELLTerm} (h : Star ELLCommStep (.lam x) d) :
    ∃ y, d = .lam y ∧ Star ELLCommStep x y := by
  generalize hx : ELLTerm.lam x = lx at h
  induction h generalizing x with
  | refl => exact ⟨x, hx.symm, .refl x⟩
  | head hs _ ih =>
      subst hx
      cases hs with
      | lam hs' =>
          obtain ⟨y, hy, hrest⟩ := ih rfl
          exact ⟨y, hy, .head hs' hrest⟩

private theorem starComm_pair_inv {u v d : ELLTerm} (h : Star ELLCommStep (.pair u v) d) :
    ∃ u' v', d = .pair u' v' ∧ Star ELLCommStep u u' ∧ Star ELLCommStep v v' := by
  generalize hp : ELLTerm.pair u v = p at h
  induction h generalizing u v with
  | refl => exact ⟨u, v, hp.symm, .refl u, .refl v⟩
  | head hs _ ih =>
      subst hp
      cases hs with
      | pairL hL =>
          obtain ⟨u', v', hd, hu', hv'⟩ := ih rfl
          exact ⟨u', v', hd, .head hL hu', hv'⟩
      | pairR hR =>
          obtain ⟨u', v', hd, hu', hv'⟩ := ih rfl
          exact ⟨u', v', hd, hu', .head hR hv'⟩

private theorem starComm_tlam_inv {x d : ELLTerm} (h : Star ELLCommStep (.tlam x) d) :
    ∃ y, d = .tlam y ∧ Star ELLCommStep x y := by
  generalize hx : ELLTerm.tlam x = lx at h
  induction h generalizing x with
  | refl => exact ⟨x, hx.symm, .refl x⟩
  | head hs _ ih =>
      subst hx
      cases hs with
      | tlam hs' =>
          obtain ⟨y, hy, hrest⟩ := ih rfl
          exact ⟨y, hy, .head hs' hrest⟩

private theorem starComm_box_inv {xs : List Nat} {x d : ELLTerm}
    (h : Star ELLCommStep (.box xs x) d) :
    ∃ y, d = .box xs y ∧ Star ELLCommStep x y := by
  generalize hx : ELLTerm.box xs x = bx at h
  induction h generalizing x with
  | refl => exact ⟨x, hx.symm, .refl x⟩
  | head hs _ ih =>
      subst hx
      cases hs with
      | boxBody hs' =>
          obtain ⟨y, hy, hrest⟩ := ih rfl
          exact ⟨y, hy, .head hs' hrest⟩

/-- **Strong Commutation (`parBeta_comm_swap`):**
Every `ELLCommStep a b` and `ELLParBeta a c` on a `BoxScoped` term `a` close into a common term
`d` with a single `ELLParBeta b d` and zero-or-more `Star ELLCommStep c d`. -/
theorem parBeta_comm_swap {a b c : ELLTerm} (hs : BoxScoped a)
    (hcomm : ELLCommStep a b) (hpar : ELLParBeta a c) :
    ∃ d, ELLParBeta b d ∧ Star ELLCommStep c d := by
  induction hcomm generalizing c with
  | commApp e t u =>
      cases hpar with
      | app hlb hu =>
          cases hlb with
          | letBang he ht =>
              exact ⟨.letBang _ (.app _ (renBang (· + 1) _)),
                .letBang he (.app ht (parBeta_renBang hu (· + 1))), .single (.commApp _ _ _)⟩
          | betaBang xs hbody ht =>
              refine ⟨.app (substBang0 xs _ _) _, ?_, .refl _⟩
              have hstep := ELLParBeta.betaBang xs hbody (.app ht (parBeta_renBang hu (· + 1)))
              rw [substBang0, substBangPar, ← substBang0, ← substBang0,
                substBang0_renBang_shift xs _ (hu.preserves_boxScoped hs.2)] at hstep
              exact hstep
  | commLetPair e t b0 =>
      cases hpar with
      | letPair hlb hb =>
          cases hlb with
          | letBang he ht =>
              exact ⟨.letBang _ (.letPair _ (renBang (· + 1) _)),
                .letBang he (.letPair ht (parBeta_renBang hb (· + 1))),
                .single (.commLetPair _ _ _)⟩
          | betaBang xs hbody ht =>
              refine ⟨.letPair (substBang0 xs _ _) _, ?_, .refl _⟩
              have hstep := ELLParBeta.betaBang xs hbody (.letPair ht (parBeta_renBang hb (· + 1)))
              rw [substBang0, substBangPar, ← substBang0, ← substBang0,
                substBang0_renBang_shift xs _ (hb.preserves_boxScoped hs.2)] at hstep
              exact hstep
  | commLetUnit e t b0 =>
      cases hpar with
      | letUnit hlb hb =>
          cases hlb with
          | letBang he ht =>
              exact ⟨.letBang _ (.letUnit _ (renBang (· + 1) _)),
                .letBang he (.letUnit ht (parBeta_renBang hb (· + 1))),
                .single (.commLetUnit _ _ _)⟩
          | betaBang xs hbody ht =>
              refine ⟨.letUnit (substBang0 xs _ _) _, ?_, .refl _⟩
              have hstep := ELLParBeta.betaBang xs hbody (.letUnit ht (parBeta_renBang hb (· + 1)))
              rw [substBang0, substBangPar, ← substBang0, ← substBang0,
                substBang0_renBang_shift xs _ (hb.preserves_boxScoped hs.2)] at hstep
              exact hstep
  | commTApp e t =>
      cases hpar with
      | tapp hlb =>
          cases hlb with
          | letBang he ht =>
              exact ⟨.letBang _ (.tapp _), .letBang he (.tapp ht), .single (.commTApp _ _)⟩
          | betaBang xs hbody ht =>
              exact ⟨.tapp (substBang0 xs _ _), .betaBang xs hbody (.tapp ht), .refl _⟩
  | commLetBang e t b0 =>
      cases hpar with
      | letBang hlb hb =>
          cases hlb with
          | letBang he ht =>
              exact ⟨.letBang _ (.letBang _ (renBang (liftRen (· + 1)) _)),
                .letBang he (.letBang ht (parBeta_renBang hb (liftRen (· + 1)))),
                .single (.commLetBang _ _ _)⟩
          | betaBang xs hbody ht =>
              refine ⟨.letBang (substBang0 xs _ _) _, ?_, .refl _⟩
              have hstep := ELLParBeta.betaBang xs hbody
                (.letBang ht (parBeta_renBang hb (liftRen (· + 1))))
              simpa only [substBang0, substBangPar,
                substBang0_lift_renBang_lift xs _ _ (hb.preserves_boxScoped hs.2)] using hstep
  | lam _ ih =>
      cases hpar with
      | lam hp =>
          obtain ⟨d, h1, h2⟩ := ih hs hp
          exact ⟨.lam d, .lam h1, star_congr1 .lam h2 ELLCommStep.lam⟩
  | appL hc ih =>
      cases hpar with
      | app h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.1 h1
          exact ⟨.app d _, .app hd1 h2, star_congr1 (fun x => .app x _) hd2 ELLCommStep.appL⟩
      | betaLam h1 h2 =>
          cases hc with
          | lam hc1 =>
              obtain ⟨d1, hd1, hd2⟩ := ih hs.1 (.lam h1)
              obtain ⟨y, rfl, hcy⟩ := starComm_lam_inv hd2
              cases hd1 with
              | lam hp1 =>
                  exact ⟨substLin0 _ y, .betaLam hp1 h2,
                    star_congr1 (substLin (substLin0Env _)) hcy
                      (fun h => commStep_substLin_right h _)⟩
  | appR _ ih =>
      cases hpar with
      | app h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 h2
          exact ⟨.app _ d, .app h1 hd1, star_congr1 (.app _) hd2 ELLCommStep.appR⟩
      | betaLam h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 h2
          refine ⟨substLin0 d _, .betaLam h1 hd1, star_comm_substLin_left _ fun i => ?_⟩
          cases i with | zero => exact hd2 | succ _ => exact .refl _
  | pairL _ ih =>
      cases hpar with
      | pair h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.1 h1
          exact ⟨.pair d _, .pair hd1 h2, star_congr1 (fun x => .pair x _) hd2 ELLCommStep.pairL⟩
  | pairR _ ih =>
      cases hpar with
      | pair h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 h2
          exact ⟨.pair _ d, .pair h1 hd1, star_congr1 (.pair _) hd2 ELLCommStep.pairR⟩
  | letPairL hc ih =>
      cases hpar with
      | letPair h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.1 h1
          exact ⟨.letPair d _, .letPair hd1 h2,
            star_congr1 (fun x => .letPair x _) hd2 ELLCommStep.letPairL⟩
      | betaPair hu hv ht =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.1 (.pair hu hv)
          obtain ⟨u2, v2, rfl, hcu, hcv⟩ := starComm_pair_inv hd2
          cases hc with
          | pairL _ =>
              cases hd1 with
              | pair hu' hv' =>
                  refine ⟨substLin01 u2 v2 _, .betaPair hu' hv' ht,
                    star_comm_substLin_left _ fun i => ?_⟩
                  cases i with
                  | zero => exact hcu
                  | succ k => cases k with | zero => exact hcv | succ _ => exact .refl _
          | pairR _ =>
              cases hd1 with
              | pair hu' hv' =>
                  refine ⟨substLin01 u2 v2 _, .betaPair hu' hv' ht,
                    star_comm_substLin_left _ fun i => ?_⟩
                  cases i with
                  | zero => exact hcu
                  | succ k => cases k with | zero => exact hcv | succ _ => exact .refl _
  | letPairR _ ih =>
      cases hpar with
      | letPair h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 h2
          exact ⟨.letPair _ d, .letPair h1 hd1, star_congr1 (.letPair _) hd2 ELLCommStep.letPairR⟩
      | betaPair hu hv ht =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 ht
          exact ⟨substLin01 _ _ d, .betaPair hu hv hd1,
            star_congr1 (substLin (substLin01Env _ _)) hd2 (fun h => commStep_substLin_right h _)⟩
  | letUnitL hc ih =>
      cases hpar with
      | letUnit h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.1 h1
          exact ⟨.letUnit d _, .letUnit hd1 h2,
            star_congr1 (fun x => .letUnit x _) hd2 ELLCommStep.letUnitL⟩
      | betaUnit _ => cases hc
  | letUnitR _ ih =>
      cases hpar with
      | letUnit h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 h2
          exact ⟨.letUnit _ d, .letUnit h1 hd1, star_congr1 (.letUnit _) hd2 ELLCommStep.letUnitR⟩
      | betaUnit ht =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 ht
          exact ⟨d, .betaUnit hd1, hd2⟩
  | tlam _ ih =>
      cases hpar with
      | tlam hp =>
          obtain ⟨d, hd1, hd2⟩ := ih hs hp
          exact ⟨.tlam d, .tlam hd1, star_congr1 .tlam hd2 ELLCommStep.tlam⟩
  | tapp hc ih =>
      cases hpar with
      | tapp hp =>
          obtain ⟨d, hd1, hd2⟩ := ih hs hp
          exact ⟨.tapp d, .tapp hd1, star_congr1 .tapp hd2 ELLCommStep.tapp⟩
      | betaForall ht =>
          cases hc with
          | tlam _ =>
              obtain ⟨d, hd1, hd2⟩ := ih hs (.tlam ht)
              obtain ⟨y, rfl, hcy⟩ := starComm_tlam_inv hd2
              cases hd1 with
              | tlam ht' => exact ⟨y, .betaForall ht', hcy⟩
  | @boxBody xs _ _ _ ih =>
      cases hpar with
      | box _ hbody =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 hbody
          exact ⟨.box xs d, .box xs hd1, star_congr1 (.box xs) hd2 ELLCommStep.boxBody⟩
  | letBangL hc ih =>
      cases hpar with
      | letBang h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.1 h1
          exact ⟨.letBang d _, .letBang hd1 h2,
            star_congr1 (fun x => .letBang x _) hd2 ELLCommStep.letBangL⟩
      | betaBang xs hbody ht =>
          cases hc with
          | boxBody _ =>
              obtain ⟨d, hd1, hd2⟩ := ih hs.1 (.box xs hbody)
              obtain ⟨y, rfl, hcb⟩ := starComm_box_inv hd2
              cases hd1 with
              | box _ hbody' =>
                  refine ⟨substBang0 xs y _, .betaBang xs hbody' ht,
                    star_comm_substBangPar_left _ fun k => ?_⟩
                  cases k with | zero => exact ⟨rfl, hcb⟩ | succ _ => exact rfl
  | letBangR _ ih =>
      cases hpar with
      | letBang h1 h2 =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 h2
          exact ⟨.letBang _ d, .letBang h1 hd1, star_congr1 (.letBang _) hd2 ELLCommStep.letBangR⟩
      | betaBang xs hbody ht =>
          obtain ⟨d, hd1, hd2⟩ := ih hs.2 ht
          exact ⟨substBang0 xs _ d, .betaBang xs hbody hd1,
            star_congr1 (substBangPar (substBang0Env xs _)) hd2
              (fun h => commStep_substBangPar_right h _)⟩

private theorem starComm_parBeta_swap {a b c : ELLTerm} (hs : BoxScoped a)
    (hcomm : Star ELLCommStep a b) (hpar : ELLParBeta a c) :
    ∃ d, ELLParBeta b d ∧ Star ELLCommStep c d := by
  induction hcomm generalizing c with
  | refl => exact ⟨c, hpar, .refl c⟩
  | head h1 _ ih =>
      obtain ⟨d1, hp1, hc1⟩ := parBeta_comm_swap hs h1 hpar
      obtain ⟨d, hp2, hc2⟩ := ih (h1.preserves_boxScoped hs) hp1
      exact ⟨d, hp2, hc1.trans hc2⟩

private theorem starComm_starParBeta_swap {a b c : ELLTerm} (hs : BoxScoped a)
    (hcomm : Star ELLCommStep a b) (hpar : Star ELLParBeta a c) :
    ∃ d, Star ELLParBeta b d ∧ Star ELLCommStep c d := by
  induction hpar generalizing b with
  | refl => exact ⟨b, .refl b, hcomm⟩
  | head h1 _ ih =>
      obtain ⟨d1, hp1, hc1⟩ := starComm_parBeta_swap hs hcomm h1
      obtain ⟨d, hp2, hc2⟩ := ih (h1.preserves_boxScoped hs) hc1
      exact ⟨d, .head hp1 hp2, hc2⟩

/-- `ELLStep` preserves `BoxScoped`. -/
theorem ELLStep.preserves_boxScoped {t t' : ELLTerm} (h : ELLStep t t') (hs : BoxScoped t) :
    BoxScoped t' := by
  cases h with
  | beta hb => exact (ELLParBeta.of_betaStep hb).preserves_boxScoped hs
  | comm hc => exact hc.preserves_boxScoped hs

private theorem ctxSplit_length_eq {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) :
    Γ.length = Γ₁.length ∧ Γ.length = Γ₂.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | none _ ih | left _ ih | right _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-- Every well-typed `ELL2` term is `BoxScoped`. -/
theorem hasType_boxScoped {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (ht : HasType Δ Γ t A) : BoxScoped t := by
  have lin : ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy},
      HasType Δ Γ t A → LinScoped Γ.length t ∧ BoxScoped t := by
    intro Δ Γ t A h
    induction h with
    | @var _ Γ' i _ hi =>
        refine ⟨?_, trivial⟩
        rcases Nat.lt_or_ge i Γ'.length with hlt | hge
        · exact hlt
        · rw [List.getElem?_eq_none hge] at hi; cases hi
    | lam _ ih => exact ih
    | app hs _ _ ih1 ih2 =>
        have hlen := ctxSplit_length_eq hs
        rw [← hlen.1] at ih1; rw [← hlen.2] at ih2
        exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
    | pair hs _ _ ih1 ih2 =>
        have hlen := ctxSplit_length_eq hs
        rw [← hlen.1] at ih1; rw [← hlen.2] at ih2
        exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
    | letPair hs _ _ ih1 ih2 =>
        have hlen := ctxSplit_length_eq hs
        rw [← hlen.1] at ih1; simp only [List.length_cons] at ih2; rw [← hlen.2] at ih2
        exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
    | unit => exact ⟨trivial, trivial⟩
    | letUnit hs _ _ ih1 ih2 =>
        have hlen := ctxSplit_length_eq hs
        rw [← hlen.1] at ih1; rw [← hlen.2] at ih2
        exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
    | tlam _ ih => rw [List.length_map] at ih; exact ih
    | tapp _ ih => exact ih
    | box hfa _ ih =>
        rw [List.length_map, ← hfa.length_eq] at ih
        exact ⟨trivial, ih⟩
    | letBang hs _ _ ih1 ih2 =>
        have hlen := ctxSplit_length_eq hs
        rw [← hlen.1] at ih1; rw [← hlen.2] at ih2
        exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
  exact (lin ht).2

private theorem starParBeta_boxScoped {a b : ELLTerm} (h : Star ELLParBeta a b) (hs : BoxScoped a) :
    BoxScoped b := by
  induction h with
  | refl => exact hs
  | head h1 _ ih => exact ih (h1.preserves_boxScoped hs)

private theorem starComm_boxScoped {a b : ELLTerm} (h : Star ELLCommStep a b) (hs : BoxScoped a) :
    BoxScoped b := by
  induction h with
  | refl => exact hs
  | head h1 _ ih => exact ih (h1.preserves_boxScoped hs)

private inductive ParOrComm : ELLTerm → ELLTerm → Prop where
  | par {a b : ELLTerm} : Star ELLParBeta a b → ParOrComm a b
  | comm {a b : ELLTerm} : Star ELLCommStep a b → ParOrComm a b

private theorem parOrComm_boxScoped {a b : ELLTerm} (h : ParOrComm a b) (hs : BoxScoped a) :
    BoxScoped b := by
  cases h with
  | par hp => exact starParBeta_boxScoped hp hs
  | comm hc => exact starComm_boxScoped hc hs

private theorem parOrComm_diamond {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : ParOrComm a b) (hac : ParOrComm a c) :
    ∃ d, ParOrComm b d ∧ ParOrComm c d := by
  cases hab with
  | par hp1 =>
      cases hac with
      | par hp2 =>
          obtain ⟨d, h1, h2⟩ := star_parBeta_confluent hs hp1 hp2
          exact ⟨d, .par h1, .par h2⟩
      | comm hc2 =>
          obtain ⟨d, h1, h2⟩ := starComm_starParBeta_swap hs hc2 hp1
          exact ⟨d, .comm h2, .par h1⟩
  | comm hc1 =>
      cases hac with
      | par hp2 =>
          obtain ⟨d, h1, h2⟩ := starComm_starParBeta_swap hs hc1 hp2
          exact ⟨d, .par h1, .comm h2⟩
      | comm hc2 =>
          obtain ⟨d, h1, h2⟩ := ellCommStep_confluent hc1 hc2
          exact ⟨d, .comm h1, .comm h2⟩

private theorem star_parOrComm_strip {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : Star ParOrComm a b) (hac : ParOrComm a c) :
    ∃ d, ParOrComm b d ∧ Star ParOrComm c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl c⟩
  | head h1 _ ih =>
      obtain ⟨d1, hbd1, hcd1⟩ := parOrComm_diamond hs h1 hac
      obtain ⟨d, hbd, hd1d⟩ := ih (parOrComm_boxScoped h1 hs) hbd1
      exact ⟨d, hbd, .head hcd1 hd1d⟩

private theorem star_parOrComm_confluent {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : Star ParOrComm a b) (hac : Star ParOrComm a c) :
    ∃ d, Star ParOrComm b d ∧ Star ParOrComm c d := by
  induction hac generalizing b with
  | refl => exact ⟨b, .refl b, hab⟩
  | head h1 _ ih =>
      obtain ⟨d1, hbd1, hcd1⟩ := star_parOrComm_strip hs hab h1
      obtain ⟨d, hd1d, hcd⟩ := ih (parOrComm_boxScoped h1 hs) hcd1
      exact ⟨d, .head hbd1 hd1d, hcd⟩

/-- **Church–Rosser Confluence on `BoxScoped` Terms (`ellStep_confluent_scoped`):**
For any `BoxScoped` term `a`, if `ELLSteps a b` and `ELLSteps a c`, then there exists `d` with
`ELLSteps b d` and `ELLSteps c d` (Hindley–Rosen over `ELLBetaStep` and `ELLCommStep`). -/
theorem ellStep_confluent_scoped {a b c : ELLTerm} (hs : BoxScoped a)
    (hab : ELLSteps a b) (hac : ELLSteps a c) :
    ∃ d, ELLSteps b d ∧ ELLSteps c d := by
  have liftPC : ∀ {x y}, ELLSteps x y → Star ParOrComm x y :=
    Star.mono fun h => by
      cases h with
      | beta hb => exact .par (.single (ELLParBeta.of_betaStep hb))
      | comm hc => exact .comm (.single hc)
  have toStepsP : ∀ {x y}, Star ELLParBeta x y → ELLSteps x y := by
    intro x y h; induction h with
    | refl => exact .refl _
    | head h1 _ ih => exact (h1.to_betaSteps.mono ELLStep.beta).trans ih
  have toStepsPC : ∀ {x y}, Star ParOrComm x y → ELLSteps x y := by
    intro x y h; induction h with
    | refl => exact .refl _
    | head h1 _ ih =>
        cases h1 with
        | par hp => exact (toStepsP hp).trans ih
        | comm hc => exact (hc.mono ELLStep.comm).trans ih
  obtain ⟨d, hbd, hcd⟩ := star_parOrComm_confluent hs (liftPC hab) (liftPC hac)
  exact ⟨d, toStepsPC hbd, toStepsPC hcd⟩

/-- **Church–Rosser Confluence (`ellStep_confluent`):**
Every well-typed `ELL2` term enjoys Church–Rosser confluence under full `ELLStep` reduction. -/
theorem ellStep_confluent {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy}
    {a b c : ELLTerm} (ht : HasType Δ Γ a A) (hab : ELLSteps a b) (hac : ELLSteps a c) :
    ∃ d, ELLSteps b d ∧ ELLSteps c d :=
  ellStep_confluent_scoped (hasType_boxScoped ht) hab hac

/-- **Unique Normal Forms (`ellStep_unique_nf`):**
If a well-typed `ELL2` term `a` reduces to two normal forms `b` and `c`, then `b = c`. -/
theorem ellStep_unique_nf {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy}
    {a b c : ELLTerm} (ht : HasType Δ Γ a A)
    (hab : ELLSteps a b) (hac : ELLSteps a c) (hnb : IsNormal b) (hnc : IsNormal c) :
    b = c := by
  obtain ⟨d, hbd, hcd⟩ := ellStep_confluent ht hab hac
  cases hbd with
  | refl =>
      cases hcd with
      | refl => rfl
      | head h1 _ => exact absurd h1 (hnc _)
  | head h1 _ => exact absurd h1 (hnb _)

end PNP.ElementaryLinearLogic
