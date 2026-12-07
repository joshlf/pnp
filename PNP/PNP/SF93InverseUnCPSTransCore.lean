/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SF93LambdaCAndCPSCore

set_option autoImplicit false

/-!
# Sabry–Felleisen (1993) Direct-Style Inverse `unCPS`, CPS `β_η`-Theory, and Core Correspondence

This module constructs the direct-style inverse translation (`unCPS`, `unCPSVal`, `unCPSCont`)
and the exact stratified CPS `β_η` equational theory (`CPSEq`, `CPSValEq`, `CPSContEq`) from
Amr Sabry and Matthias Felleisen, *"Reasoning about programs in continuation-passing style"*,
*LISP and Symbolic Computation* **6**(3–4):289–360 (November 1993), `doi:10.1007/bf01019462`,
and proves all four core lemmas of the Sabry–Felleisen Equational Correspondence Theorem:

1. **Soundness of `cpsTerm` (`sf93_cps_sound`):**
   `LambdaCEq M N → CPSEq (cpsTerm M) (cpsTerm N)`.
2. **Soundness of `unCPS` (`sf93_uncps_sound`):**
   `CPSEq P Q → LambdaCEq (unCPS P) (unCPS Q)`.
3. **Source Round-Trip Identity (`sf93_uncps_cps_eq`):**
   `LambdaCEq (unCPS (cpsTerm M)) M` for every source term `M`.
4. **Target Round-Trip Identity (`sf93_cps_uncps_eq`):**
   `CPSEq (cpsTerm (unCPS P)) P` for every well-formed stratified CPS term `P`.

## Design Notes

- In the stratified CPS grammar (`CPSVal`, `CPSCont`, `CPSTerm`), the ambient continuation
  variable `.halt` is bound by each CPS function `.lam` and shared by continuation abstractions
  `.cont`. Continuation substitution `substKT K P` therefore commutes with `unCPS` up to
  `LambdaCEq` via `β_flat` (`unCPS_substKT_eq`), while value substitution commutes on the nose.
- Because `cpsTerm` is administrative-free (dispatching on syntactic valuehood in applications),
  soundness of application congruence and `β_lift` / `β_flat` uses the uniform continuation
  expansion lemma (`cpsContTerm_app_uniform`) and the `let`-CPS lemma (`cpsContTerm_let`),
  each discharging administrative mismatches via CPS `β_k` and `β_v`.
-/

namespace PNP.SF93InverseUnCPSTransCore

open PNP.SF93LambdaCAndCPSCore

/-! ## Section 1: Sabry–Felleisen Direct-Style Inverse Translation (`unCPS`) -/

mutual
  /-- Direct-style inverse translation on CPS values (`unCPSVal : CPSVal → SrcTerm`).
  Always produces a syntactic source value (`IsVal`). -/
  def unCPSVal : CPSVal → SrcTerm
    | .var n => .var n
    | .lam P => .lam (unCPS P)

  /-- Direct-style inverse translation on CPS continuations, plugging a direct-style source
  term into the continuation context (`unCPSCont .halt M = M`,
  `unCPSCont (.cont P) M = (λx. unCPS P) M`). -/
  def unCPSCont : CPSCont → SrcTerm → SrcTerm
    | .halt, M => M
    | .cont P, M => .app (.lam (unCPS P)) M

  /-- Direct-style inverse translation on CPS terms (`unCPS : CPSTerm → SrcTerm`). -/
  def unCPS : CPSTerm → SrcTerm
    | .ret K V => unCPSCont K (unCPSVal V)
    | .app V₁ V₂ K => unCPSCont K (.app (unCPSVal V₁) (unCPSVal V₂))
end

/-- `unCPSVal V` is always a syntactic CBV value. -/
theorem isVal_unCPSVal (V : CPSVal) : IsVal (unCPSVal V) := by
  cases V with
  | var n => exact .var n
  | lam P => exact .lam (unCPS P)

/-- `unCPSCont K` respects `LambdaCEq` in its plugged source-term argument. -/
theorem unCPSCont_cong_arg (K : CPSCont) {M N : SrcTerm} (h : LambdaCEq M N) :
    LambdaCEq (unCPSCont K M) (unCPSCont K N) := by
  cases K with
  | halt => exact h
  | cont P => exact .app_cong (.refl _) h

mutual
  /-- Renaming commutes with `unCPSVal`. -/
  theorem unCPSVal_renV (ρ : Nat → Nat) :
      ∀ V : CPSVal, unCPSVal (renV ρ V) = ren ρ (unCPSVal V)
    | .var _ => rfl
    | .lam P => congrArg SrcTerm.lam (unCPS_renT (liftRen ρ) P)

  /-- Renaming commutes with `unCPSCont`. -/
  theorem unCPSCont_renK (ρ : Nat → Nat) (M : SrcTerm) :
      ∀ K : CPSCont, unCPSCont (renK ρ K) (ren ρ M) = ren ρ (unCPSCont K M)
    | .halt => rfl
    | .cont P => by
      simp only [renK, unCPSCont, ren, unCPS_renT]

  /-- Renaming commutes with `unCPS`. -/
  theorem unCPS_renT (ρ : Nat → Nat) :
      ∀ P : CPSTerm, unCPS (renT ρ P) = ren ρ (unCPS P)
    | .ret K V => by
      simp only [renT, unCPS, unCPSVal_renV, unCPSCont_renK]
    | .app V₁ V₂ K => by
      simp only [renT, unCPS, unCPSVal_renV]
      exact unCPSCont_renK ρ (.app (unCPSVal V₁) (unCPSVal V₂)) K
end

/-- Shifting commutes with `unCPSVal`. -/
theorem unCPSVal_shift1V (V : CPSVal) : unCPSVal (shift1V V) = shift1 (unCPSVal V) :=
  unCPSVal_renV Nat.succ V

/-- Shifting commutes with `unCPS`. -/
theorem unCPS_shift1T (P : CPSTerm) : unCPS (shift1T P) = shift1 (unCPS P) :=
  unCPS_renT Nat.succ P

/-- Lifting commutes between `unCPSVal ∘ σ` and `liftSubst`. -/
theorem liftSubst_unCPSVal (σ : Nat → CPSVal) (n : Nat) :
    unCPSVal (liftSubstV σ n) = liftSubst (fun k => unCPSVal (σ k)) n := by
  cases n with
  | zero => rfl
  | succ k => exact unCPSVal_shift1V (σ k)

mutual
  /-- Value substitution commutes with `unCPSVal`. -/
  theorem unCPSVal_substV (σ : Nat → CPSVal) :
      ∀ V : CPSVal, unCPSVal (substV σ V) = subst (fun k => unCPSVal (σ k)) (unCPSVal V)
    | .var _ => rfl
    | .lam P => by
      simp only [substV, unCPSVal, subst, unCPS_substTV]
      exact congrArg SrcTerm.lam (subst_ext (liftSubst_unCPSVal σ) (unCPS P))

  /-- Value substitution commutes with `unCPSCont`. -/
  theorem unCPSCont_substKV (σ : Nat → CPSVal) (M : SrcTerm) :
      ∀ K : CPSCont,
        unCPSCont (substKV σ K) (subst (fun k => unCPSVal (σ k)) M) =
          subst (fun k => unCPSVal (σ k)) (unCPSCont K M)
    | .halt => rfl
    | .cont P => by
      simp only [substKV, unCPSCont, subst, unCPS_substTV]
      rw [subst_ext (liftSubst_unCPSVal σ) (unCPS P)]

  /-- Value substitution commutes with `unCPS`. -/
  theorem unCPS_substTV (σ : Nat → CPSVal) :
      ∀ P : CPSTerm, unCPS (substTV σ P) = subst (fun k => unCPSVal (σ k)) (unCPS P)
    | .ret K V => by
      simp only [substTV, unCPS, unCPSVal_substV, unCPSCont_substKV]
    | .app V₁ V₂ K => by
      simp only [substTV, unCPS, unCPSVal_substV]
      exact unCPSCont_substKV σ (.app (unCPSVal V₁) (unCPSVal V₂)) K
end

/-- Single value substitution commutes with `unCPS`. -/
theorem unCPS_subst0T (P : CPSTerm) (W : CPSVal) :
    unCPS (subst0T P W) = subst0 (unCPS P) (unCPSVal W) := by
  unfold subst0T subst0
  rw [unCPS_substTV]
  refine subst_ext (fun n => ?_) (unCPS P)
  cases n <;> rfl

/-- Direct-style continuation-substitution lemma: `unCPS (substKT K P)` is `λ_c`-equivalent
to plugging `unCPS P` into `unCPSCont K`. Uses `β_flat` when composing nested continuations. -/
theorem unCPS_substKT_eq :
    ∀ (P : CPSTerm) (K : CPSCont), LambdaCEq (unCPS (substKT K P)) (unCPSCont K (unCPS P))
  | .ret K' V, .halt => by
    rw [substKT_halt]
    exact .refl _
  | .ret .halt V, .cont Q => .refl _
  | .ret (.cont R) V, .cont Q => by
    simp only [substKT, substKK, unCPS, unCPSCont]
    have hih := unCPS_substKT_eq R (shift1K (.cont Q))
    have hsh : unCPSCont (shift1K (.cont Q)) (unCPS R) =
        .app (shift1 (.lam (unCPS Q))) (unCPS R) := by
      simp only [shift1K, renK, unCPSCont, shift1, ren, unCPS_renT]
    rw [hsh] at hih
    exact .trans (.app_cong (.lam_cong hih) (.refl _))
      (.symm (.betaFlat (unCPS Q) (unCPS R) (unCPSVal V)))
  | .app V₁ V₂ K', .halt => by
    rw [substKT_halt]
    exact .refl _
  | .app V₁ V₂ .halt, .cont Q => .refl _
  | .app V₁ V₂ (.cont R), .cont Q => by
    simp only [substKT, substKK, unCPS, unCPSCont]
    have hih := unCPS_substKT_eq R (shift1K (.cont Q))
    have hsh : unCPSCont (shift1K (.cont Q)) (unCPS R) =
        .app (shift1 (.lam (unCPS Q))) (unCPS R) := by
      simp only [shift1K, renK, unCPSCont, shift1, ren, unCPS_renT]
    rw [hsh] at hih
    exact .trans (.app_cong (.lam_cong hih) (.refl _))
      (.symm (.betaFlat (unCPS Q) (unCPS R) (.app (unCPSVal V₁) (unCPSVal V₂))))

/-! ## Section 2: Target `β_η`-Equational Theory on Stratified CPS Terms (`CPSEq`) -/

mutual
  /-- Target `β_η` equational theory on `CPSTerm`, containing function `β_v` and continuation
  `β_k`, closed under equivalence and congruence alongside `CPSValEq` and `CPSContEq`. -/
  inductive CPSEq : CPSTerm → CPSTerm → Prop
    | refl (P : CPSTerm) : CPSEq P P
    | symm {P Q : CPSTerm} : CPSEq P Q → CPSEq Q P
    | trans {P Q R : CPSTerm} : CPSEq P Q → CPSEq Q R → CPSEq P R
    | ret_cong {K K' : CPSCont} {V V' : CPSVal} :
        CPSContEq K K' → CPSValEq V V' → CPSEq (.ret K V) (.ret K' V')
    | app_cong {V₁ V₁' V₂ V₂' : CPSVal} {K K' : CPSCont} :
        CPSValEq V₁ V₁' → CPSValEq V₂ V₂' → CPSContEq K K' →
        CPSEq (.app V₁ V₂ K) (.app V₁' V₂' K')
    | betaV (P : CPSTerm) (W : CPSVal) (K : CPSCont) :
        CPSEq (.app (.lam P) W K) (substKT K (subst0T P W))
    | betaK (P : CPSTerm) (W : CPSVal) :
        CPSEq (.ret (.cont P) W) (subst0T P W)

  /-- Target `β_η` equational theory on `CPSVal` (including function `η_v`). -/
  inductive CPSValEq : CPSVal → CPSVal → Prop
    | refl (V : CPSVal) : CPSValEq V V
    | symm {V W : CPSVal} : CPSValEq V W → CPSValEq W V
    | trans {V W U : CPSVal} : CPSValEq V W → CPSValEq W U → CPSValEq V U
    | lam_cong {P P' : CPSTerm} : CPSEq P P' → CPSValEq (.lam P) (.lam P')
    | etaV (V : CPSVal) : CPSValEq (.lam (.app (shift1V V) (.var 0) .halt)) V

  /-- Target `β_η` equational theory on `CPSCont` (including continuation `η_k`). -/
  inductive CPSContEq : CPSCont → CPSCont → Prop
    | refl (K : CPSCont) : CPSContEq K K
    | symm {K K' : CPSCont} : CPSContEq K K' → CPSContEq K' K
    | trans {K₁ K₂ K₃ : CPSCont} :
        CPSContEq K₁ K₂ → CPSContEq K₂ K₃ → CPSContEq K₁ K₃
    | cont_cong {P P' : CPSTerm} : CPSEq P P' → CPSContEq (.cont P) (.cont P')
    | etaK (K : CPSCont) : CPSContEq (.cont (.ret (shift1K K) (.var 0))) K
end

mutual
  /-- Variable renaming preserves `CPSEq`. -/
  theorem renT_preserves_CPSEq (ρ : Nat → Nat) {P Q : CPSTerm} :
      CPSEq P Q → CPSEq (renT ρ P) (renT ρ Q)
    | .refl P => .refl (renT ρ P)
    | .symm h => .symm (renT_preserves_CPSEq ρ h)
    | .trans h₁ h₂ => .trans (renT_preserves_CPSEq ρ h₁) (renT_preserves_CPSEq ρ h₂)
    | .ret_cong hK hV =>
      .ret_cong (renK_preserves_CPSContEq ρ hK) (renV_preserves_CPSValEq ρ hV)
    | .app_cong h₁ h₂ hK =>
      .app_cong (renV_preserves_CPSValEq ρ h₁) (renV_preserves_CPSValEq ρ h₂)
        (renK_preserves_CPSContEq ρ hK)
    | .betaV P W K => by
      simp only [renT, renV, renT_substKT, renT_subst0T]
      exact .betaV (renT (liftRen ρ) P) (renV ρ W) (renK ρ K)
    | .betaK P W => by
      simp only [renT, renK, renT_subst0T]
      exact .betaK (renT (liftRen ρ) P) (renV ρ W)

  /-- Variable renaming preserves `CPSValEq`. -/
  theorem renV_preserves_CPSValEq (ρ : Nat → Nat) {V W : CPSVal} :
      CPSValEq V W → CPSValEq (renV ρ V) (renV ρ W)
    | .refl V => .refl (renV ρ V)
    | .symm h => .symm (renV_preserves_CPSValEq ρ h)
    | .trans h₁ h₂ => .trans (renV_preserves_CPSValEq ρ h₁) (renV_preserves_CPSValEq ρ h₂)
    | .lam_cong h => .lam_cong (renT_preserves_CPSEq (liftRen ρ) h)
    | .etaV V => by
      simp only [renV, renT, renK, liftRen, renV_liftRen_shift1V]
      exact .etaV (renV ρ V)

  /-- Variable renaming preserves `CPSContEq`. -/
  theorem renK_preserves_CPSContEq (ρ : Nat → Nat) {K K' : CPSCont} :
      CPSContEq K K' → CPSContEq (renK ρ K) (renK ρ K')
    | .refl K => .refl (renK ρ K)
    | .symm h => .symm (renK_preserves_CPSContEq ρ h)
    | .trans h₁ h₂ => .trans (renK_preserves_CPSContEq ρ h₁) (renK_preserves_CPSContEq ρ h₂)
    | .cont_cong h => .cont_cong (renT_preserves_CPSEq (liftRen ρ) h)
    | .etaK K => by
      simp only [renK, renT, renV, liftRen, renK_liftRen_shift1K]
      exact .etaK (renK ρ K)
end

/-- Shifting preserves `CPSContEq`. -/
theorem shift1K_preserves_CPSContEq {K K' : CPSCont} (h : CPSContEq K K') :
    CPSContEq (shift1K K) (shift1K K') :=
  renK_preserves_CPSContEq Nat.succ h

/-- Shifting preserves `CPSEq`. -/
theorem shift1T_preserves_CPSEq {P Q : CPSTerm} (h : CPSEq P Q) :
    CPSEq (shift1T P) (shift1T Q) :=
  renT_preserves_CPSEq Nat.succ h

mutual
  /-- Continuation substitution `substKT K` preserves `CPSEq` in the body term. -/
  theorem substKT_preserves_CPSEq (K : CPSCont) {P Q : CPSTerm} :
      CPSEq P Q → CPSEq (substKT K P) (substKT K Q)
    | .refl P => .refl (substKT K P)
    | .symm h => .symm (substKT_preserves_CPSEq K h)
    | .trans h₁ h₂ => .trans (substKT_preserves_CPSEq K h₁) (substKT_preserves_CPSEq K h₂)
    | .ret_cong hK hV => .ret_cong (substKK_preserves_CPSContEq K hK) hV
    | .app_cong h₁ h₂ hK => .app_cong h₁ h₂ (substKK_preserves_CPSContEq K hK)
    | .betaV P W K' => by
      simp only [substKT, substKT_assoc]
      exact .betaV P W (substKK K K')
    | .betaK P W => by
      simp only [substKT, substKK]
      rw [← subst0T_substKT_shift1K]
      exact .betaK (substKT (shift1K K) P) W

  /-- Continuation substitution `substKK K` preserves `CPSContEq` in the target continuation. -/
  theorem substKK_preserves_CPSContEq (K : CPSCont) {K₁ K₂ : CPSCont} :
      CPSContEq K₁ K₂ → CPSContEq (substKK K K₁) (substKK K K₂)
    | .refl K₁ => .refl (substKK K K₁)
    | .symm h => .symm (substKK_preserves_CPSContEq K h)
    | .trans h₁ h₂ =>
      .trans (substKK_preserves_CPSContEq K h₁) (substKK_preserves_CPSContEq K h₂)
    | .cont_cong h => .cont_cong (substKT_preserves_CPSEq (shift1K K) h)
    | .etaK K₁ => by
      simp only [substKK, substKT]
      have hsh : substKK (shift1K K) (shift1K K₁) = shift1K (substKK K K₁) := by
        simp only [shift1K]
        exact (renK_substKK Nat.succ K K₁).symm
      rw [hsh]
      exact .etaK (substKK K K₁)
end

mutual
  /-- Continuation substitution `substKK` respects `CPSContEq` in the substituted continuation. -/
  theorem substKK_cong_left {K₁ K₂ : CPSCont} (h : CPSContEq K₁ K₂) :
      ∀ K' : CPSCont, CPSContEq (substKK K₁ K') (substKK K₂ K')
    | .halt => h
    | .cont P => .cont_cong (substKT_cong_left (shift1K_preserves_CPSContEq h) P)

  /-- Continuation substitution `substKT` respects `CPSContEq` in the substituted continuation. -/
  theorem substKT_cong_left {K₁ K₂ : CPSCont} (h : CPSContEq K₁ K₂) :
      ∀ P : CPSTerm, CPSEq (substKT K₁ P) (substKT K₂ P)
    | .ret K' V => .ret_cong (substKK_cong_left h K') (.refl V)
    | .app V₁ V₂ K' => .app_cong (.refl V₁) (.refl V₂) (substKK_cong_left h K')
end

/-- `cpsContTerm` respects `CPSContEq` in its continuation argument. -/
theorem cpsContTerm_cong_cont (M : SrcTerm) {K₁ K₂ : CPSCont} (h : CPSContEq K₁ K₂) :
    CPSEq (cpsContTerm M K₁) (cpsContTerm M K₂) :=
  substKT_cong_left h (cpsTerm M)

/-! ## Section 3: Uniform CPS Application and `let`-Lifting Lemmas -/

/-- Uniform expansion of `cpsContTerm (.app V N) K` when `V` is a syntactic value,
valid whether `N` is a value or a non-value (discharging the value case via CPS `β_k`). -/
theorem cpsContTerm_app_val_uniform {V : SrcTerm} (hV : IsVal V) (N : SrcTerm) (K : CPSCont) :
    CPSEq (cpsContTerm (.app V N) K)
      (cpsContTerm N (.cont (.app (shift1V (cpsValRaw V)) (.var 0) (shift1K K)))) := by
  cases N with
  | var n =>
    rw [cpsContTerm_app_val_val hV (.var n) K, cpsContTerm_of_isVal (.var n)]
    have hbk := CPSEq.betaK (.app (shift1V (cpsValRaw V)) (.var 0) (shift1K K)) (.var n)
    simp only [subst0T, substTV, substV, consSubstV] at hbk
    have h1 : substV (consSubstV (.var n) CPSVal.var) (shift1V (cpsValRaw V)) = cpsValRaw V :=
      subst0V_shift1V (cpsValRaw V) (.var n)
    have h2 : substKV (consSubstV (.var n) CPSVal.var) (shift1K K) = K :=
      subst0K_shift1K K (.var n)
    rw [h1, h2] at hbk
    exact .symm hbk
  | lam N₀ =>
    rw [cpsContTerm_app_val_val hV (.lam N₀) K, cpsContTerm_of_isVal (.lam N₀)]
    have hbk := CPSEq.betaK (.app (shift1V (cpsValRaw V)) (.var 0) (shift1K K))
      (cpsValRaw (.lam N₀))
    simp only [subst0T, substTV, substV, consSubstV] at hbk
    have h1 : substV (consSubstV (cpsValRaw (.lam N₀)) CPSVal.var) (shift1V (cpsValRaw V)) =
        cpsValRaw V := subst0V_shift1V (cpsValRaw V) (cpsValRaw (.lam N₀))
    have h2 : substKV (consSubstV (cpsValRaw (.lam N₀)) CPSVal.var) (shift1K K) = K :=
      subst0K_shift1K K (cpsValRaw (.lam N₀))
    rw [h1, h2] at hbk
    exact .symm hbk
  | app N₁ N₂ =>
    rw [cpsContTerm_app_val_nonval hV N₁ N₂ K]
    exact .refl _

/-- Uniform expansion of `cpsContTerm (.app M N) K` valid for arbitrary `M, N : SrcTerm`,
whether or not `M` or `N` is a syntactic value. -/
theorem cpsContTerm_app_uniform (M N : SrcTerm) (K : CPSCont) :
    CPSEq (cpsContTerm (.app M N) K)
      (cpsContTerm M
        (.cont (cpsContTerm (shift1 N)
          (.cont (.app (.var 1) (.var 0) (shift1K (shift1K K))))))) := by
  cases M with
  | var m =>
    have h1 := cpsContTerm_app_val_uniform (.var m) N K
    rw [cpsContTerm_of_isVal (.var m)]
    have hbk := CPSEq.betaK
      (cpsContTerm (shift1 N) (.cont (.app (.var 1) (.var 0) (shift1K (shift1K K)))))
      (.var m)
    have hsub : subst0T
        (cpsContTerm (shift1 N) (.cont (.app (.var 1) (.var 0) (shift1K (shift1K K)))))
        (.var m) =
        cpsContTerm N (.cont (.app (shift1V (.var m)) (.var 0) (shift1K K))) := by
      unfold cpsContTerm subst0T
      rw [substTV_substKT, ← shift1T_cpsTerm]
      have hN : substTV (consSubstV (.var m) CPSVal.var) (shift1T (cpsTerm N)) = cpsTerm N :=
        subst0T_shift1T (cpsTerm N) (.var m)
      rw [hN]
      simp only [substKV, substTV, substV, liftSubstV, consSubstV, shift1V, renV]
      have hK : substKV (liftSubstV (consSubstV (.var m) CPSVal.var)) (shift1K (shift1K K)) =
          shift1K K := by
        rw [substKV_liftSubstV_shift1K]
        exact congrArg shift1K (subst0K_shift1K K (.var m))
      rw [hK]
    rw [hsub] at hbk
    exact .trans h1 (.symm hbk)
  | lam M₀ =>
    have h1 := cpsContTerm_app_val_uniform (.lam M₀) N K
    rw [cpsContTerm_of_isVal (.lam M₀)]
    have hbk := CPSEq.betaK
      (cpsContTerm (shift1 N) (.cont (.app (.var 1) (.var 0) (shift1K (shift1K K)))))
      (cpsValRaw (.lam M₀))
    have hsub : subst0T
        (cpsContTerm (shift1 N) (.cont (.app (.var 1) (.var 0) (shift1K (shift1K K)))))
        (cpsValRaw (.lam M₀)) =
        cpsContTerm N (.cont (.app (shift1V (cpsValRaw (.lam M₀))) (.var 0) (shift1K K))) := by
      unfold cpsContTerm subst0T
      rw [substTV_substKT, ← shift1T_cpsTerm]
      have hN : substTV (consSubstV (cpsValRaw (.lam M₀)) CPSVal.var) (shift1T (cpsTerm N)) =
          cpsTerm N := subst0T_shift1T (cpsTerm N) (cpsValRaw (.lam M₀))
      rw [hN]
      simp only [substKV, substTV, substV, liftSubstV, consSubstV]
      have hK : substKV (liftSubstV (consSubstV (cpsValRaw (.lam M₀)) CPSVal.var))
          (shift1K (shift1K K)) = shift1K K := by
        rw [substKV_liftSubstV_shift1K]
        exact congrArg shift1K (subst0K_shift1K K (cpsValRaw (.lam M₀)))
      rw [hK]
    rw [hsub] at hbk
    exact .trans h1 (.symm hbk)
  | app M₁ M₂ =>
    cases N with
    | var n =>
      rw [cpsContTerm_app_nonval_val M₁ M₂ (.var n) K]
      refine cpsContTerm_cong_cont (.app M₁ M₂) (.cont_cong ?_)
      rw [cpsContTerm_of_isVal (isVal_shift1 (.var n))]
      have hbk := CPSEq.betaK (.app (.var 1) (.var 0) (shift1K (shift1K K)))
        (cpsValRaw (shift1 (.var n)))
      simp only [subst0T, substTV, substV, consSubstV] at hbk
      have hK : substKV (consSubstV (cpsValRaw (shift1 (.var n))) CPSVal.var)
          (shift1K (shift1K K)) = shift1K K :=
        subst0K_shift1K (shift1K K) (cpsValRaw (shift1 (.var n)))
      rw [hK] at hbk
      exact .symm hbk
    | lam N₀ =>
      rw [cpsContTerm_app_nonval_val M₁ M₂ (.lam N₀) K]
      refine cpsContTerm_cong_cont (.app M₁ M₂) (.cont_cong ?_)
      rw [cpsContTerm_of_isVal (isVal_shift1 (.lam N₀))]
      have hbk := CPSEq.betaK (.app (.var 1) (.var 0) (shift1K (shift1K K)))
        (cpsValRaw (shift1 (.lam N₀)))
      simp only [subst0T, substTV, substV, consSubstV] at hbk
      have hK : substKV (consSubstV (cpsValRaw (shift1 (.lam N₀))) CPSVal.var)
          (shift1K (shift1K K)) = shift1K K :=
        subst0K_shift1K (shift1K K) (cpsValRaw (shift1 (.lam N₀)))
      rw [hK] at hbk
      have hV : cpsValRaw (shift1 (.lam N₀)) = shift1V (cpsValRaw (.lam N₀)) :=
        (renV_cpsValRaw Nat.succ (.lam N₀)).symm
      rw [← hV]
      exact .symm hbk
    | app N₁ N₂ =>
      rw [cpsContTerm_app_nonval_nonval M₁ M₂ N₁ N₂ K]
      unfold cpsContTerm
      rw [← shift1T_cpsTerm]
      exact .refl _

/-- Exact `let`-CPS lemma: for every `M, N : SrcTerm` and continuation `K`,
`cpsContTerm ((λx. M) N) K` is `CPSEq`-equal to `cpsContTerm N (λx. cpsContTerm M (shift1K K))`. -/
theorem cpsContTerm_let (M N : SrcTerm) (K : CPSCont) :
    CPSEq (cpsContTerm (.app (.lam M) N) K)
      (cpsContTerm N (.cont (cpsContTerm M (shift1K K)))) := by
  have h1 := cpsContTerm_app_val_uniform (.lam M) N K
  refine .trans h1 (cpsContTerm_cong_cont N (.cont_cong ?_))
  simp only [cpsValRaw, shift1V, renV]
  have hbv := CPSEq.betaV (renT (liftRen Nat.succ) (cpsTerm M)) (.var 0) (shift1K K)
  rw [subst0T_ren_lift_var0] at hbv
  exact hbv

/-! ## Section 4: Flagship Theorem 1 — Four Core Correspondence Lemmas -/

/-- **Flagship Core Lemma 1 (`sf93_cps_sound`):**
Every `λ_c` equation `LambdaCEq M N` translates to a valid CPS `β_η` equation
`CPSEq (cpsTerm M) (cpsTerm N)` (Sabry & Felleisen 1993, Lemma 4.2 / Theorem 5.3). -/
theorem sf93_cps_sound {M N : SrcTerm} (h : LambdaCEq M N) :
    CPSEq (cpsTerm M) (cpsTerm N) := by
  induction h with
  | refl M => exact .refl (cpsTerm M)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lam_cong _ ih => exact .ret_cong (.refl .halt) (.lam_cong ih)
  | @app_cong M₁ M₁' N₁ N₁' _ _ ihM ihN =>
    have hL : CPSEq (cpsTerm (.app M₁ N₁))
        (cpsContTerm M₁ (.cont (cpsContTerm (shift1 N₁)
          (.cont (.app (.var 1) (.var 0) (shift1K (shift1K .halt))))))) := by
      rw [← cpsContTerm_halt]
      exact cpsContTerm_app_uniform M₁ N₁ .halt
    have hR : CPSEq (cpsTerm (.app M₁' N₁'))
        (cpsContTerm M₁' (.cont (cpsContTerm (shift1 N₁')
          (.cont (.app (.var 1) (.var 0) (shift1K (shift1K .halt))))))) := by
      rw [← cpsContTerm_halt]
      exact cpsContTerm_app_uniform M₁' N₁' .halt
    refine .trans hL (.trans ?_ (.symm hR))
    unfold cpsContTerm
    have hK : CPSContEq
        (.cont (substKT (.cont (.app (.var 1) (.var 0) (shift1K (shift1K .halt))))
          (cpsTerm (shift1 N₁))))
        (.cont (substKT (.cont (.app (.var 1) (.var 0) (shift1K (shift1K .halt))))
          (cpsTerm (shift1 N₁')))) := by
      refine .cont_cong (substKT_preserves_CPSEq _ ?_)
      rw [← shift1T_cpsTerm, ← shift1T_cpsTerm]
      exact shift1T_preserves_CPSEq ihN
    exact .trans (substKT_cong_left hK _) (substKT_preserves_CPSEq _ ihM)
  | betaV M V hV =>
    have hL : cpsTerm (.app (.lam M) V) = .app (.lam (cpsTerm M)) (cpsValRaw V) .halt := by
      have := cpsContTerm_app_val_val (.lam M) hV .halt
      simpa [cpsContTerm_halt, cpsValRaw] using this
    rw [hL]
    have hbv := CPSEq.betaV (cpsTerm M) (cpsValRaw V) .halt
    rw [substKT_halt, subst0T_cpsTerm M hV] at hbv
    exact hbv
  | etaV V hV =>
    have hbody : cpsTerm (.app (shift1 V) (.var 0)) =
        .app (shift1V (cpsValRaw V)) (.var 0) .halt := by
      have h1 := cpsContTerm_app_val_val (isVal_shift1 hV) (.var 0) .halt
      have hsh : cpsValRaw (shift1 V) = shift1V (cpsValRaw V) :=
        (renV_cpsValRaw Nat.succ hV).symm
      rw [cpsContTerm_halt, hsh] at h1
      exact h1
    rw [cpsTerm_of_isVal (.lam _), cpsTerm_of_isVal hV]
    simp only [cpsValRaw, hbody]
    exact .ret_cong (.refl .halt) (.etaV (cpsValRaw V))
  | betaLiftL M N L =>
    rw [← cpsContTerm_halt (.app (.app (.lam M) N) L),
        ← cpsContTerm_halt (.app (.lam (.app M (shift1 L))) N)]
    let KL : CPSCont := .cont (cpsContTerm (shift1 L)
      (.cont (.app (.var 1) (.var 0) (shift1K (shift1K .halt)))))
    have hLHS : CPSEq (cpsContTerm (.app (.app (.lam M) N) L) .halt)
        (cpsContTerm N (.cont (cpsContTerm M (shift1K KL)))) :=
      .trans (cpsContTerm_app_uniform (.app (.lam M) N) L .halt)
        (cpsContTerm_let M N KL)
    have hRHS : CPSEq (cpsContTerm (.app (.lam (.app M (shift1 L))) N) .halt)
        (cpsContTerm N (.cont (cpsContTerm (.app M (shift1 L)) (shift1K .halt)))) :=
      cpsContTerm_let (.app M (shift1 L)) N .halt
    have hShiftKL : shift1K KL =
        .cont (cpsContTerm (shift1 (shift1 L))
          (.cont (.app (.var 1) (.var 0) (shift1K (shift1K (shift1K .halt)))))) := by
      simp only [KL, shift1K, renK, renT_cpsContTerm, renT, renV, liftRen,
        ren_liftRen_succ_shift1]
    have hInner : CPSEq (cpsContTerm (.app M (shift1 L)) (shift1K .halt))
        (cpsContTerm M (shift1K KL)) := by
      rw [hShiftKL]
      exact cpsContTerm_app_uniform M (shift1 L) (shift1K .halt)
    exact .trans hLHS (.symm (.trans hRHS (cpsContTerm_cong_cont N (.cont_cong hInner))))
  | betaLiftR V M N hV =>
    rw [← cpsContTerm_halt (.app V (.app (.lam M) N)),
        ← cpsContTerm_halt (.app (.lam (.app (shift1 V) M)) N)]
    let KV : CPSCont := .cont (.app (shift1V (cpsValRaw V)) (.var 0) (shift1K .halt))
    have hLHS : CPSEq (cpsContTerm (.app V (.app (.lam M) N)) .halt)
        (cpsContTerm N (.cont (cpsContTerm M (shift1K KV)))) :=
      .trans (cpsContTerm_app_val_uniform hV (.app (.lam M) N) .halt)
        (cpsContTerm_let M N KV)
    have hRHS : CPSEq (cpsContTerm (.app (.lam (.app (shift1 V) M)) N) .halt)
        (cpsContTerm N (.cont (cpsContTerm (.app (shift1 V) M) (shift1K .halt)))) :=
      cpsContTerm_let (.app (shift1 V) M) N .halt
    have hShiftKV : shift1K KV =
        .cont (.app (shift1V (cpsValRaw (shift1 V))) (.var 0) (shift1K (shift1K .halt))) := by
      have hsh : cpsValRaw (shift1 V) = shift1V (cpsValRaw V) :=
        (renV_cpsValRaw Nat.succ hV).symm
      rw [hsh]
      simp only [KV, shift1K, renK, renT, renV, liftRen, renV_liftRen_shift1V]
      rfl
    have hInner : CPSEq (cpsContTerm (.app (shift1 V) M) (shift1K .halt))
        (cpsContTerm M (shift1K KV)) := by
      rw [hShiftKV]
      exact cpsContTerm_app_val_uniform (isVal_shift1 hV) M (shift1K .halt)
    exact .trans hLHS (.symm (.trans hRHS (cpsContTerm_cong_cont N (.cont_cong hInner))))
  | betaFlat L M N =>
    have hV : IsVal (.lam L) := .lam L
    rw [← cpsContTerm_halt (.app (.lam L) (.app (.lam M) N)),
        ← cpsContTerm_halt (.app (.lam (.app (shift1 (.lam L)) M)) N)]
    let KV : CPSCont := .cont (.app (shift1V (cpsValRaw (.lam L))) (.var 0) (shift1K .halt))
    have hLHS : CPSEq (cpsContTerm (.app (.lam L) (.app (.lam M) N)) .halt)
        (cpsContTerm N (.cont (cpsContTerm M (shift1K KV)))) :=
      .trans (cpsContTerm_app_val_uniform hV (.app (.lam M) N) .halt)
        (cpsContTerm_let M N KV)
    have hRHS : CPSEq (cpsContTerm (.app (.lam (.app (shift1 (.lam L)) M)) N) .halt)
        (cpsContTerm N (.cont (cpsContTerm (.app (shift1 (.lam L)) M) (shift1K .halt)))) :=
      cpsContTerm_let (.app (shift1 (.lam L)) M) N .halt
    have hShiftKV : shift1K KV =
        .cont (.app (shift1V (cpsValRaw (shift1 (.lam L)))) (.var 0) (shift1K (shift1K .halt))) := by
      have hsh : cpsValRaw (shift1 (.lam L)) = shift1V (cpsValRaw (.lam L)) :=
        (renV_cpsValRaw Nat.succ hV).symm
      rw [hsh]
      simp only [KV, shift1K, renK, renT, renV, liftRen, renV_liftRen_shift1V]
      rfl
    have hInner : CPSEq (cpsContTerm (.app (shift1 (.lam L)) M) (shift1K .halt))
        (cpsContTerm M (shift1K KV)) := by
      rw [hShiftKV]
      exact cpsContTerm_app_val_uniform (isVal_shift1 hV) M (shift1K .halt)
    exact .trans hLHS (.symm (.trans hRHS (cpsContTerm_cong_cont N (.cont_cong hInner))))
  | betaId M =>
    rw [← cpsContTerm_halt (.app (.lam (.var 0)) M), ← cpsContTerm_halt M]
    have h1 := cpsContTerm_let (.var 0) M .halt
    have hK : CPSContEq (.cont (cpsContTerm (.var 0) (shift1K .halt))) .halt := by
      simp only [cpsContTerm, cpsTerm, substKT, substKK]
      exact .etaK .halt
    exact .trans h1 (cpsContTerm_cong_cont M hK)

mutual
  /-- **Flagship Core Lemma 2 (`sf93_uncps_sound`):**
  Every target CPS `β_η` equation `CPSEq P Q` maps back via `unCPS` to a valid `λ_c` equation
  `LambdaCEq (unCPS P) (unCPS Q)` (Sabry & Felleisen 1993, Lemma 4.3 / Theorem 5.3). -/
  theorem sf93_uncps_sound {P Q : CPSTerm} :
      CPSEq P Q → LambdaCEq (unCPS P) (unCPS Q)
    | .refl P => .refl (unCPS P)
    | .symm h => .symm (sf93_uncps_sound h)
    | .trans h₁ h₂ => .trans (sf93_uncps_sound h₁) (sf93_uncps_sound h₂)
    | .ret_cong hK hV =>
      .trans (sf93_uncpsCont_sound hK _)
        (unCPSCont_cong_arg _ (sf93_uncpsVal_sound hV))
    | .app_cong h₁ h₂ hK =>
      .trans (sf93_uncpsCont_sound hK _)
        (unCPSCont_cong_arg _ (.app_cong (sf93_uncpsVal_sound h₁) (sf93_uncpsVal_sound h₂)))
    | .betaV P W K => by
      simp only [unCPS, unCPSVal]
      have h1 : LambdaCEq (unCPSCont K (.app (.lam (unCPS P)) (unCPSVal W)))
          (unCPSCont K (subst0 (unCPS P) (unCPSVal W))) :=
        unCPSCont_cong_arg K (.betaV (unCPS P) (unCPSVal W) (isVal_unCPSVal W))
      rw [← unCPS_subst0T] at h1
      exact .trans h1 (.symm (unCPS_substKT_eq (subst0T P W) K))
    | .betaK P W => by
      simp only [unCPS, unCPSCont]
      rw [unCPS_subst0T]
      exact .betaV (unCPS P) (unCPSVal W) (isVal_unCPSVal W)

  /-- Soundness of `unCPSVal` on `CPSValEq`. -/
  theorem sf93_uncpsVal_sound {V W : CPSVal} :
      CPSValEq V W → LambdaCEq (unCPSVal V) (unCPSVal W)
    | .refl V => .refl (unCPSVal V)
    | .symm h => .symm (sf93_uncpsVal_sound h)
    | .trans h₁ h₂ => .trans (sf93_uncpsVal_sound h₁) (sf93_uncpsVal_sound h₂)
    | .lam_cong h => .lam_cong (sf93_uncps_sound h)
    | .etaV V => by
      simp only [unCPSVal, unCPS, unCPSCont, unCPSVal_shift1V]
      exact .etaV (unCPSVal V) (isVal_unCPSVal V)

  /-- Soundness of `unCPSCont` on `CPSContEq` for every plugged source term `M`. -/
  theorem sf93_uncpsCont_sound {K K' : CPSCont} :
      CPSContEq K K' → ∀ M : SrcTerm, LambdaCEq (unCPSCont K M) (unCPSCont K' M)
    | .refl K, M => .refl (unCPSCont K M)
    | .symm h, M => .symm (sf93_uncpsCont_sound h M)
    | .trans h₁ h₂, M => .trans (sf93_uncpsCont_sound h₁ M) (sf93_uncpsCont_sound h₂ M)
    | .cont_cong h, M => .app_cong (.lam_cong (sf93_uncps_sound h)) (.refl M)
    | .etaK K, M => by
      cases K with
      | halt =>
        simp only [shift1K, renK, unCPSCont, unCPS, unCPSVal]
        exact .betaId M
      | cont Q =>
        simp only [shift1K, renK, unCPSCont, unCPS, unCPSVal]
        have hsh : .lam (unCPS (renT (liftRen Nat.succ) Q)) = shift1 (.lam (unCPS Q)) := by
          simp only [shift1, ren, unCPS_renT]
        rw [hsh]
        exact .app_cong (.etaV (.lam (unCPS Q)) (.lam (unCPS Q))) (.refl M)
end

/-- Helper: on syntactic values, `unCPSVal (cpsValRaw V)` is `λ_c`-equivalent to `V`
given `sf93_uncps_cps_eq` on bodies. -/
theorem unCPS_cpsTerm_of_isVal_eq {V : SrcTerm} (hV : IsVal V)
    (h : LambdaCEq (unCPS (cpsTerm V)) V) :
    LambdaCEq (unCPSVal (cpsValRaw V)) V := by
  rw [cpsTerm_of_isVal hV] at h
  exact h

/-- **Flagship Core Lemma 3 (`sf93_uncps_cps_eq`):**
For every source term `M : SrcTerm`, translating to administrative-free CPS and inverting
back to direct style recovers `M` up to `λ_c` equivalence:
`LambdaCEq (unCPS (cpsTerm M)) M` (Sabry & Felleisen 1993, Lemma 4.4 / Theorem 5.3). -/
theorem sf93_uncps_cps_eq (M : SrcTerm) :
    LambdaCEq (unCPS (cpsTerm M)) M := by
  induction M with
  | var n => exact .refl (.var n)
  | lam M ih => exact .lam_cong ih
  | app M N ihM ihN =>
    cases M with
    | var m =>
      cases N with
      | var n => exact .refl _
      | lam N₀ => exact .app_cong (.refl (.var m)) ihN
      | app N₁ N₂ =>
        simp only [cpsTerm]
        have h1 := unCPS_substKT_eq (cpsTerm (.app N₁ N₂))
          (.cont (.app (.var (m + 1)) (.var 0) .halt))
        simp only [unCPSCont, unCPS, unCPSVal] at h1
        have h2 : LambdaCEq (.app (.lam (.app (.var (m + 1)) (.var 0))) (unCPS (cpsTerm (.app N₁ N₂))))
            (.app (.lam (.app (.var (m + 1)) (.var 0))) (.app N₁ N₂)) :=
          .app_cong (.refl _) ihN
        have h3 : LambdaCEq (.lam (.app (.var (m + 1)) (.var 0))) (.var m) :=
          .etaV (.var m) (.var m)
        exact .trans h1 (.trans h2 (.app_cong h3 (.refl _)))
    | lam M₀ =>
      cases N with
      | var n => exact .app_cong ihM (.refl (.var n))
      | lam N₀ => exact .app_cong ihM ihN
      | app N₁ N₂ =>
        simp only [cpsTerm]
        have h1 := unCPS_substKT_eq (cpsTerm (.app N₁ N₂))
          (.cont (.app (shift1V (.lam (cpsTerm M₀))) (.var 0) .halt))
        simp only [unCPSCont, unCPS, unCPSVal, unCPSVal_shift1V] at h1
        have h2 : LambdaCEq
            (.app (.lam (.app (shift1 (.lam (unCPS (cpsTerm M₀)))) (.var 0)))
              (unCPS (cpsTerm (.app N₁ N₂))))
            (.app (.lam (unCPS (cpsTerm M₀))) (.app N₁ N₂)) :=
          .app_cong (.etaV (.lam (unCPS (cpsTerm M₀))) (.lam _)) ihN
        exact .trans h1 (.trans h2 (.app_cong ihM (.refl _)))
    | app M₁ M₂ =>
      cases N with
      | var n =>
        simp only [cpsTerm]
        have h1 := unCPS_substKT_eq (cpsTerm (.app M₁ M₂))
          (.cont (.app (.var 0) (.var (n + 1)) .halt))
        simp only [unCPSCont, unCPS, unCPSVal] at h1
        have h2 : LambdaCEq
            (.app (.lam (.app (.var 0) (.var (n + 1)))) (unCPS (cpsTerm (.app M₁ M₂))))
            (.app (.lam (.app (.var 0) (shift1 (.var n)))) (.app M₁ M₂)) :=
          .app_cong (.refl _) ihM
        have h3 : LambdaCEq (.app (.lam (.app (.var 0) (shift1 (.var n)))) (.app M₁ M₂))
            (.app (.app (.lam (.var 0)) (.app M₁ M₂)) (.var n)) :=
          .symm (.betaLiftL (.var 0) (.app M₁ M₂) (.var n))
        have h4 : LambdaCEq (.app (.app (.lam (.var 0)) (.app M₁ M₂)) (.var n))
            (.app (.app M₁ M₂) (.var n)) :=
          .app_cong (.betaId (.app M₁ M₂)) (.refl _)
        exact .trans h1 (.trans h2 (.trans h3 h4))
      | lam N₀ =>
        simp only [cpsTerm]
        have h1 := unCPS_substKT_eq (cpsTerm (.app M₁ M₂))
          (.cont (.app (.var 0) (shift1V (.lam (cpsTerm N₀))) .halt))
        simp only [unCPSCont, unCPS, unCPSVal, unCPSVal_shift1V] at h1
        have h2 : LambdaCEq
            (.app (.lam (.app (.var 0) (shift1 (.lam (unCPS (cpsTerm N₀))))))
              (unCPS (cpsTerm (.app M₁ M₂))))
            (.app (.lam (.app (.var 0) (shift1 (.lam N₀)))) (.app M₁ M₂)) :=
          .app_cong (.lam_cong (.app_cong (.refl (.var 0)) (ren_preserves_LambdaCEq Nat.succ ihN))) ihM
        have h3 : LambdaCEq (.app (.lam (.app (.var 0) (shift1 (.lam N₀)))) (.app M₁ M₂))
            (.app (.app (.lam (.var 0)) (.app M₁ M₂)) (.lam N₀)) :=
          .symm (.betaLiftL (.var 0) (.app M₁ M₂) (.lam N₀))
        have h4 : LambdaCEq (.app (.app (.lam (.var 0)) (.app M₁ M₂)) (.lam N₀))
            (.app (.app M₁ M₂) (.lam N₀)) :=
          .app_cong (.betaId (.app M₁ M₂)) (.refl _)
        exact .trans h1 (.trans h2 (.trans h3 h4))
      | app N₁ N₂ =>
        simp only [cpsTerm]
        have h1 := unCPS_substKT_eq (cpsTerm (.app M₁ M₂))
          (.cont (substKT (.cont (.app (.var 1) (.var 0) .halt))
            (shift1T (cpsTerm (.app N₁ N₂)))))
        simp only [unCPSCont] at h1
        have hInner1 := unCPS_substKT_eq (shift1T (cpsTerm (.app N₁ N₂)))
          (.cont (.app (.var 1) (.var 0) .halt))
        simp only [unCPSCont, unCPS, unCPSVal, unCPS_shift1T] at hInner1
        have hInner2 : LambdaCEq
            (.app (.lam (.app (.var 1) (.var 0))) (shift1 (unCPS (cpsTerm (.app N₁ N₂)))))
            (.app (.var 0) (shift1 (.app N₁ N₂))) :=
          .app_cong (.etaV (.var 0) (.var 0)) (ren_preserves_LambdaCEq Nat.succ ihN)
        have h2 : LambdaCEq
            (.app (.lam (unCPS (substKT (.cont (.app (.var 1) (.var 0) .halt))
              (shift1T (cpsTerm (.app N₁ N₂))))))
              (unCPS (cpsTerm (.app M₁ M₂))))
            (.app (.lam (.app (.var 0) (shift1 (.app N₁ N₂)))) (.app M₁ M₂)) :=
          .app_cong (.lam_cong (.trans hInner1 hInner2)) ihM
        have h3 : LambdaCEq (.app (.lam (.app (.var 0) (shift1 (.app N₁ N₂)))) (.app M₁ M₂))
            (.app (.app (.lam (.var 0)) (.app M₁ M₂)) (.app N₁ N₂)) :=
          .symm (.betaLiftL (.var 0) (.app M₁ M₂) (.app N₁ N₂))
        have h4 : LambdaCEq (.app (.app (.lam (.var 0)) (.app M₁ M₂)) (.app N₁ N₂))
            (.app (.app M₁ M₂) (.app N₁ N₂)) :=
          .app_cong (.betaId (.app M₁ M₂)) (.refl _)
        exact .trans h1 (.trans h2 (.trans h3 h4))

mutual
  /-- Value-level target round-trip: `cpsValRaw (unCPSVal V)` is `CPSValEq`-equal to `V`. -/
  theorem sf93_cpsVal_uncpsVal_eq :
      ∀ V : CPSVal, CPSValEq (cpsValRaw (unCPSVal V)) V
    | .var n => .refl (.var n)
    | .lam P => .lam_cong (sf93_cps_uncps_eq P)

  /-- **Flagship Core Lemma 4 (`sf93_cps_uncps_eq`):**
  For every well-formed stratified CPS term `P : CPSTerm`, inverting to direct style via
  `unCPS` and re-translating via `cpsTerm` recovers `P` up to `CPSEq`:
  `CPSEq (cpsTerm (unCPS P)) P` (Sabry & Felleisen 1993, Lemma 4.5 / Theorem 5.3). -/
  theorem sf93_cps_uncps_eq :
      ∀ P : CPSTerm, CPSEq (cpsTerm (unCPS P)) P
    | .ret .halt V => by
      simp only [unCPS, unCPSCont]
      rw [cpsTerm_of_isVal (isVal_unCPSVal V)]
      exact .ret_cong (.refl .halt) (sf93_cpsVal_uncpsVal_eq V)
    | .ret (.cont Q) V => by
      simp only [unCPS, unCPSCont]
      have hL : cpsTerm (.app (.lam (unCPS Q)) (unCPSVal V)) =
          .app (.lam (cpsTerm (unCPS Q))) (cpsValRaw (unCPSVal V)) .halt := by
        have := cpsContTerm_app_val_val (.lam (unCPS Q)) (isVal_unCPSVal V) .halt
        simpa [cpsContTerm_halt, cpsValRaw] using this
      rw [hL]
      have h1 : CPSEq (.app (.lam (cpsTerm (unCPS Q))) (cpsValRaw (unCPSVal V)) .halt)
          (.app (.lam Q) V .halt) :=
        .app_cong (.lam_cong (sf93_cps_uncps_eq Q)) (sf93_cpsVal_uncpsVal_eq V) (.refl .halt)
      have hbv := CPSEq.betaV Q V .halt
      rw [substKT_halt] at hbv
      exact .trans h1 (.trans hbv (.symm (.betaK Q V)))
    | .app V₁ V₂ .halt => by
      simp only [unCPS, unCPSCont]
      have hL : cpsTerm (.app (unCPSVal V₁) (unCPSVal V₂)) =
          .app (cpsValRaw (unCPSVal V₁)) (cpsValRaw (unCPSVal V₂)) .halt := by
        have := cpsContTerm_app_val_val (isVal_unCPSVal V₁) (isVal_unCPSVal V₂) .halt
        simpa [cpsContTerm_halt] using this
      rw [hL]
      exact .app_cong (sf93_cpsVal_uncpsVal_eq V₁) (sf93_cpsVal_uncpsVal_eq V₂) (.refl .halt)
    | .app V₁ V₂ (.cont Q) => by
      simp only [unCPS, unCPSCont]
      have h1 : cpsTerm (.app (.lam (unCPS Q)) (.app (unCPSVal V₁) (unCPSVal V₂))) =
          substKT (.cont (.app (shift1V (.lam (cpsTerm (unCPS Q)))) (.var 0) .halt))
            (cpsTerm (.app (unCPSVal V₁) (unCPSVal V₂))) := rfl
      have h2 : cpsTerm (.app (unCPSVal V₁) (unCPSVal V₂)) =
          .app (cpsValRaw (unCPSVal V₁)) (cpsValRaw (unCPSVal V₂)) .halt := by
        have := cpsContTerm_app_val_val (isVal_unCPSVal V₁) (isVal_unCPSVal V₂) .halt
        simpa [cpsContTerm_halt] using this
      rw [h1, h2]
      simp only [substKT, substKK, shift1V, renV]
      have hK1 : CPSContEq
          (.cont (.app (.lam (renT (liftRen Nat.succ) (cpsTerm (unCPS Q)))) (.var 0) .halt))
          (.cont (.app (.lam (renT (liftRen Nat.succ) Q)) (.var 0) .halt)) :=
        .cont_cong (.app_cong
          (.lam_cong (renT_preserves_CPSEq (liftRen Nat.succ) (sf93_cps_uncps_eq Q)))
          (.refl (.var 0)) (.refl .halt))
      have hK2 : CPSContEq
          (.cont (.app (.lam (renT (liftRen Nat.succ) Q)) (.var 0) .halt))
          (.cont Q) := by
        refine .cont_cong ?_
        have hbv := CPSEq.betaV (renT (liftRen Nat.succ) Q) (.var 0) .halt
        rw [substKT_halt, subst0T_ren_lift_var0] at hbv
        exact hbv
      exact .app_cong (sf93_cpsVal_uncpsVal_eq V₁) (sf93_cpsVal_uncpsVal_eq V₂)
        (.trans hK1 hK2)
end

/-- Bundled Flagship Theorem 1: all four Sabry–Felleisen (1993) equational correspondence
core lemmas together in one statement. -/
theorem sf93_four_core_lemmas :
    (∀ {M N : SrcTerm}, LambdaCEq M N → CPSEq (cpsTerm M) (cpsTerm N)) ∧
    (∀ {P Q : CPSTerm}, CPSEq P Q → LambdaCEq (unCPS P) (unCPS Q)) ∧
    (∀ M : SrcTerm, LambdaCEq (unCPS (cpsTerm M)) M) ∧
    (∀ P : CPSTerm, CPSEq (cpsTerm (unCPS P)) P) :=
  ⟨fun h => sf93_cps_sound h,
   fun h => sf93_uncps_sound h,
   sf93_uncps_cps_eq,
   sf93_cps_uncps_eq⟩

end PNP.SF93InverseUnCPSTransCore
