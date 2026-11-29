/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ElementaryLinearLogicCore
import PNP.ElementaryLinearLogicConfluence
import PNP.StatmanOrevkovNonelementarySpeedup

/-!
# Round-by-Round Elementary Normalization (`ELL2`) and the Unstratified `Tower(n)` Barrier

This module proves the Girard (1998) / Danos–Joinet (2003) quantitative elementary normalization
theorem for second-order Elementary Linear Logic (`ELL2`) and contrasts it with the nonelementary
`Tower(n)` cut-elimination blowup recovered when dereliction (`!A ⊸ A`) and digging (`!A ⊸ !!A`)
are restored, connecting directly to `PNP.StatmanOrevkovNonelementarySpeedup`.

For comparison with prior mechanizations of standard Linear Logic (without elementary-time box-depth
stratification or Turing-machine simulation), see Olivier Laurent's Coq `Yalla` library.

## Architecture

1. **Section 1 — Danos–Joinet / Girard Round-by-Round Elementary Normalization:**
   - Defines `iterExp := StatmanOrevkovNonelementarySpeedup.iterTower` and proves exact linear
     variable occurrence counts (`hasType_occLin`) together with exact `fullSize`/`size0`
     substitution identities.
   - Constructs the deterministic two-phase depth-0 normalizer (`stepDepth0LinComm` +
     `stepDepth0BetaBang`) and the full round-by-round normalizer `roundStep`, proving
     `roundStep_sound`, `roundStep_none_iff_isNormal`, and **`ell_elementary_normalization_bound`**:
     every well-typed `ELL2` term `t` of size `S = fullSize t` and box-depth `d = boxDepth t`
     normalizes in at most `iterExp d ((S + 4) ^ 3)` steps, with every intermediate term and the
     unique normal form bounded in `fullSize` by `iterExp d ((S + 4) ^ 3)`.
2. **Section 2 — Unstratified Dereliction + Digging `Tower(n)` Counterexample:**
   - Formalizes full dual-context second-order `IMLL` (`LLTerm`, `LLHasType`, `LLStep`) extending
     the `ELL2` exponential fragment with dereliction (`ll_dereliction_provable`) and digging
     (`ll_digging_provable`).
   - Types `expLL : Nat_LL ⊸ Nat_LL` and `towerLL : Nat_LL ⊸ Nat_LL`, proving
     **`dereliction_digging_recovers_tower_growth`** (`llSize (app towerLL (churchNatLL n)) ≤ 2 * n + 40`
     normalizing to `churchNatLL (tower n)` of size `≥ StatmanOrevkovNonelementarySpeedup.tower n`)
     and **`ell_vs_ll_tower_separation`**.

All definitions and theorems in this module are constructive over `[propext, Quot.sound]` without
`Classical.choice`.
-/

namespace PNP.ElementaryLinearLogic

open PNP.StatmanOrevkovNonelementarySpeedup

private theorem ctxSplit_length_eq {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) :
    Γ.length = Γ₁.length ∧ Γ.length = Γ₂.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | none _ ih | left _ ih | right _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-! ## Section 1: Danos–Joinet / Girard Round-by-Round Elementary Normalization -/

/-- Height-`d` Kalmár iterated exponential envelope (`iterExp d x := iterTower d x`), matching
`PNP.StatmanOrevkovNonelementarySpeedup.iterTower`. -/
abbrev iterExp : Nat → Nat → Nat := iterTower

/-! ### Part 1a: Exact Linearity of `occLin` and Size Identities -/

/-- Every linear variable occurs at most once at depth `0` in a well-typed `ELL2` term. -/
theorem hasType_occLin_le_one {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) (k : Nat) : occLin k t ≤ 1 := by
  have hle := hasType_occLin h k
  cases hΓ : Γ[k]? with
  | none => rw [hΓ] at hle; exact Nat.le_trans hle (Nat.zero_le 1)
  | some o =>
      cases o with
      | none => rw [hΓ] at hle; exact Nat.le_trans hle (Nat.zero_le 1)
      | some _ => rw [hΓ] at hle; exact hle

private def finSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => finSum k f + f k

private theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [finSum, ih]

private theorem finSum_add (n : Nat) (f g : Nat → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega

private theorem finSum_le (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
      have h2 := h k (Nat.lt_succ_self k)
      simp only [finSum]; omega

private theorem finSum_congr (n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [finSum, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

private theorem finSum_single {n j v : Nat} (hj : j < n) :
    finSum n (fun i => (if j = i then 1 else 0) * v) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [finSum]
      by_cases h : j = k
      · rw [h]
        have hzero : ∀ p, p ≤ k → finSum p (fun i => (if k = i then 1 else 0) * v) = 0 := by
          intro p hp
          induction p with
          | zero => rfl
          | succ q ihq =>
              simp only [finSum, ihq (by omega)]
              have hne : k ≠ q := by omega
              simp [hne]
        rw [hzero k (Nat.le_refl k)]; simp
      · have hlt : j < k := by omega
        rw [ih hlt]; simp [h]

private theorem finSum_succ_shift (n : Nat) (f : Nat → Nat) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [finSum, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
      rw [finSum, ih, finSum]; omega

private def occExtraFull (ρ : Nat → ELLTerm) : ELLTerm → Nat
  | .var i => fullSize (ρ i) - 1
  | .unit | .box _ _ => 0
  | .lam t => occExtraFull (liftLinSubst ρ) t
  | .tlam t | .tapp t => occExtraFull ρ t
  | .app t u | .pair t u | .letUnit t u | .letBang t u =>
      occExtraFull ρ t + occExtraFull ρ u
  | .letPair p t => occExtraFull ρ p + occExtraFull (liftLinSubst2 ρ) t

private def occExtra0 (ρ : Nat → ELLTerm) : ELLTerm → Nat
  | .var i => size0 (ρ i) - 1
  | .unit | .box _ _ => 0
  | .lam t => occExtra0 (liftLinSubst ρ) t
  | .tlam t | .tapp t => occExtra0 ρ t
  | .app t u | .pair t u | .letUnit t u | .letBang t u =>
      occExtra0 ρ t + occExtra0 ρ u
  | .letPair p t => occExtra0 ρ p + occExtra0 (liftLinSubst2 ρ) t

private theorem occExtraFull_congr :
    ∀ (t : ELLTerm) {ρ₁ ρ₂ : Nat → ELLTerm},
      (∀ i, fullSize (ρ₁ i) = fullSize (ρ₂ i)) → occExtraFull ρ₁ t = occExtraFull ρ₂ t
  | .var i, _, _, h => by simp only [occExtraFull, h i]
  | .unit, _, _, _ | .box _ _, _, _, _ => rfl
  | .lam t, _, _, h =>
      occExtraFull_congr t fun i => by
        cases i with | zero => rfl | succ k => simp only [liftLinSubst, fullSize_renLin, h k]
  | .tlam t, _, _, h | .tapp t, _, _, h => occExtraFull_congr t h
  | .app t u, _, _, h | .pair t u, _, _, h | .letUnit t u, _, _, h => by
      simp only [occExtraFull, occExtraFull_congr t h, occExtraFull_congr u h]
  | .letPair p t, _, _, h => by
      simp only [occExtraFull, occExtraFull_congr p h]
      congr 1
      refine occExtraFull_congr t fun i => ?_
      cases i with
      | zero => rfl
      | succ k => cases k with | zero => rfl | succ j => simp only [liftLinSubst2, liftLinSubst, fullSize_renLin, h j]
  | .letBang e t, _, _, h => by
      simp only [occExtraFull, occExtraFull_congr e h, occExtraFull_congr t h]

private theorem occExtra0_congr :
    ∀ (t : ELLTerm) {ρ₁ ρ₂ : Nat → ELLTerm},
      (∀ i, size0 (ρ₁ i) = size0 (ρ₂ i)) → occExtra0 ρ₁ t = occExtra0 ρ₂ t
  | .var i, _, _, h => by simp only [occExtra0, h i]
  | .unit, _, _, _ | .box _ _, _, _, _ => rfl
  | .lam t, _, _, h =>
      occExtra0_congr t fun i => by
        cases i with | zero => rfl | succ k => simp only [liftLinSubst, size0_renLin, h k]
  | .tlam t, _, _, h | .tapp t, _, _, h => occExtra0_congr t h
  | .app t u, _, _, h | .pair t u, _, _, h | .letUnit t u, _, _, h => by
      simp only [occExtra0, occExtra0_congr t h, occExtra0_congr u h]
  | .letPair p t, _, _, h => by
      simp only [occExtra0, occExtra0_congr p h]
      congr 1
      refine occExtra0_congr t fun i => ?_
      cases i with
      | zero => rfl
      | succ k => cases k with | zero => rfl | succ j => simp only [liftLinSubst2, liftLinSubst, size0_renLin, h j]
  | .letBang e t, _, _, h => by
      simp only [occExtra0, occExtra0_congr e h, occExtra0_congr t h]

private theorem fullSize_substLin_eq (ρ : Nat → ELLTerm) :
    ∀ t : ELLTerm, fullSize (substLin ρ t) = fullSize t + occExtraFull ρ t
  | .var i => by have h := fullSize_pos (ρ i); simp only [substLin, fullSize, occExtraFull]; omega
  | .unit | .box _ _ => by simp only [substLin, fullSize, occExtraFull, Nat.add_zero]
  | .lam t => by
      have ih := fullSize_substLin_eq (liftLinSubst ρ) t
      simp only [substLin, fullSize, occExtraFull]; omega
  | .tlam t | .tapp t => by
      have ih := fullSize_substLin_eq ρ t
      simp only [substLin, fullSize, occExtraFull]; omega
  | .app t u | .pair t u | .letUnit t u => by
      have h1 := fullSize_substLin_eq ρ t; have h2 := fullSize_substLin_eq ρ u
      simp only [substLin, fullSize, occExtraFull]; omega
  | .letBang e t => by
      have h1 := fullSize_substLin_eq ρ e
      have h2 := fullSize_substLin_eq (shiftBangLinSubst ρ) t
      have hcongr := occExtraFull_congr t (ρ₁ := shiftBangLinSubst ρ) (ρ₂ := ρ)
        (fun i => fullSize_renBang (· + 1) (ρ i))
      simp only [substLin, fullSize, occExtraFull]; omega
  | .letPair p t => by
      have h1 := fullSize_substLin_eq ρ p; have h2 := fullSize_substLin_eq (liftLinSubst2 ρ) t
      simp only [substLin, fullSize, occExtraFull]; omega

private theorem size0_substLin_eq (ρ : Nat → ELLTerm) :
    ∀ t : ELLTerm, size0 (substLin ρ t) = size0 t + occExtra0 ρ t
  | .var i => by have h := size0_pos (ρ i); simp only [substLin, size0, occExtra0]; omega
  | .unit | .box _ _ => by simp only [substLin, size0, occExtra0, Nat.add_zero]
  | .lam t => by
      have ih := size0_substLin_eq (liftLinSubst ρ) t
      simp only [substLin, size0, occExtra0]; omega
  | .tlam t | .tapp t => by
      have ih := size0_substLin_eq ρ t
      simp only [substLin, size0, occExtra0]; omega
  | .app t u | .pair t u | .letUnit t u => by
      have h1 := size0_substLin_eq ρ t; have h2 := size0_substLin_eq ρ u
      simp only [substLin, size0, occExtra0]; omega
  | .letBang e t => by
      have h1 := size0_substLin_eq ρ e
      have h2 := size0_substLin_eq (shiftBangLinSubst ρ) t
      have hcongr := occExtra0_congr t (ρ₁ := shiftBangLinSubst ρ) (ρ₂ := ρ)
        (fun i => size0_renBang (· + 1) (ρ i))
      simp only [substLin, size0, occExtra0]; omega
  | .letPair p t => by
      have h1 := size0_substLin_eq ρ p; have h2 := size0_substLin_eq (liftLinSubst2 ρ) t
      simp only [substLin, size0, occExtra0]; omega

private theorem occExtraFull_eq_finSum :
    ∀ {t : ELLTerm} {n : Nat} (ρ : Nat → ELLTerm),
      LinScoped n t → occExtraFull ρ t = finSum n (fun i => occLin i t * (fullSize (ρ i) - 1))
  | .var j, n, ρ, hj => by
      rw [occExtraFull, ← finSum_single (v := fullSize (ρ j) - 1) hj]
      congr 1; funext i; simp only [occLin]; by_cases h : j = i <;> simp [h]
  | .unit, n, ρ, _ => by
      have h0 : (fun i => occLin i ELLTerm.unit * (fullSize (ρ i) - 1)) = (fun _ => 0) := by
        funext i; simp only [occLin, Nat.zero_mul]
      rw [occExtraFull, h0, finSum_zero]
  | .box xs b, n, ρ, _ => by
      have h0 : (fun i => occLin i (ELLTerm.box xs b) * (fullSize (ρ i) - 1)) = (fun _ => 0) := by
        funext i; simp only [occLin, Nat.zero_mul]
      rw [occExtraFull, h0, finSum_zero]
  | .lam t, n, ρ, h => by
      rw [occExtraFull, occExtraFull_eq_finSum (t := t) (liftLinSubst ρ) h, finSum_succ_shift]
      simp only [liftLinSubst, occLin, fullSize, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
        fullSize_renLin]
  | .tlam t, _, ρ, h => occExtraFull_eq_finSum (t := t) ρ h
  | .tapp t, _, ρ, h => occExtraFull_eq_finSum (t := t) ρ h
  | .app t u, n, ρ, ⟨h1, h2⟩ | .pair t u, n, ρ, ⟨h1, h2⟩
  | .letUnit t u, n, ρ, ⟨h1, h2⟩ | .letBang t u, n, ρ, ⟨h1, h2⟩ => by
      simp only [occExtraFull, occExtraFull_eq_finSum (t := t) ρ h1,
        occExtraFull_eq_finSum (t := u) ρ h2, occLin, Nat.add_mul, finSum_add]
  | .letPair p t, n, ρ, ⟨h1, h2⟩ => by
      simp only [occExtraFull, occExtraFull_eq_finSum (t := p) ρ h1,
        occExtraFull_eq_finSum (t := t) (liftLinSubst2 ρ) h2, occLin, Nat.add_mul, finSum_add]
      congr 1
      rw [finSum_succ_shift, finSum_succ_shift]
      simp only [liftLinSubst2, liftLinSubst, fullSize, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
        fullSize_renLin]

private theorem occExtra0_eq_finSum :
    ∀ {t : ELLTerm} {n : Nat} (ρ : Nat → ELLTerm),
      LinScoped n t → occExtra0 ρ t = finSum n (fun i => occLin i t * (size0 (ρ i) - 1))
  | .var j, n, ρ, hj => by
      rw [occExtra0, ← finSum_single (v := size0 (ρ j) - 1) hj]
      congr 1; funext i; simp only [occLin]; by_cases h : j = i <;> simp [h]
  | .unit, n, ρ, _ => by
      have h0 : (fun i => occLin i ELLTerm.unit * (size0 (ρ i) - 1)) = (fun _ => 0) := by
        funext i; simp only [occLin, Nat.zero_mul]
      rw [occExtra0, h0, finSum_zero]
  | .box xs b, n, ρ, _ => by
      have h0 : (fun i => occLin i (ELLTerm.box xs b) * (size0 (ρ i) - 1)) = (fun _ => 0) := by
        funext i; simp only [occLin, Nat.zero_mul]
      rw [occExtra0, h0, finSum_zero]
  | .lam t, n, ρ, h => by
      rw [occExtra0, occExtra0_eq_finSum (t := t) (liftLinSubst ρ) h, finSum_succ_shift]
      simp only [liftLinSubst, occLin, size0, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
        size0_renLin]
  | .tlam t, _, ρ, h => occExtra0_eq_finSum (t := t) ρ h
  | .tapp t, _, ρ, h => occExtra0_eq_finSum (t := t) ρ h
  | .app t u, n, ρ, ⟨h1, h2⟩ | .pair t u, n, ρ, ⟨h1, h2⟩
  | .letUnit t u, n, ρ, ⟨h1, h2⟩ | .letBang t u, n, ρ, ⟨h1, h2⟩ => by
      simp only [occExtra0, occExtra0_eq_finSum (t := t) ρ h1,
        occExtra0_eq_finSum (t := u) ρ h2, occLin, Nat.add_mul, finSum_add]
  | .letPair p t, n, ρ, ⟨h1, h2⟩ => by
      simp only [occExtra0, occExtra0_eq_finSum (t := p) ρ h1,
        occExtra0_eq_finSum (t := t) (liftLinSubst2 ρ) h2, occLin, Nat.add_mul, finSum_add]
      congr 1
      rw [finSum_succ_shift, finSum_succ_shift]
      simp only [liftLinSubst2, liftLinSubst, size0, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
        size0_renLin]

private theorem finSum_zero_tail (n : Nat) (f : Nat → Nat) (hf : ∀ i, i < n → f (i + 1) = 0) :
    finSum (n + 1) f = f 0 := by
  rw [finSum_succ_shift]
  have hz : finSum n (fun i => f (i + 1)) = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
        simp only [finSum, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]
  omega

private theorem hasType_linScoped {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm}
    {A : ELLTy} (h : HasType Δ Γ t A) : LinScoped Γ.length t :=
  (hasType_scoped h).1

private theorem fullSize_substLin0_of_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {t u : ELLTerm} {A B : ELLTy} (ht : HasType Δ (some A :: Γ) t B) :
    fullSize (substLin0 u t) ≤ fullSize t + fullSize u - 1 := by
  rw [substLin0, fullSize_substLin_eq, occExtraFull_eq_finSum _ (hasType_linScoped ht)]
  simp only [List.length_cons]
  rw [finSum_zero_tail Γ.length _ (fun i _ => by simp only [substLin0Env, fullSize, Nat.sub_self, Nat.mul_zero])]
  have hocc : occLin 0 t ≤ 1 := hasType_occLin_le_one ht 0
  have hmul := Nat.mul_le_mul_right (fullSize u - 1) hocc
  simp only [substLin0Env, Nat.one_mul] at hmul ⊢
  have hu := fullSize_pos u
  omega

private theorem size0_substLin0_of_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {t u : ELLTerm} {A B : ELLTy} (ht : HasType Δ (some A :: Γ) t B) :
    size0 (substLin0 u t) ≤ size0 t + size0 u - 1 := by
  rw [substLin0, size0_substLin_eq, occExtra0_eq_finSum _ (hasType_linScoped ht)]
  simp only [List.length_cons]
  rw [finSum_zero_tail Γ.length _ (fun i _ => by simp only [substLin0Env, size0, Nat.sub_self, Nat.mul_zero])]
  have hocc : occLin 0 t ≤ 1 := hasType_occLin_le_one ht 0
  have hmul := Nat.mul_le_mul_right (size0 u - 1) hocc
  simp only [substLin0Env, Nat.one_mul] at hmul ⊢
  have hu := size0_pos u
  omega

private theorem fullSize_substLin01_of_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {t u v : ELLTerm} {A B C : ELLTy} (ht : HasType Δ (some A :: some B :: Γ) t C) :
    fullSize (substLin01 u v t) ≤ fullSize t + fullSize u + fullSize v - 2 := by
  rw [substLin01, fullSize_substLin_eq, occExtraFull_eq_finSum _ (hasType_linScoped ht)]
  simp only [List.length_cons]
  rw [finSum_succ_shift, finSum_zero_tail Γ.length _
    (fun i _ => by simp only [substLin01Env, fullSize, Nat.sub_self, Nat.mul_zero])]
  have ho0 : occLin 0 t ≤ 1 := hasType_occLin_le_one ht 0
  have ho1 : occLin 1 t ≤ 1 := hasType_occLin_le_one ht 1
  have hm0 := Nat.mul_le_mul_right (fullSize u - 1) ho0
  have hm1 := Nat.mul_le_mul_right (fullSize v - 1) ho1
  simp only [substLin01Env, Nat.one_mul, Nat.zero_add] at hm0 hm1 ⊢
  have hu := fullSize_pos u; have hv := fullSize_pos v
  omega

private theorem size0_substLin01_of_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {t u v : ELLTerm} {A B C : ELLTy} (ht : HasType Δ (some A :: some B :: Γ) t C) :
    size0 (substLin01 u v t) ≤ size0 t + size0 u + size0 v - 2 := by
  rw [substLin01, size0_substLin_eq, occExtra0_eq_finSum _ (hasType_linScoped ht)]
  simp only [List.length_cons]
  rw [finSum_succ_shift, finSum_zero_tail Γ.length _
    (fun i _ => by simp only [substLin01Env, size0, Nat.sub_self, Nat.mul_zero])]
  have ho0 : occLin 0 t ≤ 1 := hasType_occLin_le_one ht 0
  have ho1 : occLin 1 t ≤ 1 := hasType_occLin_le_one ht 1
  have hm0 := Nat.mul_le_mul_right (size0 u - 1) ho0
  have hm1 := Nat.mul_le_mul_right (size0 v - 1) ho1
  simp only [substLin01Env, Nat.one_mul, Nat.zero_add] at hm0 hm1 ⊢
  have hu := size0_pos u; have hv := size0_pos v
  omega

/-! ### Part 1b: Depth-0 Linear + Commuting Normalization (Phase A) -/

/-- Predicate asserting that `t` contains no depth-0 linear `β`-redex (`β_⊸`, `β_⊗`, `β_1`, `β_∀`)
and no depth-0 commuting conversion redex (`letBang` in an eliminator head). -/
def Depth0LinCommNormal : ELLTerm → Prop
  | .var _ | .unit | .box _ _ => True
  | .lam t | .tlam t => Depth0LinCommNormal t
  | .app t u =>
      (∀ t0, t ≠ .lam t0) ∧ (∀ e0 t0, t ≠ .letBang e0 t0) ∧
      Depth0LinCommNormal t ∧ Depth0LinCommNormal u
  | .pair t u => Depth0LinCommNormal t ∧ Depth0LinCommNormal u
  | .letPair p t =>
      (∀ u0 v0, p ≠ .pair u0 v0) ∧ (∀ e0 t0, p ≠ .letBang e0 t0) ∧
      Depth0LinCommNormal p ∧ Depth0LinCommNormal t
  | .letUnit u t =>
      u ≠ .unit ∧ (∀ e0 t0, u ≠ .letBang e0 t0) ∧
      Depth0LinCommNormal u ∧ Depth0LinCommNormal t
  | .tapp t =>
      (∀ t0, t ≠ .tlam t0) ∧ (∀ e0 t0, t ≠ .letBang e0 t0) ∧
      Depth0LinCommNormal t
  | .letBang e t =>
      (∀ e0 t0, e ≠ .letBang e0 t0) ∧
      Depth0LinCommNormal e ∧ Depth0LinCommNormal t

/-- Deterministic depth-0 linear `β` and commuting-conversion step (`stepDepth0LinComm`),
never entering `box` bodies and never firing `β_!`. -/
def stepDepth0LinComm : ELLTerm → Option ELLTerm
  | .var _ | .unit | .box _ _ => none
  | .lam t => (stepDepth0LinComm t).map .lam
  | .app (.lam t) u => some (substLin0 u t)
  | .app (.letBang e t) u => some (.letBang e (.app t (renBang (· + 1) u)))
  | .app t u =>
      match stepDepth0LinComm t with
      | some t' => some (.app t' u)
      | none => (stepDepth0LinComm u).map (.app t)
  | .pair t u =>
      match stepDepth0LinComm t with
      | some t' => some (.pair t' u)
      | none => (stepDepth0LinComm u).map (.pair t)
  | .letPair (.pair u v) t => some (substLin01 u v t)
  | .letPair (.letBang e t) b => some (.letBang e (.letPair t (renBang (· + 1) b)))
  | .letPair p t =>
      match stepDepth0LinComm p with
      | some p' => some (.letPair p' t)
      | none => (stepDepth0LinComm t).map (.letPair p)
  | .letUnit .unit t => some t
  | .letUnit (.letBang e t) b => some (.letBang e (.letUnit t (renBang (· + 1) b)))
  | .letUnit u t =>
      match stepDepth0LinComm u with
      | some u' => some (.letUnit u' t)
      | none => (stepDepth0LinComm t).map (.letUnit u)
  | .tlam t => (stepDepth0LinComm t).map .tlam
  | .tapp (.tlam t) => some t
  | .tapp (.letBang e t) => some (.letBang e (.tapp t))
  | .tapp t => (stepDepth0LinComm t).map .tapp
  | .letBang (.letBang e t) b => some (.letBang e (.letBang t (renBang (liftRen (· + 1)) b)))
  | .letBang e t =>
      match stepDepth0LinComm e with
      | some e' => some (.letBang e' t)
      | none => (stepDepth0LinComm t).map (.letBang e)

private theorem stepDepth0LinComm_app_eq {t u : ELLTerm}
    (hl : ∀ t0, t ≠ .lam t0) (hlb : ∀ e0 t0, t ≠ .letBang e0 t0) :
    stepDepth0LinComm (.app t u) =
      match stepDepth0LinComm t with
      | some t' => some (.app t' u)
      | none => (stepDepth0LinComm u).map (.app t) := by
  cases t <;> first | exact absurd rfl (hl _) | exact absurd rfl (hlb _ _) | rfl

private theorem stepDepth0LinComm_letPair_eq {p t : ELLTerm}
    (hp : ∀ u0 v0, p ≠ .pair u0 v0) (hlb : ∀ e0 t0, p ≠ .letBang e0 t0) :
    stepDepth0LinComm (.letPair p t) =
      match stepDepth0LinComm p with
      | some p' => some (.letPair p' t)
      | none => (stepDepth0LinComm t).map (.letPair p) := by
  cases p <;> first | exact absurd rfl (hp _ _) | exact absurd rfl (hlb _ _) | rfl

private theorem stepDepth0LinComm_letUnit_eq {u t : ELLTerm}
    (hu : u ≠ .unit) (hlb : ∀ e0 t0, u ≠ .letBang e0 t0) :
    stepDepth0LinComm (.letUnit u t) =
      match stepDepth0LinComm u with
      | some u' => some (.letUnit u' t)
      | none => (stepDepth0LinComm t).map (.letUnit u) := by
  cases u <;> first | exact absurd rfl hu | exact absurd rfl (hlb _ _) | rfl

private theorem stepDepth0LinComm_tapp_eq {t : ELLTerm}
    (htl : ∀ t0, t ≠ .tlam t0) (hlb : ∀ e0 t0, t ≠ .letBang e0 t0) :
    stepDepth0LinComm (.tapp t) = (stepDepth0LinComm t).map .tapp := by
  cases t <;> first | exact absurd rfl (htl _) | exact absurd rfl (hlb _ _) | rfl

private theorem stepDepth0LinComm_letBang_eq {e t : ELLTerm}
    (hlb : ∀ e0 t0, e ≠ .letBang e0 t0) :
    stepDepth0LinComm (.letBang e t) =
      match stepDepth0LinComm e with
      | some e' => some (.letBang e' t)
      | none => (stepDepth0LinComm t).map (.letBang e) := by
  cases e <;> first | exact absurd rfl (hlb _ _) | rfl

/-- `stepDepth0LinComm t = none` implies `Depth0LinCommNormal t`. -/
theorem stepDepth0LinComm_none_normal :
    ∀ {t : ELLTerm}, stepDepth0LinComm t = none → Depth0LinCommNormal t
  | .var _, _ | .unit, _ | .box _ _, _ => trivial
  | .lam t, h => by
      rw [stepDepth0LinComm, Option.map_eq_none_iff] at h
      exact stepDepth0LinComm_none_normal (t := t) h
  | .tlam t, h => by
      rw [stepDepth0LinComm, Option.map_eq_none_iff] at h
      exact stepDepth0LinComm_none_normal (t := t) h
  | .pair t u, h => by
      simp only [stepDepth0LinComm] at h
      cases ht : stepDepth0LinComm t with
      | some _ => rw [ht] at h; cases h
      | none =>
          rw [ht, Option.map_eq_none_iff] at h
          exact ⟨stepDepth0LinComm_none_normal ht, stepDepth0LinComm_none_normal h⟩
  | .app t u, h => by
      have hl : ∀ t0, t ≠ .lam t0 := by intro t0 heq; subst heq; cases h
      have hlb : ∀ e0 t0, t ≠ .letBang e0 t0 := by intro e0 t0 heq; subst heq; cases h
      rw [stepDepth0LinComm_app_eq hl hlb] at h
      cases ht : stepDepth0LinComm t with
      | some _ => rw [ht] at h; cases h
      | none =>
          rw [ht, Option.map_eq_none_iff] at h
          exact ⟨hl, hlb, stepDepth0LinComm_none_normal ht, stepDepth0LinComm_none_normal h⟩
  | .letPair p t, h => by
      have hp : ∀ u0 v0, p ≠ .pair u0 v0 := by intro u0 v0 heq; subst heq; cases h
      have hlb : ∀ e0 t0, p ≠ .letBang e0 t0 := by intro e0 t0 heq; subst heq; cases h
      rw [stepDepth0LinComm_letPair_eq hp hlb] at h
      cases hp0 : stepDepth0LinComm p with
      | some _ => rw [hp0] at h; cases h
      | none =>
          rw [hp0, Option.map_eq_none_iff] at h
          exact ⟨hp, hlb, stepDepth0LinComm_none_normal hp0, stepDepth0LinComm_none_normal h⟩
  | .letUnit u t, h => by
      have hu : u ≠ .unit := by intro heq; subst heq; cases h
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := by intro e0 t0 heq; subst heq; cases h
      rw [stepDepth0LinComm_letUnit_eq hu hlb] at h
      cases hu0 : stepDepth0LinComm u with
      | some _ => rw [hu0] at h; cases h
      | none =>
          rw [hu0, Option.map_eq_none_iff] at h
          exact ⟨hu, hlb, stepDepth0LinComm_none_normal hu0, stepDepth0LinComm_none_normal h⟩
  | .tapp t, h => by
      have htl : ∀ t0, t ≠ .tlam t0 := by intro t0 heq; subst heq; cases h
      have hlb : ∀ e0 t0, t ≠ .letBang e0 t0 := by intro e0 t0 heq; subst heq; cases h
      rw [stepDepth0LinComm_tapp_eq htl hlb, Option.map_eq_none_iff] at h
      exact ⟨htl, hlb, stepDepth0LinComm_none_normal h⟩
  | .letBang e t, h => by
      have hlb : ∀ e0 t0, e ≠ .letBang e0 t0 := by intro e0 t0 heq; subst heq; cases h
      rw [stepDepth0LinComm_letBang_eq hlb] at h
      cases he : stepDepth0LinComm e with
      | some _ => rw [he] at h; cases h
      | none =>
          rw [he, Option.map_eq_none_iff] at h
          exact ⟨hlb, stepDepth0LinComm_none_normal he, stepDepth0LinComm_none_normal h⟩

/-- Every `stepDepth0LinComm` step is a valid `ELLStep`, never increases `fullSize`, and either
strictly decreases `size0` or preserves `size0` and `lbCount0` while strictly decreasing
`commPot0`. -/
theorem stepDepth0LinComm_spec :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t t' : ELLTerm} {A : ELLTy},
      HasType Δ Γ t A → stepDepth0LinComm t = some t' →
      ELLStep t t' ∧ fullSize t' ≤ fullSize t ∧
      (size0 t' < size0 t ∨
        (size0 t' = size0 t ∧ lbCount0 t' = lbCount0 t ∧ commPot0 t' < commPot0 t))
  | _, _, .var _, _, _, _, h | _, _, .unit, _, _, _, h | _, _, .box _ _, _, _, _, h => by
      simp only [stepDepth0LinComm] at h; cases h
  | _, _, .lam t, t', _, ht, h => by
      cases ht with
      | lam hb =>
          simp only [stepDepth0LinComm, Option.map_eq_some_iff] at h
          obtain ⟨u', hu', rfl⟩ := h
          obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec hb hu'
          refine ⟨by cases hs with | beta h1 => exact .beta (.lam h1) | comm h1 => exact .comm (.lam h1),
            by simp only [fullSize]; omega, ?_⟩
          rcases hm with hlt | ⟨heq, hlb, hcp⟩
          · exact Or.inl (by simp only [size0]; omega)
          · exact Or.inr ⟨by simp only [size0]; omega, hlb, hcp⟩
  | _, _, .tlam t, t', _, ht, h => by
      cases ht with
      | tlam hb =>
          simp only [stepDepth0LinComm, Option.map_eq_some_iff] at h
          obtain ⟨u', hu', rfl⟩ := h
          obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec hb hu'
          refine ⟨by cases hs with | beta h1 => exact .beta (.tlam h1) | comm h1 => exact .comm (.tlam h1),
            by simp only [fullSize]; omega, ?_⟩
          rcases hm with hlt | ⟨heq, hlb, hcp⟩
          · exact Or.inl (by simp only [size0]; omega)
          · exact Or.inr ⟨by simp only [size0]; omega, hlb, hcp⟩
  | _, _, .pair t u, t', _, ht, h => by
      cases ht with
      | pair _ h1 h2 =>
          simp only [stepDepth0LinComm] at h
          cases hs1 : stepDepth0LinComm t with
          | some t1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h1 hs1
              refine ⟨by cases hs with | beta h0 => exact .beta (.pairL h0) | comm h0 => exact .comm (.pairL h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h
              obtain ⟨u1, hu1, rfl⟩ := h
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h2 hu1
              refine ⟨by cases hs with | beta h0 => exact .beta (.pairR h0) | comm h0 => exact .comm (.pairR h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
  | _, _, .app t u, t', _, ht, h => by
      cases ht with
      | app _ h1 h2 =>
          by_cases hl : ∃ body, t = .lam body
          · obtain ⟨body, rfl⟩ := hl
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            cases h1 with
            | lam hb =>
                have hfs := fullSize_substLin0_of_typed (u := u) hb
                have hs0 := size0_substLin0_of_typed (u := u) hb
                refine ⟨.beta (.betaLam body u), ?_, Or.inl ?_⟩
                · simp only [fullSize]; omega
                · simp only [size0]; omega
          by_cases hlb : ∃ e body, t = .letBang e body
          · obtain ⟨e, body, rfl⟩ := hlb
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            refine ⟨.comm (.commApp e body u), ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
            · simp only [fullSize, fullSize_renBang]; omega
            · simp only [size0, size0_renBang]; omega
            · simp only [lbCount0, lbCount0_renBang]; omega
            · simp only [commPot0, commPot0_renBang, lbCount0]; omega
          rw [stepDepth0LinComm_app_eq (fun b heq => hl ⟨b, heq⟩)
            (fun e b heq => hlb ⟨e, b, heq⟩)] at h
          cases hs1 : stepDepth0LinComm t with
          | some t1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h1 hs1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.appL h0) | comm h0 => exact .comm (.appL h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h
              obtain ⟨u1, hu1, rfl⟩ := h
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h2 hu1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.appR h0) | comm h0 => exact .comm (.appR h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
  | _, _, .letPair p t, t', _, ht, h => by
      cases ht with
      | letPair _ h1 h2 =>
          by_cases hp : ∃ u v, p = .pair u v
          · obtain ⟨u, v, rfl⟩ := hp
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            have hfs := fullSize_substLin01_of_typed (u := u) (v := v) h2
            have hs0 := size0_substLin01_of_typed (u := u) (v := v) h2
            refine ⟨.beta (.betaPair u v t), ?_, Or.inl ?_⟩
            · simp only [fullSize]; omega
            · simp only [size0]; omega
          by_cases hlb : ∃ e body, p = .letBang e body
          · obtain ⟨e, body, rfl⟩ := hlb
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            refine ⟨.comm (.commLetPair e body t), ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
            · simp only [fullSize, fullSize_renBang]; omega
            · simp only [size0, size0_renBang]; omega
            · simp only [lbCount0, lbCount0_renBang]; omega
            · simp only [commPot0, commPot0_renBang, lbCount0]; omega
          rw [stepDepth0LinComm_letPair_eq (fun u v heq => hp ⟨u, v, heq⟩)
            (fun e b heq => hlb ⟨e, b, heq⟩)] at h
          cases hs1 : stepDepth0LinComm p with
          | some p1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h1 hs1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letPairL h0) | comm h0 => exact .comm (.letPairL h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h
              obtain ⟨u1, hu1, rfl⟩ := h
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h2 hu1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letPairR h0) | comm h0 => exact .comm (.letPairR h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
  | _, _, .letUnit u t, t', _, ht, h => by
      cases ht with
      | letUnit _ h1 h2 =>
          by_cases hu : u = .unit
          · subst hu
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            exact ⟨.beta (.betaUnit t), by simp only [fullSize]; omega,
              Or.inl (by simp only [size0]; omega)⟩
          by_cases hlb : ∃ e body, u = .letBang e body
          · obtain ⟨e, body, rfl⟩ := hlb
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            refine ⟨.comm (.commLetUnit e body t), ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
            · simp only [fullSize, fullSize_renBang]; omega
            · simp only [size0, size0_renBang]; omega
            · simp only [lbCount0, lbCount0_renBang]; omega
            · simp only [commPot0, commPot0_renBang, lbCount0]; omega
          rw [stepDepth0LinComm_letUnit_eq hu (fun e b heq => hlb ⟨e, b, heq⟩)] at h
          cases hs1 : stepDepth0LinComm u with
          | some u1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h1 hs1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letUnitL h0) | comm h0 => exact .comm (.letUnitL h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h
              obtain ⟨t1, ht1, rfl⟩ := h
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h2 ht1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letUnitR h0) | comm h0 => exact .comm (.letUnitR h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
  | _, _, .tapp t, t', _, ht, h => by
      cases ht with
      | tapp h1 =>
          by_cases htl : ∃ body, t = .tlam body
          · obtain ⟨body, rfl⟩ := htl
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            exact ⟨.beta (.betaForall body), by simp only [fullSize]; omega,
              Or.inl (by simp only [size0]; omega)⟩
          by_cases hlb : ∃ e body, t = .letBang e body
          · obtain ⟨e, body, rfl⟩ := hlb
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            refine ⟨.comm (.commTApp e body), ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
            · simp only [fullSize]; omega
            · simp only [size0]; omega
            · rfl
            · simp only [commPot0, lbCount0]; omega
          rw [stepDepth0LinComm_tapp_eq (fun b heq => htl ⟨b, heq⟩)
            (fun e b heq => hlb ⟨e, b, heq⟩), Option.map_eq_some_iff] at h
          obtain ⟨t1, ht1, rfl⟩ := h
          obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h1 ht1
          refine ⟨by cases hs with
            | beta h0 => exact .beta (.tapp h0) | comm h0 => exact .comm (.tapp h0),
            by simp only [fullSize]; omega, ?_⟩
          rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
          · exact Or.inl (by simp only [size0]; omega)
          · exact Or.inr ⟨by simp only [size0]; omega, hlb2, by simp only [commPot0]; omega⟩
  | _, _, .letBang e t, t', _, ht, h => by
      cases ht with
      | letBang _ h1 h2 =>
          by_cases hlb : ∃ e0 t0, e = .letBang e0 t0
          · obtain ⟨e0, t0, rfl⟩ := hlb
            simp only [stepDepth0LinComm] at h; injection h with heq; subst heq
            refine ⟨.comm (.commLetBang e0 t0 t), ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
            · simp only [fullSize, fullSize_renBang]; omega
            · simp only [size0, size0_renBang]; omega
            · simp only [lbCount0, lbCount0_renBang]; omega
            · simp only [commPot0, commPot0_renBang, lbCount0]; omega
          rw [stepDepth0LinComm_letBang_eq (fun e0 t0 heq => hlb ⟨e0, t0, heq⟩)] at h
          cases hs1 : stepDepth0LinComm e with
          | some e1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h1 hs1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letBangL h0) | comm h0 => exact .comm (.letBangL h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h
              obtain ⟨t1, ht1, rfl⟩ := h
              obtain ⟨hs, hfs, hm⟩ := stepDepth0LinComm_spec h2 ht1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letBangR h0) | comm h0 => exact .comm (.letBangR h0),
                by simp only [fullSize]; omega, ?_⟩
              rcases hm with hlt | ⟨hsz, hlb2, hcp⟩
              · exact Or.inl (by simp only [size0]; omega)
              · exact Or.inr ⟨by simp only [size0]; omega, by simp only [lbCount0]; omega,
                  by simp only [commPot0]; omega⟩

/-! ### Part 1c: Outermost Depth-0 `β_!` Normalization (Phase B) -/

/-- Deterministic outermost depth-0 `β_!` step (`stepDepth0BetaBang`), firing a `letBang (box _ _) _`
redex before descending into its body and never entering `box` bodies. -/
def stepDepth0BetaBang : ELLTerm → Option ELLTerm
  | .var _ | .unit | .box _ _ => none
  | .lam t => (stepDepth0BetaBang t).map .lam
  | .app t u =>
      match stepDepth0BetaBang t with
      | some t' => some (.app t' u)
      | none => (stepDepth0BetaBang u).map (.app t)
  | .pair t u =>
      match stepDepth0BetaBang t with
      | some t' => some (.pair t' u)
      | none => (stepDepth0BetaBang u).map (.pair t)
  | .letPair p t =>
      match stepDepth0BetaBang p with
      | some p' => some (.letPair p' t)
      | none => (stepDepth0BetaBang t).map (.letPair p)
  | .letUnit u t =>
      match stepDepth0BetaBang u with
      | some u' => some (.letUnit u' t)
      | none => (stepDepth0BetaBang t).map (.letUnit u)
  | .tlam t => (stepDepth0BetaBang t).map .tlam
  | .tapp t => (stepDepth0BetaBang t).map .tapp
  | .letBang (.box xs body) t => some (substBang0 xs body t)
  | .letBang e t =>
      match stepDepth0BetaBang e with
      | some e' => some (.letBang e' t)
      | none => (stepDepth0BetaBang t).map (.letBang e)

/-- Number of active depth-0 `letBang (box _ _) _` redexes in `t`. -/
def activeBetaBangCount : ELLTerm → Nat
  | .var _ | .unit | .box _ _ => 0
  | .lam t | .tlam t | .tapp t => activeBetaBangCount t
  | .app t u | .pair t u | .letPair t u | .letUnit t u =>
      activeBetaBangCount t + activeBetaBangCount u
  | .letBang (.box _ _) t => 1 + activeBetaBangCount t
  | .letBang e t => activeBetaBangCount e + activeBetaBangCount t

/-- Maximum `occBang 0 u` over all active depth-0 `letBang (box _ _) u` redexes in `t`. -/
def activeMaxOcc0 : ELLTerm → Nat
  | .var _ | .unit | .box _ _ => 0
  | .lam t | .tlam t | .tapp t => activeMaxOcc0 t
  | .app t u | .pair t u | .letPair t u | .letUnit t u =>
      max (activeMaxOcc0 t) (activeMaxOcc0 u)
  | .letBang (.box _ _) u => max (occBang 0 u) (activeMaxOcc0 u)
  | .letBang e u => max (activeMaxOcc0 e) (activeMaxOcc0 u)

private theorem stepDepth0BetaBang_letBang_eq {e t : ELLTerm} (hb : ∀ xs b, e ≠ .box xs b) :
    stepDepth0BetaBang (.letBang e t) =
      match stepDepth0BetaBang e with
      | some e' => some (.letBang e' t)
      | none => (stepDepth0BetaBang t).map (.letBang e) := by
  cases e <;> first | exact absurd rfl (hb _ _) | rfl

private theorem activeBetaBangCount_letBang_eq {e t : ELLTerm} (hb : ∀ xs b, e ≠ .box xs b) :
    activeBetaBangCount (.letBang e t) = activeBetaBangCount e + activeBetaBangCount t := by
  cases e <;> first | exact absurd rfl (hb _ _) | rfl

private theorem activeMaxOcc0_letBang_eq {e t : ELLTerm} (hb : ∀ xs b, e ≠ .box xs b) :
    activeMaxOcc0 (.letBang e t) = max (activeMaxOcc0 e) (activeMaxOcc0 t) := by
  cases e <;> first | exact absurd rfl (hb _ _) | rfl

/-- `activeBetaBangCount t` never exceeds `size0 t`. -/
theorem activeBetaBangCount_le_size0 : ∀ t : ELLTerm, activeBetaBangCount t ≤ size0 t
  | .var _ | .unit | .box _ _ => Nat.zero_le _
  | .lam t | .tlam t | .tapp t =>
      Nat.le_trans (activeBetaBangCount_le_size0 t) (Nat.le_succ _)
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      have h1 := activeBetaBangCount_le_size0 t; have h2 := activeBetaBangCount_le_size0 u
      simp only [activeBetaBangCount, size0]; omega
  | .letBang e t => by
      by_cases hbx : ∃ xs b, e = .box xs b
      · obtain ⟨xs, b, rfl⟩ := hbx
        have h2 := activeBetaBangCount_le_size0 t
        simp only [activeBetaBangCount, size0]; omega
      · rw [activeBetaBangCount_letBang_eq (fun xs b heq => hbx ⟨xs, b, heq⟩)]
        have h1 := activeBetaBangCount_le_size0 e
        have h2 := activeBetaBangCount_le_size0 t
        simp only [size0]; omega

/-- `activeMaxOcc0 t` never exceeds `fullSize t`. -/
theorem activeMaxOcc0_le_fullSize : ∀ t : ELLTerm, activeMaxOcc0 t ≤ fullSize t
  | .var _ | .unit | .box _ _ => Nat.zero_le _
  | .lam t | .tlam t | .tapp t =>
      Nat.le_trans (activeMaxOcc0_le_fullSize t) (Nat.le_succ _)
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      have h1 := activeMaxOcc0_le_fullSize t; have h2 := activeMaxOcc0_le_fullSize u
      simp only [activeMaxOcc0, fullSize]; omega
  | .letBang e t => by
      by_cases hbx : ∃ xs b, e = .box xs b
      · obtain ⟨xs, b, rfl⟩ := hbx
        have h1 := occBang_le_fullSize 0 t; have h2 := activeMaxOcc0_le_fullSize t
        simp only [activeMaxOcc0, fullSize]; omega
      · rw [activeMaxOcc0_letBang_eq (fun xs b heq => hbx ⟨xs, b, heq⟩)]
        have h1 := activeMaxOcc0_le_fullSize e
        have h2 := activeMaxOcc0_le_fullSize t
        simp only [fullSize]; omega

private def termHeadTag : ELLTerm → Nat
  | .var _ => 0 | .lam _ => 1 | .app _ _ => 2 | .pair _ _ => 3 | .letPair _ _ => 4
  | .unit => 5 | .letUnit _ _ => 6 | .tlam _ => 7 | .tapp _ => 8 | .box _ _ => 9 | .letBang _ _ => 10

private theorem termHeadTag_eq_inv {u v : ELLTerm} (h : termHeadTag v = termHeadTag u) :
    ((∀ t0, u ≠ .lam t0) → ∀ t0, v ≠ .lam t0) ∧
    ((∀ u0 w0, u ≠ .pair u0 w0) → ∀ u0 w0, v ≠ .pair u0 w0) ∧
    (u ≠ .unit → v ≠ .unit) ∧
    ((∀ t0, u ≠ .tlam t0) → ∀ t0, v ≠ .tlam t0) ∧
    ((∀ e0 t0, u ≠ .letBang e0 t0) → ∀ e0 t0, v ≠ .letBang e0 t0) ∧
    ((∀ xs b, u ≠ .box xs b) → ∀ xs b, v ≠ .box xs b) := by
  refine ⟨fun hu t0 hv => by subst hv; cases u <;> (simp [termHeadTag] at h; try exact hu _ rfl),
    fun hu u0 w0 hv => by subst hv; cases u <;> (simp [termHeadTag] at h; try exact hu _ _ rfl),
    fun hu hv => by subst hv; cases u <;> (simp [termHeadTag] at h; try exact hu rfl),
    fun hu t0 hv => by subst hv; cases u <;> (simp [termHeadTag] at h; try exact hu _ rfl),
    fun hu e0 t0 hv => by subst hv; cases u <;> (simp [termHeadTag] at h; try exact hu _ _ rfl),
    fun hu xs b hv => by subst hv; cases u <;> (simp [termHeadTag] at h; try exact hu _ _ rfl)⟩

private theorem substBangPar_preserves_tag (θ : Nat → Sum Nat (List Nat × ELLTerm)) (t : ELLTerm) :
    termHeadTag (substBangPar θ t) = termHeadTag t := by
  cases t <;> rfl

private theorem substBangPar_preserves_linCommNormal (θ : Nat → Sum Nat (List Nat × ELLTerm))
    {t : ELLTerm} : Depth0LinCommNormal t → Depth0LinCommNormal (substBangPar θ t) := by
  induction t generalizing θ with
  | var _ | unit | box _ _ => intro _; trivial
  | lam _ ih | tlam _ ih => exact ih θ
  | pair _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 θ h1, ih2 θ h2⟩
  | app t u ih1 ih2 =>
      intro ⟨hl, hlb, h1, h2⟩
      have htag := termHeadTag_eq_inv (substBangPar_preserves_tag θ t)
      exact ⟨htag.1 hl, htag.2.2.2.2.1 hlb, ih1 θ h1, ih2 θ h2⟩
  | letPair p t ih1 ih2 =>
      intro ⟨hp, hlb, h1, h2⟩
      have htag := termHeadTag_eq_inv (substBangPar_preserves_tag θ p)
      exact ⟨htag.2.1 hp, htag.2.2.2.2.1 hlb, ih1 θ h1, ih2 θ h2⟩
  | letUnit u t ih1 ih2 =>
      intro ⟨hu, hlb, h1, h2⟩
      have htag := termHeadTag_eq_inv (substBangPar_preserves_tag θ u)
      exact ⟨htag.2.2.1 hu, htag.2.2.2.2.1 hlb, ih1 θ h1, ih2 θ h2⟩
  | tapp t ih =>
      intro ⟨htl, hlb, h1⟩
      have htag := termHeadTag_eq_inv (substBangPar_preserves_tag θ t)
      exact ⟨htag.2.2.2.1 htl, htag.2.2.2.2.1 hlb, ih θ h1⟩
  | letBang e t ih1 ih2 =>
      intro ⟨hlb, h1, h2⟩
      have htag := termHeadTag_eq_inv (substBangPar_preserves_tag θ e)
      exact ⟨htag.2.2.2.2.1 hlb, ih1 θ h1, ih2 (liftBangSubst θ) h2⟩

private theorem activeBetaBangCount_substBangPar (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (t : ELLTerm) : activeBetaBangCount (substBangPar θ t) = activeBetaBangCount t := by
  induction t generalizing θ with
  | var _ | unit | box _ _ => rfl
  | lam _ ih | tlam _ ih | tapp _ ih => exact ih θ
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | letPair _ _ ih1 ih2 | letUnit _ _ ih1 ih2 =>
      simp only [substBangPar, activeBetaBangCount, ih1 θ, ih2 θ]
  | letBang e t ih1 ih2 =>
      by_cases hbx : ∃ xs body, e = .box xs body
      · obtain ⟨xs, body, rfl⟩ := hbx
        simp only [substBangPar, activeBetaBangCount, ih2 (liftBangSubst θ)]
      · have hnbx : ∀ xs body, e ≠ .box xs body := fun xs body heq => hbx ⟨xs, body, heq⟩
        have hnbx' : ∀ xs body, substBangPar θ e ≠ .box xs body :=
          (termHeadTag_eq_inv (substBangPar_preserves_tag θ e)).2.2.2.2.2 hnbx
        simp only [substBangPar]
        rw [activeBetaBangCount_letBang_eq hnbx', activeBetaBangCount_letBang_eq hnbx,
          ih1 θ, ih2 (liftBangSubst θ)]

private theorem count_expandBangListAux_zero_lt (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (k : Nat) (hθ : ∀ y, match θ y with
      | .inl y' => (y' = k) ↔ (y = k)
      | .inr (xs, _) => y ≠ k ∧ k ∉ xs) :
    ∀ (off : Nat) (ys : List Nat),
      (expandBangListAux θ off ys).1.count k = ys.count k
  | _, [] => rfl
  | off, y :: ys => by
      simp only [expandBangListAux]
      have hy := hθ y
      cases h : θ y with
      | inl y' =>
          rw [h] at hy
          dsimp only
          have ih := count_expandBangListAux_zero_lt θ k hθ (off + 1) ys
          simp only [List.count_cons, ih]
          by_cases h1 : y = k
          · have h2 : y' = k := hy.mpr h1
            simp [h1, h2]
          · have h2 : y' ≠ k := fun heq => h1 (hy.mp heq)
            simp [h1, h2]
      | inr p =>
          rcases p with ⟨xs, body⟩
          rw [h] at hy
          dsimp only
          have ih := count_expandBangListAux_zero_lt θ k hθ (off + xs.length) ys
          have hxs0 : xs.count k = 0 := List.count_eq_zero.mpr hy.2
          simp only [List.count_append, List.count_cons, ih, hxs0]
          have hne : (y == k) = false := beq_false_of_ne hy.1
          simp [hne]

private theorem liftBangSubst_preserves_occBang_lt (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (m : Nat) (t : ELLTerm)
    (h : ∀ y, match θ y with
      | .inl y' => (y' = m) ↔ (y = m)
      | .inr (xs, _) => y ≠ m ∧ m ∉ xs) :
    occBang m (substBangPar θ t) = occBang m t := by
  induction t generalizing θ m with
  | var _ | unit => rfl
  | lam _ ih | tlam _ ih | tapp _ ih => exact ih θ m h
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | letPair _ _ ih1 ih2 | letUnit _ _ ih1 ih2 =>
      simp only [substBangPar, occBang, ih1 θ m h, ih2 θ m h]
  | box xs _ => exact count_expandBangListAux_zero_lt θ m h 0 xs
  | letBang e t ih1 ih2 =>
      have h1 := ih1 θ m h
      have h2 := ih2 (liftBangSubst θ) (m + 1) (fun y => by
        cases y with
        | zero => simp only [liftBangSubst]
        | succ j =>
            have hj := h j
            simp only [liftBangSubst]
            cases hj' : θ j with
            | inl y' =>
                rw [hj'] at hj
                exact ⟨fun heq => by omega, fun heq => by omega⟩
            | inr p =>
                rcases p with ⟨xs, b⟩
                rw [hj'] at hj
                refine ⟨fun heq => hj.1 (by omega), fun hmem => ?_⟩
                obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
                have hxm : x = m := by omega
                exact hj.2 (hxm ▸ hx))
      simp only [substBangPar, occBang, h1, h2]

private theorem activeMaxOcc0_substBangPar (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (t : ELLTerm) : activeMaxOcc0 (substBangPar θ t) = activeMaxOcc0 t := by
  induction t generalizing θ with
  | var _ | unit | box _ _ => rfl
  | lam _ ih | tlam _ ih | tapp _ ih => exact ih θ
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | letPair _ _ ih1 ih2 | letUnit _ _ ih1 ih2 =>
      simp only [substBangPar, activeMaxOcc0, ih1 θ, ih2 θ]
  | letBang e t ih1 ih2 =>
      by_cases hbx : ∃ xs body, e = .box xs body
      · obtain ⟨xs, body, rfl⟩ := hbx
        have hocc : occBang 0 (substBangPar (liftBangSubst θ) t) = occBang 0 t := by
          refine liftBangSubst_preserves_occBang_lt (liftBangSubst θ) 0 t (fun y => ?_)
          cases y with
          | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
          | succ j =>
              simp only [liftBangSubst]
              cases θ j with
              | inl y' => exact ⟨fun h0 => by omega, fun h0 => by omega⟩
              | inr p =>
                  refine ⟨fun h0 => by omega, fun hmem => ?_⟩
                  obtain ⟨x, _, heq⟩ := List.mem_map.mp hmem
                  omega
        simp only [substBangPar, activeMaxOcc0, hocc, ih2 (liftBangSubst θ)]
      · have hnbx : ∀ xs body, e ≠ .box xs body := fun xs body heq => hbx ⟨xs, body, heq⟩
        have hnbx' : ∀ xs body, substBangPar θ e ≠ .box xs body :=
          (termHeadTag_eq_inv (substBangPar_preserves_tag θ e)).2.2.2.2.2 hnbx
        simp only [substBangPar]
        rw [activeMaxOcc0_letBang_eq hnbx', activeMaxOcc0_letBang_eq hnbx,
          ih1 θ, ih2 (liftBangSubst θ)]

private theorem fullSize_substBangPar_single_le {xs : List Nat} {body : ELLTerm} :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
      (k : Nat) (θ : Nat → Sum Nat (List Nat × ELLTerm)),
      HasType Δ Γ t A →
      (∀ y, if y = k then θ y = .inr (xs.map (· + k), body) else ∃ z, θ y = .inl z) →
      fullSize (substBangPar θ t) ≤ fullSize t + occBang k t * fullSize (.box xs body) := by
  intro Δ Γ t A k θ ht hθ
  induction ht generalizing k θ with
  | var _ | unit => simp only [substBangPar, occBang, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | lam _ ih | tlam _ ih | tapp _ ih =>
      have h1 := ih k θ hθ; simp only [substBangPar, fullSize, occBang] at h1 ⊢; omega
  | app _ _ _ ih1 ih2 | pair _ _ _ ih1 ih2 | letPair _ _ _ ih1 ih2 | letUnit _ _ _ ih1 ih2 =>
      have h1 := ih1 k θ hθ; have h2 := ih2 k θ hθ
      simp only [substBangPar, fullSize, occBang, Nat.add_mul] at h1 h2 ⊢; omega
  | letBang _ _ _ ih1 ih2 =>
      have h1 := ih1 k θ hθ
      have h2 := ih2 (k + 1) (liftBangSubst θ) (fun y => by
        cases y with
        | zero => simp only [liftBangSubst]; exact ⟨0, rfl⟩
        | succ j =>
            have hj := hθ j
            simp only [liftBangSubst]
            by_cases hjk : j = k
            · have hjk' : j + 1 = k + 1 := by omega
              simp only [hjk, ↓reduceIte] at hj
              simp only [hjk', ↓reduceIte]
              rw [hjk, hj]; simp only [List.map_map]
              refine congrArg (fun l => Sum.inr (l, body))
                (List.map_congr_left fun x _ => by dsimp; omega)
            · have hjk' : j + 1 ≠ k + 1 := by omega
              simp only [hjk, ↓reduceIte] at hj
              simp only [hjk', ↓reduceIte]
              obtain ⟨z, hz⟩ := hj
              exact ⟨z + 1, by rw [hz]⟩)
      simp only [substBangPar, fullSize, occBang, Nat.add_mul] at h1 h2 ⊢; omega
  | @box _ _ ys As body0 _ hfa hbody _ =>
      simp only [substBangPar, fullSize, occBang]
      have hlen_ys : ys.length = As.length := hfa.length_eq
      have hsc_b : LinScoped ys.length body0 := by
        have := hasType_linScoped hbody; rw [List.length_map, ← hlen_ys] at this; exact this
      have hocc_le : ∀ i, occLin i body0 ≤ 1 := hasType_occLin_le_one hbody
      have hexp : ∀ (off : Nat) (zs : List Nat),
          let r := expandBangListAux θ off zs
          r.1.length ≤ zs.length + zs.count k * xs.length ∧
          finSum zs.length (fun i => fullSize (listToLinSubst r.2.1 i) - 1) =
            zs.count k * (fullSize body - 1) := by
        intro off zs
        induction zs generalizing off with
        | nil =>
            simp only [expandBangListAux, List.length_nil, List.count_nil, Nat.zero_mul,
              Nat.add_zero, Nat.le_refl, true_and]; rfl
        | cons z zs ihz =>
            simp only [expandBangListAux]
            have hz := hθ z
            by_cases hzk : z = k
            · subst hzk
              simp only [↓reduceIte] at hz
              rw [hz]; dsimp only
              have h1 := ihz (off + (xs.map (· + z)).length)
              rcases hr : expandBangListAux θ (off + (xs.map (· + z)).length) zs with ⟨a, b, c⟩
              rw [hr] at h1; dsimp only at h1 ⊢
              simp only [List.length_append, List.length_map, List.length_cons,
                List.count_cons_self, Nat.succ_mul]
              refine ⟨by omega, ?_⟩
              rw [finSum_succ_shift]
              simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some, fullSize_renLin]
              have hblen : b.length = zs.length := by
                have := (expandBangListAux_lengths θ (off + (xs.map (· + z)).length) zs).1
                rw [hr] at this; exact this
              let row : List ELLTerm := renLin (· + off) body :: b
              have htail : finSum zs.length (fun i =>
                  fullSize (row[i + 1]?.getD (.var (i + 1))) - 1) =
                  finSum zs.length (fun i => fullSize (listToLinSubst b i) - 1) :=
                finSum_congr zs.length fun i hi => by
                  simp only [row, List.getElem?_cons_succ, listToLinSubst]
                  cases hg : b[i]? with
                  | none => exfalso; have := List.getElem?_eq_none_iff.mp hg; omega
                  | some _ => rfl
              rw [htail, h1.2]
              have hadd_m : (List.count z zs + 1) * (fullSize body - 1) =
                  fullSize body - 1 + List.count z zs * (fullSize body - 1) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            · simp only [hzk, ↓reduceIte] at hz
              obtain ⟨w, hw⟩ := hz
              rw [hw]; dsimp only
              have h1 := ihz (off + 1)
              rcases hr : expandBangListAux θ (off + 1) zs with ⟨a, b, c⟩
              rw [hr] at h1; dsimp only at h1 ⊢
              have hcnt : (z :: zs).count k = zs.count k := by
                rw [List.count_cons, beq_false_of_ne hzk]; simp
              simp only [List.length_cons, hcnt]
              refine ⟨by omega, ?_⟩
              rw [finSum_succ_shift]
              simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some, fullSize,
                Nat.sub_self, Nat.zero_add]
              have hblen : b.length = zs.length := by
                have := (expandBangListAux_lengths θ (off + 1) zs).1
                rw [hr] at this; exact this
              let row : List ELLTerm := ELLTerm.var off :: b
              have htail : finSum zs.length (fun i =>
                  fullSize (row[i + 1]?.getD (.var (i + 1))) - 1) =
                  finSum zs.length (fun i => fullSize (listToLinSubst b i) - 1) :=
                finSum_congr zs.length fun i hi => by
                  simp only [row, List.getElem?_cons_succ, listToLinSubst]
                  cases hg : b[i]? with
                  | none => exfalso; have := List.getElem?_eq_none_iff.mp hg; omega
                  | some _ => rfl
              rw [htail, h1.2]
      have he0 := hexp 0 ys
      rcases hr : expandBangListAux θ 0 ys with ⟨a, b, c⟩
      rw [hr] at he0; dsimp only at he0 ⊢
      rw [fullSize_substLin_eq, occExtraFull_eq_finSum _ hsc_b]
      have hsum_le : finSum ys.length (fun i => occLin i body0 * (fullSize (listToLinSubst b i) - 1)) ≤
          finSum ys.length (fun i => fullSize (listToLinSubst b i) - 1) :=
        finSum_le ys.length fun i _ =>
          Nat.le_trans (Nat.mul_le_mul_right _ (hocc_le i)) (by omega)
      rw [he0.2] at hsum_le
      have hmul : ys.count k * (xs.length + fullSize body + 1) =
          ys.count k * xs.length + ys.count k * fullSize body + ys.count k := by
        simp only [Nat.mul_add, Nat.mul_one]
      have hsub_le : ys.count k * (fullSize body - 1) ≤ ys.count k * fullSize body :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega

/-- Exact size growth bound for a single `β_!` substitution on a well-typed term:
`fullSize (substBang0 xs body t) ≤ fullSize t + occBang 0 t * fullSize (.box xs body)`. -/
theorem fullSize_substBang0_le {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {xs : List Nat} {body t : ELLTerm} {A B : ELLTy}
    (ht : HasType (A :: Δ) Γ t B) :
    fullSize (substBang0 xs body t) ≤ fullSize t + occBang 0 t * fullSize (.box xs body) := by
  refine fullSize_substBangPar_single_le 0 (substBang0Env xs body) ht (fun y => ?_)
  cases y with
  | zero =>
      simp only [↓reduceIte, substBang0Env]
      have hm : xs.map (· + 0) = xs := by
        have : (fun x => x + 0) = id := funext Nat.add_zero
        rw [this, List.map_id]
      rw [hm]
  | succ j => exact ⟨j, rfl⟩

private theorem stepDepth0BetaBang_preserves_tag :
    ∀ {t t' : ELLTerm}, (∀ e0 t0, t ≠ .letBang e0 t0) →
      stepDepth0BetaBang t = some t' → termHeadTag t' = termHeadTag t
  | .letBang _ _, _, hnlb, _ => absurd rfl (hnlb _ _)
  | .var _, _, _, h | .unit, _, _, h | .box _ _, _, _, h => by
      simp only [stepDepth0BetaBang] at h; cases h
  | .lam _, _, _, h | .tlam _, _, _, h | .tapp _, _, _, h => by
      simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
  | .app t _, _, _, h | .pair t _, _, _, h | .letPair t _, _, _, h | .letUnit t _, _, _, h => by
      simp only [stepDepth0BetaBang] at h
      cases h1 : stepDepth0BetaBang t with
      | some _ => rw [h1] at h; injection h with heq; subst heq; rfl
      | none => rw [h1, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl

/-- Every `stepDepth0BetaBang` step on a well-typed `Depth0LinCommNormal` term:
(1) is a valid `ELLStep`, (2) preserves `Depth0LinCommNormal`, (3) strictly decreases
`activeBetaBangCount` by `1`, (4) never increases `activeMaxOcc0`, and (5) multiplies `fullSize`
by at most `activeMaxOcc0 t + 1`. -/
theorem stepDepth0BetaBang_spec :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t t' : ELLTerm} {A : ELLTy},
      HasType Δ Γ t A → Depth0LinCommNormal t → stepDepth0BetaBang t = some t' →
      ELLStep t t' ∧ Depth0LinCommNormal t' ∧
      activeBetaBangCount t' + 1 = activeBetaBangCount t ∧
      activeMaxOcc0 t' ≤ activeMaxOcc0 t ∧
      fullSize t' ≤ (activeMaxOcc0 t + 1) * fullSize t
  | _, _, .var _, _, _, _, _, h | _, _, .unit, _, _, _, _, h | _, _, .box _ _, _, _, _, _, h => by
      simp only [stepDepth0BetaBang] at h; cases h
  | _, _, .lam t, t', _, ht, hn, h => by
      cases ht with
      | lam hb =>
          simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
          obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec hb hn hu'
          refine ⟨by cases hs with | beta h0 => exact .beta (.lam h0) | comm h0 => exact .comm (.lam h0),
            hn', hc, hm, ?_⟩
          simp only [fullSize, activeMaxOcc0, Nat.mul_add, Nat.mul_one] at hfs ⊢; omega
  | _, _, .tlam t, t', _, ht, hn, h => by
      cases ht with
      | tlam hb =>
          simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
          obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec hb hn hu'
          refine ⟨by cases hs with | beta h0 => exact .beta (.tlam h0) | comm h0 => exact .comm (.tlam h0),
            hn', hc, hm, ?_⟩
          simp only [fullSize, activeMaxOcc0, Nat.mul_add, Nat.mul_one] at hfs ⊢; omega
  | _, _, .tapp t, t', _, ht, hn, h => by
      cases ht with
      | tapp hb =>
          simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
          obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec hb hn.2.2 hu'
          have htag := termHeadTag_eq_inv (stepDepth0BetaBang_preserves_tag hn.2.1 hu')
          refine ⟨by cases hs with | beta h0 => exact .beta (.tapp h0) | comm h0 => exact .comm (.tapp h0),
            ⟨htag.2.2.2.1 hn.1, htag.2.2.2.2.1 hn.2.1, hn'⟩, hc, hm, ?_⟩
          simp only [fullSize, activeMaxOcc0, Nat.mul_add, Nat.mul_one] at hfs ⊢; omega
  | _, _, .pair t u, t', _, ht, hn, h => by
      cases ht with
      | pair _ h1 h2 =>
          simp only [stepDepth0BetaBang] at h
          cases hs1 : stepDepth0BetaBang t with
          | some t1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h1 hn.1 hs1
              refine ⟨by cases hs with | beta h0 => exact .beta (.pairL h0) | comm h0 => exact .comm (.pairL h0),
                ⟨hn', hn.2⟩, by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 t + 1) * fullSize t ≤
                  (max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1) * fullSize t :=
                Nat.mul_le_mul_right _ (by omega)
              have hu1 := Nat.le_mul_of_pos_left (fullSize u)
                (show 1 ≤ max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle hu1 ⊢; omega
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h2 hn.2 hu1
              refine ⟨by cases hs with | beta h0 => exact .beta (.pairR h0) | comm h0 => exact .comm (.pairR h0),
                ⟨hn.1, hn'⟩, by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 u + 1) * fullSize u ≤
                  (max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1) * fullSize u :=
                Nat.mul_le_mul_right _ (by omega)
              have ht1 := Nat.le_mul_of_pos_left (fullSize t)
                (show 1 ≤ max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle ht1 ⊢; omega
  | _, _, .app t u, t', _, ht, hn, h => by
      cases ht with
      | app _ h1 h2 =>
          simp only [stepDepth0BetaBang] at h
          cases hs1 : stepDepth0BetaBang t with
          | some t1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h1 hn.2.2.1 hs1
              have htag := termHeadTag_eq_inv (stepDepth0BetaBang_preserves_tag hn.2.1 hs1)
              refine ⟨by cases hs with | beta h0 => exact .beta (.appL h0) | comm h0 => exact .comm (.appL h0),
                ⟨htag.1 hn.1, htag.2.2.2.2.1 hn.2.1, hn', hn.2.2.2⟩,
                by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 t + 1) * fullSize t ≤
                  (max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1) * fullSize t :=
                Nat.mul_le_mul_right _ (by omega)
              have hu1 := Nat.le_mul_of_pos_left (fullSize u)
                (show 1 ≤ max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle hu1 ⊢; omega
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h2 hn.2.2.2 hu1
              refine ⟨by cases hs with | beta h0 => exact .beta (.appR h0) | comm h0 => exact .comm (.appR h0),
                ⟨hn.1, hn.2.1, hn.2.2.1, hn'⟩, by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 u + 1) * fullSize u ≤
                  (max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1) * fullSize u :=
                Nat.mul_le_mul_right _ (by omega)
              have ht1 := Nat.le_mul_of_pos_left (fullSize t)
                (show 1 ≤ max (activeMaxOcc0 t) (activeMaxOcc0 u) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle ht1 ⊢; omega
  | _, _, .letPair p t, t', _, ht, hn, h => by
      cases ht with
      | letPair _ h1 h2 =>
          simp only [stepDepth0BetaBang] at h
          cases hs1 : stepDepth0BetaBang p with
          | some p1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h1 hn.2.2.1 hs1
              have htag := termHeadTag_eq_inv (stepDepth0BetaBang_preserves_tag hn.2.1 hs1)
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letPairL h0) | comm h0 => exact .comm (.letPairL h0),
                ⟨htag.2.1 hn.1, htag.2.2.2.2.1 hn.2.1, hn', hn.2.2.2⟩,
                by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 p + 1) * fullSize p ≤
                  (max (activeMaxOcc0 p) (activeMaxOcc0 t) + 1) * fullSize p :=
                Nat.mul_le_mul_right _ (by omega)
              have ht1 := Nat.le_mul_of_pos_left (fullSize t)
                (show 1 ≤ max (activeMaxOcc0 p) (activeMaxOcc0 t) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle ht1 ⊢; omega
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h2 hn.2.2.2 ht1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letPairR h0) | comm h0 => exact .comm (.letPairR h0),
                ⟨hn.1, hn.2.1, hn.2.2.1, hn'⟩, by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 t + 1) * fullSize t ≤
                  (max (activeMaxOcc0 p) (activeMaxOcc0 t) + 1) * fullSize t :=
                Nat.mul_le_mul_right _ (by omega)
              have hp1 := Nat.le_mul_of_pos_left (fullSize p)
                (show 1 ≤ max (activeMaxOcc0 p) (activeMaxOcc0 t) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle hp1 ⊢; omega
  | _, _, .letUnit u t, t', _, ht, hn, h => by
      cases ht with
      | letUnit _ h1 h2 =>
          simp only [stepDepth0BetaBang] at h
          cases hs1 : stepDepth0BetaBang u with
          | some u1 =>
              rw [hs1] at h; injection h with heq; subst heq
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h1 hn.2.2.1 hs1
              have htag := termHeadTag_eq_inv (stepDepth0BetaBang_preserves_tag hn.2.1 hs1)
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letUnitL h0) | comm h0 => exact .comm (.letUnitL h0),
                ⟨htag.2.2.1 hn.1, htag.2.2.2.2.1 hn.2.1, hn', hn.2.2.2⟩,
                by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 u + 1) * fullSize u ≤
                  (max (activeMaxOcc0 u) (activeMaxOcc0 t) + 1) * fullSize u :=
                Nat.mul_le_mul_right _ (by omega)
              have ht1 := Nat.le_mul_of_pos_left (fullSize t)
                (show 1 ≤ max (activeMaxOcc0 u) (activeMaxOcc0 t) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle ht1 ⊢; omega
          | none =>
              rw [hs1, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
              obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h2 hn.2.2.2 ht1
              refine ⟨by cases hs with
                | beta h0 => exact .beta (.letUnitR h0) | comm h0 => exact .comm (.letUnitR h0),
                ⟨hn.1, hn.2.1, hn.2.2.1, hn'⟩, by simp only [activeBetaBangCount]; omega,
                by simp only [activeMaxOcc0]; omega, ?_⟩
              have hle : (activeMaxOcc0 t + 1) * fullSize t ≤
                  (max (activeMaxOcc0 u) (activeMaxOcc0 t) + 1) * fullSize t :=
                Nat.mul_le_mul_right _ (by omega)
              have hu1 := Nat.le_mul_of_pos_left (fullSize u)
                (show 1 ≤ max (activeMaxOcc0 u) (activeMaxOcc0 t) + 1 by omega)
              simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul,
                Nat.mul_add, Nat.mul_one] at hfs hle hu1 ⊢; omega
  | _, _, .letBang e t, t', _, ht, hn, h => by
      cases ht with
      | letBang _ h1 h2 =>
          by_cases hbx : ∃ xs body, e = .box xs body
          · obtain ⟨xs, body, rfl⟩ := hbx
            simp only [stepDepth0BetaBang] at h; injection h with heq; subst heq
            refine ⟨.beta (.betaBang xs body t),
              substBangPar_preserves_linCommNormal _ hn.2.2,
              by simp only [activeBetaBangCount, substBang0, activeBetaBangCount_substBangPar]; omega,
              by simp only [activeMaxOcc0, substBang0, activeMaxOcc0_substBangPar]; omega, ?_⟩
            have hfs := fullSize_substBang0_le (xs := xs) (body := body) h2
            have hmul : occBang 0 t * fullSize (.box xs body) ≤
                max (occBang 0 t) (activeMaxOcc0 t) * fullSize (.box xs body) :=
              Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
            have hbox_le : max (occBang 0 t) (activeMaxOcc0 t) * fullSize (.box xs body) ≤
                max (occBang 0 t) (activeMaxOcc0 t) * (fullSize (.box xs body) + fullSize t + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            simp only [fullSize, activeMaxOcc0, Nat.add_mul, Nat.one_mul] at hfs hmul hbox_le ⊢
            omega
          · have hnbx : ∀ xs body, e ≠ .box xs body := fun xs body heq => hbx ⟨xs, body, heq⟩
            rw [stepDepth0BetaBang_letBang_eq hnbx] at h
            cases hs1 : stepDepth0BetaBang e with
            | some e1 =>
                rw [hs1] at h; injection h with heq; subst heq
                obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h1 hn.2.1 hs1
                have htag := termHeadTag_eq_inv (stepDepth0BetaBang_preserves_tag hn.1 hs1)
                have hne_box : ∀ xs0 b0, e1 ≠ .box xs0 b0 := htag.2.2.2.2.2 hnbx
                have hne_lb : ∀ e0 t0, e1 ≠ .letBang e0 t0 := htag.2.2.2.2.1 hn.1
                rw [activeBetaBangCount_letBang_eq hnbx, activeBetaBangCount_letBang_eq hne_box,
                  activeMaxOcc0_letBang_eq hnbx, activeMaxOcc0_letBang_eq hne_box]
                refine ⟨by cases hs with
                    | beta h0 => exact .beta (.letBangL h0) | comm h0 => exact .comm (.letBangL h0),
                  ⟨hne_lb, hn', hn.2.2⟩, by omega, by omega, ?_⟩
                have hle : (activeMaxOcc0 e + 1) * fullSize e ≤
                    (max (activeMaxOcc0 e) (activeMaxOcc0 t) + 1) * fullSize e :=
                  Nat.mul_le_mul_right _ (by omega)
                have ht1 := Nat.le_mul_of_pos_left (fullSize t)
                  (show 1 ≤ max (activeMaxOcc0 e) (activeMaxOcc0 t) + 1 by omega)
                simp only [fullSize, Nat.add_mul, Nat.one_mul,
                  Nat.mul_add, Nat.mul_one] at hfs hle ht1 ⊢; omega
            | none =>
                rw [hs1, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
                obtain ⟨hs, hn', hc, hm, hfs⟩ := stepDepth0BetaBang_spec h2 hn.2.2 ht1
                rw [activeBetaBangCount_letBang_eq hnbx, activeBetaBangCount_letBang_eq hnbx,
                  activeMaxOcc0_letBang_eq hnbx, activeMaxOcc0_letBang_eq hnbx]
                refine ⟨by cases hs with
                    | beta h0 => exact .beta (.letBangR h0) | comm h0 => exact .comm (.letBangR h0),
                  ⟨hn.1, hn.2.1, hn'⟩, by omega, by omega, ?_⟩
                have hle : (activeMaxOcc0 t + 1) * fullSize t ≤
                    (max (activeMaxOcc0 e) (activeMaxOcc0 t) + 1) * fullSize t :=
                  Nat.mul_le_mul_right _ (by omega)
                have he1 := Nat.le_mul_of_pos_left (fullSize e)
                  (show 1 ≤ max (activeMaxOcc0 e) (activeMaxOcc0 t) + 1 by omega)
                simp only [fullSize, Nat.add_mul, Nat.one_mul,
                  Nat.mul_add, Nat.mul_one] at hfs hle he1 ⊢; omega

/-! ### Part 1d: Full Deterministic Round-by-Round Normalizer (`roundStep`) & Elementary Bound -/

/-- Auxiliary mutual-flag step function for `roundStep`:
- `inside = false`: try depth-0 Phase A (`stepDepth0LinComm`), then depth-0 Phase B
  (`stepDepth0BetaBang`), else descend into top-level boxes (`inside = true`).
- `inside = true`: descend left-to-right to the first `box xs body` whose `body` steps under
  `roundStepAux false`. -/
def roundStepAux : Bool → ELLTerm → Option ELLTerm
  | false, t =>
      match stepDepth0LinComm t with
      | some t' => some t'
      | none =>
          match stepDepth0BetaBang t with
          | some t' => some t'
          | none => roundStepAux true t
  | true, .var _ => none
  | true, .unit => none
  | true, .lam t => (roundStepAux true t).map .lam
  | true, .app t u =>
      match roundStepAux true t with
      | some t' => some (.app t' u)
      | none => (roundStepAux true u).map (.app t)
  | true, .pair t u =>
      match roundStepAux true t with
      | some t' => some (.pair t' u)
      | none => (roundStepAux true u).map (.pair t)
  | true, .letPair p t =>
      match roundStepAux true p with
      | some p' => some (.letPair p' t)
      | none => (roundStepAux true t).map (.letPair p)
  | true, .letUnit u t =>
      match roundStepAux true u with
      | some u' => some (.letUnit u' t)
      | none => (roundStepAux true t).map (.letUnit u)
  | true, .tlam t => (roundStepAux true t).map .tlam
  | true, .tapp t => (roundStepAux true t).map .tapp
  | true, .box xs body => (roundStepAux false body).map (.box xs)
  | true, .letBang e t =>
      match roundStepAux true e with
      | some e' => some (.letBang e' t)
      | none => (roundStepAux true t).map (.letBang e)
termination_by b t => (fullSize t, if b then 0 else 1)
decreasing_by
  all_goals
    (try simp only [fullSize])
    first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by decide)

/-- Deterministic round-by-round `ELL2` single-step normalizer (`roundStep`). -/
def roundStep (t : ELLTerm) : Option ELLTerm :=
  roundStepAux false t

/-- Iterate a partial deterministic step function `f` for at most `fuel` steps, returning the final
state, actual step count used, and maximum `fullSize` encountered along the trajectory. -/
def iterStepTrace (f : ELLTerm → Option ELLTerm) : Nat → ELLTerm → ELLTerm × Nat × Nat
  | 0, t => (t, 0, fullSize t)
  | n + 1, t =>
      match f t with
      | none => (t, 0, fullSize t)
      | some t' =>
          let (nf, steps, maxSz) := iterStepTrace f n t'
          (nf, steps + 1, max (fullSize t) maxSz)

/-- Elementary step-and-size normalization envelope `ellNormBound d S := iterExp d ((S + 4) ^ 3)`. -/
def ellNormBound (d S : Nat) : Nat :=
  iterExp d ((S + 4) ^ 3)

private theorem stepDepth0LinComm_sound_untyped :
    ∀ {t t' : ELLTerm}, stepDepth0LinComm t = some t' → ELLStep t t'
  | .var _, _, h | .unit, _, h | .box _ _, _, h => by simp only [stepDepth0LinComm] at h; cases h
  | .lam t, _, h => by
      simp only [stepDepth0LinComm, Option.map_eq_some_iff] at h
      obtain ⟨u', hu', rfl⟩ := h
      cases stepDepth0LinComm_sound_untyped hu' with
      | beta hb => exact .beta (.lam hb) | comm hc => exact .comm (.lam hc)
  | .tlam t, _, h => by
      simp only [stepDepth0LinComm, Option.map_eq_some_iff] at h
      obtain ⟨u', hu', rfl⟩ := h
      cases stepDepth0LinComm_sound_untyped hu' with
      | beta hb => exact .beta (.tlam hb) | comm hc => exact .comm (.tlam hc)
  | .pair t u, _, h => by
      simp only [stepDepth0LinComm] at h
      cases ht : stepDepth0LinComm t with
      | some t1 =>
          rw [ht] at h; injection h with heq; subst heq
          cases stepDepth0LinComm_sound_untyped ht with
          | beta hb => exact .beta (.pairL hb) | comm hc => exact .comm (.pairL hc)
      | none =>
          rw [ht, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          cases stepDepth0LinComm_sound_untyped hu1 with
          | beta hb => exact .beta (.pairR hb) | comm hc => exact .comm (.pairR hc)
  | .app t u, _, h => by
      by_cases hl : ∃ t0, t = .lam t0
      · obtain ⟨t0, rfl⟩ := hl
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .beta (.betaLam t0 u)
      by_cases hlb : ∃ e0 t0, t = .letBang e0 t0
      · obtain ⟨e0, t0, rfl⟩ := hlb
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .comm (.commApp e0 t0 u)
      rw [stepDepth0LinComm_app_eq (fun _ h0 => hl ⟨_, h0⟩) (fun _ _ h0 => hlb ⟨_, _, h0⟩)] at h
      cases ht : stepDepth0LinComm t with
      | some t1 =>
          rw [ht] at h; injection h with heq; subst heq
          cases stepDepth0LinComm_sound_untyped ht with
          | beta hb => exact .beta (.appL hb) | comm hc => exact .comm (.appL hc)
      | none =>
          rw [ht, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          cases stepDepth0LinComm_sound_untyped hu1 with
          | beta hb => exact .beta (.appR hb) | comm hc => exact .comm (.appR hc)
  | .letPair p t, _, h => by
      by_cases hp : ∃ u0 v0, p = .pair u0 v0
      · obtain ⟨u0, v0, rfl⟩ := hp
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .beta (.betaPair u0 v0 t)
      by_cases hlb : ∃ e0 t0, p = .letBang e0 t0
      · obtain ⟨e0, t0, rfl⟩ := hlb
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .comm (.commLetPair e0 t0 t)
      rw [stepDepth0LinComm_letPair_eq (fun _ _ h0 => hp ⟨_, _, h0⟩) (fun _ _ h0 => hlb ⟨_, _, h0⟩)] at h
      cases hp0 : stepDepth0LinComm p with
      | some p1 =>
          rw [hp0] at h; injection h with heq; subst heq
          cases stepDepth0LinComm_sound_untyped hp0 with
          | beta hb => exact .beta (.letPairL hb) | comm hc => exact .comm (.letPairL hc)
      | none =>
          rw [hp0, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          cases stepDepth0LinComm_sound_untyped ht1 with
          | beta hb => exact .beta (.letPairR hb) | comm hc => exact .comm (.letPairR hc)
  | .letUnit u t, _, h => by
      by_cases hu : u = .unit
      · subst hu; simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .beta (.betaUnit t)
      by_cases hlb : ∃ e0 t0, u = .letBang e0 t0
      · obtain ⟨e0, t0, rfl⟩ := hlb
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .comm (.commLetUnit e0 t0 t)
      rw [stepDepth0LinComm_letUnit_eq hu (fun _ _ h0 => hlb ⟨_, _, h0⟩)] at h
      cases hu0 : stepDepth0LinComm u with
      | some u1 =>
          rw [hu0] at h; injection h with heq; subst heq
          cases stepDepth0LinComm_sound_untyped hu0 with
          | beta hb => exact .beta (.letUnitL hb) | comm hc => exact .comm (.letUnitL hc)
      | none =>
          rw [hu0, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          cases stepDepth0LinComm_sound_untyped ht1 with
          | beta hb => exact .beta (.letUnitR hb) | comm hc => exact .comm (.letUnitR hc)
  | .tapp t, _, h => by
      by_cases htl : ∃ t0, t = .tlam t0
      · obtain ⟨t0, rfl⟩ := htl
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .beta (.betaForall t0)
      by_cases hlb : ∃ e0 t0, t = .letBang e0 t0
      · obtain ⟨e0, t0, rfl⟩ := hlb
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .comm (.commTApp e0 t0)
      rw [stepDepth0LinComm_tapp_eq (fun _ h0 => htl ⟨_, h0⟩) (fun _ _ h0 => hlb ⟨_, _, h0⟩)] at h
      rw [Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
      cases stepDepth0LinComm_sound_untyped ht1 with
      | beta hb => exact .beta (.tapp hb) | comm hc => exact .comm (.tapp hc)
  | .letBang e t, _, h => by
      by_cases hlb : ∃ e0 t0, e = .letBang e0 t0
      · obtain ⟨e0, t0, rfl⟩ := hlb
        simp only [stepDepth0LinComm] at h; injection h with heq; subst heq; exact .comm (.commLetBang e0 t0 t)
      rw [stepDepth0LinComm_letBang_eq (fun _ _ h0 => hlb ⟨_, _, h0⟩)] at h
      cases he : stepDepth0LinComm e with
      | some e1 =>
          rw [he] at h; injection h with heq; subst heq
          cases stepDepth0LinComm_sound_untyped he with
          | beta hb => exact .beta (.letBangL hb) | comm hc => exact .comm (.letBangL hc)
      | none =>
          rw [he, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          cases stepDepth0LinComm_sound_untyped ht1 with
          | beta hb => exact .beta (.letBangR hb) | comm hc => exact .comm (.letBangR hc)

private theorem stepDepth0BetaBang_sound_untyped :
    ∀ {t t' : ELLTerm}, stepDepth0BetaBang t = some t' → ELLStep t t'
  | .var _, _, h | .unit, _, h | .box _ _, _, h => by simp only [stepDepth0BetaBang] at h; cases h
  | .lam t, _, h => by
      simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
      cases stepDepth0BetaBang_sound_untyped hu' with
      | beta hb => exact .beta (.lam hb) | comm hc => exact .comm (.lam hc)
  | .tlam t, _, h => by
      simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
      cases stepDepth0BetaBang_sound_untyped hu' with
      | beta hb => exact .beta (.tlam hb) | comm hc => exact .comm (.tlam hc)
  | .tapp t, _, h => by
      simp only [stepDepth0BetaBang, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
      cases stepDepth0BetaBang_sound_untyped hu' with
      | beta hb => exact .beta (.tapp hb) | comm hc => exact .comm (.tapp hc)
  | .app t u, _, h => by
      simp only [stepDepth0BetaBang] at h
      cases ht : stepDepth0BetaBang t with
      | some t1 =>
          rw [ht] at h; injection h with heq; subst heq
          cases stepDepth0BetaBang_sound_untyped ht with
          | beta hb => exact .beta (.appL hb) | comm hc => exact .comm (.appL hc)
      | none =>
          rw [ht, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          cases stepDepth0BetaBang_sound_untyped hu1 with
          | beta hb => exact .beta (.appR hb) | comm hc => exact .comm (.appR hc)
  | .pair t u, _, h => by
      simp only [stepDepth0BetaBang] at h
      cases ht : stepDepth0BetaBang t with
      | some t1 =>
          rw [ht] at h; injection h with heq; subst heq
          cases stepDepth0BetaBang_sound_untyped ht with
          | beta hb => exact .beta (.pairL hb) | comm hc => exact .comm (.pairL hc)
      | none =>
          rw [ht, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          cases stepDepth0BetaBang_sound_untyped hu1 with
          | beta hb => exact .beta (.pairR hb) | comm hc => exact .comm (.pairR hc)
  | .letPair p t, _, h => by
      simp only [stepDepth0BetaBang] at h
      cases hp : stepDepth0BetaBang p with
      | some p1 =>
          rw [hp] at h; injection h with heq; subst heq
          cases stepDepth0BetaBang_sound_untyped hp with
          | beta hb => exact .beta (.letPairL hb) | comm hc => exact .comm (.letPairL hc)
      | none =>
          rw [hp, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          cases stepDepth0BetaBang_sound_untyped ht1 with
          | beta hb => exact .beta (.letPairR hb) | comm hc => exact .comm (.letPairR hc)
  | .letUnit u t, _, h => by
      simp only [stepDepth0BetaBang] at h
      cases hu : stepDepth0BetaBang u with
      | some u1 =>
          rw [hu] at h; injection h with heq; subst heq
          cases stepDepth0BetaBang_sound_untyped hu with
          | beta hb => exact .beta (.letUnitL hb) | comm hc => exact .comm (.letUnitL hc)
      | none =>
          rw [hu, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          cases stepDepth0BetaBang_sound_untyped ht1 with
          | beta hb => exact .beta (.letUnitR hb) | comm hc => exact .comm (.letUnitR hc)
  | .letBang e t, _, h => by
      by_cases hbx : ∃ xs b, e = .box xs b
      · obtain ⟨xs, b, rfl⟩ := hbx
        simp only [stepDepth0BetaBang] at h; injection h with heq; subst heq
        exact .beta (.betaBang xs b t)
      rw [stepDepth0BetaBang_letBang_eq (fun _ _ h0 => hbx ⟨_, _, h0⟩)] at h
      cases he : stepDepth0BetaBang e with
      | some e1 =>
          rw [he] at h; injection h with heq; subst heq
          cases stepDepth0BetaBang_sound_untyped he with
          | beta hb => exact .beta (.letBangL hb) | comm hc => exact .comm (.letBangL hc)
      | none =>
          rw [he, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          cases stepDepth0BetaBang_sound_untyped ht1 with
          | beta hb => exact .beta (.letBangR hb) | comm hc => exact .comm (.letBangR hc)

private theorem ellStep_lift {t1 t2 u1 u2 : ELLTerm}
    (fb : ELLBetaStep t1 t2 → ELLBetaStep u1 u2) (fc : ELLCommStep t1 t2 → ELLCommStep u1 u2)
    (h : ELLStep t1 t2) : ELLStep u1 u2 := by
  cases h with | beta hb => exact .beta (fb hb) | comm hc => exact .comm (fc hc)

/-- Every step taken by `roundStepAux` is a valid `ELLStep`. -/
theorem roundStepAux_sound : ∀ (b : Bool) {t t' : ELLTerm}, roundStepAux b t = some t' → ELLStep t t'
  | false, t, t', h => by
      rw [roundStepAux] at h
      cases h1 : stepDepth0LinComm t with
      | some u => rw [h1] at h; injection h with heq; subst heq; exact stepDepth0LinComm_sound_untyped h1
      | none =>
          rw [h1] at h
          cases h2 : stepDepth0BetaBang t with
          | some u => rw [h2] at h; injection h with heq; subst heq; exact stepDepth0BetaBang_sound_untyped h2
          | none => rw [h2] at h; exact roundStepAux_sound true h
  | true, .var _, _, h | true, .unit, _, h => by rw [roundStepAux] at h; cases h
  | true, .lam t, _, h => by
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      exact ellStep_lift .lam .lam (roundStepAux_sound true hu)
  | true, .tlam t, _, h => by
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      exact ellStep_lift .tlam .tlam (roundStepAux_sound true hu)
  | true, .tapp t, _, h => by
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      exact ellStep_lift .tapp .tapp (roundStepAux_sound true hu)
  | true, .box xs body, _, h => by
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      exact ellStep_lift .boxBody .boxBody (roundStepAux_sound false hu)
  | true, .app t u, _, h => by
      rw [roundStepAux] at h
      cases ht : roundStepAux true t with
      | some t1 =>
          rw [ht] at h; injection h with heq; subst heq
          exact ellStep_lift .appL .appL (roundStepAux_sound true ht)
      | none =>
          rw [ht, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          exact ellStep_lift .appR .appR (roundStepAux_sound true hu1)
  | true, .pair t u, _, h => by
      rw [roundStepAux] at h
      cases ht : roundStepAux true t with
      | some t1 =>
          rw [ht] at h; injection h with heq; subst heq
          exact ellStep_lift .pairL .pairL (roundStepAux_sound true ht)
      | none =>
          rw [ht, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          exact ellStep_lift .pairR .pairR (roundStepAux_sound true hu1)
  | true, .letPair p t, _, h => by
      rw [roundStepAux] at h
      cases hp : roundStepAux true p with
      | some p1 =>
          rw [hp] at h; injection h with heq; subst heq
          exact ellStep_lift .letPairL .letPairL (roundStepAux_sound true hp)
      | none =>
          rw [hp, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          exact ellStep_lift .letPairR .letPairR (roundStepAux_sound true ht1)
  | true, .letUnit u t, _, h => by
      rw [roundStepAux] at h
      cases hu : roundStepAux true u with
      | some u1 =>
          rw [hu] at h; injection h with heq; subst heq
          exact ellStep_lift .letUnitL .letUnitL (roundStepAux_sound true hu)
      | none =>
          rw [hu, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          exact ellStep_lift .letUnitR .letUnitR (roundStepAux_sound true ht1)
  | true, .letBang e t, _, h => by
      rw [roundStepAux] at h
      cases he : roundStepAux true e with
      | some e1 =>
          rw [he] at h; injection h with heq; subst heq
          exact ellStep_lift .letBangL .letBangL (roundStepAux_sound true he)
      | none =>
          rw [he, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          exact ellStep_lift .letBangR .letBangR (roundStepAux_sound true ht1)
termination_by b t _ _ => (fullSize t, if b then 0 else 1)
decreasing_by
  all_goals
    (try simp only [fullSize])
    first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by decide)

/-- Every `roundStep` step is a valid `ELLStep`. -/
theorem roundStep_sound {t t' : ELLTerm} (h : roundStep t = some t') : ELLStep t t' :=
  roundStepAux_sound false h

private theorem stepDepth0LinComm_none_no_comm :
    ∀ {t t' : ELLTerm}, stepDepth0LinComm t = none →
      roundStepAux true t = none →
      (∀ xs body, fullSize (.box xs body) ≤ fullSize t →
        roundStepAux true (.box xs body) = none → IsNormal body) →
      ¬ ELLCommStep t t' := by
  intro t t' hlc hbox hbin hc
  induction hc with
  | commApp _ _ _ | commLetPair _ _ _ | commLetUnit _ _ _ | commTApp _ _ | commLetBang _ _ _ =>
      simp only [stepDepth0LinComm] at hlc; cases hlc
  | lam _ ih =>
      simp only [stepDepth0LinComm, Option.map_eq_none_iff] at hlc
      rw [roundStepAux, Option.map_eq_none_iff] at hbox
      exact ih hlc hbox (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | tlam _ ih =>
      simp only [stepDepth0LinComm, Option.map_eq_none_iff] at hlc
      rw [roundStepAux, Option.map_eq_none_iff] at hbox
      exact ih hlc hbox (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @tapp u _ _ ih =>
      have htl : ∀ t0, u ≠ .tlam t0 := fun _ h => by subst h; cases hlc
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_tapp_eq htl hlb, Option.map_eq_none_iff] at hlc
      rw [roundStepAux, Option.map_eq_none_iff] at hbox
      exact ih hlc hbox (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @boxBody xs body _ hstep _ =>
      exact hbin xs body (Nat.le_refl _) hbox _ (.comm hstep)
  | @appL u _ _ _ ih =>
      have hl : ∀ t0, u ≠ .lam t0 := fun _ h => by subst h; cases hlc
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_app_eq hl hlb] at hlc
      cases h1 : stepDepth0LinComm u with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true u with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              exact ih h1 h2 (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @appR u _ _ _ ih =>
      have hl : ∀ t0, u ≠ .lam t0 := fun _ h => by subst h; cases hlc
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_app_eq hl hlb] at hlc
      cases h1 : stepDepth0LinComm u with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [h1, Option.map_eq_none_iff] at hlc
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true u with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              rw [h2, Option.map_eq_none_iff] at hbox
              exact ih hlc hbox
                (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @pairL t _ _ _ ih =>
      simp only [stepDepth0LinComm] at hlc
      cases h1 : stepDepth0LinComm t with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true t with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              exact ih h1 h2 (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @pairR t _ _ _ ih =>
      simp only [stepDepth0LinComm] at hlc
      cases h1 : stepDepth0LinComm t with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [h1, Option.map_eq_none_iff] at hlc
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true t with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              rw [h2, Option.map_eq_none_iff] at hbox
              exact ih hlc hbox
                (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @letPairL p _ _ _ ih =>
      have hp : ∀ u0 v0, p ≠ .pair u0 v0 := fun _ _ h => by subst h; cases hlc
      have hlb : ∀ e0 t0, p ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_letPair_eq hp hlb] at hlc
      cases h1 : stepDepth0LinComm p with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true p with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              exact ih h1 h2 (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @letPairR p _ _ _ ih =>
      have hp : ∀ u0 v0, p ≠ .pair u0 v0 := fun _ _ h => by subst h; cases hlc
      have hlb : ∀ e0 t0, p ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_letPair_eq hp hlb] at hlc
      cases h1 : stepDepth0LinComm p with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [h1, Option.map_eq_none_iff] at hlc
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true p with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              rw [h2, Option.map_eq_none_iff] at hbox
              exact ih hlc hbox
                (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @letUnitL u _ _ _ ih =>
      have hu : u ≠ .unit := fun h => by subst h; cases hlc
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_letUnit_eq hu hlb] at hlc
      cases h1 : stepDepth0LinComm u with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true u with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              exact ih h1 h2 (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @letUnitR u _ _ _ ih =>
      have hu : u ≠ .unit := fun h => by subst h; cases hlc
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_letUnit_eq hu hlb] at hlc
      cases h1 : stepDepth0LinComm u with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [h1, Option.map_eq_none_iff] at hlc
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true u with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              rw [h2, Option.map_eq_none_iff] at hbox
              exact ih hlc hbox
                (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @letBangL e _ _ _ ih =>
      have hlb : ∀ e0 t0, e ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_letBang_eq hlb] at hlc
      cases h1 : stepDepth0LinComm e with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true e with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              exact ih h1 h2 (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)
  | @letBangR e _ _ _ ih =>
      have hlb : ∀ e0 t0, e ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
      rw [stepDepth0LinComm_letBang_eq hlb] at hlc
      cases h1 : stepDepth0LinComm e with
      | some _ => rw [h1] at hlc; cases hlc
      | none =>
          rw [h1, Option.map_eq_none_iff] at hlc
          rw [roundStepAux] at hbox
          cases h2 : roundStepAux true e with
          | some _ => rw [h2] at hbox; cases hbox
          | none =>
              rw [h2, Option.map_eq_none_iff] at hbox
              exact ih hlc hbox
                (fun xs body hsz hbx => hbin xs body (by simp only [fullSize] at *; omega) hbx)

private theorem roundStep_none_isNormal_strong :
    ∀ (n : Nat) (t : ELLTerm), fullSize t ≤ n → roundStep t = none → IsNormal t := by
  intro n
  induction n with
  | zero => intro t hle _; have := fullSize_pos t; omega
  | succ k ih =>
      intro t hle hnone
      have hdecomp : stepDepth0LinComm t = none ∧ stepDepth0BetaBang t = none ∧
          roundStepAux true t = none := by
        rw [roundStep, roundStepAux] at hnone
        cases h1 : stepDepth0LinComm t with
        | some _ => rw [h1] at hnone; cases hnone
        | none =>
            rw [h1] at hnone
            cases h2 : stepDepth0BetaBang t with
            | some _ => rw [h2] at hnone; cases hnone
            | none => rw [h2] at hnone; exact ⟨rfl, rfl, hnone⟩
      have hbox_norm : ∀ xs body, fullSize (.box xs body) ≤ k + 1 →
          roundStepAux true (.box xs body) = none → IsNormal body := by
        intro xs body hsz hbu
        rw [roundStepAux, Option.map_eq_none_iff] at hbu
        exact ih body (by simp only [fullSize] at hsz; omega) hbu
      have hno_step : ∀ {u : ELLTerm}, fullSize u ≤ k + 1 →
          stepDepth0LinComm u = none → stepDepth0BetaBang u = none →
          roundStepAux true u = none → IsNormal u := by
        intro u hu hlc hbb hbx t' hs
        cases hs with
        | comm hc =>
            exact stepDepth0LinComm_none_no_comm hlc hbx
              (fun xs body hsz => hbox_norm xs body (Nat.le_trans hsz hu)) hc
        | beta hb =>
            induction hb with
            | betaLam _ _ | betaPair _ _ _ | betaUnit _ | betaForall _ =>
                simp only [stepDepth0LinComm] at hlc; cases hlc
            | betaBang _ _ _ => simp only [stepDepth0BetaBang] at hbb; cases hbb
            | lam _ ihb =>
                rw [stepDepth0LinComm, Option.map_eq_none_iff] at hlc
                rw [stepDepth0BetaBang, Option.map_eq_none_iff] at hbb
                rw [roundStepAux, Option.map_eq_none_iff] at hbx
                exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | tlam _ ihb =>
                rw [stepDepth0LinComm, Option.map_eq_none_iff] at hlc
                rw [stepDepth0BetaBang, Option.map_eq_none_iff] at hbb
                rw [roundStepAux, Option.map_eq_none_iff] at hbx
                exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | @tapp v _ _ ihb =>
                have htl : ∀ t0, v ≠ .tlam t0 := fun _ h => by subst h; cases hlc
                have hlb : ∀ e0 t0, v ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_tapp_eq htl hlb, Option.map_eq_none_iff] at hlc
                simp only [stepDepth0BetaBang, Option.map_eq_none_iff] at hbb
                rw [roundStepAux, Option.map_eq_none_iff] at hbx
                exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | @boxBody xs body _ hstep _ =>
                exact hbox_norm xs body hu hbx _ (.beta hstep)
            | @appL v _ _ _ ihb =>
                have hl : ∀ t0, v ≠ .lam t0 := fun _ h => by subst h; cases hlc
                have hlb : ∀ e0 t0, v ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_app_eq hl hlb] at hlc
                cases h1 : stepDepth0LinComm v with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang v with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true v with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none => exact ihb (by simp only [fullSize] at hu; omega) h1 h2 h3
            | @appR v _ _ _ ihb =>
                have hl : ∀ t0, v ≠ .lam t0 := fun _ h => by subst h; cases hlc
                have hlb : ∀ e0 t0, v ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_app_eq hl hlb] at hlc
                cases h1 : stepDepth0LinComm v with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    rw [h1, Option.map_eq_none_iff] at hlc; simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang v with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [h2, Option.map_eq_none_iff] at hbb; rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true v with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none =>
                            rw [h3, Option.map_eq_none_iff] at hbx
                            exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | @pairL v _ _ _ ihb =>
                simp only [stepDepth0LinComm] at hlc
                cases h1 : stepDepth0LinComm v with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang v with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true v with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none => exact ihb (by simp only [fullSize] at hu; omega) h1 h2 h3
            | @pairR v _ _ _ ihb =>
                simp only [stepDepth0LinComm] at hlc
                cases h1 : stepDepth0LinComm v with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    rw [h1, Option.map_eq_none_iff] at hlc; simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang v with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [h2, Option.map_eq_none_iff] at hbb; rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true v with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none =>
                            rw [h3, Option.map_eq_none_iff] at hbx
                            exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | @letPairL p _ _ _ ihb =>
                have hp : ∀ u0 v0, p ≠ .pair u0 v0 := fun _ _ h => by subst h; cases hlc
                have hlb : ∀ e0 t0, p ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_letPair_eq hp hlb] at hlc
                cases h1 : stepDepth0LinComm p with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang p with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true p with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none => exact ihb (by simp only [fullSize] at hu; omega) h1 h2 h3
            | @letPairR p _ _ _ ihb =>
                have hp : ∀ u0 v0, p ≠ .pair u0 v0 := fun _ _ h => by subst h; cases hlc
                have hlb : ∀ e0 t0, p ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_letPair_eq hp hlb] at hlc
                cases h1 : stepDepth0LinComm p with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    rw [h1, Option.map_eq_none_iff] at hlc
                    simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang p with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [h2, Option.map_eq_none_iff] at hbb
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true p with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none =>
                            rw [h3, Option.map_eq_none_iff] at hbx
                            exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | @letUnitL v _ _ _ ihb =>
                have hu0 : v ≠ .unit := fun h => by subst h; cases hlc
                have hlb : ∀ e0 t0, v ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_letUnit_eq hu0 hlb] at hlc
                cases h1 : stepDepth0LinComm v with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang v with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true v with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none => exact ihb (by simp only [fullSize] at hu; omega) h1 h2 h3
            | @letUnitR v _ _ _ ihb =>
                have hu0 : v ≠ .unit := fun h => by subst h; cases hlc
                have hlb : ∀ e0 t0, v ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                rw [stepDepth0LinComm_letUnit_eq hu0 hlb] at hlc
                cases h1 : stepDepth0LinComm v with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    rw [h1, Option.map_eq_none_iff] at hlc
                    simp only [stepDepth0BetaBang] at hbb
                    cases h2 : stepDepth0BetaBang v with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [h2, Option.map_eq_none_iff] at hbb
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true v with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none =>
                            rw [h3, Option.map_eq_none_iff] at hbx
                            exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
            | @letBangL e _ _ _ ihb =>
                have hlb : ∀ e0 t0, e ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                have hbx0 : ∀ xs b, e ≠ .box xs b := fun _ _ h => by subst h; cases hbb
                rw [stepDepth0LinComm_letBang_eq hlb] at hlc
                rw [stepDepth0BetaBang_letBang_eq hbx0] at hbb
                cases h1 : stepDepth0LinComm e with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    cases h2 : stepDepth0BetaBang e with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true e with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none => exact ihb (by simp only [fullSize] at hu; omega) h1 h2 h3
            | @letBangR e _ _ _ ihb =>
                have hlb : ∀ e0 t0, e ≠ .letBang e0 t0 := fun _ _ h => by subst h; cases hlc
                have hbx0 : ∀ xs b, e ≠ .box xs b := fun _ _ h => by subst h; cases hbb
                rw [stepDepth0LinComm_letBang_eq hlb] at hlc
                rw [stepDepth0BetaBang_letBang_eq hbx0] at hbb
                cases h1 : stepDepth0LinComm e with
                | some _ => rw [h1] at hlc; cases hlc
                | none =>
                    rw [h1, Option.map_eq_none_iff] at hlc
                    cases h2 : stepDepth0BetaBang e with
                    | some _ => rw [h2] at hbb; cases hbb
                    | none =>
                        rw [h2, Option.map_eq_none_iff] at hbb
                        rw [roundStepAux] at hbx
                        cases h3 : roundStepAux true e with
                        | some _ => rw [h3] at hbx; cases hbx
                        | none =>
                            rw [h3, Option.map_eq_none_iff] at hbx
                            exact ihb (by simp only [fullSize] at hu; omega) hlc hbb hbx
      exact hno_step hle hdecomp.1 hdecomp.2.1 hdecomp.2.2

/-- `roundStep t = none` if and only if `t` is fully normal (`IsNormal t`). -/
theorem roundStep_none_iff_isNormal (t : ELLTerm) : roundStep t = none ↔ IsNormal t := by
  constructor
  · exact roundStep_none_isNormal_strong (fullSize t) t (Nat.le_refl _)
  · intro hnorm
    cases hr : roundStep t with
    | none => rfl
    | some t' => exact absurd (roundStep_sound hr) (hnorm t')

/-- Step-indexed `roundStep` reduction trace `RoundTrace t u k M`: `t` reduces to `u` in `k`
`roundStep` steps with every intermediate term (including `t` and `u`) having `fullSize ≤ M`. -/
inductive RoundTrace : ELLTerm → ELLTerm → Nat → Nat → Prop where
  -- Zero steps: `fullSize t ≤ M`.
  | refl (t : ELLTerm) {M : Nat} : fullSize t ≤ M → RoundTrace t t 0 M
  -- One `roundStep` step with `fullSize t ≤ M` followed by a tail trace.
  | step {t t' u : ELLTerm} {k M : Nat} :
      fullSize t ≤ M → roundStep t = some t' → RoundTrace t' u k M → RoundTrace t u (k + 1) M

/-- Monotonicity of `RoundTrace` in the size envelope `M`. -/
theorem RoundTrace.monoM {t u : ELLTerm} {k M M' : Nat} (h : RoundTrace t u k M) (hM : M ≤ M') :
    RoundTrace t u k M' := by
  induction h with
  | refl t ht => exact .refl t (Nat.le_trans ht hM)
  | step ht hst _ ih => exact .step (Nat.le_trans ht hM) hst (ih hM)

/-- Transitivity of `RoundTrace`, adding step counts and taking the max size envelope. -/
theorem RoundTrace.trans {t u v : ELLTerm} {k₁ k₂ M₁ M₂ : Nat}
    (h1 : RoundTrace t u k₁ M₁) (h2 : RoundTrace u v k₂ M₂) :
    RoundTrace t v (k₁ + k₂) (max M₁ M₂) := by
  induction h1 with
  | refl _ _ => rw [Nat.zero_add]; exact h2.monoM (Nat.le_max_right _ _)
  | step ht hst _ ih =>
      rw [Nat.succ_add]
      exact .step (Nat.le_trans ht (Nat.le_max_left _ _)) hst (ih h2)

/-- Every `RoundTrace t u k M` implies `ELLSteps t u`, `fullSize t ≤ M`, and `fullSize u ≤ M`. -/
theorem RoundTrace.to_ellSteps {t u : ELLTerm} {k M : Nat} (h : RoundTrace t u k M) :
    ELLSteps t u ∧ fullSize t ≤ M ∧ fullSize u ≤ M := by
  induction h with
  | refl t ht => exact ⟨.refl t, ht, ht⟩
  | step ht hst _ ih => exact ⟨.head (roundStep_sound hst) ih.1, ht, ih.2.2⟩

/-- Executing `iterStepTrace roundStep` with `fuel ≥ k` on a trace ending at a normal form returns
that exact normal form with step count `k` and max size `≤ M`. -/
theorem iterStepTrace_of_roundTrace {t nf : ELLTerm} {k M : Nat}
    (h : RoundTrace t nf k M) (hnf : roundStep nf = none) :
    ∀ {fuel : Nat}, k ≤ fuel →
      let r := iterStepTrace roundStep fuel t
      r.1 = nf ∧ r.2.1 = k ∧ r.2.2 ≤ M := by
  induction h with
  | refl t ht =>
      intro fuel _
      cases fuel with
      | zero => exact ⟨rfl, rfl, ht⟩
      | succ f => simp only [iterStepTrace, hnf, true_and]; exact ht
  | step ht hst _ ih =>
      intro fuel hle
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [iterStepTrace, hst]
          have h1 := ih hnf (fuel := f) (by omega)
          rcases hr : iterStepTrace roundStep f _ with ⟨a, b, c⟩
          rw [hr] at h1; dsimp only at h1 ⊢
          exact ⟨h1.1, congrArg (· + 1) h1.2.1, by omega⟩

private theorem depth0LinCommNormal_step_none {t : ELLTerm} (h : Depth0LinCommNormal t) :
    stepDepth0LinComm t = none := by
  induction t with
  | var _ | unit | box _ _ => rfl
  | lam _ ih => rw [stepDepth0LinComm, ih h]; rfl
  | tlam _ ih => rw [stepDepth0LinComm, ih h]; rfl
  | pair _ _ ih1 ih2 => simp only [stepDepth0LinComm, ih1 h.1, ih2 h.2]; rfl
  | app _ _ ih1 ih2 => rw [stepDepth0LinComm_app_eq h.1 h.2.1, ih1 h.2.2.1, ih2 h.2.2.2]; rfl
  | letPair _ _ ih1 ih2 => rw [stepDepth0LinComm_letPair_eq h.1 h.2.1, ih1 h.2.2.1, ih2 h.2.2.2]; rfl
  | letUnit _ _ ih1 ih2 => rw [stepDepth0LinComm_letUnit_eq h.1 h.2.1, ih1 h.2.2.1, ih2 h.2.2.2]; rfl
  | tapp _ ih => rw [stepDepth0LinComm_tapp_eq h.1 h.2.1, ih h.2.2]; rfl
  | letBang _ _ ih1 ih2 => rw [stepDepth0LinComm_letBang_eq h.1, ih1 h.2.1, ih2 h.2.2]; rfl

private theorem phaseA_norm_bound {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy}
    {t : ELLTerm} (ht : HasType Δ Γ t A) :
    ∃ t₁ k, RoundTrace t t₁ k (fullSize t) ∧ k ≤ (fullSize t + 1) ^ 3 ∧
      HasType Δ Γ t₁ A ∧ boxDepth t₁ ≤ boxDepth t ∧ fullSize t₁ ≤ fullSize t ∧
      stepDepth0LinComm t₁ = none ∧ Depth0LinCommNormal t₁ := by
  let S0 := size0 t
  have gen : ∀ (pot : Nat) (u : ELLTerm),
      HasType Δ Γ u A → size0 u ≤ S0 → size0 u * (S0 * S0 + 1) + commPot0 u ≤ pot →
      ∃ t₁ k, RoundTrace u t₁ k (fullSize u) ∧ k ≤ pot ∧
        HasType Δ Γ t₁ A ∧ boxDepth t₁ ≤ boxDepth u ∧ fullSize t₁ ≤ fullSize u ∧
        stepDepth0LinComm t₁ = none ∧ Depth0LinCommNormal t₁ := by
    intro pot
    induction pot with
    | zero =>
        intro u _ _ hpot
        have hpos := size0_pos u
        have h1 : 1 ≤ size0 u * (S0 * S0 + 1) := Nat.le_trans (by omega)
          (Nat.mul_le_mul hpos (Nat.le_refl _))
        omega
    | succ p ih =>
        intro u hu hsz hpot
        cases hs : stepDepth0LinComm u with
        | none =>
            exact ⟨u, 0, .refl u (Nat.le_refl _), Nat.zero_le _, hu, Nat.le_refl _,
              Nat.le_refl _, hs, stepDepth0LinComm_none_normal hs⟩
        | some u' =>
            obtain ⟨hstep, hfs, hm⟩ := stepDepth0LinComm_spec hu hs
            have hu' : HasType Δ Γ u' A := ellStep_preserves_typing hu hstep
            have hbd : boxDepth u' ≤ boxDepth u := ellStep_preserves_boxDepth hstep
            have hsz' : size0 u' ≤ S0 := by
              rcases hm with hlt | ⟨heq, _, _⟩ <;> omega
            have hpot' : size0 u' * (S0 * S0 + 1) + commPot0 u' ≤ p := by
              rcases hm with hlt | ⟨heq, _, hcp⟩
              · have hcp' : commPot0 u' ≤ S0 * S0 :=
                  Nat.le_trans (commPot0_le_size0_sq u') (Nat.mul_le_mul hsz' hsz')
                have hmul : (size0 u' + 1) * (S0 * S0 + 1) ≤ size0 u * (S0 * S0 + 1) :=
                  Nat.mul_le_mul_right _ hlt
                simp only [Nat.add_mul, Nat.one_mul] at hmul
                omega
              · rw [heq]; omega
            obtain ⟨t₁, k, htr, hk, ht₁, hbd₁, hfs₁, hlc₁, hn₁⟩ := ih u' hu' hsz' hpot'
            have hr : roundStep u = some u' := by rw [roundStep, roundStepAux, hs]
            exact ⟨t₁, k + 1, .step (Nat.le_refl _) hr (htr.monoM hfs), by omega,
              ht₁, Nat.le_trans hbd₁ hbd, Nat.le_trans hfs₁ hfs, hlc₁, hn₁⟩
  have hcp := commPot0_le_size0_sq t
  have hS0_le : S0 ≤ fullSize t := size0_le_fullSize t
  have hpot_le : S0 * (S0 * S0 + 1) + commPot0 t ≤ (fullSize t + 1) ^ 3 := by
    dsimp only [S0] at hcp hS0_le ⊢
    have h1 : size0 t * (size0 t * size0 t + 1) + commPot0 t ≤
        (size0 t + 1) * (size0 t * size0 t + 1) := by
      simp only [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (size0 t + 1) * (size0 t * size0 t + 1) ≤
        (size0 t + 1) * ((size0 t + 1) * (size0 t + 1)) := by
      refine Nat.mul_le_mul_left _ ?_
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h3 : (size0 t + 1) * ((size0 t + 1) * (size0 t + 1)) ≤
        (fullSize t + 1) * ((fullSize t + 1) * (fullSize t + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have h4 : (fullSize t + 1) ^ 3 = (fullSize t + 1) * ((fullSize t + 1) * (fullSize t + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    omega
  obtain ⟨t₁, k, htr, hk, ht₁, hbd₁, hfs₁, hlc₁, hn₁⟩ :=
    gen (S0 * (S0 * S0 + 1) + commPot0 t) t ht (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨t₁, k, htr, Nat.le_trans hk hpot_le, ht₁, hbd₁, hfs₁, hlc₁, hn₁⟩

private theorem phaseB_norm_bound {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy}
    {t : ELLTerm} (ht : HasType Δ Γ t A) (hn : Depth0LinCommNormal t) :
    ∃ t₂ k, RoundTrace t t₂ k ((activeMaxOcc0 t + 1) ^ activeBetaBangCount t * fullSize t) ∧
      k ≤ activeBetaBangCount t ∧ HasType Δ Γ t₂ A ∧ boxDepth t₂ ≤ boxDepth t ∧
      fullSize t₂ ≤ (activeMaxOcc0 t + 1) ^ activeBetaBangCount t * fullSize t ∧
      stepDepth0LinComm t₂ = none ∧ stepDepth0BetaBang t₂ = none := by
  have gen : ∀ (c M0 : Nat) (u : ELLTerm),
      HasType Δ Γ u A → Depth0LinCommNormal u →
      activeBetaBangCount u ≤ c → activeMaxOcc0 u ≤ M0 →
      ∃ t₂ k, RoundTrace u t₂ k ((M0 + 1) ^ c * fullSize u) ∧ k ≤ c ∧
        HasType Δ Γ t₂ A ∧ boxDepth t₂ ≤ boxDepth u ∧
        fullSize t₂ ≤ (M0 + 1) ^ c * fullSize u ∧
        stepDepth0LinComm t₂ = none ∧ stepDepth0BetaBang t₂ = none := by
    intro c
    induction c with
    | zero =>
        intro M0 u hu hnu hc _
        have hbb : stepDepth0BetaBang u = none := by
          cases hs : stepDepth0BetaBang u with
          | none => rfl
          | some u' =>
              obtain ⟨_, _, hdec, _, _⟩ := stepDepth0BetaBang_spec hu hnu hs
              omega
        exact ⟨u, 0, .refl u (by simp), Nat.le_refl 0, hu, Nat.le_refl _, by simp,
          depth0LinCommNormal_step_none hnu, hbb⟩
    | succ c' ih =>
        intro M0 u hu hnu hc hM0
        cases hs : stepDepth0BetaBang u with
        | none =>
            have hpow : 1 ≤ (M0 + 1) ^ (c' + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have hle : fullSize u ≤ (M0 + 1) ^ (c' + 1) * fullSize u :=
              Nat.le_mul_of_pos_left _ hpow
            exact ⟨u, 0, .refl u hle, Nat.zero_le _, hu, Nat.le_refl _, hle,
              depth0LinCommNormal_step_none hnu, hs⟩
        | some u' =>
            obtain ⟨hstep, hnu', hdec, hamo', hfs'⟩ := stepDepth0BetaBang_spec hu hnu hs
            have hu' : HasType Δ Γ u' A := ellStep_preserves_typing hu hstep
            have hbd' : boxDepth u' ≤ boxDepth u := ellStep_preserves_boxDepth hstep
            have hfs_M0 : fullSize u' ≤ (M0 + 1) * fullSize u :=
              Nat.le_trans hfs' (Nat.mul_le_mul_right _ (by omega))
            obtain ⟨t₂, k, htr, hk, ht₂, hbd₂, hfs₂, hlc₂, hbb₂⟩ :=
              ih M0 u' hu' hnu' (by omega) (Nat.le_trans hamo' hM0)
            have hbound : (M0 + 1) ^ c' * fullSize u' ≤ (M0 + 1) ^ (c' + 1) * fullSize u := by
              calc
                (M0 + 1) ^ c' * fullSize u'
                    ≤ (M0 + 1) ^ c' * ((M0 + 1) * fullSize u) := Nat.mul_le_mul_left _ hfs_M0
                _ = ((M0 + 1) ^ c' * (M0 + 1)) * fullSize u := (Nat.mul_assoc _ _ _).symm
                _ = (M0 + 1) ^ (c' + 1) * fullSize u := by rw [Nat.pow_succ]
            have hself : fullSize u ≤ (M0 + 1) ^ (c' + 1) * fullSize u :=
              Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
            have hlc_u : stepDepth0LinComm u = none := depth0LinCommNormal_step_none hnu
            have hr : roundStep u = some u' := by rw [roundStep, roundStepAux, hlc_u, hs]
            exact ⟨t₂, k + 1, .step hself hr (htr.monoM hbound), by omega,
              ht₂, Nat.le_trans hbd₂ hbd', Nat.le_trans hfs₂ hbound, hlc₂, hbb₂⟩
  exact gen (activeBetaBangCount t) (activeMaxOcc0 t) t ht hn (Nat.le_refl _) (Nat.le_refl _)

private theorem activeBetaBangCount_eq_zero_of_boxDepth_zero {t : ELLTerm}
    (h : boxDepth t = 0) : activeBetaBangCount t = 0 := by
  induction t with
  | var _ | unit => rfl
  | box _ _ => simp only [boxDepth] at h; omega
  | lam _ ih | tlam _ ih | tapp _ ih => exact ih h
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | letPair _ _ ih1 ih2 | letUnit _ _ ih1 ih2 =>
      simp only [boxDepth] at h
      simp only [activeBetaBangCount, ih1 (by omega), ih2 (by omega)]
  | letBang e _ ih1 ih2 =>
      simp only [boxDepth] at h
      have hbx : ∀ xs b, e ≠ .box xs b := fun xs b heq => by subst heq; simp [boxDepth] at h
      rw [activeBetaBangCount_letBang_eq hbx, ih1 (by omega), ih2 (by omega)]

private theorem roundStepAux_true_none_of_boxDepth_zero {t : ELLTerm}
    (h : boxDepth t = 0) : roundStepAux true t = none := by
  induction t with
  | var _ | unit => simp only [roundStepAux]
  | box _ _ => simp only [boxDepth] at h; omega
  | lam _ ih | tlam _ ih | tapp _ ih => simp only [roundStepAux, ih h]; rfl
  | app _ _ ih1 ih2 | pair _ _ ih1 ih2 | letPair _ _ ih1 ih2 | letUnit _ _ ih1 ih2
  | letBang _ _ ih1 ih2 =>
      simp only [boxDepth] at h
      simp only [roundStepAux, ih1 (by omega), ih2 (by omega)]; rfl

private theorem roundStepAux_true_preserves_tag :
    ∀ {t t' : ELLTerm}, roundStepAux true t = some t' → termHeadTag t' = termHeadTag t
  | .var _, _, h | .unit, _, h => by rw [roundStepAux] at h; cases h
  | .lam _, _, h | .tlam _, _, h | .tapp _, _, h | .box _ _, _, h => by
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
  | .app t _, _, h | .pair t _, _, h | .letPair t _, _, h | .letUnit t _, _, h
  | .letBang t _, _, h => by
      rw [roundStepAux] at h
      cases h1 : roundStepAux true t with
      | some _ => rw [h1] at h; injection h with heq; subst heq; rfl
      | none => rw [h1, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl

private theorem opt_match_none {o1 o2 : Option ELLTerm} (f g : ELLTerm → ELLTerm)
    (h : (match o1 with | some a => some (f a) | none => o2.map g) = none) :
    o1 = none ∧ o2 = none := by
  cases o1 with
  | some _ => cases h
  | none => rw [Option.map_eq_none_iff] at h; exact ⟨rfl, h⟩

private theorem roundStepAux_true_preserves_depth0_none :
    ∀ {t t' : ELLTerm}, stepDepth0LinComm t = none → stepDepth0BetaBang t = none →
      roundStepAux true t = some t' →
      stepDepth0LinComm t' = none ∧ stepDepth0BetaBang t' = none
  | .var _, _, _, _, h | .unit, _, _, _, h => by rw [roundStepAux] at h; cases h
  | .box xs body, _, _, _, h => by
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | .lam t, _, hlc, hbb, h => by
      simp only [stepDepth0LinComm, Option.map_eq_none_iff] at hlc
      simp only [stepDepth0BetaBang, Option.map_eq_none_iff] at hbb
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hlc hbb hu
      exact ⟨by simp only [stepDepth0LinComm, h1]; rfl, by simp only [stepDepth0BetaBang, h2]; rfl⟩
  | .tlam t, _, hlc, hbb, h => by
      simp only [stepDepth0LinComm, Option.map_eq_none_iff] at hlc
      simp only [stepDepth0BetaBang, Option.map_eq_none_iff] at hbb
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hlc hbb hu
      exact ⟨by simp only [stepDepth0LinComm, h1]; rfl, by simp only [stepDepth0BetaBang, h2]; rfl⟩
  | .tapp t, _, hlc, hbb, h => by
      have htl : ∀ t0, t ≠ .tlam t0 := fun _ heq => by subst heq; cases hlc
      have hlb : ∀ e0 t0, t ≠ .letBang e0 t0 := fun _ _ heq => by subst heq; cases hlc
      rw [stepDepth0LinComm_tapp_eq htl hlb, Option.map_eq_none_iff] at hlc
      simp only [stepDepth0BetaBang, Option.map_eq_none_iff] at hbb
      rw [roundStepAux, Option.map_eq_some_iff] at h; obtain ⟨u, hu, rfl⟩ := h
      have htag := termHeadTag_eq_inv (roundStepAux_true_preserves_tag hu)
      obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hlc hbb hu
      rw [stepDepth0LinComm_tapp_eq (htag.2.2.2.1 htl) (htag.2.2.2.2.1 hlb), h1]
      simp only [stepDepth0BetaBang, h2]; exact ⟨rfl, rfl⟩
  | .pair t u, _, hlc, hbb, h => by
      simp only [stepDepth0LinComm] at hlc; obtain ⟨hl1, hl2⟩ := opt_match_none (·.pair u) (.pair t) hlc
      simp only [stepDepth0BetaBang] at hbb; obtain ⟨hb1, hb2⟩ := opt_match_none (·.pair u) (.pair t) hbb
      rw [roundStepAux] at h
      cases ht1 : roundStepAux true t with
      | some t1 =>
          rw [ht1] at h; injection h with heq; subst heq
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl1 hb1 ht1
          exact ⟨by simp only [stepDepth0LinComm, h1, hl2]; rfl, by simp only [stepDepth0BetaBang, h2, hb2]; rfl⟩
      | none =>
          rw [ht1, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl2 hb2 hu1
          exact ⟨by simp only [stepDepth0LinComm, hl1, h1]; rfl, by simp only [stepDepth0BetaBang, hb1, h2]; rfl⟩
  | .app t u, _, hlc, hbb, h => by
      have hl : ∀ t0, t ≠ .lam t0 := fun _ heq => by subst heq; cases hlc
      have hlb : ∀ e0 t0, t ≠ .letBang e0 t0 := fun _ _ heq => by subst heq; cases hlc
      rw [stepDepth0LinComm_app_eq hl hlb] at hlc; obtain ⟨hl1, hl2⟩ := opt_match_none (·.app u) (.app t) hlc
      simp only [stepDepth0BetaBang] at hbb; obtain ⟨hb1, hb2⟩ := opt_match_none (·.app u) (.app t) hbb
      rw [roundStepAux] at h
      cases ht1 : roundStepAux true t with
      | some t1 =>
          rw [ht1] at h; injection h with heq; subst heq
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl1 hb1 ht1
          have htag := termHeadTag_eq_inv (roundStepAux_true_preserves_tag ht1)
          rw [stepDepth0LinComm_app_eq (htag.1 hl) (htag.2.2.2.2.1 hlb), h1, hl2]
          simp only [stepDepth0BetaBang, h2, hb2]; exact ⟨rfl, rfl⟩
      | none =>
          rw [ht1, Option.map_eq_some_iff] at h; obtain ⟨u1, hu1, rfl⟩ := h
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl2 hb2 hu1
          rw [stepDepth0LinComm_app_eq hl hlb, hl1, h1]
          simp only [stepDepth0BetaBang, hb1, h2]; exact ⟨rfl, rfl⟩
  | .letPair p t, _, hlc, hbb, h => by
      have hp : ∀ u0 v0, p ≠ .pair u0 v0 := fun _ _ heq => by subst heq; cases hlc
      have hlb : ∀ e0 t0, p ≠ .letBang e0 t0 := fun _ _ heq => by subst heq; cases hlc
      rw [stepDepth0LinComm_letPair_eq hp hlb] at hlc
      obtain ⟨hl1, hl2⟩ := opt_match_none (·.letPair t) (.letPair p) hlc
      simp only [stepDepth0BetaBang] at hbb
      obtain ⟨hb1, hb2⟩ := opt_match_none (·.letPair t) (.letPair p) hbb
      rw [roundStepAux] at h
      cases hp1 : roundStepAux true p with
      | some p1 =>
          rw [hp1] at h; injection h with heq; subst heq
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl1 hb1 hp1
          have htag := termHeadTag_eq_inv (roundStepAux_true_preserves_tag hp1)
          rw [stepDepth0LinComm_letPair_eq (htag.2.1 hp) (htag.2.2.2.2.1 hlb), h1, hl2]
          simp only [stepDepth0BetaBang, h2, hb2]; exact ⟨rfl, rfl⟩
      | none =>
          rw [hp1, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl2 hb2 ht1
          rw [stepDepth0LinComm_letPair_eq hp hlb, hl1, h1]
          simp only [stepDepth0BetaBang, hb1, h2]; exact ⟨rfl, rfl⟩
  | .letUnit u t, _, hlc, hbb, h => by
      have hu : u ≠ .unit := fun heq => by subst heq; cases hlc
      have hlb : ∀ e0 t0, u ≠ .letBang e0 t0 := fun _ _ heq => by subst heq; cases hlc
      rw [stepDepth0LinComm_letUnit_eq hu hlb] at hlc
      obtain ⟨hl1, hl2⟩ := opt_match_none (·.letUnit t) (.letUnit u) hlc
      simp only [stepDepth0BetaBang] at hbb
      obtain ⟨hb1, hb2⟩ := opt_match_none (·.letUnit t) (.letUnit u) hbb
      rw [roundStepAux] at h
      cases hu1 : roundStepAux true u with
      | some u1 =>
          rw [hu1] at h; injection h with heq; subst heq
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl1 hb1 hu1
          have htag := termHeadTag_eq_inv (roundStepAux_true_preserves_tag hu1)
          rw [stepDepth0LinComm_letUnit_eq (htag.2.2.1 hu) (htag.2.2.2.2.1 hlb), h1, hl2]
          simp only [stepDepth0BetaBang, h2, hb2]; exact ⟨rfl, rfl⟩
      | none =>
          rw [hu1, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl2 hb2 ht1
          rw [stepDepth0LinComm_letUnit_eq hu hlb, hl1, h1]
          simp only [stepDepth0BetaBang, hb1, h2]; exact ⟨rfl, rfl⟩
  | .letBang e t, _, hlc, hbb, h => by
      have hlb : ∀ e0 t0, e ≠ .letBang e0 t0 := fun _ _ heq => by subst heq; cases hlc
      have hbx : ∀ xs b, e ≠ .box xs b := fun _ _ heq => by subst heq; cases hbb
      rw [stepDepth0LinComm_letBang_eq hlb] at hlc
      obtain ⟨hl1, hl2⟩ := opt_match_none (·.letBang t) (.letBang e) hlc
      rw [stepDepth0BetaBang_letBang_eq hbx] at hbb
      obtain ⟨hb1, hb2⟩ := opt_match_none (·.letBang t) (.letBang e) hbb
      rw [roundStepAux] at h
      cases he1 : roundStepAux true e with
      | some e1 =>
          rw [he1] at h; injection h with heq; subst heq
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl1 hb1 he1
          have htag := termHeadTag_eq_inv (roundStepAux_true_preserves_tag he1)
          rw [stepDepth0LinComm_letBang_eq (htag.2.2.2.2.1 hlb),
            stepDepth0BetaBang_letBang_eq (htag.2.2.2.2.2 hbx), h1, hl2, h2, hb2]
          exact ⟨rfl, rfl⟩
      | none =>
          rw [he1, Option.map_eq_some_iff] at h; obtain ⟨t1, ht1, rfl⟩ := h
          obtain ⟨h1, h2⟩ := roundStepAux_true_preserves_depth0_none hl2 hb2 ht1
          rw [stepDepth0LinComm_letBang_eq hlb, stepDepth0BetaBang_letBang_eq hbx, hl1, h1, hb1, h2]
          exact ⟨rfl, rfl⟩

/-- Lifting a `RoundTrace` strictly inside top-level boxes (`roundStepAux true`). -/
private inductive BoxTrace : ELLTerm → ELLTerm → Nat → Nat → Prop where
  | refl (t : ELLTerm) {M : Nat} : fullSize t ≤ M → BoxTrace t t 0 M
  | step {t t' u : ELLTerm} {k M : Nat} :
      fullSize t ≤ M → roundStepAux true t = some t' → BoxTrace t' u k M → BoxTrace t u (k + 1) M

private theorem BoxTrace.monoM {t u : ELLTerm} {k M M' : Nat} (h : BoxTrace t u k M) (hM : M ≤ M') :
    BoxTrace t u k M' := by
  induction h with
  | refl t ht => exact .refl t (Nat.le_trans ht hM)
  | step ht hst _ ih => exact .step (Nat.le_trans ht hM) hst (ih hM)

private theorem BoxTrace.trans {t u v : ELLTerm} {k₁ k₂ M₁ M₂ : Nat}
    (h1 : BoxTrace t u k₁ M₁) (h2 : BoxTrace u v k₂ M₂) :
    BoxTrace t v (k₁ + k₂) (max M₁ M₂) := by
  induction h1 with
  | refl _ _ => rw [Nat.zero_add]; exact h2.monoM (Nat.le_max_right _ _)
  | step ht hst _ ih =>
      rw [Nat.succ_add]
      exact .step (Nat.le_trans ht (Nat.le_max_left _ _)) hst (ih h2)

private theorem boxTrace_to_roundTrace {t u : ELLTerm} {k M : Nat}
    (h : BoxTrace t u k M) (hlc : stepDepth0LinComm t = none) (hbb : stepDepth0BetaBang t = none) :
    RoundTrace t u k M ∧ stepDepth0LinComm u = none ∧ stepDepth0BetaBang u = none := by
  induction h with
  | refl t ht => exact ⟨.refl t ht, hlc, hbb⟩
  | @step t0 t1 u0 k0 M0 ht hst _ ih =>
      obtain ⟨hlc', hbb'⟩ := roundStepAux_true_preserves_depth0_none hlc hbb hst
      obtain ⟨htr, hlc_u, hbb_u⟩ := ih hlc' hbb'
      have hr : roundStep t0 = some t1 := by rw [roundStep]; simp only [roundStepAux, hlc, hbb, hst]
      exact ⟨.step ht hr htr, hlc_u, hbb_u⟩

private theorem boxTrace_congr1 (f : ELLTerm → ELLTerm) (c : Nat)
    (hfs : ∀ x, fullSize (f x) = fullSize x + c)
    (hstep : ∀ x y, roundStepAux true x = some y → roundStepAux true (f x) = some (f y))
    {t u : ELLTerm} {k M : Nat} (h : BoxTrace t u k M) :
    BoxTrace (f t) (f u) k (M + c) := by
  induction h with
  | refl t ht => exact .refl (f t) (by rw [hfs]; omega)
  | step ht hst _ ih => exact .step (by rw [hfs]; omega) (hstep _ _ hst) ih

private theorem BoxTrace.end_le {t u : ELLTerm} {k M : Nat} (h : BoxTrace t u k M) : fullSize u ≤ M := by
  induction h with | refl _ h => exact h | step _ _ _ ih => exact ih

private theorem boxTrace_congr2 (f : ELLTerm → ELLTerm → ELLTerm)
    (hfs : ∀ x y, fullSize (f x y) = fullSize x + fullSize y + 1)
    (hstepL : ∀ x x' y, roundStepAux true x = some x' → roundStepAux true (f x y) = some (f x' y))
    (hstepR : ∀ x y y', roundStepAux true x = none → roundStepAux true y = some y' →
      roundStepAux true (f x y) = some (f x y'))
    {t t' u u' : ELLTerm} {k₁ k₂ M₁ M₂ : Nat}
    (ht : BoxTrace t t' k₁ M₁) (ht_none : roundStepAux true t' = none)
    (hu : BoxTrace u u' k₂ M₂) :
    BoxTrace (f t u) (f t' u') (k₁ + k₂) (1 + M₁ + M₂) := by
  have hu_le : fullSize u ≤ M₂ := by
    cases hu with | refl _ h => exact h | step h _ _ => exact h
  have ht'_le : fullSize t' ≤ M₁ := ht.end_le
  have hL : BoxTrace (f t u) (f t' u) k₁ (1 + M₁ + M₂) := by
    clear ht_none ht'_le
    induction ht with
    | refl _ h => exact .refl _ (by rw [hfs]; omega)
    | step h hst _ ih => exact .step (by rw [hfs]; omega) (hstepL _ _ _ hst) ih
  have hR : BoxTrace (f t' u) (f t' u') k₂ (1 + M₁ + M₂) := by
    clear hL hu_le ht
    induction hu with
    | refl _ h => exact .refl _ (by rw [hfs]; omega)
    | step h hst _ ih => exact .step (by rw [hfs]; omega) (hstepR _ _ _ ht_none hst) ih
  have htr := hL.trans hR
  simpa only [Nat.max_self] using htr

private theorem roundTrace_lift_box (xs : List Nat) {b b' : ELLTerm} {k M : Nat}
    (h : RoundTrace b b' k M) :
    BoxTrace (.box xs b) (.box xs b') k (xs.length + M + 1) := by
  induction h with
  | refl b hb => exact .refl (.box xs b) (by simp only [fullSize]; omega)
  | step hb hst _ ih =>
      refine .step (by simp only [fullSize]; omega) ?_ ih
      rw [roundStepAux]; simp only [roundStep] at hst; rw [hst]; rfl

private theorem boxes_norm_unary {B_steps B_size : Nat} (hB_pos : 1 ≤ B_size)
    (f : ELLTerm → ELLTerm) (hfs_f : ∀ x, fullSize (f x) = fullSize x + 1)
    (hstep : ∀ x y, roundStepAux true x = some y → roundStepAux true (f x) = some (f y))
    (hnone : ∀ x, roundStepAux true x = none → roundStepAux true (f x) = none)
    {t : ELLTerm}
    (ih : ∃ t' k, BoxTrace t t' k (fullSize t * B_size) ∧ k ≤ fullSize t * B_steps ∧
      roundStepAux true t' = none) :
    ∃ u' k, BoxTrace (f t) u' k (fullSize (f t) * B_size) ∧ k ≤ fullSize (f t) * B_steps ∧
      roundStepAux true u' = none := by
  obtain ⟨t', k, htr, hk, hn⟩ := ih
  refine ⟨f t', k, (boxTrace_congr1 f 1 hfs_f hstep htr).monoM ?_, ?_, hnone t' hn⟩
  · rw [hfs_f]; simp only [Nat.add_mul, Nat.one_mul]; omega
  · rw [hfs_f]; simp only [Nat.add_mul, Nat.one_mul]; omega

private theorem boxes_norm_binary {B_steps B_size : Nat} (hB_pos : 1 ≤ B_size)
    (f : ELLTerm → ELLTerm → ELLTerm)
    (hfs_f : ∀ x y, fullSize (f x y) = fullSize x + fullSize y + 1)
    (hstepL : ∀ x x' y, roundStepAux true x = some x' → roundStepAux true (f x y) = some (f x' y))
    (hstepR : ∀ x y y', roundStepAux true x = none → roundStepAux true y = some y' →
      roundStepAux true (f x y) = some (f x y'))
    (hnone : ∀ x y, roundStepAux true x = none → roundStepAux true y = none →
      roundStepAux true (f x y) = none)
    {t u : ELLTerm}
    (ih1 : ∃ t' k, BoxTrace t t' k (fullSize t * B_size) ∧ k ≤ fullSize t * B_steps ∧
      roundStepAux true t' = none)
    (ih2 : ∃ u' k, BoxTrace u u' k (fullSize u * B_size) ∧ k ≤ fullSize u * B_steps ∧
      roundStepAux true u' = none) :
    ∃ w' k, BoxTrace (f t u) w' k (fullSize (f t u) * B_size) ∧ k ≤ fullSize (f t u) * B_steps ∧
      roundStepAux true w' = none := by
  obtain ⟨t', k1, ht1, hk1, hn1⟩ := ih1
  obtain ⟨u', k2, hu2, hk2, hn2⟩ := ih2
  refine ⟨f t' u', k1 + k2, (boxTrace_congr2 f hfs_f hstepL hstepR ht1 hn1 hu2).monoM ?_, ?_,
    hnone t' u' hn1 hn2⟩
  · rw [hfs_f]; simp only [Nat.add_mul, Nat.one_mul]; omega
  · rw [hfs_f]; simp only [Nat.add_mul, Nat.one_mul]; omega

private theorem boxes_norm_bound {d B_cap B_steps B_size : Nat} (hB_pos : 1 ≤ B_size)
    (hIH : ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {b : ELLTerm},
      HasType Δ Γ b A → boxDepth b ≤ d → fullSize b ≤ B_cap →
      ∃ b' k, RoundTrace b b' k B_size ∧ k ≤ B_steps ∧ roundStep b' = none) :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
      HasType Δ Γ t A → boxDepth t ≤ d + 1 → fullSize t ≤ B_cap →
      ∃ t' k, BoxTrace t t' k (fullSize t * B_size) ∧ k ≤ fullSize t * B_steps ∧
        roundStepAux true t' = none := by
  intro Δ Γ A t ht
  induction ht with
  | var _ | unit =>
      intro _ _
      exact ⟨_, 0, .refl _ (by simp only [fullSize]; omega), Nat.zero_le _, by rw [roundStepAux]⟩
  | lam _ ih =>
      intro hbd hfs
      exact boxes_norm_unary hB_pos .lam (fun _ => rfl)
        (fun x y h => by rw [roundStepAux, h]; rfl) (fun x h => by rw [roundStepAux, h]; rfl)
        (ih hbd (by simp only [fullSize] at hfs; omega))
  | tlam _ ih =>
      intro hbd hfs
      exact boxes_norm_unary hB_pos .tlam (fun _ => rfl)
        (fun x y h => by rw [roundStepAux, h]; rfl) (fun x h => by rw [roundStepAux, h]; rfl)
        (ih hbd (by simp only [fullSize] at hfs; omega))
  | tapp _ ih =>
      intro hbd hfs
      exact boxes_norm_unary hB_pos .tapp (fun _ => rfl)
        (fun x y h => by rw [roundStepAux, h]; rfl) (fun x h => by rw [roundStepAux, h]; rfl)
        (ih hbd (by simp only [fullSize] at hfs; omega))
  | app _ _ _ ih1 ih2 =>
      intro hbd hfs; simp only [boxDepth, fullSize] at hbd hfs
      exact boxes_norm_binary hB_pos .app (fun _ _ => rfl)
        (fun x x' y h => by rw [roundStepAux, h])
        (fun x y y' hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (fun x y hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (ih1 (by omega) (by omega)) (ih2 (by omega) (by omega))
  | pair _ _ _ ih1 ih2 =>
      intro hbd hfs; simp only [boxDepth, fullSize] at hbd hfs
      exact boxes_norm_binary hB_pos .pair (fun _ _ => rfl)
        (fun x x' y h => by rw [roundStepAux, h])
        (fun x y y' hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (fun x y hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (ih1 (by omega) (by omega)) (ih2 (by omega) (by omega))
  | letPair _ _ _ ih1 ih2 =>
      intro hbd hfs; simp only [boxDepth, fullSize] at hbd hfs
      exact boxes_norm_binary hB_pos .letPair (fun _ _ => rfl)
        (fun x x' y h => by rw [roundStepAux, h])
        (fun x y y' hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (fun x y hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (ih1 (by omega) (by omega)) (ih2 (by omega) (by omega))
  | letUnit _ _ _ ih1 ih2 =>
      intro hbd hfs; simp only [boxDepth, fullSize] at hbd hfs
      exact boxes_norm_binary hB_pos .letUnit (fun _ _ => rfl)
        (fun x x' y h => by rw [roundStepAux, h])
        (fun x y y' hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (fun x y hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (ih1 (by omega) (by omega)) (ih2 (by omega) (by omega))
  | letBang _ _ _ ih1 ih2 =>
      intro hbd hfs; simp only [boxDepth, fullSize] at hbd hfs
      exact boxes_norm_binary hB_pos .letBang (fun _ _ => rfl)
        (fun x x' y h => by rw [roundStepAux, h])
        (fun x y y' hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (fun x y hx hy => by rw [roundStepAux, hx, hy]; rfl)
        (ih1 (by omega) (by omega)) (ih2 (by omega) (by omega))
  | @box _ _ xs _ body _ hfa hbody _ =>
      intro hbd hfs
      simp only [boxDepth, fullSize] at hbd hfs
      obtain ⟨b', k, hb, hk, hnb⟩ := hIH hbody (by omega) (by omega)
      refine ⟨.box xs b', k, (roundTrace_lift_box xs hb).monoM ?_, ?_, ?_⟩
      · have hpos := fullSize_pos body
        have h1 : xs.length + B_size + 1 ≤ (xs.length + fullSize body + 1) * B_size := by
          have ha := Nat.mul_le_mul_left (xs.length + 1) hB_pos
          have hb' := Nat.mul_le_mul_right B_size hpos
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one] at ha hb' ⊢
          omega
        simpa only [fullSize] using h1
      · have := Nat.le_mul_of_pos_left B_steps (show 1 ≤ xs.length + fullSize body + 1 by omega)
        simp only [fullSize]; omega
      · rw [roundStepAux]; simp only [roundStep] at hnb; rw [hnb]; rfl

private theorem iterExp_add_ge : ∀ (d a b : Nat), iterExp d a + b ≤ iterExp d (a + b)
  | 0, _, _ => Nat.le_refl _
  | d + 1, a, b => by
      have ih := iterExp_add_ge d a b
      have h1 : 2 ^ (iterExp d a + b) ≤ 2 ^ iterExp d (a + b) :=
        Nat.pow_le_pow_right (by decide) ih
      rw [Nat.pow_add] at h1
      have hpos : 1 ≤ 2 ^ iterExp d a := Nat.one_le_pow _ 2 (by decide)
      have hb : b < 2 ^ b := lt_two_pow_self b
      have h2 : 2 ^ iterExp d a + b ≤ 2 ^ iterExp d a * 2 ^ b := by
        cases b with
        | zero => simp
        | succ k =>
            have hge2 : 2 ≤ 2 ^ (k + 1) := by
              rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
            have hsplit : 2 ^ iterExp d a * 2 ^ (k + 1) =
                (2 ^ iterExp d a - 1) * (2 ^ (k + 1) - 1) + 2 ^ iterExp d a + 2 ^ (k + 1) - 1 := by
              have h1' : 2 ^ iterExp d a = (2 ^ iterExp d a - 1) + 1 := by omega
              have h2' : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
              conv_lhs => rw [h1', h2']
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            omega
      exact Nat.le_trans h2 h1

private theorem pow_mul_self_le_two_pow_sq (S : Nat) :
    (S + 1) ^ S * S ≤ 2 ^ ((S + 1) * (S + 1)) := by
  have h1 : (S + 1) ^ S * S ≤ (S + 1) ^ (S + 1) := by
    rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : S + 1 ≤ 2 ^ (S + 1) := Nat.le_of_lt (lt_two_pow_self (S + 1))
  have h3 : (S + 1) ^ (S + 1) ≤ (2 ^ (S + 1)) ^ (S + 1) := Nat.pow_le_pow_left h2 (S + 1)
  rw [← Nat.pow_mul] at h3
  exact Nat.le_trans h1 h3

private theorem ellNormBound_pos (d S : Nat) : 1 ≤ ellNormBound d S := by
  induction d with
  | zero =>
      simp only [ellNormBound, iterExp, iterTower]
      exact Nat.one_le_pow 3 (S + 4) (by omega)
  | succ _ _ => exact Nat.one_le_pow _ 2 (by decide)

private theorem ellNormBound_mono_right (d : Nat) {a b : Nat} (h : a ≤ b) :
    ellNormBound d a ≤ ellNormBound d b :=
  iterTower_mono_right d (Nat.pow_le_pow_left (by omega) 3)

private theorem ellNormBound_step (d S : Nat) :
    let M := 2 ^ ((S + 1) * (S + 1))
    (S + 1) ^ 3 + S + M * ellNormBound d M ≤ ellNormBound (d + 1) S := by
  intro M
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ 2 (by decide)
  have hM4 : M + 4 ≤ 2 ^ ((S + 1) * (S + 1) + 3) := by
    rw [Nat.pow_add]; change M + 4 ≤ M * 8; omega
  have hM4_3 : (M + 4) ^ 3 ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 9) := by
    have h1 := Nat.pow_le_pow_left hM4 3
    rw [← Nat.pow_mul] at h1
    have h2 : ((S + 1) * (S + 1) + 3) * 3 = 3 * ((S + 1) * (S + 1)) + 9 := by omega
    rwa [h2] at h1
  have hS3_le : (S + 1) ^ 3 + S ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 9) := by
    have h1 : S + 1 ≤ 2 ^ (S + 1) := Nat.le_of_lt (lt_two_pow_self (S + 1))
    have h2 : (S + 1) ^ 3 ≤ 2 ^ (3 * (S + 1)) := by
      have := Nat.pow_le_pow_left h1 3; rw [← Nat.pow_mul] at this
      have heq : (S + 1) * 3 = 3 * (S + 1) := Nat.mul_comm _ _
      rwa [heq] at this
    have hsq : S + 1 ≤ (S + 1) * (S + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos S)
    have h3 : (S + 1) ^ 3 ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 8) :=
      Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hS_lt : S ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 8) :=
      Nat.le_trans (Nat.le_of_lt (lt_two_pow_self S))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h4 : 2 ^ (3 * ((S + 1) * (S + 1)) + 9) = 2 ^ (3 * ((S + 1) * (S + 1)) + 8) * 2 :=
      Nat.pow_succ 2 (3 * ((S + 1) * (S + 1)) + 8)
    omega
  have hpoly : 4 * ((S + 1) * (S + 1)) + 11 ≤ (S + 4) ^ 3 := by
    have hsplit : S + 4 = (S + 1) + 3 := by omega
    have hmul1 : (S + 1) * (S + 4) = (S + 1) * (S + 1) + (S + 1) * 3 := by
      rw [hsplit, Nat.mul_add]
    have hmul2 : (S + 4) * (S + 4) = (S + 1) * (S + 4) + 3 * (S + 4) := by
      rw [hsplit, Nat.add_mul]
    have hsq : (S + 1) * (S + 1) + 6 ≤ (S + 4) * (S + 4) := by
      have hpos1 : 3 ≤ (S + 1) * 3 := Nat.le_mul_of_pos_left 3 (Nat.succ_pos S)
      have hpos2 : 3 ≤ 3 * (S + 4) := by omega
      omega
    have hcube1 : 4 * ((S + 1) * (S + 1)) + 24 ≤ 4 * ((S + 4) * (S + 4)) := by
      have := Nat.mul_le_mul_left 4 hsq
      rw [Nat.mul_add] at this; omega
    have hcube2 : 4 * ((S + 4) * (S + 4)) ≤ (S + 4) * ((S + 4) * (S + 4)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hcube3 : (S + 4) ^ 3 = (S + 4) * ((S + 4) * (S + 4)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    omega
  cases d with
  | zero =>
      simp only [ellNormBound, iterExp, iterTower]
      have hmul : M * (M + 4) ^ 3 ≤ 2 ^ (4 * ((S + 1) * (S + 1)) + 9) := by
        have h1 : M * (M + 4) ^ 3 ≤ M * 2 ^ (3 * ((S + 1) * (S + 1)) + 9) :=
          Nat.mul_le_mul_left M hM4_3
        rw [← Nat.pow_add] at h1
        have heq : (S + 1) * (S + 1) + (3 * ((S + 1) * (S + 1)) + 9) =
            4 * ((S + 1) * (S + 1)) + 9 := by omega
        rwa [heq] at h1
      have hS_le : (S + 1) ^ 3 + S ≤ 2 ^ (4 * ((S + 1) * (S + 1)) + 9) :=
        Nat.le_trans hS3_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h2pow : 2 ^ (4 * ((S + 1) * (S + 1)) + 10) =
          2 ^ (4 * ((S + 1) * (S + 1)) + 9) * 2 :=
        Nat.pow_succ 2 (4 * ((S + 1) * (S + 1)) + 9)
      have hsum : (S + 1) ^ 3 + S + M * (M + 4) ^ 3 ≤ 2 ^ (4 * ((S + 1) * (S + 1)) + 10) := by
        omega
      exact Nat.le_trans hsum (Nat.pow_le_pow_right (by decide) (by omega))
  | succ d' =>
      simp only [ellNormBound, iterExp, iterTower]
      let Y := iterTower d' ((M + 4) ^ 3)
      have hY_pos : 1 ≤ 2 ^ Y := Nat.one_le_pow Y 2 (by decide)
      have hcoef : (S + 1) ^ 3 + S + M ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 10) := by
        have hM_le : M ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 9) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2pow : 2 ^ (3 * ((S + 1) * (S + 1)) + 10) =
            2 ^ (3 * ((S + 1) * (S + 1)) + 9) * 2 :=
          Nat.pow_succ 2 (3 * ((S + 1) * (S + 1)) + 9)
        omega
      have h1 : (S + 1) ^ 3 + S + M * 2 ^ Y ≤ ((S + 1) ^ 3 + S + M) * 2 ^ Y := by
        have hmul := Nat.le_mul_of_pos_right ((S + 1) ^ 3 + S) hY_pos
        rw [Nat.add_mul]
        omega
      have h2 : ((S + 1) ^ 3 + S + M) * 2 ^ Y ≤ 2 ^ (Y + (3 * ((S + 1) * (S + 1)) + 10)) := by
        have hmul := Nat.mul_le_mul_right (2 ^ Y) hcoef
        rw [← Nat.pow_add, Nat.add_comm (3 * ((S + 1) * (S + 1)) + 10) Y] at hmul
        exact hmul
      have h3 : Y + (3 * ((S + 1) * (S + 1)) + 10) ≤
          iterTower d' ((M + 4) ^ 3 + (3 * ((S + 1) * (S + 1)) + 10)) :=
        iterExp_add_ge d' ((M + 4) ^ 3) (3 * ((S + 1) * (S + 1)) + 10)
      have h4 : (M + 4) ^ 3 + (3 * ((S + 1) * (S + 1)) + 10) ≤ 2 ^ ((S + 4) ^ 3) := by
        have hlin : 3 * ((S + 1) * (S + 1)) + 10 ≤ 2 ^ (3 * ((S + 1) * (S + 1)) + 9) := by
          have := lt_two_pow_self (3 * ((S + 1) * (S + 1)) + 9)
          omega
        have h2pow : 2 ^ (3 * ((S + 1) * (S + 1)) + 10) =
            2 ^ (3 * ((S + 1) * (S + 1)) + 9) * 2 :=
          Nat.pow_succ 2 (3 * ((S + 1) * (S + 1)) + 9)
        have hsum : (M + 4) ^ 3 + (3 * ((S + 1) * (S + 1)) + 10) ≤
            2 ^ (3 * ((S + 1) * (S + 1)) + 10) := by
          omega
        exact Nat.le_trans hsum (Nat.pow_le_pow_right (by decide) (by omega))
      have h5 : iterTower d' ((M + 4) ^ 3 + (3 * ((S + 1) * (S + 1)) + 10)) ≤
          iterTower d' (2 ^ ((S + 4) ^ 3)) :=
        iterTower_mono_right d' h4
      have h6 : iterTower d' (2 ^ ((S + 4) ^ 3)) = iterTower (d' + 1) ((S + 4) ^ 3) := by
        have := iterTower_add d' 1 ((S + 4) ^ 3)
        simpa only [iterTower] using this
      rw [h6] at h5
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) (Nat.le_trans h3 h5)))

/-- **Deterministic Round-by-Round Elementary Normalization (`roundStep_elementary_normalization`):**
For every well-typed `ELL2` term `t` of size `S = fullSize t` and box-depth `d = boxDepth t`,
`roundStep` reaches the unique normal form `nf` in `k ≤ ellNormBound d S` steps, with every
intermediate term (and `nf` itself) bounded in `fullSize` by `ellNormBound d S`. -/
theorem roundStep_elementary_normalization :
    ∀ (d : Nat) {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
      HasType Δ Γ t A → boxDepth t ≤ d →
      ∃ nf k, RoundTrace t nf k (ellNormBound d (fullSize t)) ∧
        k ≤ ellNormBound d (fullSize t) ∧
        roundStep nf = none ∧ IsNormal nf := by
  intro d
  induction d with
  | zero =>
      intro Δ Γ A t ht hbd
      obtain ⟨t₁, k, htr, hk, _, hbd₁, _, hlc₁, hn₁⟩ := phaseA_norm_bound ht
      have hbd0 : boxDepth t₁ = 0 := by omega
      have hbb₁ : stepDepth0BetaBang t₁ = none := by
        cases hs : stepDepth0BetaBang t₁ with
        | none => rfl
        | some u' =>
            obtain ⟨_, _, hdec, _, _⟩ :=
              stepDepth0BetaBang_spec (ellSteps_preserves_typing ht htr.to_ellSteps.1) hn₁ hs
            have h0 := activeBetaBangCount_eq_zero_of_boxDepth_zero hbd0
            omega
      have hbx₁ : roundStepAux true t₁ = none := roundStepAux_true_none_of_boxDepth_zero hbd0
      have hr₁ : roundStep t₁ = none := by rw [roundStep, roundStepAux, hlc₁, hbb₁, hbx₁]
      have hbound1 : (fullSize t + 1) ^ 3 ≤ ellNormBound 0 (fullSize t) := by
        simp only [ellNormBound, iterExp, iterTower]
        exact Nat.pow_le_pow_left (by omega) 3
      have hfs_le : fullSize t ≤ ellNormBound 0 (fullSize t) := by
        simp only [ellNormBound, iterExp, iterTower]
        have h1 : 1 ≤ (fullSize t + 4) * (fullSize t + 4) := Nat.mul_pos (by omega) (by omega)
        have h2 : fullSize t + 4 ≤ (fullSize t + 4) * ((fullSize t + 4) * (fullSize t + 4)) :=
          Nat.le_mul_of_pos_right _ h1
        have h3 : (fullSize t + 4) ^ 3 =
            (fullSize t + 4) * ((fullSize t + 4) * (fullSize t + 4)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        omega
      exact ⟨t₁, k, htr.monoM hfs_le, Nat.le_trans hk hbound1, hr₁,
        (roundStep_none_iff_isNormal t₁).mp hr₁⟩
  | succ d' ih =>
      intro Δ Γ A t ht hbd
      let S := fullSize t
      let M := 2 ^ ((S + 1) * (S + 1))
      obtain ⟨t₁, kA, htrA, hkA, ht₁, hbd₁, hfs₁, _, hn₁⟩ := phaseA_norm_bound ht
      obtain ⟨t₂, kB, htrB, hkB, ht₂, hbd₂, hfs₂, hlc₂, hbb₂⟩ := phaseB_norm_bound ht₁ hn₁
      have hM_ge : (activeMaxOcc0 t₁ + 1) ^ activeBetaBangCount t₁ * fullSize t₁ ≤ M := by
        have h1 : activeMaxOcc0 t₁ ≤ S := Nat.le_trans (activeMaxOcc0_le_fullSize t₁) hfs₁
        have h2 : activeBetaBangCount t₁ ≤ S :=
          Nat.le_trans (activeBetaBangCount_le_size0 t₁) (Nat.le_trans (size0_le_fullSize t₁) hfs₁)
        have h3 : (activeMaxOcc0 t₁ + 1) ^ activeBetaBangCount t₁ ≤ (S + 1) ^ S :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_right (by omega) h2)
        exact Nat.le_trans (Nat.mul_le_mul h3 hfs₁) (pow_mul_self_le_two_pow_sq S)
      have hfs₂_M : fullSize t₂ ≤ M := Nat.le_trans hfs₂ hM_ge
      have hBM_pos : 1 ≤ ellNormBound d' M := ellNormBound_pos d' M
      have hM_le_BM : M ≤ ellNormBound d' M := by
        have hbase : M ≤ (M + 4) ^ 3 := by
          have h1 : 1 ≤ (M + 4) * (M + 4) := Nat.mul_pos (by omega) (by omega)
          have h2 : M + 4 ≤ (M + 4) * ((M + 4) * (M + 4)) := Nat.le_mul_of_pos_right _ h1
          have h3 : (M + 4) ^ 3 = (M + 4) * ((M + 4) * (M + 4)) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
          omega
        have hmono : ∀ k x, x ≤ iterTower k x := by
          intro k; induction k with
          | zero => intro x; exact Nat.le_refl x
          | succ q ihq => intro x; exact Nat.le_trans (ihq x) (Nat.le_of_lt (lt_two_pow_self _))
        exact Nat.le_trans hbase (hmono d' ((M + 4) ^ 3))
      obtain ⟨nf, kBox, htrBox, hkBox, hbx_nf⟩ :=
        boxes_norm_bound (d := d') (B_cap := M) (B_steps := ellNormBound d' M)
          (B_size := ellNormBound d' M) hBM_pos
          (fun hb hbd_b hfs_b => by
            obtain ⟨b', kb, htrb, hkb, hnb, _⟩ := ih hb hbd_b
            have hle_b : ellNormBound d' (fullSize _) ≤ ellNormBound d' M :=
              ellNormBound_mono_right d' hfs_b
            exact ⟨b', kb, htrb.monoM hle_b, Nat.le_trans hkb hle_b, hnb⟩)
          ht₂ (Nat.le_trans hbd₂ (Nat.le_trans hbd₁ hbd)) hfs₂_M
      obtain ⟨htrBoxR, hlc_nf, hbb_nf⟩ := boxTrace_to_roundTrace htrBox hlc₂ hbb₂
      have hr_nf : roundStep nf = none := by rw [roundStep, roundStepAux, hlc_nf, hbb_nf, hbx_nf]
      have hstep_bound : (S + 1) ^ 3 + S + M * ellNormBound d' M ≤ ellNormBound (d' + 1) S :=
        ellNormBound_step d' S
      have htot_k : kA + kB + kBox ≤ ellNormBound (d' + 1) S := by
        change kA ≤ (S + 1) ^ 3 at hkA
        have hkB_S : kB ≤ S :=
          Nat.le_trans hkB (Nat.le_trans (activeBetaBangCount_le_size0 t₁)
            (Nat.le_trans (size0_le_fullSize t₁) hfs₁))
        have hkBox_M : kBox ≤ M * ellNormBound d' M :=
          Nat.le_trans hkBox (Nat.mul_le_mul_right _ hfs₂_M)
        omega
      have htr_all : RoundTrace t nf (kA + kB + kBox) (ellNormBound (d' + 1) S) := by
        have hS_le_M : fullSize t ≤ M := by
          have := pow_mul_self_le_two_pow_sq S
          have hpow1 : 1 ≤ (S + 1) ^ S := Nat.one_le_pow S (S + 1) (Nat.succ_pos S)
          have := Nat.le_mul_of_pos_left S hpow1
          omega
        have hAB := (htrA.monoM hS_le_M).trans (htrB.monoM hM_ge)
        have hM_le_B : M ≤ ellNormBound (d' + 1) S := by
          have := Nat.le_mul_of_pos_right M hBM_pos; omega
        have hBox_le : fullSize t₂ * ellNormBound d' M ≤ ellNormBound (d' + 1) S := by
          have := Nat.mul_le_mul_right (ellNormBound d' M) hfs₂_M; omega
        have h12 := (hAB.monoM (by simp only [Nat.max_self]; exact hM_le_B)).trans
          (htrBoxR.monoM hBox_le)
        simpa only [Nat.max_self] using h12
      exact ⟨nf, kA + kB + kBox, htr_all, htot_k, hr_nf, (roundStep_none_iff_isNormal nf).mp hr_nf⟩

/-- **Girard (1998) / Danos–Joinet (2003) Elementary Normalization Theorem
(`ell_elementary_normalization_bound`):**
Every well-typed `ELL2` term `t` of size `S = fullSize t` and box-depth `d = boxDepth t` reduces
to its unique normal form `nf` in at most `iterExp d ((S + 4) ^ 3)` steps, with every intermediate
term and `nf` having `fullSize ≤ iterExp d ((S + 4) ^ 3)`, and `iterStepTrace roundStep` computes
`nf` within that exact elementary step budget. -/
theorem ell_elementary_normalization_bound {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {A : ELLTy} {t : ELLTerm} (ht : HasType Δ Γ t A) :
    ∃ nf k,
      RoundTrace t nf k (iterExp (boxDepth t) ((fullSize t + 4) ^ 3)) ∧
      ELLSteps t nf ∧
      IsNormal nf ∧
      k ≤ iterExp (boxDepth t) ((fullSize t + 4) ^ 3) ∧
      fullSize nf ≤ iterExp (boxDepth t) ((fullSize t + 4) ^ 3) ∧
      (∀ nf', ELLSteps t nf' → IsNormal nf' → nf' = nf) := by
  obtain ⟨nf, k, htr, hk, _, hnorm⟩ :=
    roundStep_elementary_normalization (boxDepth t) ht (Nat.le_refl _)
  have hsteps := htr.to_ellSteps
  exact ⟨nf, k, htr, hsteps.1, hnorm, hk, hsteps.2.2,
    fun nf' h' hn' => ellStep_unique_nf ht h' hsteps.1 hn' hnorm⟩

/-! ## Section 2: Unstratified Dereliction + Digging `Tower(n)` Counterexample -/

/-- Full unstratified dual-context second-order `IMLL` terms (`LLTerm`), extending the `ELL2`
exponential fragment with dereliction (`bvar k`, direct use of exponential assumptions) and
unstratified promotion (`box body`, preserving the ambient exponential context `Δ` to admit
digging `!A ⊸ !!A`). -/
inductive LLTerm : Type where
  -- Linear variable at de Bruijn index `i`.
  | var (i : Nat)
  -- Derelicted exponential variable at de Bruijn index `k` (implements `!A ⊸ A`).
  | bvar (k : Nat)
  -- Linear abstraction `λ x. body`.
  | lam (body : LLTerm)
  -- Linear application `fn arg`.
  | app (fn arg : LLTerm)
  -- Second-order type abstraction `Λ α. body`.
  | tlam (body : LLTerm)
  -- Second-order type instantiation marker `term [B]`.
  | tapp (term : LLTerm)
  -- Unstratified exponential promotion box (preserves ambient `Δ`, enabling `!A ⊸ !!A`).
  | box (body : LLTerm)
  -- Exponential elimination `let! d = scrut in body`.
  | letBang (scrut body : LLTerm)
  deriving DecidableEq, Repr

/-- AST node size of an unstratified `LLTerm`. -/
def llSize : LLTerm → Nat
  | .var _ | .bvar _ => 1
  | .lam t | .tlam t | .tapp t | .box t => 1 + llSize t
  | .app t u | .letBang t u => 1 + llSize t + llSize u

/-- Linear variable renaming on `LLTerm` (does not enter `box`, which has empty linear context). -/
def llRenLin (ξ : Nat → Nat) : LLTerm → LLTerm
  | .var i => .var (ξ i)
  | .bvar k => .bvar k
  | .lam t => .lam (llRenLin (liftRen ξ) t)
  | .app t u => .app (llRenLin ξ t) (llRenLin ξ u)
  | .tlam t => .tlam (llRenLin ξ t)
  | .tapp t => .tapp (llRenLin ξ t)
  | .box b => .box b
  | .letBang e t => .letBang (llRenLin ξ e) (llRenLin ξ t)

/-- Exponential variable renaming on `LLTerm` (enters `box`, reflecting unstratified `Δ`). -/
def llRenBang (ξ : Nat → Nat) : LLTerm → LLTerm
  | .var i => .var i
  | .bvar k => .bvar (ξ k)
  | .lam t => .lam (llRenBang ξ t)
  | .app t u => .app (llRenBang ξ t) (llRenBang ξ u)
  | .tlam t => .tlam (llRenBang ξ t)
  | .tapp t => .tapp (llRenBang ξ t)
  | .box b => .box (llRenBang ξ b)
  | .letBang e t => .letBang (llRenBang ξ e) (llRenBang (liftRen ξ) t)

/-- Linear substitution on `LLTerm`. -/
def llSubstLin (ρ : Nat → LLTerm) : LLTerm → LLTerm
  | .var i => ρ i
  | .bvar k => .bvar k
  | .lam t => .lam (llSubstLin (fun i => match i with | 0 => .var 0 | k + 1 => llRenLin (· + 1) (ρ k)) t)
  | .app t u => .app (llSubstLin ρ t) (llSubstLin ρ u)
  | .tlam t => .tlam (llSubstLin ρ t)
  | .tapp t => .tapp (llSubstLin ρ t)
  | .box b => .box b
  | .letBang e t => .letBang (llSubstLin ρ e) (llSubstLin (fun i => llRenBang (· + 1) (ρ i)) t)

/-- Single linear substitution `t[u / 0]` on `LLTerm`. -/
def llSubstLin0 (u t : LLTerm) : LLTerm :=
  llSubstLin (fun i => match i with | 0 => u | k + 1 => .var k) t

/-- Exponential substitution on `LLTerm` (replaces `bvar k` by `θ k`, entering `box`). -/
def llSubstBang (θ : Nat → LLTerm) : LLTerm → LLTerm
  | .var i => .var i
  | .bvar k => θ k
  | .lam t => .lam (llSubstBang θ t)
  | .app t u => .app (llSubstBang θ t) (llSubstBang θ u)
  | .tlam t => .tlam (llSubstBang θ t)
  | .tapp t => .tapp (llSubstBang θ t)
  | .box b => .box (llSubstBang θ b)
  | .letBang e t =>
      .letBang (llSubstBang θ e)
        (llSubstBang (fun k => match k with | 0 => .bvar 0 | j + 1 => llRenBang (· + 1) (θ j)) t)

/-- Single exponential substitution `t[b / !0]` on `LLTerm`. -/
def llSubstBang0 (b t : LLTerm) : LLTerm :=
  llSubstBang (fun k => match k with | 0 => b | j + 1 => .bvar j) t

/-- Dual-context typing for full unstratified `IMLL2` (`LLHasType`), extending `ELL2` with
dereliction (`bvar`) and unstratified promotion (`box` keeping `Δ`, yielding digging `!A ⊸ !!A`). -/
inductive LLHasType : List ELLTy → List (Option ELLTy) → LLTerm → ELLTy → Prop where
  -- Linear variable rule.
  | var {Δ : List ELLTy} {Γ : List (Option ELLTy)} {i : Nat} {A : ELLTy} :
      CtxSingle Γ i A → LLHasType Δ Γ (.var i) A
  -- Dereliction rule: use exponential assumption `Δ[k]? = some A` directly as a term of type `A`.
  | bvar {Δ : List ELLTy} {Γ : List (Option ELLTy)} {k : Nat} {A : ELLTy} :
      CtxEmpty Γ → Δ[k]? = some A → LLHasType Δ Γ (.bvar k) A
  -- Linear abstraction.
  | lam {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : LLTerm} {A B : ELLTy} :
      LLHasType Δ (some A :: Γ) t B → LLHasType Δ Γ (.lam t) (.lolli A B)
  -- Linear application.
  | app {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {t u : LLTerm} {A B : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → LLHasType Δ Γ₁ t (.lolli A B) → LLHasType Δ Γ₂ u A →
      LLHasType Δ Γ (.app t u) B
  -- Second-order universal introduction.
  | tlam {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : LLTerm} {A : ELLTy} :
      LLHasType (Δ.map (renTy (· + 1))) (Γ.map (Option.map (renTy (· + 1)))) t A →
      LLHasType Δ Γ (.tlam t) (.forallT A)
  -- Second-order universal elimination.
  | tapp {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : LLTerm} {A B : ELLTy} :
      LLHasType Δ Γ t (.forallT A) → LLHasType Δ Γ (.tapp t) (substTy0 B A)
  -- Unstratified promotion: retains `Δ`, enabling digging `!A ⊸ !!A`.
  | box {Δ : List ELLTy} {Γ : List (Option ELLTy)} {body : LLTerm} {A : ELLTy} :
      CtxEmpty Γ → LLHasType Δ [] body A → LLHasType Δ Γ (.box body) (.bang A)
  -- Exponential elimination.
  | letBang {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {e t : LLTerm} {A B : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → LLHasType Δ Γ₁ e (.bang A) → LLHasType (A :: Δ) Γ₂ t B →
      LLHasType Δ Γ (.letBang e t) B

/-- **Dereliction Is Provable in Full `LL` (`ll_dereliction_provable`):**
Contrast directly with `dereliction_unprovable` in `ELL2`. -/
theorem ll_dereliction_provable :
    ∃ t : LLTerm, LLHasType [] [] t (.forallT (.lolli (.bang (.tvar 0)) (.tvar 0))) :=
  ⟨.tlam (.lam (.letBang (.var 0) (.bvar 0))),
    .tlam (.lam (.letBang (.left .nil) (.var (.here .nil)) (.bvar (.cons .nil) rfl)))⟩

/-- **Digging Is Provable in Full `LL` (`ll_digging_provable`):**
Contrast directly with `digging_unprovable` in `ELL2`. -/
theorem ll_digging_provable :
    ∃ t : LLTerm,
        LLHasType [] [] t (.forallT (.lolli (.bang (.tvar 0)) (.bang (.bang (.tvar 0))))) :=
  ⟨.tlam (.lam (.letBang (.var 0) (.box (.box (.bvar 0))))),
    .tlam (.lam (.letBang (.left .nil) (.var (.here .nil))
      (.box (.cons .nil) (.box .nil (.bvar .nil rfl)))))⟩

/-- Small-step `β`-reduction for full unstratified `IMLL2` (`LLStep`). -/
inductive LLStep : LLTerm → LLTerm → Prop where
  -- Linear `β_⊸`.
  | betaLam (t u : LLTerm) : LLStep (.app (.lam t) u) (llSubstLin0 u t)
  -- Second-order `β_∀`.
  | betaForall (t : LLTerm) : LLStep (.tapp (.tlam t)) t
  -- Unstratified exponential `β_!`.
  | betaBang (b t : LLTerm) : LLStep (.letBang (.box b) t) (llSubstBang0 b t)
  -- Congruence under `lam`.
  | lam {t t' : LLTerm} : LLStep t t' → LLStep (.lam t) (.lam t')
  -- Congruence on left of `app`.
  | appL {t t' u : LLTerm} : LLStep t t' → LLStep (.app t u) (.app t' u)
  -- Congruence on right of `app`.
  | appR {t u u' : LLTerm} : LLStep u u' → LLStep (.app t u) (.app t u')
  -- Congruence under `tlam`.
  | tlam {t t' : LLTerm} : LLStep t t' → LLStep (.tlam t) (.tlam t')
  -- Congruence under `tapp`.
  | tapp {t t' : LLTerm} : LLStep t t' → LLStep (.tapp t) (.tapp t')
  -- Congruence under `box`.
  | box {b b' : LLTerm} : LLStep b b' → LLStep (.box b) (.box b')
  -- Congruence on scrutinee of `letBang`.
  | letBangL {e e' t : LLTerm} : LLStep e e' → LLStep (.letBang e t) (.letBang e' t)
  -- Congruence on body of `letBang`.
  | letBangR {e t t' : LLTerm} : LLStep t t' → LLStep (.letBang e t) (.letBang e t')

/-- Multi-step reduction in full unstratified `LL` (`LLSteps := Star LLStep`). -/
abbrev LLSteps := Star LLStep

/-- Normal form predicate for `LLTerm`. -/
def IsLLNormal (t : LLTerm) : Prop :=
  ∀ t', ¬ LLStep t t'

/-- Full-`LL` Church numeral type `Nat_LL := ∀ α. !(α ⊸ α) ⊸ (α ⊸ α)` (available without an output
`!` thanks to dereliction). -/
def natLLTy : ELLTy :=
  .forallT (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.lolli (.tvar 0) (.tvar 0)))

/-- Iterated application `f^n x` on `LLTerm`. -/
def iterAppLL (f : LLTerm) : Nat → LLTerm → LLTerm
  | 0, x => x
  | k + 1, x => .app f (iterAppLL f k x)

/-- Church numeral `n` in full `LL`: `Λ α. λ f : !(α ⊸ α). let! g = f in λ x. g^n x`. -/
def churchNatLL (n : Nat) : LLTerm :=
  .tlam (.lam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) n (.var 0)))))

/-- Size of `churchNatLL n` is exactly `2 * n + 6`. -/
theorem llSize_churchNatLL (n : Nat) : llSize (churchNatLL n) = 2 * n + 6 := by
  have hi : ∀ k, llSize (iterAppLL (.bvar 0) k (.var 0)) = 2 * k + 1 := by
    intro k; induction k with | zero => rfl | succ j ih => simp only [iterAppLL, llSize, ih]; omega
  simp only [churchNatLL, llSize, hi]; omega

/-- Every `churchNatLL n` is normal (`IsLLNormal`). -/
theorem churchNatLL_isNormal (n : Nat) : IsLLNormal (churchNatLL n) := by
  have hi : ∀ k, IsLLNormal (iterAppLL (.bvar 0) k (.var 0)) := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ j ih =>
        intro _ h
        cases h with
        | appL h1 => cases h1
        | appR h2 => exact ih _ h2
  intro _ h
  cases h with
  | tlam h1 =>
      cases h1 with
      | lam h2 =>
          cases h2 with
          | letBangL h3 => cases h3
          | letBangR h4 => cases h4 with | lam h5 => exact hi n _ h5

private theorem ctxEmpty_map_renTy {Γ : List (Option ELLTy)} (h : CtxEmpty Γ) (ξ : Nat → Nat) :
    CtxEmpty (Γ.map (Option.map (renTy ξ))) := by
  induction h with
  | nil => exact .nil
  | cons _ ih => exact .cons ih

private theorem renTy_natLLTy (ξ : Nat → Nat) : renTy ξ natLLTy = natLLTy := by
  simp only [natLLTy, renTy, liftRen]

/-- Every `churchNatLL n` is well-typed in full `LL` at `natLLTy`. -/
theorem churchNatLL_typed (n : Nat) {Γ : List (Option ELLTy)} (he : CtxEmpty Γ) :
    LLHasType [] Γ (churchNatLL n) natLLTy := by
  have hi : ∀ {Γ' : List (Option ELLTy)} (he' : CtxEmpty Γ') (k : Nat),
      LLHasType [.lolli (.tvar 0) (.tvar 0)] (some (.tvar 0) :: Γ')
        (iterAppLL (.bvar 0) k (.var 0)) (.tvar 0) := by
    intro Γ' he' k
    induction k with
    | zero => exact .var (.here he')
    | succ j ih => exact .app (.right he'.splitSelf) (.bvar (.cons he') rfl) ih
  exact .tlam (.lam (.letBang (.left (ctxEmpty_map_renTy he _).splitSelf)
    (.var (.here (ctxEmpty_map_renTy he _)))
    (.lam (hi (.cons (ctxEmpty_map_renTy he _)) n))))

/-- Doubling functional `dblLL : !(α ⊸ α) ⊸ !(α ⊸ α)` (uses both dereliction and digging). -/
def dblLL : LLTerm :=
  .lam (.letBang (.var 0) (.box (.lam (.app (.bvar 0) (.app (.bvar 0) (.var 0))))))

/-- Unstratified exponentiation combinator `expLL : Nat_LL ⊸ Nat_LL` (requires both dereliction
and digging; impossible in `ELL2` without an output `!`). -/
def expLL : LLTerm :=
  .lam (.tlam (.lam (.letBang (.var 0)
    (.letBang (.app (.app (.tapp (.var 1)) (.box dblLL)) (.box (.lam (.app (.bvar 0) (.var 0)))))
      (.bvar 0)))))

/-- Unstratified Kalmár tower combinator `towerLL : Nat_LL ⊸ Nat_LL`. -/
def towerLL : LLTerm :=
  .lam (.app (.app (.tapp (.var 0)) (.box expLL)) (churchNatLL 1))

private theorem dblLL_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (he : CtxEmpty Γ)
    (A : ELLTy) : LLHasType Δ Γ dblLL (.lolli (.bang (.lolli A A)) (.bang (.lolli A A))) := by
  refine .lam (.letBang (.left he.splitSelf) (.var (.here he)) ?_)
  refine .box (.cons he) (.lam ?_)
  exact .app (.right .nil) (.bvar (.cons .nil) rfl)
    (.app (.right .nil) (.bvar (.cons .nil) rfl) (.var (.here .nil)))

/-- `expLL` has unstratified endomorphism type `natLLTy ⊸ natLLTy` in full `LL`. -/
theorem expLL_typed : LLHasType [] [] expLL (.lolli natLLTy natLLTy) := by
  refine .lam (.tlam (.lam ?_))
  refine .letBang (.left (.right .nil)) (.var (.here (.cons .nil))) ?_
  refine .letBang (.none (.left .nil)) ?_ (.bvar (.cons (.cons .nil)) rfl)
  refine .app (A := .bang (.lolli (.tvar 0) (.tvar 0))) (.none (.left .nil)) ?_ ?_
  · refine .app (A := .bang (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.bang (.lolli (.tvar 0) (.tvar 0))))) (.none (.left .nil)) ?_ ?_
    · have hvar : LLHasType [.lolli (.tvar 0) (.tvar 0)] [none, some (renTy (· + 1) natLLTy)]
          (.var 1) natLLTy := by
        rw [renTy_natLLTy]; exact .var (.there (.here .nil))
      have htapp := LLHasType.tapp (B := .bang (.lolli (.tvar 0) (.tvar 0))) hvar
      simpa only [natLLTy, substTy0, substTy, substTy0Env, List.map_nil] using htapp
    · exact .box (.cons (.cons .nil)) (dblLL_typed .nil (.tvar 0))
  · exact .box (.cons (.cons .nil))
      (.lam (.app (.right .nil) (.bvar (.cons .nil) rfl) (.var (.here .nil))))

/-- `towerLL` has unstratified endomorphism type `natLLTy ⊸ natLLTy` in full `LL`. -/
theorem towerLL_typed : LLHasType [] [] towerLL (.lolli natLLTy natLLTy) := by
  refine .lam (.app (A := natLLTy) (.left .nil) ?_ (churchNatLL_typed 1 (.cons .nil)))
  refine .app (A := .bang (.lolli natLLTy natLLTy)) (.left .nil) ?_ (.box (.cons .nil) expLL_typed)
  have hvar : LLHasType [] [some natLLTy] (.var 0) natLLTy := .var (.here .nil)
  have htapp := LLHasType.tapp (B := natLLTy) hvar
  simpa only [natLLTy, substTy0, substTy, substTy0Env] using htapp

private theorem llStep_congr1 (f : LLTerm → LLTerm)
    {a b : LLTerm} (h : LLSteps a b) (hf : ∀ {x y}, LLStep x y → LLStep (f x) (f y)) :
    LLSteps (f a) (f b) := by
  induction h with | refl => exact .refl _ | head h1 _ ih => exact .head (hf h1) ih

private theorem llSubstLin0_iterAppLL_bvar0 (u : LLTerm) :
    ∀ k : Nat, llSubstLin0 u (iterAppLL (.bvar 0) k (.var 0)) = iterAppLL (.bvar 0) k u
  | 0 => rfl
  | k + 1 => by
      have ih := llSubstLin0_iterAppLL_bvar0 u k
      rw [iterAppLL, llSubstLin0, llSubstLin]
      change LLTerm.app (.bvar 0) (llSubstLin0 u (iterAppLL (.bvar 0) k (.var 0))) =
        iterAppLL (.bvar 0) (k + 1) u
      rw [ih]; rfl

private theorem iterAppLL_add (f : LLTerm) (a b : Nat) (x : LLTerm) :
    iterAppLL f a (iterAppLL f b x) = iterAppLL f (a + b) x := by
  induction a with
  | zero => simp only [iterAppLL, Nat.zero_add]
  | succ k ih => simp only [iterAppLL, Nat.succ_add, ih]

private theorem llSubstBang0_iterAppLL (b : LLTerm) :
    ∀ (k : Nat), llSubstBang0 b (iterAppLL (.bvar 0) k (.var 0)) = iterAppLL b k (.var 0)
  | 0 => rfl
  | k + 1 => by
      have ih := llSubstBang0_iterAppLL b k
      rw [iterAppLL, llSubstBang0, llSubstBang]
      change LLTerm.app b (llSubstBang0 b (iterAppLL (.bvar 0) k (.var 0))) =
        iterAppLL b (k + 1) (.var 0)
      rw [ih]; rfl

private theorem dblLL_step_iter (m : Nat) :
    LLSteps (.app dblLL (.box (.lam (iterAppLL (.bvar 0) m (.var 0)))))
      (.box (.lam (iterAppLL (.bvar 0) (m + m) (.var 0)))) := by
  have h1 : LLStep (.app dblLL (.box (.lam (iterAppLL (.bvar 0) m (.var 0)))))
      (.letBang (.box (.lam (iterAppLL (.bvar 0) m (.var 0))))
        (.box (.lam (.app (.bvar 0) (.app (.bvar 0) (.var 0)))))) := .betaLam _ _
  have h2 : LLStep
      (.letBang (.box (.lam (iterAppLL (.bvar 0) m (.var 0))))
        (.box (.lam (.app (.bvar 0) (.app (.bvar 0) (.var 0))))))
      (.box (.lam (.app (.lam (iterAppLL (.bvar 0) m (.var 0)))
        (.app (.lam (iterAppLL (.bvar 0) m (.var 0))) (.var 0))))) := .betaBang _ _
  have h3 : LLStep
      (.box (.lam (.app (.lam (iterAppLL (.bvar 0) m (.var 0)))
        (.app (.lam (iterAppLL (.bvar 0) m (.var 0))) (.var 0)))))
      (.box (.lam (.app (.lam (iterAppLL (.bvar 0) m (.var 0)))
        (iterAppLL (.bvar 0) m (.var 0))))) := by
    refine .box (.lam (.appR ?_))
    have hb := LLStep.betaLam (iterAppLL (.bvar 0) m (.var 0)) (.var 0)
    rwa [llSubstLin0_iterAppLL_bvar0] at hb
  have h4 : LLStep
      (.box (.lam (.app (.lam (iterAppLL (.bvar 0) m (.var 0)))
        (iterAppLL (.bvar 0) m (.var 0)))))
      (.box (.lam (iterAppLL (.bvar 0) (m + m) (.var 0)))) := by
    refine .box (.lam ?_)
    have hb := LLStep.betaLam (iterAppLL (.bvar 0) m (.var 0)) (iterAppLL (.bvar 0) m (.var 0))
    rwa [llSubstLin0_iterAppLL_bvar0, iterAppLL_add] at hb
  exact .head h1 (.head h2 (.head h3 (.single h4)))

private theorem iterAppLL_dblLL (k : Nat) :
    ∀ m : Nat, LLSteps (iterAppLL dblLL k (.box (.lam (iterAppLL (.bvar 0) m (.var 0)))))
      (.box (.lam (iterAppLL (.bvar 0) (m * 2 ^ k) (.var 0)))) := by
  induction k with
  | zero => intro m; simp only [iterAppLL, Nat.pow_zero, Nat.mul_one]; exact .refl _
  | succ j ih =>
      intro m
      have h1 := llStep_congr1 (.app dblLL) (ih m) LLStep.appR
      have h2 := dblLL_step_iter (m * 2 ^ j)
      have heq : m * 2 ^ j + m * 2 ^ j = m * 2 ^ (j + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
      rw [heq] at h2
      exact h1.trans h2

private theorem llRenLin_churchNatLL (ξ : Nat → Nat) (n : Nat) :
    llRenLin ξ (churchNatLL n) = churchNatLL n := by
  have hi : ∀ k, llRenLin (liftRen (liftRen ξ)) (iterAppLL (.bvar 0) k (.var 0)) =
      iterAppLL (.bvar 0) k (.var 0) := by
    intro k; induction k with | zero => rfl | succ j ih => simp only [iterAppLL, llRenLin, ih]
  simp only [churchNatLL, llRenLin, liftRen, hi]

private theorem llRenBang_churchNatLL (ξ : Nat → Nat) (n : Nat) :
    llRenBang ξ (churchNatLL n) = churchNatLL n := by
  have hi : ∀ k, llRenBang (liftRen ξ) (iterAppLL (.bvar 0) k (.var 0)) =
      iterAppLL (.bvar 0) k (.var 0) := by
    intro k; induction k with | zero => rfl | succ j ih => simp only [iterAppLL, llRenBang, liftRen, ih]
  simp only [churchNatLL, llRenBang, hi]

private theorem llSubstLin_churchNatLL (ρ : Nat → LLTerm) (n : Nat) :
    llSubstLin ρ (churchNatLL n) = churchNatLL n := by
  have hi : ∀ k,
      llSubstLin (fun i => match i with
        | 0 => .var 0
        | j + 1 => llRenLin (· + 1) (llRenBang (· + 1)
            (match j with | 0 => .var 0 | m + 1 => llRenLin (· + 1) (ρ m))))
        (iterAppLL (.bvar 0) k (.var 0)) = iterAppLL (.bvar 0) k (.var 0) := by
    intro k; induction k with | zero => rfl | succ j ih => simp only [iterAppLL, llSubstLin, ih]
  simp only [churchNatLL, llSubstLin, hi]

/-- `expLL (churchNatLL k)` reduces to `churchNatLL (2 ^ k)`. -/
theorem expLL_reduces (k : Nat) : LLSteps (.app expLL (churchNatLL k)) (churchNatLL (2 ^ k)) := by
  have h1 : LLStep (.app expLL (churchNatLL k))
      (.tlam (.lam (.letBang (.var 0)
        (.letBang (.app (.app (.tapp (churchNatLL k)) (.box dblLL))
          (.box (.lam (.app (.bvar 0) (.var 0))))) (.bvar 0))))) := by
    unfold expLL
    have hb := LLStep.betaLam
      (.tlam (.lam (.letBang (.var 0)
        (.letBang (.app (.app (.tapp (.var 1)) (.box dblLL))
          (.box (.lam (.app (.bvar 0) (.var 0))))) (.bvar 0))))) (churchNatLL k)
    simpa only [llSubstLin0, llSubstLin, llRenLin_churchNatLL, llRenBang_churchNatLL] using hb
  have hinner : LLSteps
      (.letBang (.app (.app (.tapp (churchNatLL k)) (.box dblLL))
        (.box (.lam (.app (.bvar 0) (.var 0))))) (.bvar 0))
      (.lam (iterAppLL (.bvar 0) (2 ^ k) (.var 0))) := by
    have s1 : LLStep (.tapp (churchNatLL k))
        (.lam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) k (.var 0))))) := .betaForall _
    have s2 : LLStep
        (.app (.lam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) k (.var 0))))) (.box dblLL))
        (.letBang (.box dblLL) (.lam (iterAppLL (.bvar 0) k (.var 0)))) := by
      have hb := LLStep.betaLam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) k (.var 0)))) (.box dblLL)
      have hi : ∀ j, llSubstLin (fun i => match i with
          | 0 => .var 0
          | m + 1 => llRenLin (· + 1) (llRenBang (· + 1)
              (match m with | 0 => .box dblLL | p + 1 => .var p)))
          (iterAppLL (.bvar 0) j (.var 0)) = iterAppLL (.bvar 0) j (.var 0) := by
        intro j; induction j with | zero => rfl | succ q ih => simp only [iterAppLL, llSubstLin, ih]
      simpa only [llSubstLin0, llSubstLin, hi] using hb
    have s3 : LLStep (.letBang (.box dblLL) (.lam (iterAppLL (.bvar 0) k (.var 0))))
        (.lam (iterAppLL dblLL k (.var 0))) := by
      have hb := LLStep.betaBang dblLL (.lam (iterAppLL (.bvar 0) k (.var 0)))
      rw [llSubstBang0, llSubstBang] at hb
      change LLStep _ (.lam (llSubstBang0 dblLL (iterAppLL (.bvar 0) k (.var 0)))) at hb
      rwa [llSubstBang0_iterAppLL] at hb
    have s4 : LLStep
        (.app (.lam (iterAppLL dblLL k (.var 0))) (.box (.lam (.app (.bvar 0) (.var 0)))))
        (iterAppLL dblLL k (.box (.lam (iterAppLL (.bvar 0) 1 (.var 0))))) := by
      have hi : ∀ j, llSubstLin0 (.box (.lam (.app (.bvar 0) (.var 0)))) (iterAppLL dblLL j (.var 0)) =
          iterAppLL dblLL j (.box (.lam (iterAppLL (.bvar 0) 1 (.var 0)))) := by
        intro j; induction j with
        | zero => rfl
        | succ q ih =>
            simp only [iterAppLL, llSubstLin0, llSubstLin] at ih ⊢
            rw [ih]; rfl
      have hb := LLStep.betaLam (iterAppLL dblLL k (.var 0)) (.box (.lam (.app (.bvar 0) (.var 0))))
      rwa [hi k] at hb
    have s5 := iterAppLL_dblLL k 1
    simp only [Nat.one_mul] at s5
    have s6 : LLStep (.letBang (.box (.lam (iterAppLL (.bvar 0) (2 ^ k) (.var 0)))) (.bvar 0))
        (.lam (iterAppLL (.bvar 0) (2 ^ k) (.var 0))) := .betaBang _ _
    have pre : LLSteps
        (.app (.app (.tapp (churchNatLL k)) (.box dblLL)) (.box (.lam (.app (.bvar 0) (.var 0)))))
        (.box (.lam (iterAppLL (.bvar 0) (2 ^ k) (.var 0)))) :=
      .head (.appL (.appL s1)) (.head (.appL s2) (.head (.appL s3) (.head s4 s5)))
    exact (llStep_congr1 (fun e => .letBang e (.bvar 0)) pre LLStep.letBangL).trans (.single s6)
  exact .head h1 (llStep_congr1 (fun b => .tlam (.lam (.letBang (.var 0) b))) hinner
    (fun h => .tlam (.lam (.letBangR h))))

/-- `towerLL (churchNatLL n)` reduces to `churchNatLL (tower n)`. -/
theorem towerLL_reduces (n : Nat) : LLSteps (.app towerLL (churchNatLL n)) (churchNatLL (tower n)) := by
  have h1 : LLStep (.app towerLL (churchNatLL n))
      (.app (.app (.tapp (churchNatLL n)) (.box expLL)) (churchNatLL 1)) := by
    unfold towerLL
    have hb := LLStep.betaLam (.app (.app (.tapp (.var 0)) (.box expLL)) (churchNatLL 1)) (churchNatLL n)
    simpa only [llSubstLin0, llSubstLin, llSubstLin_churchNatLL] using hb
  have s1 : LLStep (.tapp (churchNatLL n))
      (.lam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) n (.var 0))))) := .betaForall _
  have s2 : LLStep (.app (.lam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) n (.var 0))))) (.box expLL))
      (.letBang (.box expLL) (.lam (iterAppLL (.bvar 0) n (.var 0)))) := by
    have hb := LLStep.betaLam (.letBang (.var 0) (.lam (iterAppLL (.bvar 0) n (.var 0)))) (.box expLL)
    have hi : ∀ j, llSubstLin (fun i => match i with
        | 0 => .var 0
        | m + 1 => llRenLin (· + 1) (llRenBang (· + 1)
            (match m with | 0 => .box expLL | p + 1 => .var p)))
        (iterAppLL (.bvar 0) j (.var 0)) = iterAppLL (.bvar 0) j (.var 0) := by
      intro j; induction j with | zero => rfl | succ q ih => simp only [iterAppLL, llSubstLin, ih]
    simpa only [llSubstLin0, llSubstLin, hi] using hb
  have s3 : LLStep (.letBang (.box expLL) (.lam (iterAppLL (.bvar 0) n (.var 0))))
      (.lam (iterAppLL expLL n (.var 0))) := by
    have hb := LLStep.betaBang expLL (.lam (iterAppLL (.bvar 0) n (.var 0)))
    rw [llSubstBang0, llSubstBang] at hb
    change LLStep _ (.lam (llSubstBang0 expLL (iterAppLL (.bvar 0) n (.var 0)))) at hb
    rwa [llSubstBang0_iterAppLL] at hb
  have s4 : LLStep (.app (.lam (iterAppLL expLL n (.var 0))) (churchNatLL 1))
      (iterAppLL expLL n (churchNatLL 1)) := by
    have hi : ∀ j, llSubstLin0 (churchNatLL 1) (iterAppLL expLL j (.var 0)) =
        iterAppLL expLL j (churchNatLL 1) := by
      intro j; induction j with
      | zero => rfl
      | succ q ih =>
          simp only [iterAppLL, llSubstLin0, llSubstLin] at ih ⊢
          rw [ih]; rfl
    have hb := LLStep.betaLam (iterAppLL expLL n (.var 0)) (churchNatLL 1)
    rwa [hi n] at hb
  have hiter : ∀ k, LLSteps (iterAppLL expLL k (churchNatLL 1)) (churchNatLL (tower k)) := by
    intro k; induction k with
    | zero => exact .refl _
    | succ j ih =>
        exact (llStep_congr1 (.app expLL) ih LLStep.appR).trans (expLL_reduces (tower j))
  exact .head h1 (.head (.appL (.appL s1)) (.head (.appL s2) (.head (.appL s3) (.head s4 (hiter n)))))

/-- **Unstratified Dereliction + Digging Recovers Nonelementary `Tower(n)` Growth
(`dereliction_digging_recovers_tower_growth`):**
Extending `ELL2` with dereliction (`!A ⊸ A`) and digging (`!A ⊸ !!A`) types the linear-size
program family `t_n := app towerLL (churchNatLL n)` (`llSize t_n ≤ 2 * n + 60`) whose normal form
`churchNatLL (tower n)` has size at least `StatmanOrevkovNonelementarySpeedup.tower n`. -/
theorem dereliction_digging_recovers_tower_growth (n : Nat) :
    let t := LLTerm.app towerLL (churchNatLL n)
    let nf := churchNatLL (tower n)
    LLHasType [] [] t natLLTy ∧
    llSize t ≤ 2 * n + 60 ∧
    LLSteps t nf ∧
    IsLLNormal nf ∧
    tower n ≤ llSize nf := by
  refine ⟨.app .nil towerLL_typed (churchNatLL_typed n .nil), ?_, towerLL_reduces n,
    churchNatLL_isNormal (tower n), ?_⟩
  · have hc := llSize_churchNatLL n
    have ht : llSize towerLL ≤ 45 := by
      simp only [towerLL, churchNatLL, expLL, dblLL, iterAppLL, llSize]; omega
    simp only [llSize]; omega
  · have hc := llSize_churchNatLL (tower n); omega

/-- **Structural Separation Between Stratified `ELL2` and Unstratified `LL`
(`ell_vs_ll_tower_separation`):**
1. Every fixed-depth `d` family of well-typed `ELL2` terms of size `S` normalizes in at most
   `iterExp d ((S + 4) ^ 3)` steps to a normal form of size `≤ iterExp d ((S + 4) ^ 3)`.
2. In contrast, restoring dereliction and digging (`LL`) yields a fixed-program linear-size family
   `t_n` (`llSize t_n ≤ 2 * n + 60`) whose normal form size `≥ tower n` eventually dominates
   `iterExp d ((2 * n + 64) ^ 3)` for every fixed tower height `d`. -/
theorem ell_vs_ll_tower_separation (d : Nat) :
    (∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy} {t : ELLTerm},
      HasType Δ Γ t A → boxDepth t ≤ d →
      ∃ nf k, ELLSteps t nf ∧ IsNormal nf ∧
        k ≤ iterExp d ((fullSize t + 4) ^ 3) ∧
        fullSize nf ≤ iterExp d ((fullSize t + 4) ^ 3)) ∧
    (∃ N : Nat, ∀ n ≥ N,
      let t := LLTerm.app towerLL (churchNatLL n)
      let nf := churchNatLL (tower n)
      LLHasType [] [] t natLLTy ∧ LLSteps t nf ∧ IsLLNormal nf ∧
      iterExp d ((llSize t + 4) ^ 3) < llSize nf) := by
  constructor
  · intro Δ Γ A t ht hbd
    obtain ⟨nf, k, htr, hk, _, hnorm⟩ := roundStep_elementary_normalization d ht hbd
    exact ⟨nf, k, htr.to_ellSteps.1, hnorm, hk, htr.to_ellSteps.2.2⟩
  · obtain ⟨N, hN⟩ := elementary_eventually_lt_tower d (64 ^ 3) 3
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨ht, hsz, hred, hnorm, hlb⟩ := dereliction_digging_recovers_tower_growth n
    refine ⟨ht, hred, hnorm, ?_⟩
    have hbase : llSize (.app towerLL (churchNatLL n)) + 4 ≤ 64 * (n + 1) := by omega
    have hcube : (llSize (.app towerLL (churchNatLL n)) + 4) ^ 3 ≤ 64 ^ 3 * (n + 1) ^ 3 := by
      have h1 := Nat.pow_le_pow_left hbase 3
      rwa [Nat.mul_pow] at h1
    have hdom := hN n hn
    have hiter := iterTower_mono_right d hcube
    exact Nat.lt_of_le_of_lt hiter (Nat.lt_of_lt_of_le hdom hlb)

end PNP.ElementaryLinearLogic
