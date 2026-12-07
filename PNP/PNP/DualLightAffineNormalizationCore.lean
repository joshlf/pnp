/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DualLightAffineLogicCore

/-!
# Dual Light Affine Logic (`DLAL`): Depth-`0` Origin-Tag Linearity & Quadratic Bound

This file proves the core depth-`0` quadratic normalization infrastructure for Dual Light Affine
Logic (`DLAL`) defined in `PNP.DualLightAffineLogicCore`, supporting `PNP.DualLightAffineNormalization`:

- Patrick Baillot and Kazushige Terui (*LICS 2004* / *Information & Computation* 207(1):41–62,
  2009), *"Light types for polynomial time computation in lambda calculus"*;
- Jean-Yves Girard (1998), *Light Linear Logic*, and Andrea Asperti–Luca Roversi (2002),
  *Intuitionistic Light Affine Logic*;
- Yves Lafont (2004), *Soft Linear Logic and Polynomial Time*;
- Olivier Laurent's Coq `Yalla` style and Sebastien Heraud–David Nowak (*ITP 2011*, Coq
  `bellantonicook`).

## Contents
1. **Arithmetic & Depth-`0` Size Potentials**: `four_mul_le_sq`, `pow_add_le_pow_sum`,
   `sum_pow_le_pow_sum`, `pow_add_ge_pow_add`, `StepAt0`, `stepAt0_decreases_size0`.
2. **Origin-Tag Tracking (`TagTerm`) & Affine Substitution Invariants**: `renLinTag_invs`,
   `renImpTag_invs`, `tyRenameTag_invs`, `substLinTag_single`, `substImpTag_preserves`.
3. **Depth-`0` Step Lifting & Quadratic Bound**: `stepAt0_tag_lift`, `tagInitAux_spec`,
   `StepAt0N`, `stepAt0N_to_dlalStepsN`, and `dlalStepsN_stepAt0_bound`.
-/

namespace PNP.DualLightAffineLogic

/-! ## Section 1: Stratified Depth-`0` Quadratic Bound & Polynomial Normalization -/

/-- AM-GM integer form: `4 * a * b ≤ (a + b)^2`. -/
private theorem four_mul_le_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_comm d a; simp only [Nat.add_mul, Nat.mul_add]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_comm b d; simp only [Nat.add_mul, Nat.mul_add]; omega

/-- Superadditivity of powers `a^M + b^M ≤ (a + b)^M` for `M ≥ 1`. -/
private theorem pow_add_le_pow_sum {a b M : Nat} (hM : 1 ≤ M) : a ^ M + b ^ M ≤ (a + b) ^ M := by
  induction M with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
          have hmul := Nat.mul_le_mul_left (a + b) (ih (by omega))
          have ha : a * a ^ (k + 1) ≤ (a + b) * a ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          have hb : b * b ^ (k + 1) ≤ (a + b) * b ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1), Nat.pow_succ (a + b) (k + 1),
            Nat.mul_comm (a ^ (k + 1)) a, Nat.mul_comm (b ^ (k + 1)) b,
            Nat.mul_comm ((a + b) ^ (k + 1)) (a + b), Nat.mul_add] at *
          omega

/-- List superadditivity `(xs.map (· ^ M)).sum ≤ xs.sum ^ M` for `M ≥ 1`. -/
private theorem sum_pow_le_pow_sum (M : Nat) (hM : 1 ≤ M) :
    ∀ xs : List Nat, (xs.map (· ^ M)).sum ≤ xs.sum ^ M
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.le_trans (Nat.add_le_add_left (sum_pow_le_pow_sum M hM xs) _)
        (pow_add_le_pow_sum hM)

/-- Monotonicity lower bound `(X + Y)^M ≥ X^M + Y` for `X ≥ 1` and `M ≥ 1`. -/
private theorem pow_add_ge_pow_add {X Y M : Nat} (hX : 1 ≤ X) (hM : 1 ≤ M) :
    X ^ M + Y ≤ (X + Y) ^ M := by
  induction M with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
          have ih' := ih (by omega)
          have hpow1 : 1 ≤ X ^ (k + 1) := Nat.one_le_pow _ _ hX
          have hy : Y ≤ Y * X ^ (k + 1) := Nat.le_mul_of_pos_right _ hpow1
          have hmul : (X + Y) * (X ^ (k + 1) + Y) ≤ (X + Y) * (X + Y) ^ (k + 1) :=
            Nat.mul_le_mul_left _ ih'
          have hexp : (X + Y) * (X ^ (k + 1) + Y) =
              X * X ^ (k + 1) + X * Y + Y * X ^ (k + 1) + Y * Y := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          rw [Nat.pow_succ X (k + 1), Nat.pow_succ (X + Y) (k + 1),
            Nat.mul_comm (X ^ (k + 1)) X, Nat.mul_comm ((X + Y) ^ (k + 1)) (X + Y)]
          omega

/-- Step-counted multi-step DLAL reduction relation `DLALStepsN t n t'`. -/
inductive DLALStepsN : DLALTerm → Nat → DLALTerm → Prop where
  | refl (t : DLALTerm) : DLALStepsN t 0 t
  | head {t u v : DLALTerm} {n : Nat} : DLALStep t u → DLALStepsN u n v → DLALStepsN t (n + 1) v

/-- Transitivity of step-counted DLAL reduction. -/
theorem DLALStepsN.trans {t u v : DLALTerm} {m n : Nat}
    (h₁ : DLALStepsN t m u) (h₂ : DLALStepsN u n v) : DLALStepsN t (m + n) v := by
  induction h₁ with
  | refl _ => simpa using h₂
  | head hs _ ih =>
      have h' := ih h₂
      simpa [Nat.succ_add] using DLALStepsN.head hs h'

/-- Forget step counts from `DLALStepsN` to `DLALSteps`. -/
theorem DLALStepsN.toDLALSteps {t t' : DLALTerm} {n : Nat} (h : DLALStepsN t n t') :
    DLALSteps t t' := by
  induction h with
  | refl _ => exact Star.refl _
  | head hs _ ih => exact Star.head hs ih

/-- Single-step depth-`0` DLAL reduction (excludes `appImpR` and `paraBody` at depth `≥ 1`). -/
inductive StepAt0 : DLALTerm → DLALTerm → Prop where
  | step0 {t t' : DLALTerm} : Step0 t t' → StepAt0 t t'
  | lamLin {A : DLALType} {b b' : DLALTerm} : StepAt0 b b' → StepAt0 (.lamLin A b) (.lamLin A b')
  | appLinL {f f' a : DLALTerm} : StepAt0 f f' → StepAt0 (.appLin f a) (.appLin f' a)
  | appLinR {f a a' : DLALTerm} : StepAt0 a a' → StepAt0 (.appLin f a) (.appLin f a')
  | lamImp {A : DLALType} {b b' : DLALTerm} : StepAt0 b b' → StepAt0 (.lamImp A b) (.lamImp A b')
  | appImpL {f f' : DLALTerm} {impSrc : Option Nat} {a : DLALTerm} :
      StepAt0 f f' → StepAt0 (.appImp f impSrc a) (.appImp f' impSrc a)
  | paraArg (pre : List (Sum Nat DLALTerm)) {u u' : DLALTerm}
      (post : List (Sum Nat DLALTerm)) (b : DLALTerm) :
      StepAt0 u u' →
      StepAt0 (.para (pre ++ .inr u :: post) b) (.para (pre ++ .inr u' :: post) b)
  | tLam {b b' : DLALTerm} : StepAt0 b b' → StepAt0 (.tLam b) (.tLam b')
  | tApp {f f' : DLALTerm} {B : DLALType} : StepAt0 f f' → StepAt0 (.tApp f B) (.tApp f' B)

/-- Every `StepAt0` step is a valid `DLALStep`. -/
theorem stepAt0_to_dlalStep {t t' : DLALTerm} (h : StepAt0 t t') : DLALStep t t' := by
  induction h with
  | step0 hs => exact .step0 hs
  | lamLin _ ih => exact .lamLin ih
  | appLinL _ ih => exact .appLinL ih
  | appLinR _ ih => exact .appLinR ih
  | lamImp _ ih => exact .lamImp ih
  | appImpL _ ih => exact .appImpL ih
  | paraArg pre post b _ ih => exact .paraArg pre post b ih
  | tLam _ ih => exact .tLam ih
  | tApp _ ih => exact .tApp ih

/-- At `boxDepth = 0`, every `DLALStep` is already a `StepAt0` step. -/
theorem stepAt0_of_boxDepth_zero {t t' : DLALTerm} (hs : DLALStep t t') (hd : boxDepth t = 0) :
    StepAt0 t t' := by
  induction hs with
  | step0 hs0 => exact .step0 hs0
  | lamLin _ ih => exact .lamLin (ih hd)
  | appLinL _ ih => simp only [boxDepth] at hd; exact .appLinL (ih (by omega))
  | appLinR _ ih => simp only [boxDepth] at hd; exact .appLinR (ih (by omega))
  | lamImp _ ih => exact .lamImp (ih hd)
  | appImpL _ _ => simp only [boxDepth] at hd; omega
  | appImpR _ _ => simp only [boxDepth] at hd; omega
  | paraArg _ _ _ _ _ => simp only [boxDepth] at hd; omega
  | paraBody _ _ => simp only [boxDepth] at hd; omega
  | tLam _ ih => exact .tLam (ih hd)
  | tApp _ ih => exact .tApp (ih hd)

mutual
  /-- Count of depth-`0` intuitionistic `.inl` captures across `para` argument spines. -/
  def inlCount0 : DLALTerm → Nat
    | .var _ => 0
    | .lamLin _ b => inlCount0 b
    | .appLin f a => inlCount0 f + inlCount0 a
    | .lamImp _ b => inlCount0 b
    | .appImp f _ _ => inlCount0 f
    | .para args _ => inlCount0Args args
    | .tLam b => inlCount0 b
    | .tApp f _ => inlCount0 f

  /-- Count of `.inl` captures in a `para` argument spine. -/
  def inlCount0Args : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => 1 + inlCount0Args as
    | .inr u :: as => inlCount0 u + inlCount0Args as
end

mutual
  /-- Total `fullSize` of all depth-`1` sealed bodies (`appImp` arguments and `para` bodies). -/
  def box1BodySum : DLALTerm → Nat
    | .var _ => 0
    | .lamLin _ b => box1BodySum b
    | .appLin f a => box1BodySum f + box1BodySum a
    | .lamImp _ b => box1BodySum b
    | .appImp f _ a => box1BodySum f + fullSize a
    | .para args b => box1BodySumArgs args + fullSize b
    | .tLam b => box1BodySum b
    | .tApp f _ => box1BodySum f

  /-- Total depth-`1` sealed body size across `para` argument spines. -/
  def box1BodySumArgs : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => box1BodySumArgs as
    | .inr u :: as => box1BodySum u + box1BodySumArgs as
end

/-- Exact partition identity `fullSize t = size0 t + inlCount0 t + box1BodySum t`. -/
theorem fullSize_eq_split :
    (∀ t : DLALTerm, fullSize t = size0 t + inlCount0 t + box1BodySum t) ∧
    (∀ as : List (Sum Nat DLALTerm), fullSizeArgs as = size0Args as + inlCount0Args as + box1BodySumArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro _ _ ih; simp [fullSize, size0, inlCount0, box1BodySum, ih]; omega
  · intro _ _ ihf iha; simp [fullSize, size0, inlCount0, box1BodySum, ihf, iha]; omega
  · intro _ _ ih; simp [fullSize, size0, inlCount0, box1BodySum, ih]; omega
  · intro _ _ _ ihf _; simp [fullSize, size0, inlCount0, box1BodySum, ihf]; omega
  · intro _ _ ihas _; simp [fullSize, size0, inlCount0, box1BodySum, ihas]; omega
  · intro _ ih; simp [fullSize, size0, inlCount0, box1BodySum, ih]; omega
  · intro _ _ ih; simp [fullSize, size0, inlCount0, box1BodySum, ih]; omega
  · rfl
  · intro _ _ ih; simp [fullSizeArgs, size0Args, inlCount0Args, box1BodySumArgs, ih]; omega
  · intro _ _ ihu iha; simp [fullSizeArgs, size0Args, inlCount0Args, box1BodySumArgs, ihu, iha]; omega

/-- `size0` is invariant under `renLin`. -/
theorem size0_renLin :
    (∀ (t : DLALTerm) (ρ : Nat → Nat), size0 (renLin ρ t) = size0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ρ : Nat → Nat), size0Args (renLinArgs ρ as) = size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renLin, renLinArgs, size0, size0Args]

/-- `size0` is invariant under `renImp`. -/
theorem size0_renImp :
    (∀ (t : DLALTerm) (ρ : Nat → Nat), size0 (renImp ρ t) = size0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ρ : Nat → Nat), size0Args (renImpArgs ρ as) = size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renImp, renImpArgs, size0, size0Args]

/-- `size0` is invariant under `tyRenameTerm`. -/
theorem size0_tyRenameTerm :
    (∀ (t : DLALTerm) (ξ : Nat → Nat), size0 (tyRenameTerm ξ t) = size0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ξ : Nat → Nat), size0Args (tyRenameTermArgs ξ as) = size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tyRenameTerm, tyRenameTermArgs, size0, size0Args]

/-- `size0` is invariant under `tySubstTerm`. -/
theorem size0_tySubstTerm :
    (∀ (t : DLALTerm) (σ : Nat → DLALType), size0 (tySubstTerm σ t) = size0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALType), size0Args (tySubstTermArgs σ as) = size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tySubstTerm, tySubstTermArgs, size0, size0Args]

/-- When every occurring linear variable maps to a term of `size0 ≤ 1`, `substLin` does not grow `size0`. -/
theorem size0_substLin_le_of_le_one :
    (∀ (t : DLALTerm) (σ : Nat → DLALTerm),
      (∀ x, 0 < occLin x t → size0 (σ x) ≤ 1) → size0 (substLin σ t) ≤ size0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALTerm),
      (∀ x, 0 < occLinArgs x as → size0 (σ x) ≤ 1) → size0Args (substLinArgs σ as) ≤ size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ hσ; exact hσ i (by simp [occLin])
  · intro _ _ ih σ hσ; simp only [substLin, size0]
    have h1 := ih (liftLinSubst 1 σ) fun x hx => match x with
      | 0 => Nat.le_refl 1
      | n + 1 => by simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte,
          Nat.add_sub_cancel, size0_renLin.1]; exact hσ n hx
    omega
  · intro _ _ ihf iha σ hσ; simp only [substLin, size0]
    have h1 := ihf σ fun x hx => hσ x (by simp [occLin]; omega)
    have h2 := iha σ fun x hx => hσ x (by simp [occLin]; omega); omega
  · intro _ _ ih σ hσ; simp only [substLin, size0]
    have h1 := ih (shiftImpInLinSubst σ) fun x hx => by simp [shiftImpInLinSubst, size0_renImp.1]; exact hσ x hx
    omega
  · intro _ _ _ ihf _ σ hσ; simp only [substLin, size0]; have := ihf σ hσ; omega
  · intro _ _ ihas _ σ hσ; simp only [substLin, size0]; have := ihas σ hσ; omega
  · intro _ ih σ hσ; simp only [substLin, size0]
    have h1 := ih (fun x => tyShiftTerm (σ x)) fun x hx => by
      change size0 (tyRenameTerm Nat.succ (σ x)) ≤ 1; rw [size0_tyRenameTerm.1]; exact hσ x hx
    omega
  · intro _ _ ih σ hσ; simp only [substLin, size0]; have := ih σ hσ; omega
  · intro _ _; exact Nat.le_refl 0
  · intro _ _ ihas σ hσ; exact ihas σ hσ
  · intro _ _ ihu ihas σ hσ; simp only [substLinArgs, size0Args]
    have h1 := ihu σ fun x hx => hσ x (by simp [occLinArgs]; omega)
    have h2 := ihas σ fun x hx => hσ x (by simp [occLinArgs]; omega); omega

/-- General `size0` bound for affine substitution of a single term `a` at index `j`. -/
private def singleSubst (j : Nat) (a : DLALTerm) (x : Nat) : DLALTerm :=
  if x < j then .var x else if x = j then a else .var (x - 1)

/-- Lifting single-variable `singleSubst` across one linear binder. -/
private theorem liftLinSubst_singleSubst (j : Nat) (a : DLALTerm) :
    liftLinSubst 1 (singleSubst j a) = singleSubst (j + 1) (renLin (· + 1) a) := by
  funext x; cases x with
  | zero => rfl
  | succ n =>
      simp only [liftLinSubst, singleSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hn : n < j
      · simp [hn, show n + 1 < j + 1 by omega, renLin]
      · by_cases heq : n = j
        · subst heq; simp [Nat.lt_irrefl]
        · simp [hn, heq, show ¬ n + 1 < j + 1 by omega, renLin, show n - 1 + 1 = n + 1 - 1 by omega]

/-- `singleSubst j a x` has `size0 ≤ 1` whenever `x ≠ j`. -/
private theorem singleSubst_size0_le_one {j : Nat} {a : DLALTerm} {x : Nat} (hne : x ≠ j) :
    size0 (singleSubst j a x) ≤ 1 := by
  dsimp [singleSubst]; by_cases h1 : x < j <;> simp [h1, hne, size0]

/-- Single linear substitution satisfies `size0 ≤ size0 t + size0 a` when `occLin j t ≤ 1`. -/
theorem size0_substLin_single_le :
    (∀ (t : DLALTerm) (j : Nat) (a : DLALTerm),
      occLin j t ≤ 1 → size0 (substLin (singleSubst j a) t) ≤ size0 t + size0 a) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (j : Nat) (a : DLALTerm),
      occLinArgs j as ≤ 1 → size0Args (substLinArgs (singleSubst j a) as) ≤ size0Args as + size0 a) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j a _; dsimp [singleSubst, substLin]
    split
    · simp [size0]
    · split <;> simp [size0]
  · intro _ _ ih j a hocc; simp only [substLin, size0, liftLinSubst_singleSubst]
    have ih' := ih (j + 1) (renLin (· + 1) a) hocc; rw [size0_renLin.1] at ih'; omega
  · intro f a' ihf iha j arg hocc; simp only [occLin] at hocc; simp only [substLin, size0]
    rcases Nat.eq_zero_or_pos (occLin j f) with hf0 | hfpos
    · have := size0_substLin_le_of_le_one.1 f (singleSubst j arg)
        fun x hx => singleSubst_size0_le_one (fun h => by subst x; omega)
      have := iha j arg (by omega); omega
    · have ha0 : occLin j a' = 0 := by omega
      have := ihf j arg (by omega)
      have := size0_substLin_le_of_le_one.1 a' (singleSubst j arg)
        fun x hx => singleSubst_size0_le_one (fun h => by subst x; omega)
      omega
  · intro _ _ ih j a hocc
    have hsh : shiftImpInLinSubst (singleSubst j a) = singleSubst j (renImp Nat.succ a) := by
      funext x; dsimp [shiftImpInLinSubst, singleSubst]
      by_cases h1 : x < j <;> by_cases h2 : x = j <;> simp [h1, h2, renImp]
    simp only [substLin, size0, hsh]; have ih' := ih j (renImp Nat.succ a) hocc
    rw [size0_renImp.1] at ih'; omega
  · intro _ _ _ ihf _ j a hocc; simp only [substLin, size0]; have := ihf j a hocc; omega
  · intro _ _ ihas _ j a hocc; simp only [substLin, size0]; have := ihas j a hocc; omega
  · intro _ ih j a hocc
    have hty : (fun x => tyShiftTerm (singleSubst j a x)) = singleSubst j (tyShiftTerm a) := by
      funext x; dsimp [singleSubst]; split; rfl; split <;> rfl
    simp only [substLin, size0, hty]; have ih' := ih j (tyShiftTerm a) hocc
    have hsz : size0 (tyShiftTerm a) = size0 a := size0_tyRenameTerm.1 a Nat.succ; omega
  · intro _ _ ih j a hocc; simp only [substLin, size0]; have := ih j a hocc; omega
  · intro j a _; simp [substLinArgs, size0Args]
  · intro _ _ ihas j a hocc; exact ihas j a hocc
  · intro u as ihu ihas j a hocc; simp only [occLinArgs] at hocc; simp only [substLinArgs, size0Args]
    rcases Nat.eq_zero_or_pos (occLin j u) with hu0 | hupos
    · have := size0_substLin_le_of_le_one.1 u (singleSubst j a)
        fun x hx => singleSubst_size0_le_one (fun h => by subst x; omega)
      have := ihas j a (by omega); omega
    · have ha0 : occLinArgs j as = 0 := by omega
      have := ihu j a (by omega)
      have := size0_substLin_le_of_le_one.2 as (singleSubst j a)
        fun x hx => singleSubst_size0_le_one (fun h => by subst x; omega)
      omega

/-- Top-level affine linear substitution bound `size0 (substLin0 a b) ≤ size0 b + size0 a`. -/
theorem size0_substLin0_le {a b : DLALTerm} (hocc : occLin 0 b ≤ 1) :
    size0 (substLin0 a b) ≤ size0 b + size0 a := by
  have hcongr : substLin0 a b = substLin (singleSubst 0 a) b :=
    substLin_congr_all.1 b _ _ (fun x => by cases x <;> simp [singleSubst])
  rw [hcongr]; exact size0_substLin_single_le.1 b 0 a hocc

/-- Intuitionistic substitution never increases depth-`0` size (`size0`). -/
theorem size0_substImp_le :
    (∀ (t : DLALTerm) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm),
      size0 (substImp k impSrc arg t) ≤ size0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm),
      size0Args (substImpPara k impSrc arg as).1 ≤ size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; exact Nat.le_refl _
  · intro _ _ ih k impSrc arg; simp only [substImp, size0]; exact Nat.add_le_add_left (ih k impSrc arg) 1
  · intro _ _ ihf iha k impSrc arg
    have h1 := ihf k impSrc arg; have h2 := iha k impSrc arg; simp only [substImp, size0]; omega
  · intro _ _ ih k impSrc arg; simp only [substImp, size0]
    exact Nat.add_le_add_left (ih (k + 1) (impSrc.map Nat.succ) arg) 1
  · intro _ src _ ihf _ k impSrc arg; have h1 := ihf k impSrc arg
    cases src with
    | none => simp only [substImp, size0]; omega
    | some _ => simp only [substImp, size0]; split <;> simp [size0] <;> omega
  · intro _ _ ihas _ k impSrc arg; have h1 := ihas k impSrc arg; simp only [substImp, size0]; omega
  · intro _ ih k impSrc arg; simp only [substImp, size0]; exact Nat.add_le_add_left (ih k impSrc (tyShiftTerm arg)) 1
  · intro _ _ ih k impSrc arg; simp only [substImp, size0]; exact Nat.add_le_add_left (ih k impSrc arg) 1
  · intro _ _ _; exact Nat.le_refl 0
  · intro j _ ihas k impSrc arg; have h1 := ihas k impSrc arg; simp only [substImpPara]
    by_cases hjk : j = k
    · cases impSrc <;> simp [hjk, size0Args] <;> omega
    · simp [hjk, size0Args]; omega
  · intro _ _ ihu ihas k impSrc arg
    have h1 := ihu k impSrc arg; have h2 := ihas k impSrc arg; simp only [substImpPara, size0Args]; omega

/-- Every depth-`0` step on a well-typed term strictly decreases `size0`. -/
theorem stepAt0_decreases_size0 {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0 t t') : size0 t' + 1 ≤ size0 t := by
  induction hs generalizing Γ Δ A with
  | step0 hs0 =>
      cases hs0 with
      | betaForall =>
          simp only [tySubstTermTop, size0_tySubstTerm.1, size0]; omega
      | @betaLin _ b a' =>
          cases ht with
          | appLin _ hf _ =>
              cases hf with
              | lamLin hb =>
                  have hocc := (hasDLALType_occLin.1 hb 0).1
                  have hle := size0_substLin0_le (a := a') hocc
                  simp only [size0] at *; omega
      | @betaImp _ b impSrc a =>
          have hle := size0_substImp_le.1 b 0 impSrc a
          simp only [substImp0, size0] at *; omega
      | betaParaPara pre argsU bu post b =>
          simp only [size0, size0Args_append, size0Args]; omega
  | lamLin _ ih => cases ht with | lamLin hb => simp only [size0]; have := ih hb; omega
  | appLinL _ ih => cases ht with | appLin _ hf _ => simp only [size0]; have := ih hf; omega
  | appLinR _ ih => cases ht with | appLin _ _ ha => simp only [size0]; have := ih ha; omega
  | lamImp _ ih => cases ht with | lamImp hb => simp only [size0]; have := ih hb; omega
  | appImpL _ ih => cases ht with | appImp hf _ => simp only [size0]; have := ih hf; omega
  | paraArg pre post b _ ih =>
      cases ht with
      | para hargs _ =>
          obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre hargs
          cases htail with
          | consLin _ hu _ =>
              have hlt := ih hu
              simp only [size0, size0Args_append, size0Args]; omega
  | tLam _ ih => cases ht with | tLam hb => simp only [size0]; have := ih hb; omega
  | tApp _ ih => cases ht with | tApp hf => simp only [size0]; have := ih hf; omega

/-- `fullSize` is invariant under `renLin`. -/
theorem fullSize_renLin :
    (∀ (t : DLALTerm) (ρ : Nat → Nat), fullSize (renLin ρ t) = fullSize t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ρ : Nat → Nat),
      fullSizeArgs (renLinArgs ρ as) = fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renLin, renLinArgs, fullSize, fullSizeArgs]

/-- `fullSize` is invariant under `renImp`. -/
theorem fullSize_renImp :
    (∀ (t : DLALTerm) (ρ : Nat → Nat), fullSize (renImp ρ t) = fullSize t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ρ : Nat → Nat),
      fullSizeArgs (renImpArgs ρ as) = fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renImp, renImpArgs, fullSize, fullSizeArgs]

/-- `fullSize` is invariant under `tyRenameTerm`. -/
theorem fullSize_tyRenameTerm :
    (∀ (t : DLALTerm) (ξ : Nat → Nat), fullSize (tyRenameTerm ξ t) = fullSize t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ξ : Nat → Nat),
      fullSizeArgs (tyRenameTermArgs ξ as) = fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tyRenameTerm, tyRenameTermArgs, fullSize, fullSizeArgs]

/-- Sum of `f i` over `0 ≤ i < n`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Additivity of `sumFin`. -/
theorem sumFin_add (n : Nat) (f g : Nat → Nat) :
    sumFin n (fun x => f x + g x) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]; omega

/-- Pointwise monotonicity of `sumFin`. -/
theorem sumFin_le {n : Nat} {f g : Nat → Nat} (h : ∀ x, x < n → f x ≤ g x) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      have hk := ih (fun x hx => h x (by omega))
      have hlast := h k (by omega)
      simp only [sumFin]; omega

/-- Single-indicator evaluation of `sumFin`. -/
theorem sumFin_ite_eq (m i : Nat) (f : Nat → Nat) :
    sumFin m (fun x => (if x == i then 1 else 0) * f x) = if i < m then f i else 0 := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
      simp only [sumFin, ih]
      by_cases hk : k = i
      · subst hk; simp
      · have hne : (k == i) = false := beq_false_of_ne hk
        have hlt : (i < k + 1) ↔ (i < k) := by omega
        simp [hne, hlt]

/-- Shifting `sumFin` with `0` prepended at index `0`. -/
theorem sumFin_shift0 (m : Nat) (f : Nat → Nat) :
    sumFin (m + 1) (fun x => match x with | 0 => 0 | n + 1 => f n) = sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, sumFin]

/-- General linear-substitution `fullSize` bound parameterized by `occLin` weights. -/
theorem fullSize_substLin_le_active :
    (∀ (t : DLALTerm) (m : Nat) (σ : Nat → DLALTerm) (extra : Nat → Nat),
      (∀ x, fullSize (σ x) ≤ 1 + extra x) → (∀ x, m ≤ x → extra x = 0) →
      fullSize (substLin σ t) ≤ fullSize t + sumFin m (fun x => occLin x t * extra x)) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (m : Nat) (σ : Nat → DLALTerm) (extra : Nat → Nat),
      (∀ x, fullSize (σ x) ≤ 1 + extra x) → (∀ x, m ≤ x → extra x = 0) →
      fullSizeArgs (substLinArgs σ as) ≤
        fullSizeArgs as + sumFin m (fun x => occLinArgs x as * extra x)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m σ extra hσ hm; simp only [substLin, fullSize, occLin, sumFin_ite_eq]
    have hsi := hσ i
    by_cases him : i < m
    · simp only [him, ↓reduceIte]; omega
    · have := hm i (by omega); simp only [him, ↓reduceIte]; omega
  · intro _ b ih m σ extra hσ hm
    let extra' : Nat → Nat := fun | 0 => 0 | n + 1 => extra n
    have ih' := ih (m + 1) (liftLinSubst 1 σ) extra'
      (fun x => match x with
        | 0 => by simp [liftLinSubst, fullSize, extra']
        | n + 1 => by
            simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte,
              Nat.add_sub_cancel, fullSize_renLin.1, extra']; exact hσ n)
      (fun x hx => match x with | 0 => rfl | n + 1 => hm n (by omega))
    have h1 : sumFin (m + 1) (fun x => occLin x b * extra' x) =
        sumFin (m + 1) (fun | 0 => 0 | n + 1 => occLin (n + 1) b * extra n) :=
      Nat.le_antisymm (sumFin_le fun x _ => by cases x <;> simp [extra'])
        (sumFin_le fun x _ => by cases x <;> simp [extra'])
    rw [h1, sumFin_shift0] at ih'; simp only [substLin, fullSize, occLin]; omega
  · intro f a ihf iha m σ extra hσ hm
    have hf := ihf m σ extra hσ hm; have ha := iha m σ extra hσ hm
    have heq : (fun x => (occLin x f + occLin x a) * extra x) =
        fun x => occLin x f * extra x + occLin x a * extra x := funext fun x => Nat.add_mul _ _ _
    simp only [substLin, fullSize, occLin, heq, sumFin_add]; omega
  · intro _ _ ih m σ extra hσ hm
    have ih' := ih m (shiftImpInLinSubst σ) extra
      (fun x => by simp only [shiftImpInLinSubst, fullSize_renImp.1]; exact hσ x) hm
    simp only [substLin, fullSize, occLin]; omega
  · intro _ _ _ ihf _ m σ extra hσ hm; have := ihf m σ extra hσ hm; simp only [substLin, fullSize, occLin]; omega
  · intro _ _ ihas _ m σ extra hσ hm; have := ihas m σ extra hσ hm; simp only [substLin, fullSize, occLin]; omega
  · intro _ ih m σ extra hσ hm
    have ih' := ih m (fun x => tyShiftTerm (σ x)) extra
      (fun x => by change fullSize (tyRenameTerm Nat.succ (σ x)) ≤ 1 + extra x
                   rw [fullSize_tyRenameTerm.1]; exact hσ x) hm
    simp only [substLin, fullSize, occLin]; omega
  · intro _ _ ih m σ extra hσ hm
    have := ih m σ extra hσ hm; simp only [substLin, fullSize, occLin]; omega
  · intro m σ extra _ _; simp [substLinArgs, fullSizeArgs]
  · intro _ _ ihas m σ extra hσ hm; have := ihas m σ extra hσ hm
    simp only [substLinArgs, fullSizeArgs, occLinArgs]; omega
  · intro u as ihu ihas m σ extra hσ hm
    have hu := ihu m σ extra hσ hm; have has := ihas m σ extra hσ hm
    have heq : (fun x => (occLin x u + occLinArgs x as) * extra x) =
        fun x => occLin x u * extra x + occLinArgs x as * extra x := funext fun x => Nat.add_mul _ _ _
    simp only [substLinArgs, fullSizeArgs, occLinArgs, heq, sumFin_add]; omega

/-- Affine bound `fullSize (substLin σ t) ≤ fullSize t + sumFin m extra` when `∀ x, occLin x t ≤ 1`. -/
theorem fullSize_substLin_le_sumFin {t : DLALTerm} {m : Nat} {σ : Nat → DLALTerm}
    {extra : Nat → Nat} (hocc : ∀ x, occLin x t ≤ 1)
    (hσ : ∀ x, fullSize (σ x) ≤ 1 + extra x) (hm : ∀ x, m ≤ x → extra x = 0) :
    fullSize (substLin σ t) ≤ fullSize t + sumFin m extra := by
  have h1 := fullSize_substLin_le_active.1 t m σ extra hσ hm
  have h2 : sumFin m (fun x => occLin x t * extra x) ≤ sumFin m extra :=
    sumFin_le fun x _ => by
      have hx := hocc x
      calc occLin x t * extra x ≤ 1 * extra x := Nat.mul_le_mul_right _ hx
        _ = extra x := Nat.one_mul _
  omega

/-- Single-variable affine `fullSize` bound for `substLin0`. -/
theorem fullSize_substLin0_le {a b : DLALTerm} (hocc : occLin 0 b ≤ 1) :
    fullSize (substLin0 a b) ≤ fullSize b + fullSize a := by
  let extra : Nat → Nat := fun | 0 => fullSize a | _ + 1 => 0
  have h1 := fullSize_substLin_le_active.1 b 1 (fun | 0 => a | n + 1 => .var n) extra
    (fun x => by cases x <;> simp [extra, fullSize])
    (fun x hx => by cases x with | zero => omega | succ _ => rfl)
  simp only [sumFin, extra, Nat.zero_add] at h1
  have hmul : occLin 0 b * fullSize a ≤ fullSize a := by
    calc occLin 0 b * fullSize a ≤ 1 * fullSize a := Nat.mul_le_mul_right _ hocc
      _ = fullSize a := Nat.one_mul _
  exact Nat.le_trans h1 (Nat.add_le_add_left hmul _)

/-- Disjointness predicate between two lists of origin IDs. -/
def ListDisj (xs ys : List Nat) : Prop := ∀ x, x ∈ xs → x ∉ ys

/-- `ListDisj` is symmetric. -/
theorem listDisj_symm {xs ys : List Nat} (h : ListDisj xs ys) : ListDisj ys xs :=
  fun x hy hx => h x hx hy

/-- Left append elimination for `ListDisj`. -/
theorem listDisj_append_left {a b c : List Nat} :
    ListDisj (a ++ b) c ↔ ListDisj a c ∧ ListDisj b c := by
  constructor
  · intro h; exact ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩
  · intro ⟨ha, hb⟩ x hx
    rcases List.mem_append.mp hx with hxa | hxb
    · exact ha x hxa
    · exact hb x hxb

/-- Right append elimination for `ListDisj`. -/
theorem listDisj_append_right {a b c : List Nat} :
    ListDisj a (b ++ c) ↔ ListDisj a b ∧ ListDisj a c := by
  constructor
  · intro h; exact listDisj_symm h |> listDisj_append_left.mp |> fun ⟨h1, h2⟩ =>
      ⟨listDisj_symm h1, listDisj_symm h2⟩
  · intro ⟨h1, h2⟩; exact listDisj_symm (listDisj_append_left.mpr ⟨listDisj_symm h1, listDisj_symm h2⟩)

/-- Concatenation preserves `Nodup` across disjoint lists. -/
theorem nodup_append_of_disj {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ListDisj xs ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
      simp only [List.cons_append, List.nodup_cons] at hx ⊢
      refine ⟨fun hm => ?_, ih hx.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact hx.1 h1
      · exact hd a List.mem_cons_self h2

/-- Origin-index annotated depth-`0` term tracking box-argument lineage through `StepAt0`. -/
inductive TagTerm : Type where
  | var (idx : Nat)
  | lamLin (A : DLALType) (b : TagTerm)
  | appLin (f a : TagTerm)
  | lamImp (A : DLALType) (b : TagTerm)
  | appImp (f : TagTerm) (impSrc : Option Nat) (a : DLALTerm) (ids : List Nat)
  | para (args : List (Sum (Nat × List Nat) TagTerm)) (b : DLALTerm)
      (bIds : List Nat) (deadSlots : List (List Nat))
  | tLam (b : TagTerm)
  | tApp (f : TagTerm) (B : DLALType)

mutual
  private theorem tagTermGo {P : TagTerm → Prop} {Pargs : List (Sum (Nat × List Nat) TagTerm) → Prop}
      (hvar : ∀ i, P (.var i)) (hlamLin : ∀ A b, P b → P (.lamLin A b))
      (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ A b, P b → P (.lamImp A b))
      (happImp : ∀ f impSrc a ids, P f → P (.appImp f impSrc a ids))
      (hpara : ∀ args b bIds dead, Pargs args → P (.para args b bIds dead))
      (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f B, P f → P (.tApp f B))
      (hargsNil : Pargs []) (hargsInl : ∀ k sIds as, Pargs as → Pargs (.inl (k, sIds) :: as))
      (hargsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) : ∀ t : TagTerm, P t
    | .var i => hvar i
    | .lamLin A b => hlamLin A b
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr b)
    | .appLin f a => happLin f a
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr f)
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr a)
    | .lamImp A b => hlamImp A b
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr b)
    | .appImp f s a ids => happImp f s a ids
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr f)
    | .para args b bIds dead => hpara args b bIds dead
        (tagTermGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr args)
    | .tLam b => htLam b (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr b)
    | .tApp f B => htApp f B
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr f)

  private theorem tagTermGoArgs {P : TagTerm → Prop} {Pargs : List (Sum (Nat × List Nat) TagTerm) → Prop}
      (hvar : ∀ i, P (.var i)) (hlamLin : ∀ A b, P b → P (.lamLin A b))
      (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ A b, P b → P (.lamImp A b))
      (happImp : ∀ f impSrc a ids, P f → P (.appImp f impSrc a ids))
      (hpara : ∀ args b bIds dead, Pargs args → P (.para args b bIds dead))
      (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f B, P f → P (.tApp f B))
      (hargsNil : Pargs []) (hargsInl : ∀ k sIds as, Pargs as → Pargs (.inl (k, sIds) :: as))
      (hargsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) :
      ∀ as : List (Sum (Nat × List Nat) TagTerm), Pargs as
    | [] => hargsNil
    | .inl (k, sIds) :: as => hargsInl k sIds as
        (tagTermGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr as)
    | .inr u :: as => hargsInr u as
        (tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr u)
        (tagTermGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr as)
end

/-- Structural induction principle for `TagTerm` and its `para` argument lists. -/
theorem tagTerm_inductWithArgs
    {P : TagTerm → Prop} {Pargs : List (Sum (Nat × List Nat) TagTerm) → Prop}
    (hvar : ∀ i, P (.var i)) (hlamLin : ∀ A b, P b → P (.lamLin A b))
    (happLin : ∀ f a, P f → P a → P (.appLin f a)) (hlamImp : ∀ A b, P b → P (.lamImp A b))
    (happImp : ∀ f impSrc a ids, P f → P (.appImp f impSrc a ids))
    (hpara : ∀ args b bIds dead, Pargs args → P (.para args b bIds dead))
    (htLam : ∀ b, P b → P (.tLam b)) (htApp : ∀ f B, P f → P (.tApp f B))
    (hargsNil : Pargs []) (hargsInl : ∀ k sIds as, Pargs as → Pargs (.inl (k, sIds) :: as))
    (hargsInr : ∀ u as, P u → Pargs as → Pargs (.inr u :: as)) : (∀ t, P t) ∧ (∀ as, Pargs as) :=
  ⟨tagTermGo hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr,
   tagTermGoArgs hvar hlamLin happLin hlamImp happImp hpara htLam htApp hargsNil hargsInl hargsInr⟩

mutual
  /-- Erase origin tags back to a `DLALTerm`. -/
  def tagErase : TagTerm → DLALTerm
    | .var i => .var i
    | .lamLin A b => .lamLin A (tagErase b)
    | .appLin f a => .appLin (tagErase f) (tagErase a)
    | .lamImp A b => .lamImp A (tagErase b)
    | .appImp f impSrc a _ => .appImp (tagErase f) impSrc a
    | .para args b _ _ => .para (tagEraseArgs args) b
    | .tLam b => .tLam (tagErase b)
    | .tApp f B => .tApp (tagErase f) B

  /-- Erase origin tags across `para` argument lists. -/
  def tagEraseArgs : List (Sum (Nat × List Nat) TagTerm) → List (Sum Nat DLALTerm)
    | [] => []
    | .inl (k, _) :: as => .inl k :: tagEraseArgs as
    | .inr u :: as => .inr (tagErase u) :: tagEraseArgs as
end

/-- `tagEraseArgs` commutes with append. -/
@[simp] theorem tagEraseArgs_append (as₁ as₂ : List (Sum (Nat × List Nat) TagTerm)) :
    tagEraseArgs (as₁ ++ as₂) = tagEraseArgs as₁ ++ tagEraseArgs as₂ := by
  induction as₁ with
  | nil => rfl
  | cons x as₁ ih => cases x <;> simp [tagEraseArgs, ih]

/-- `tagEraseArgs` preserves list length. -/
@[simp] theorem tagEraseArgs_length (as : List (Sum (Nat × List Nat) TagTerm)) :
    (tagEraseArgs as).length = as.length := by
  induction as with
  | nil => rfl
  | cons x as ih => cases x <;> simp [tagEraseArgs, ih]

/-- Sum of `fullSize` over a list of origin box terms indexed by `ids`. -/
def origSum (orig : List DLALTerm) (ids : List Nat) : Nat :=
  (ids.map (fun i => match orig[i]? with | none => 0 | some u => fullSize u)).sum

/-- `origSum` distributes over list append. -/
@[simp] theorem origSum_append (orig : List DLALTerm) (xs ys : List Nat) :
    origSum orig (xs ++ ys) = origSum orig xs + origSum orig ys := by
  simp [origSum]

/-- Removing one element from a list lowers mapped sums by at most `f x`. -/
private theorem sum_map_le_of_nodup_subset {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (xs ys : List α), xs.Nodup → (∀ z, z ∈ xs → z ∈ ys) →
      (xs.map f).sum ≤ (ys.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnodup, hsub => by
      simp only [List.nodup_cons] at hnodup
      have hxys : x ∈ ys := hsub x List.mem_cons_self
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hxys
      have ih := sum_map_le_of_nodup_subset f xs (p ++ q) hnodup.2 fun z hz => by
        have hmem := List.mem_append.mp (hsub z (List.mem_cons_of_mem _ hz))
        rcases hmem with hp | hxq
        · exact List.mem_append_left _ hp
        · rcases List.mem_cons.mp hxq with rfl | hq
          · exact False.elim (hnodup.1 hz)
          · exact List.mem_append_right _ hq
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
      omega

/-- Any `Nodup` list of valid indices has `origSum ≤ (orig.map fullSize).sum`. -/
theorem origSum_le_total (orig : List DLALTerm) (ids : List Nat)
    (hnodup : ids.Nodup) (hbound : ∀ i, i ∈ ids → i < orig.length) :
    origSum orig ids ≤ (orig.map fullSize).sum := by
  have hsub : origSum orig ids ≤ origSum orig (List.range orig.length) :=
    sum_map_le_of_nodup_subset _ ids (List.range orig.length) hnodup
      (fun i hi => List.mem_range.mpr (hbound i hi))
  have hrange : ∀ (n : Nat) (L : List DLALTerm),
      (L.length = n) →
      ((List.range n).map (fun i => match L[i]? with | none => 0 | some u => fullSize u)).sum =
        (L.map fullSize).sum := by
    intro n L hlen
    induction n generalizing L with
    | zero => cases L <;> simp at hlen ⊢
    | succ k ih =>
        cases L with
        | nil => simp at hlen
        | cons u us =>
            have h0 : List.range (k + 1) = 0 :: (List.range k).map Nat.succ := List.range_succ_eq_map
            rw [h0]
            simp only [List.map_cons, List.sum_cons, List.getElem?_cons_zero, List.map_map,
              Function.comp_def, List.getElem?_cons_succ]
            rw [ih us (by simp at hlen; omega)]
  exact Nat.le_trans hsub (Nat.le_of_eq (hrange orig.length orig rfl))

/-- Total `origSum` over live `.inl` slots in a `TagTerm` spine. -/
def slotOrigSum (orig : List DLALTerm) : List (Sum (Nat × List Nat) TagTerm) → Nat
  | [] => 0
  | .inl (_, sIds) :: as => origSum orig sIds + slotOrigSum orig as
  | .inr _ :: as => slotOrigSum orig as

/-- Total `origSum` over dead (retired `.inl`) slots in a `para` node. -/
def deadOrigSum (orig : List DLALTerm) (dead : List (List Nat)) : Nat :=
  (dead.map (origSum orig)).sum

/-- Total `origSum` over `dead` slots distributes over append. -/
@[simp] theorem deadOrigSum_append (orig : List DLALTerm) (d₁ d₂ : List (List Nat)) :
    deadOrigSum orig (d₁ ++ d₂) = deadOrigSum orig d₁ + deadOrigSum orig d₂ := by
  simp [deadOrigSum]

/-- `slotOrigSum` distributes over append. -/
@[simp] theorem slotOrigSum_append (orig : List DLALTerm)
    (as₁ as₂ : List (Sum (Nat × List Nat) TagTerm)) :
    slotOrigSum orig (as₁ ++ as₂) = slotOrigSum orig as₁ + slotOrigSum orig as₂ := by
  induction as₁ with
  | nil => simp [slotOrigSum]
  | cons x as₁ ih => cases x <;> simp [slotOrigSum, ih]; omega

mutual
  /-- Collect all origin IDs appearing in depth-`0` boxes/slots/bodies of `tt`. -/
  def allTagIds : TagTerm → List Nat
    | .var _ => []
    | .lamLin _ b => allTagIds b
    | .appLin f a => allTagIds f ++ allTagIds a
    | .lamImp _ b => allTagIds b
    | .appImp f _ _ ids => ids ++ allTagIds f
    | .para args _ bIds dead => bIds ++ dead.flatten ++ allTagIdsArgs args
    | .tLam b => allTagIds b
    | .tApp f _ => allTagIds f

  /-- Collect all origin IDs appearing in `para` argument spines. -/
  def allTagIdsArgs : List (Sum (Nat × List Nat) TagTerm) → List Nat
    | [] => []
    | .inl (_, sIds) :: as => sIds ++ allTagIdsArgs as
    | .inr u :: as => allTagIds u ++ allTagIdsArgs as
end

mutual
  /-- Collect all `para` body ID lists `bIds` appearing at depth `0` in `tt`. -/
  def allParaBIds : TagTerm → List Nat
    | .var _ => []
    | .lamLin _ b => allParaBIds b
    | .appLin f a => allParaBIds f ++ allParaBIds a
    | .lamImp _ b => allParaBIds b
    | .appImp f _ _ _ => allParaBIds f
    | .para args _ bIds _ => bIds ++ allParaBIdsArgs args
    | .tLam b => allParaBIds b
    | .tApp f _ => allParaBIds f

  /-- Collect all `para` body IDs across `para` argument spines. -/
  def allParaBIdsArgs : List (Sum (Nat × List Nat) TagTerm) → List Nat
    | [] => []
    | .inl _ :: as => allParaBIdsArgs as
    | .inr u :: as => allParaBIds u ++ allParaBIdsArgs as
end

mutual
  /-- Collect IDs of boxes/slots capturing intuitionistic variable `k` inside `tt`. -/
  def capIds (k : Nat) : TagTerm → List Nat
    | .var _ => []
    | .lamLin _ b => capIds k b
    | .appLin f a => capIds k f ++ capIds k a
    | .lamImp _ b => capIds (k + 1) b
    | .appImp f src _ ids => (match src with | some j => if j == k then ids else [] | none => []) ++ capIds k f
    | .para args _ _ _ => capIdsArgs k args
    | .tLam b => capIds k b
    | .tApp f _ => capIds k f

  /-- Collect IDs of `.inl` captures of intuitionistic variable `k` across `para` spines. -/
  def capIdsArgs (k : Nat) : List (Sum (Nat × List Nat) TagTerm) → List Nat
    | [] => []
    | .inl (j, sIds) :: as => (if j == k then sIds else []) ++ capIdsArgs k as
    | .inr u :: as => capIds k u ++ capIdsArgs k as
end

mutual
  /-- Union of `capIds 0 b` over all `lamImp _ b` binders appearing at depth `0` in `tt`. -/
  def ownBoundIds : TagTerm → List Nat
    | .var _ => []
    | .lamLin _ b => ownBoundIds b
    | .appLin f a => ownBoundIds f ++ ownBoundIds a
    | .lamImp _ b => capIds 0 b ++ ownBoundIds b
    | .appImp f _ _ _ => ownBoundIds f
    | .para args _ _ _ => ownBoundIdsArgs args
    | .tLam b => ownBoundIds b
    | .tApp f _ => ownBoundIds f

  /-- Union of `ownBoundIds` across `para` argument spines. -/
  def ownBoundIdsArgs : List (Sum (Nat × List Nat) TagTerm) → List Nat
    | [] => []
    | .inl _ :: as => ownBoundIdsArgs as
    | .inr u :: as => ownBoundIds u ++ ownBoundIdsArgs as
end

mutual
  /-- Structural size-accounting invariant for `TagTerm` relative to origin table `orig`. -/
  def TagSizeInv (orig : List DLALTerm) : TagTerm → Prop
    | .var _ => True
    | .lamLin _ b => TagSizeInv orig b
    | .appLin f a => TagSizeInv orig f ∧ TagSizeInv orig a
    | .lamImp _ b => TagSizeInv orig b
    | .appImp f _ a ids =>
        TagSizeInv orig f ∧ ids.Nodup ∧ (∀ x, x ∈ ids → x < orig.length) ∧ fullSize a ≤ origSum orig ids
    | .para args b bIds dead =>
        TagSizeInvArgs orig args ∧ bIds.Nodup ∧ (∀ x, x ∈ bIds → x < orig.length) ∧
        (∀ s, s ∈ dead → s.Nodup ∧ (∀ x, x ∈ s → x < orig.length)) ∧
        fullSize b ≤ origSum orig bIds + slotOrigSum orig args + deadOrigSum orig dead
    | .tLam b => TagSizeInv orig b
    | .tApp f _ => TagSizeInv orig f

  /-- Spine-wise `TagSizeInv` invariant for `para` arguments. -/
  def TagSizeInvArgs (orig : List DLALTerm) : List (Sum (Nat × List Nat) TagTerm) → Prop
    | [] => True
    | .inl (_, sIds) :: as => sIds.Nodup ∧ (∀ x, x ∈ sIds → x < orig.length) ∧ TagSizeInvArgs orig as
    | .inr u :: as => TagSizeInv orig u ∧ TagSizeInvArgs orig as
end

mutual
  /-- Disjointness invariant ensuring `ids` pasted by `betaImp` never overlap existing IDs. -/
  def TagFresh : TagTerm → Prop
    | .var _ => True
    | .lamLin _ b => TagFresh b
    | .appLin f a =>
        TagFresh f ∧ TagFresh a ∧ ListDisj (allTagIds f) (ownBoundIds a) ∧
        ListDisj (allTagIds a) (ownBoundIds f) ∧ ListDisj (allParaBIds f) (allParaBIds a)
    | .lamImp _ b => TagFresh b
    | .appImp f _ _ ids => TagFresh f ∧ ListDisj ids (ownBoundIds f)
    | .para args _ bIds _ => TagFreshArgs args ∧ ListDisj bIds (allParaBIdsArgs args)
    | .tLam b => TagFresh b
    | .tApp f _ => TagFresh f

  /-- Spine-wise `TagFresh` invariant for `para` arguments. -/
  def TagFreshArgs : List (Sum (Nat × List Nat) TagTerm) → Prop
    | [] => True
    | .inl _ :: as => TagFreshArgs as
    | .inr u :: as =>
        TagFresh u ∧ TagFreshArgs as ∧ ListDisj (allTagIds u) (ownBoundIdsArgs as) ∧
        ListDisj (allTagIdsArgs as) (ownBoundIds u) ∧ ListDisj (allParaBIds u) (allParaBIdsArgs as)
end

/-- `allParaBIds tt` is `Nodup` whenever `TagSizeInv` and `TagFresh` hold. -/
theorem tag_allParaBIds_nodup {orig : List DLALTerm} :
    (∀ tt : TagTerm, TagSizeInv orig tt → TagFresh tt → (allParaBIds tt).Nodup) ∧
    (∀ as : List (Sum (Nat × List Nat) TagTerm),
      TagSizeInvArgs orig as → TagFreshArgs as → (allParaBIdsArgs as).Nodup) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; exact .nil
  · intro _ _ ih hs hf; exact ih hs hf
  · intro _ _ ihf iha hs hf
    exact nodup_append_of_disj (ihf hs.1 hf.1) (iha hs.2 hf.2.1) hf.2.2.2.2
  · intro _ _ ih hs hf; exact ih hs hf
  · intro _ _ _ _ ih hs hf; exact ih hs.1 hf.1
  · intro _ _ _ _ ihas hs hf
    exact nodup_append_of_disj hs.2.1 (ihas hs.1 hf.1) hf.2
  · intro _ ih hs hf; exact ih hs hf
  · intro _ _ ih hs hf; exact ih hs hf
  · intro _ _; exact .nil
  · intro _ _ _ ihas hs hf; exact ihas hs.2.2 hf
  · intro _ _ ihu ihas hs hf
    exact nodup_append_of_disj (ihu hs.1 hf.1) (ihas hs.2 hf.2.1) hf.2.2.2.2

/-- Total count of live `.inl` slots and retired `dead` slots at depth `0` of `tt`. -/
def paraSlotCount : TagTerm → Nat
  | .var _ => 0
  | .lamLin _ b => paraSlotCount b
  | .appLin f a => paraSlotCount f + paraSlotCount a
  | .lamImp _ b => paraSlotCount b
  | .appImp f _ _ _ => paraSlotCount f
  | .para args _ _ dead => paraSlotCountArgs args + dead.length
  | .tLam b => paraSlotCount b
  | .tApp f _ => paraSlotCount f
where
  -- Spine-wise live `.inl` + nested `paraSlotCount` tally.
  paraSlotCountArgs : List (Sum (Nat × List Nat) TagTerm) → Nat
    | [] => 0
    | .inl _ :: as => 1 + paraSlotCountArgs as
    | .inr u :: as => paraSlotCount u + paraSlotCountArgs as

/-- `paraSlotCountArgs` distributes over list append. -/
@[simp] private theorem paraSlotCountArgs_append (as₁ as₂ : List (Sum (Nat × List Nat) TagTerm)) :
    paraSlotCount.paraSlotCountArgs (as₁ ++ as₂) =
      paraSlotCount.paraSlotCountArgs as₁ + paraSlotCount.paraSlotCountArgs as₂ := by
  induction as₁ with
  | nil => simp [paraSlotCount.paraSlotCountArgs]
  | cons x as₁ ih => cases x <;> simp [paraSlotCount.paraSlotCountArgs, ih, Nat.add_assoc]

/-- Upper bound `inlCount0 (tagErase tt) ≤ paraSlotCount tt`. -/
theorem inlCount0_tagErase_le :
    (∀ tt : TagTerm, inlCount0 (tagErase tt) ≤ paraSlotCount tt) ∧
    (∀ as : List (Sum (Nat × List Nat) TagTerm),
      inlCount0Args (tagEraseArgs as) ≤ paraSlotCount.paraSlotCountArgs as) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [tagErase, inlCount0, paraSlotCount]
  · intro _ _ ih; simp [tagErase, inlCount0, paraSlotCount]; exact ih
  · intro _ _ ihf iha; simp [tagErase, inlCount0, paraSlotCount]; omega
  · intro _ _ ih; simp [tagErase, inlCount0, paraSlotCount]; exact ih
  · intro _ _ _ _ ih; simp [tagErase, inlCount0, paraSlotCount]; exact ih
  · intro _ _ _ _ ihas; simp [tagErase, inlCount0, paraSlotCount]; omega
  · intro _ ih; simp [tagErase, inlCount0, paraSlotCount]; exact ih
  · intro _ _ ih; simp [tagErase, inlCount0, paraSlotCount]; exact ih
  · simp [tagEraseArgs, inlCount0Args, paraSlotCount.paraSlotCountArgs]
  · intro _ _ _ ihas; simp [tagEraseArgs, inlCount0Args, paraSlotCount.paraSlotCountArgs]; exact ihas
  · intro _ _ ihu ihas; simp [tagEraseArgs, inlCount0Args, paraSlotCount.paraSlotCountArgs]; omega

/-- Sum of `origSum` over all `para` body IDs, live `.inl` slots, and `dead` slots at depth `0`,
plus `appImp` box sizes directly via `box1BodySum`. -/
def countAppImp0 : DLALTerm → Nat
  | .var _ => 0
  | .lamLin _ b => countAppImp0 b
  | .appLin f a => countAppImp0 f + countAppImp0 a
  | .lamImp _ b => countAppImp0 b
  | .appImp f _ _ => 1 + countAppImp0 f
  | .para args _ => countAppImp0Args args
  | .tLam b => countAppImp0 b
  | .tApp f _ => countAppImp0 f
where
  -- Count of depth-`0` `appImp` nodes inside `para` argument spines.
  countAppImp0Args : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => countAppImp0Args as
    | .inr u :: as => countAppImp0 u + countAppImp0Args as

/-- Every term satisfies `1 + countAppImp0 t ≤ size0 t`. -/
theorem one_add_countAppImp0_le_size0 :
    (∀ t : DLALTerm, 1 + countAppImp0 t ≤ size0 t) ∧
    (∀ as : List (Sum Nat DLALTerm), countAppImp0.countAppImp0Args as ≤ size0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [countAppImp0, size0]
  · intro _ _ ih; simp [countAppImp0, size0]; omega
  · intro _ _ ihf iha; simp [countAppImp0, size0]; omega
  · intro _ _ ih; simp [countAppImp0, size0]; omega
  · intro _ _ _ ihf _; simp [countAppImp0, size0]; omega
  · intro _ _ ihas _; simp [countAppImp0, size0]; omega
  · intro _ ih; simp [countAppImp0, size0]; omega
  · intro _ _ ih; simp [countAppImp0, size0]; omega
  · simp [countAppImp0.countAppImp0Args, size0Args]
  · intro _ _ ih; simp [countAppImp0.countAppImp0Args, size0Args]; omega
  · intro u _ ihu ihas
    have h1 := size0_pos u
    simp [countAppImp0.countAppImp0Args, size0Args]
    omega

/-- Total dead origin sum is bounded by `dead.length * total`. -/
private theorem deadOrigSum_le_length_mul {orig : List DLALTerm} :
    ∀ dead : List (List Nat),
      (∀ s, s ∈ dead → s.Nodup ∧ (∀ x, x ∈ s → x < orig.length)) →
      deadOrigSum orig dead ≤ dead.length * (orig.map fullSize).sum
  | [], _ => by simp [deadOrigSum]
  | s :: ds, h => by
      have hsd := h s List.mem_cons_self
      have hs_le := origSum_le_total orig s hsd.1 hsd.2
      have hds := deadOrigSum_le_length_mul ds (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
      simp only [deadOrigSum, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hds ⊢
      omega

/-- Bound `box1BodySum (tagErase tt)` and `slotOrigSum` jointly using `origSum`, `paraSlotCount`,
and `countAppImp0`. -/
theorem box1BodySum_tag_bound {orig : List DLALTerm} :
    (∀ tt : TagTerm, TagSizeInv orig tt →
      box1BodySum (tagErase tt) ≤ countAppImp0 (tagErase tt) * (orig.map fullSize).sum +
        origSum orig (allParaBIds tt) + paraSlotCount tt * (orig.map fullSize).sum) ∧
    (∀ as : List (Sum (Nat × List Nat) TagTerm), TagSizeInvArgs orig as →
      box1BodySumArgs (tagEraseArgs as) + slotOrigSum orig as ≤
        countAppImp0.countAppImp0Args (tagEraseArgs as) * (orig.map fullSize).sum +
        origSum orig (allParaBIdsArgs as) + paraSlotCount.paraSlotCountArgs as * (orig.map fullSize).sum) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp [tagErase, box1BodySum, countAppImp0, allParaBIds, origSum, paraSlotCount]
  · intro _ _ ih hs; exact ih hs
  · intro _ _ ihf iha hs; have h1 := ihf hs.1; have h2 := iha hs.2
    simp only [tagErase, box1BodySum, countAppImp0, allParaBIds, origSum_append, paraSlotCount]
    simp only [Nat.add_mul] at *; omega
  · intro _ _ ih hs; exact ih hs
  · intro _ _ _ ids ih hs; have hf := ih hs.1
    have ha : fullSize _ ≤ (orig.map fullSize).sum := Nat.le_trans hs.2.2.2 (origSum_le_total orig ids hs.2.1 hs.2.2.1)
    simp only [tagErase, box1BodySum, countAppImp0, allParaBIds, paraSlotCount]
    simp only [Nat.add_mul, Nat.one_mul] at *; omega
  · intro args b bIds dead ihas hs; have ha := ihas hs.1
    have hdead := deadOrigSum_le_length_mul dead hs.2.2.2.1; have hb := hs.2.2.2.2
    simp only [tagErase, box1BodySum, countAppImp0, allParaBIds, origSum_append, paraSlotCount, Nat.add_mul] at ha ⊢
    omega
  · intro _ ih hs; exact ih hs
  · intro _ _ ih hs; exact ih hs
  · intro _; simp [tagEraseArgs, box1BodySumArgs, slotOrigSum, countAppImp0.countAppImp0Args,
      allParaBIdsArgs, origSum, paraSlotCount.paraSlotCountArgs]
  · intro _ sIds _ ihas hs; have ha := ihas hs.2.2
    have hslot := origSum_le_total orig sIds hs.1 hs.2.1
    simp only [tagEraseArgs, box1BodySumArgs, slotOrigSum, countAppImp0.countAppImp0Args,
      allParaBIdsArgs, paraSlotCount.paraSlotCountArgs, Nat.add_mul, Nat.one_mul] at ha ⊢; omega
  · intro _ _ ihu ihas hs; have hu := ihu hs.1; have ha := ihas hs.2
    simp only [tagEraseArgs, box1BodySumArgs, slotOrigSum, countAppImp0.countAppImp0Args,
      allParaBIdsArgs, origSum_append, paraSlotCount.paraSlotCountArgs, Nat.add_mul] at hu ha ⊢; omega

/-- Every index in `allParaBIds` is bounded by `orig.length` under `TagSizeInv`. -/
private theorem allParaBIds_lt_orig {orig : List DLALTerm} :
    (∀ t : TagTerm, TagSizeInv orig t → ∀ i, i ∈ allParaBIds t → i < orig.length) ∧
    (∀ as : List (Sum (Nat × List Nat) TagTerm), TagSizeInvArgs orig as →
      ∀ i, i ∈ allParaBIdsArgs as → i < orig.length) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ i hi; simp [allParaBIds] at hi
  · intro _ _ ih h i hi; exact ih h i hi
  · intro _ _ ih1 ih2 h i hi; simp only [allParaBIds, List.mem_append] at hi
    exact hi.elim (ih1 h.1 _) (ih2 h.2 _)
  · intro _ _ ih h i hi; exact ih h i hi
  · intro _ _ _ _ ih h i hi; exact ih h.1 i hi
  · intro _ _ _ _ ihas h i hi; simp only [allParaBIds, List.mem_append] at hi
    exact hi.elim (h.2.2.1 _) (ihas h.1 _)
  · intro _ ih h i hi; exact ih h i hi
  · intro _ _ ih h i hi; exact ih h i hi
  · intro _ i hi; simp [allParaBIdsArgs] at hi
  · intro _ _ _ ihas h i hi; exact ihas h.2.2 i hi
  · intro _ _ ih1 ih2 h i hi; simp only [allParaBIdsArgs, List.mem_append] at hi
    exact hi.elim (ih1 h.1 _) (ih2 h.2 _)

/-- Simplified total `box1BodySum` bound from `TagSizeInv` and `TagFresh`. -/
theorem box1BodySum_le_tag {orig : List DLALTerm} {tt : TagTerm} (hs : TagSizeInv orig tt) (hf : TagFresh tt) :
    box1BodySum (tagErase tt) ≤ (size0 (tagErase tt) + paraSlotCount tt) * (orig.map fullSize).sum := by
  have h1 := box1BodySum_tag_bound.1 tt hs
  have h2 := one_add_countAppImp0_le_size0.1 (tagErase tt)
  have hbids := origSum_le_total orig (allParaBIds tt) (tag_allParaBIds_nodup.1 tt hs hf)
    (allParaBIds_lt_orig.1 tt hs)
  have hmul : (countAppImp0 (tagErase tt) + 1) * (orig.map fullSize).sum ≤
      size0 (tagErase tt) * (orig.map fullSize).sum := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hmul ⊢; omega

mutual
  /-- Linear variable renaming inside `TagTerm` without altering origin tags. -/
  def renLinTag (ρ : Nat → Nat) : TagTerm → TagTerm
    | .var i => .var (ρ i)
    | .lamLin A b => .lamLin A (renLinTag (liftRen 1 ρ) b)
    | .appLin f a => .appLin (renLinTag ρ f) (renLinTag ρ a)
    | .lamImp A b => .lamImp A (renLinTag ρ b)
    | .appImp f impSrc a ids => .appImp (renLinTag ρ f) impSrc a ids
    | .para args b bIds dead => .para (renLinTagArgs ρ args) b bIds dead
    | .tLam b => .tLam (renLinTag ρ b)
    | .tApp f B => .tApp (renLinTag ρ f) B

  /-- Spine-wise linear variable renaming inside `TagTerm` arguments. -/
  def renLinTagArgs (ρ : Nat → Nat) :
      List (Sum (Nat × List Nat) TagTerm) → List (Sum (Nat × List Nat) TagTerm)
    | [] => []
    | .inl p :: as => .inl p :: renLinTagArgs ρ as
    | .inr u :: as => .inr (renLinTag ρ u) :: renLinTagArgs ρ as
end

mutual
  /-- Intuitionistic variable renaming inside `TagTerm` without altering origin tags. -/
  def renImpTag (ρ : Nat → Nat) : TagTerm → TagTerm
    | .var i => .var i
    | .lamLin A b => .lamLin A (renImpTag ρ b)
    | .appLin f a => .appLin (renImpTag ρ f) (renImpTag ρ a)
    | .lamImp A b => .lamImp A (renImpTag (liftRen 1 ρ) b)
    | .appImp f impSrc a ids => .appImp (renImpTag ρ f) (impSrc.map ρ) a ids
    | .para args b bIds dead => .para (renImpTagArgs ρ args) b bIds dead
    | .tLam b => .tLam (renImpTag ρ b)
    | .tApp f B => .tApp (renImpTag ρ f) B

  /-- Spine-wise intuitionistic variable renaming inside `TagTerm` arguments. -/
  def renImpTagArgs (ρ : Nat → Nat) :
      List (Sum (Nat × List Nat) TagTerm) → List (Sum (Nat × List Nat) TagTerm)
    | [] => []
    | .inl (j, sIds) :: as => .inl (ρ j, sIds) :: renImpTagArgs ρ as
    | .inr u :: as => .inr (renImpTag ρ u) :: renImpTagArgs ρ as
end

mutual
  /-- Type variable renaming inside `TagTerm` without altering origin tags. -/
  def tyRenameTag (ξ : Nat → Nat) : TagTerm → TagTerm
    | .var i => .var i
    | .lamLin A b => .lamLin (renTy ξ A) (tyRenameTag ξ b)
    | .appLin f a => .appLin (tyRenameTag ξ f) (tyRenameTag ξ a)
    | .lamImp A b => .lamImp (renTy ξ A) (tyRenameTag ξ b)
    | .appImp f impSrc a ids => .appImp (tyRenameTag ξ f) impSrc (tyRenameTerm ξ a) ids
    | .para args b bIds dead => .para (tyRenameTagArgs ξ args) (tyRenameTerm ξ b) bIds dead
    | .tLam b => .tLam (tyRenameTag (liftTyRen 1 ξ) b)
    | .tApp f B => .tApp (tyRenameTag ξ f) (renTy ξ B)

  /-- Spine-wise type variable renaming inside `TagTerm` arguments. -/
  def tyRenameTagArgs (ξ : Nat → Nat) :
      List (Sum (Nat × List Nat) TagTerm) → List (Sum (Nat × List Nat) TagTerm)
    | [] => []
    | .inl p :: as => .inl p :: tyRenameTagArgs ξ as
    | .inr u :: as => .inr (tyRenameTag ξ u) :: tyRenameTagArgs ξ as
end

/-- `fullSize` is invariant under `tySubstTerm`. -/
theorem fullSize_tySubstTerm :
    (∀ (t : DLALTerm) (σ : Nat → DLALType), fullSize (tySubstTerm σ t) = fullSize t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALType),
      fullSizeArgs (tySubstTermArgs σ as) = fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; rfl
  · intro _ _ ih σ; exact congrArg (1 + ·) (ih σ)
  · intro _ _ ihf iha σ; simp [tySubstTerm, fullSize, ihf σ, iha σ]
  · intro _ _ ih σ; exact congrArg (1 + ·) (ih σ)
  · intro _ _ _ ihf iha σ; simp [tySubstTerm, fullSize, ihf σ, iha σ]
  · intro _ _ ihas ihb σ; simp [tySubstTerm, fullSize, ihas σ, ihb σ]
  · intro _ ih σ; exact congrArg (1 + ·) (ih (liftTySubst σ))
  · intro _ _ ih σ; exact congrArg (1 + ·) (ih σ)
  · intro _; rfl
  · intro _ _ ihas σ; exact congrArg (1 + ·) (ihas σ)
  · intro _ _ ihu ihas σ; simp [tySubstTermArgs, fullSizeArgs, ihu σ, ihas σ]

/-- `tagErase` commutes with `renLinTag`. -/
theorem tagErase_renLinTag :
    (∀ (tt : TagTerm) (ρ : Nat → Nat), tagErase (renLinTag ρ tt) = renLin ρ (tagErase tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat),
      tagEraseArgs (renLinTagArgs ρ as) = renLinArgs ρ (tagEraseArgs as)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tagErase, tagEraseArgs, renLinTag, renLinTagArgs, renLin, renLinArgs]

/-- `tagErase` commutes with `renImpTag`. -/
theorem tagErase_renImpTag :
    (∀ (tt : TagTerm) (ρ : Nat → Nat), tagErase (renImpTag ρ tt) = renImp ρ (tagErase tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat),
      tagEraseArgs (renImpTagArgs ρ as) = renImpArgs ρ (tagEraseArgs as)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tagErase, tagEraseArgs, renImpTag, renImpTagArgs, renImp, renImpArgs]

/-- `tagErase` commutes with `tyRenameTag`. -/
theorem tagErase_tyRenameTag :
    (∀ (tt : TagTerm) (ξ : Nat → Nat),
      tagErase (tyRenameTag ξ tt) = tyRenameTerm ξ (tagErase tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ξ : Nat → Nat),
      tagEraseArgs (tyRenameTagArgs ξ as) = tyRenameTermArgs ξ (tagEraseArgs as)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tagErase, tagEraseArgs, tyRenameTag, tyRenameTagArgs, tyRenameTerm,
      tyRenameTermArgs]

/-- Lifting a `TagTerm` linear substitution under a linear binder. -/
def liftLinTagSubst (σ : Nat → TagTerm) : Nat → TagTerm
  | 0 => .var 0
  | n + 1 => renLinTag Nat.succ (σ n)

/-- Shifting a `TagTerm` linear substitution under an intuitionistic binder. -/
def shiftImpTagSubst (σ : Nat → TagTerm) (x : Nat) : TagTerm := renImpTag Nat.succ (σ x)

/-- Shifting a `TagTerm` linear substitution under a type binder. -/
def shiftTyTagSubst (σ : Nat → TagTerm) (x : Nat) : TagTerm := tyRenameTag Nat.succ (σ x)

mutual
  /-- Type substitution inside `TagTerm` preserving depth-`0` origin tags. -/
  def tySubstTag (σ : Nat → DLALType) : TagTerm → TagTerm
    | .var i => .var i
    | .lamLin A b => .lamLin (substTy σ A) (tySubstTag σ b)
    | .appLin f a => .appLin (tySubstTag σ f) (tySubstTag σ a)
    | .lamImp A b => .lamImp (substTy σ A) (tySubstTag σ b)
    | .appImp f impSrc a ids => .appImp (tySubstTag σ f) impSrc (tySubstTerm σ a) ids
    | .para args b bIds dead => .para (tySubstTagArgs σ args) (tySubstTerm σ b) bIds dead
    | .tLam b => .tLam (tySubstTag (liftTySubst σ) b)
    | .tApp f B => .tApp (tySubstTag σ f) (substTy σ B)

  /-- Spine-wise type substitution inside `TagTerm` arguments. -/
  def tySubstTagArgs (σ : Nat → DLALType) :
      List (Sum (Nat × List Nat) TagTerm) → List (Sum (Nat × List Nat) TagTerm)
    | [] => []
    | .inl p :: as => .inl p :: tySubstTagArgs σ as
    | .inr u :: as => .inr (tySubstTag σ u) :: tySubstTagArgs σ as
end

/-- `tagErase` commutes with `tySubstTag`. -/
theorem tagErase_tySubstTag :
    (∀ (tt : TagTerm) (σ : Nat → DLALType),
      tagErase (tySubstTag σ tt) = tySubstTerm σ (tagErase tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (σ : Nat → DLALType),
      tagEraseArgs (tySubstTagArgs σ as) = tySubstTermArgs σ (tagEraseArgs as)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [tagErase, tagEraseArgs, tySubstTag, tySubstTagArgs, tySubstTerm,
      tySubstTermArgs]

mutual
  /-- Linear variable substitution inside `TagTerm` preserving depth-`0` origin tags. -/
  def substLinTag (σ : Nat → TagTerm) : TagTerm → TagTerm
    | .var i => σ i
    | .lamLin A b => .lamLin A (substLinTag (liftLinTagSubst σ) b)
    | .appLin f a => .appLin (substLinTag σ f) (substLinTag σ a)
    | .lamImp A b => .lamImp A (substLinTag (shiftImpTagSubst σ) b)
    | .appImp f impSrc a ids => .appImp (substLinTag σ f) impSrc a ids
    | .para args b bIds dead => .para (substLinTagArgs σ args) b bIds dead
    | .tLam b => .tLam (substLinTag (shiftTyTagSubst σ) b)
    | .tApp f B => .tApp (substLinTag σ f) B

  /-- Spine-wise linear substitution inside `TagTerm` arguments. -/
  def substLinTagArgs (σ : Nat → TagTerm) :
      List (Sum (Nat × List Nat) TagTerm) → List (Sum (Nat × List Nat) TagTerm)
    | [] => []
    | .inl p :: as => .inl p :: substLinTagArgs σ as
    | .inr u :: as => .inr (substLinTag σ u) :: substLinTagArgs σ as
end

/-- `tagErase` commutes with `substLinTag`. -/
theorem tagErase_substLinTag :
    (∀ (tt : TagTerm) (σ : Nat → TagTerm),
      tagErase (substLinTag σ tt) = substLin (fun x => tagErase (σ x)) (tagErase tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (σ : Nat → TagTerm),
      tagEraseArgs (substLinTagArgs σ as) =
        substLinArgs (fun x => tagErase (σ x)) (tagEraseArgs as)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; rfl
  · intro A b ih σ
    have hlift : (fun x => tagErase (liftLinTagSubst σ x)) =
        liftLinSubst 1 (fun x => tagErase (σ x)) := by
      funext x; cases x with
      | zero => rfl
      | succ n => simp [liftLinTagSubst, liftLinSubst, tagErase_renLinTag.1]
    simp only [tagErase, substLinTag, substLin, ih, hlift]
  · intro _ _ ihf iha σ; simp [tagErase, substLinTag, substLin, ihf, iha]
  · intro A b ih σ
    have hsh : (fun x => tagErase (shiftImpTagSubst σ x)) =
        shiftImpInLinSubst (fun x => tagErase (σ x)) := by
      funext x; simp [shiftImpTagSubst, shiftImpInLinSubst, tagErase_renImpTag.1]
    simp only [tagErase, substLinTag, substLin, ih, hsh]
  · intro _ _ _ _ ih σ; simp [tagErase, substLinTag, substLin, ih]
  · intro _ _ _ _ ihas σ; simp [tagErase, substLinTag, substLin, ihas]
  · intro b ih σ
    have hty : (fun x => tagErase (shiftTyTagSubst σ x)) =
        (fun x => tyShiftTerm (tagErase (σ x))) := by
      funext x; simp [shiftTyTagSubst, tagErase_tyRenameTag.1, tyShiftTerm]
    simp only [tagErase, substLinTag, substLin, ih, hty]
  · intro _ _ ih σ; simp [tagErase, substLinTag, substLin, ih]
  · intro _; rfl
  · intro _ _ _ ihas σ; simp [tagEraseArgs, substLinTagArgs, substLinArgs, ihas]
  · intro _ _ ihu ihas σ; simp [tagEraseArgs, substLinTagArgs, substLinArgs, ihu, ihas]

/-- Single linear substitution environment on `TagTerm`. -/
def singleLinTagSubst (k : Nat) (u : TagTerm) (x : Nat) : TagTerm :=
  if x < k then .var x else if x == k then u else .var (x - 1)

/-- Lifting `singleLinTagSubst` adds `1` to `k` and shifts `u` via `renLinTag Nat.succ`. -/
theorem liftLinTagSubst_single (k : Nat) (u : TagTerm) :
    liftLinTagSubst (singleLinTagSubst k u) = singleLinTagSubst (k + 1) (renLinTag Nat.succ u) := by
  funext x
  cases x with
  | zero => rfl
  | succ n =>
      dsimp [liftLinTagSubst, singleLinTagSubst]
      by_cases hn : n < k
      · have hn' : n + 1 < k + 1 := by omega
        simp [hn, hn', renLinTag]
      · by_cases heq : n = k
        · subst heq; simp [Nat.lt_irrefl]
        · have hn' : ¬ n + 1 < k + 1 := by omega
          have hne' : (n + 1 == k + 1) = false := beq_false_of_ne (by omega)
          have hne : (n == k) = false := beq_false_of_ne heq
          have hsub : n - 1 + 1 = n + 1 - 1 := by omega
          simp [hn, hne, hn', hne', renLinTag, hsub]

mutual
  /-- Intuitionistic substitution inside `TagTerm`, propagating `idsArg` into replaced boxes/slots. -/
  def substImpTag (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) (idsArg : List Nat) :
      TagTerm → TagTerm
    | .var i => .var i
    | .lamLin A b => .lamLin A (substImpTag k impSrc arg idsArg b)
    | .appLin f a =>
        .appLin (substImpTag k impSrc arg idsArg f) (substImpTag k impSrc arg idsArg a)
    | .lamImp A b => .lamImp A (substImpTag (k + 1) (impSrc.map Nat.succ) arg idsArg b)
    | .appImp f src a ids =>
        let f' := substImpTag k impSrc arg idsArg f
        match src with
        | some j =>
            if j == k then .appImp f' impSrc (substLin0 arg a) (ids ++ idsArg)
            else .appImp f' (some (if j < k then j else j - 1)) a ids
        | none => .appImp f' none a ids
    | .para args b bIds dead =>
        let p := substImpTagPara k impSrc arg idsArg args
        .para p.1 (substLin p.2.1 b) bIds (dead ++ p.2.2)
    | .tLam b => .tLam (substImpTag k impSrc (tyShiftTerm arg) idsArg b)
    | .tApp f B => .tApp (substImpTag k impSrc arg idsArg f) B

  /-- Spine-wise intuitionistic substitution returning `(newArgs, bodySubst, retiredDeadIds)`. -/
  def substImpTagPara (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) (idsArg : List Nat) :
      List (Sum (Nat × List Nat) TagTerm) →
        List (Sum (Nat × List Nat) TagTerm) × (Nat → DLALTerm) × List (List Nat)
    | [] => ([], DLALTerm.var, [])
    | .inl (j, sIds) :: as =>
        let p := substImpTagPara k impSrc arg idsArg as
        if j == k then
          match impSrc with
          | none => (p.1, fun | 0 => arg | n + 1 => p.2.1 n, (sIds ++ idsArg) :: p.2.2)
          | some dst =>
              (.inl (dst, sIds ++ idsArg) :: p.1,
               fun | 0 => arg | n + 1 => renLin Nat.succ (p.2.1 n), p.2.2)
        else
          (.inl (if j < k then j else j - 1, sIds) :: p.1,
           fun | 0 => .var 0 | n + 1 => renLin Nat.succ (p.2.1 n), p.2.2)
    | .inr u :: as =>
        let p := substImpTagPara k impSrc arg idsArg as
        (.inr (substImpTag k impSrc arg idsArg u) :: p.1,
         fun | 0 => .var 0 | n + 1 => renLin Nat.succ (p.2.1 n), p.2.2)
end

/-- `substImpTag` matches `substImp` after erasing origin tags. -/
theorem tagErase_substImpTag :
    (∀ (tt : TagTerm) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) (idsArg : List Nat),
      tagErase (substImpTag k impSrc arg idsArg tt) =
        substImp k impSrc arg (tagErase tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (k : Nat) (impSrc : Option Nat)
        (arg : DLALTerm) (idsArg : List Nat),
      let tp := substImpTagPara k impSrc arg idsArg as
      let ep := substImpPara k impSrc arg (tagEraseArgs as)
      tagEraseArgs tp.1 = ep.1 ∧ tp.2.1 = ep.2) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro _ _ ih k impSrc arg idsArg; simp [tagErase, substImpTag, substImp, ih]
  · intro _ _ ihf iha k impSrc arg idsArg; simp [tagErase, substImpTag, substImp, ihf, iha]
  · intro _ _ ih k impSrc arg idsArg; simp [tagErase, substImpTag, substImp, ih]
  · intro _ src _ _ ih k impSrc arg idsArg
    cases src with
    | none => simp [tagErase, substImpTag, substImp, ih]
    | some j =>
        by_cases hjk : j = k
        · subst hjk; simp [tagErase, substImpTag, substImp, ih]
        · have hne : (j == k) = false := beq_false_of_ne hjk
          simp [tagErase, substImpTag, substImp, hjk, hne, ih]
  · intro args b _ _ ihas k impSrc arg idsArg
    obtain ⟨h1, h2⟩ := ihas k impSrc arg idsArg
    simp [tagErase, substImpTag, substImp, h1, h2]
  · intro _ ih k impSrc arg idsArg; simp [tagErase, substImpTag, substImp, ih]
  · intro _ _ ih k impSrc arg idsArg; simp [tagErase, substImpTag, substImp, ih]
  · intro _ _ _ _; exact ⟨rfl, rfl⟩
  · intro j _ _ ihas k impSrc arg idsArg; obtain ⟨h1, h2⟩ := ihas k impSrc arg idsArg
    by_cases hjk : j = k
    · subst hjk; cases impSrc <;>
        exact ⟨by simp [tagEraseArgs, substImpTagPara, substImpPara, h1],
          by simp only [tagEraseArgs, substImpTagPara, substImpPara, beq_self_eq_true, ↓reduceIte]
             rw [h2]; funext x; cases x <;> rfl⟩
    · have hne : (j == k) = false := beq_false_of_ne hjk
      exact ⟨by simp [tagEraseArgs, substImpTagPara, substImpPara, hjk, hne, h1],
        by simp only [tagEraseArgs, substImpTagPara, substImpPara, hjk, hne, Bool.false_eq_true, ↓reduceIte]
           rw [h2]; funext x; cases x <;> rfl⟩
  · intro u as ihu ihas k impSrc arg idsArg
    obtain ⟨h1, h2⟩ := ihas k impSrc arg idsArg
    exact ⟨by simp [tagEraseArgs, substImpTagPara, substImpPara, ihu, h1],
      by simp only [tagEraseArgs, substImpTagPara, substImpPara]; rw [h2]; funext x; cases x <;> rfl⟩

/-- Depth-`0` affine occurrence invariant inside depth-`1` box bodies and linear binders. -/
def AffineBoxes : DLALTerm → Prop
  | .var _ => True
  | .lamLin _ b => occLin 0 b ≤ 1 ∧ AffineBoxes b
  | .appLin f a => AffineBoxes f ∧ AffineBoxes a
  | .lamImp _ b => AffineBoxes b
  | .appImp f _ a => occLin 0 a ≤ 1 ∧ AffineBoxes f
  | .para args b => (∀ i, occLin i b ≤ 1) ∧ AffineBoxesArgs args
  | .tLam b => AffineBoxes b
  | .tApp f _ => AffineBoxes f
where
  -- Spine-wise affine box check for `para` argument lists.
  AffineBoxesArgs : List (Sum Nat DLALTerm) → Prop
    | [] => True
    | .inl _ :: as => AffineBoxesArgs as
    | .inr u :: as => AffineBoxes u ∧ AffineBoxesArgs as

mutual
  private theorem hasDLALType_affineBoxes_aux :
      ∀ {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
        HasDLALType Γ Δ t A → AffineBoxes t
    | _, _, _, _, .var _ => trivial
    | _, _, _, _, .lamLin hb => ⟨(hasDLALType_occLin.1 hb 0).1, hasDLALType_affineBoxes_aux hb⟩
    | _, _, _, _, .appLin _ hf ha => ⟨hasDLALType_affineBoxes_aux hf, hasDLALType_affineBoxes_aux ha⟩
    | _, _, _, _, .lamImp hb => by dsimp only [AffineBoxes]; exact hasDLALType_affineBoxes_aux hb
    | _, _, _, _, .appImp hf ha => by
        refine ⟨?_, hasDLALType_affineBoxes_aux hf⟩
        cases ha with
        | closed ha' => exact (hasDLALType_occLin.1 ha' 0).1
        | cap _ ha' => exact (hasDLALType_occLin.1 ha' 0).1
    | _, _, _, _, .para hargs hb =>
        ⟨fun i => (hasDLALType_occLin.1 hb i).1, hasDLALArgs_affineBoxes_aux hargs⟩
    | _, _, _, _, .tLam hb => by dsimp only [AffineBoxes]; exact hasDLALType_affineBoxes_aux hb
    | _, _, _, _, .tApp hf => by dsimp only [AffineBoxes]; exact hasDLALType_affineBoxes_aux hf

  private theorem hasDLALArgs_affineBoxes_aux :
      ∀ {Γ : ImpCtx} {Δ : LinCtx} {as : List (Sum Nat DLALTerm)} {Θ : List DLALType},
        HasDLALArgs Γ Δ as Θ → AffineBoxes.AffineBoxesArgs as
    | _, _, _, _, .nil => trivial
    | _, _, _, _, .consImp _ h => by
        dsimp only [AffineBoxes.AffineBoxesArgs]; exact hasDLALArgs_affineBoxes_aux h
    | _, _, _, _, .consLin _ hu h => ⟨hasDLALType_affineBoxes_aux hu, hasDLALArgs_affineBoxes_aux h⟩
end

/-- Every well-typed `DLALTerm` satisfies `AffineBoxes`. -/
theorem hasDLALType_affineBoxes {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) : AffineBoxes t :=
  hasDLALType_affineBoxes_aux ht

/-- `slotOrigSum` is invariant under `tySubstTagArgs`. -/
@[simp] private theorem slotOrigSum_tySubstTagArgs (orig : List DLALTerm) (σ : Nat → DLALType) :
    ∀ as, slotOrigSum orig (tySubstTagArgs σ as) = slotOrigSum orig as
  | [] => rfl
  | .inl _ :: as => by simp [tySubstTagArgs, slotOrigSum, slotOrigSum_tySubstTagArgs orig σ as]
  | .inr _ :: as => by simp [tySubstTagArgs, slotOrigSum, slotOrigSum_tySubstTagArgs orig σ as]

/-- `slotOrigSum` is invariant under `renLinTagArgs`. -/
@[simp] private theorem slotOrigSum_renLinTagArgs (orig : List DLALTerm) (ρ : Nat → Nat) :
    ∀ as, slotOrigSum orig (renLinTagArgs ρ as) = slotOrigSum orig as
  | [] => rfl
  | .inl _ :: as => by simp [renLinTagArgs, slotOrigSum, slotOrigSum_renLinTagArgs orig ρ as]
  | .inr _ :: as => by simp [renLinTagArgs, slotOrigSum, slotOrigSum_renLinTagArgs orig ρ as]

/-- `slotOrigSum` is invariant under `tyRenameTagArgs`. -/
@[simp] private theorem slotOrigSum_tyRenameTagArgs (orig : List DLALTerm) (ξ : Nat → Nat) :
    ∀ as, slotOrigSum orig (tyRenameTagArgs ξ as) = slotOrigSum orig as
  | [] => rfl
  | .inl _ :: as => by simp [tyRenameTagArgs, slotOrigSum, slotOrigSum_tyRenameTagArgs orig ξ as]
  | .inr _ :: as => by simp [tyRenameTagArgs, slotOrigSum, slotOrigSum_tyRenameTagArgs orig ξ as]

/-- `slotOrigSum` is invariant under `substLinTagArgs`. -/
@[simp] private theorem slotOrigSum_substLinTagArgs (orig : List DLALTerm) (σ : Nat → TagTerm) :
    ∀ as, slotOrigSum orig (substLinTagArgs σ as) = slotOrigSum orig as
  | [] => rfl
  | .inl _ :: as => by simp [substLinTagArgs, slotOrigSum, slotOrigSum_substLinTagArgs orig σ as]
  | .inr _ :: as => by simp [substLinTagArgs, slotOrigSum, slotOrigSum_substLinTagArgs orig σ as]

/-- Combined ID-list and `paraSlotCount` preservation predicate for `TagTerm` endomorphisms. -/
private def TagIdTuple (tt' tt : TagTerm) : Prop :=
  allTagIds tt' = allTagIds tt ∧ allParaBIds tt' = allParaBIds tt ∧
  (∀ j, capIds j tt' = capIds j tt) ∧ ownBoundIds tt' = ownBoundIds tt ∧
  paraSlotCount tt' = paraSlotCount tt

/-- Spine-wise `TagIdTuple` invariant. -/
private def TagIdTupleArgs (as' as : List (Sum (Nat × List Nat) TagTerm)) : Prop :=
  allTagIdsArgs as' = allTagIdsArgs as ∧ allParaBIdsArgs as' = allParaBIdsArgs as ∧
  (∀ j, capIdsArgs j as' = capIdsArgs j as) ∧ ownBoundIdsArgs as' = ownBoundIdsArgs as ∧
  paraSlotCount.paraSlotCountArgs as' = paraSlotCount.paraSlotCountArgs as

/-- Combine `TagIdTuple` with `TagSizeInv`/`TagFresh` preservation into the full invariant tuple. -/
private theorem tagInv_pack {orig : List DLALTerm} {tt' tt : TagTerm} (h1 : TagIdTuple tt' tt)
    (h2 : (TagSizeInv orig tt → TagSizeInv orig tt') ∧ (TagFresh tt → TagFresh tt')) :
    allTagIds tt' = allTagIds tt ∧ allParaBIds tt' = allParaBIds tt ∧
    (∀ j, capIds j tt' = capIds j tt) ∧ ownBoundIds tt' = ownBoundIds tt ∧
    paraSlotCount tt' = paraSlotCount tt ∧ (TagSizeInv orig tt → TagSizeInv orig tt') ∧
    (TagFresh tt → TagFresh tt') :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.1, h2.2⟩

/-- Spine-wise version of `tagInv_pack`. -/
private theorem tagInvArgs_pack {orig : List DLALTerm}
    {as' as : List (Sum (Nat × List Nat) TagTerm)} (h1 : TagIdTupleArgs as' as)
    (h2 : (TagSizeInvArgs orig as → TagSizeInvArgs orig as') ∧ (TagFreshArgs as → TagFreshArgs as')) :
    allTagIdsArgs as' = allTagIdsArgs as ∧ allParaBIdsArgs as' = allParaBIdsArgs as ∧
    (∀ j, capIdsArgs j as' = capIdsArgs j as) ∧ ownBoundIdsArgs as' = ownBoundIdsArgs as ∧
    paraSlotCount.paraSlotCountArgs as' = paraSlotCount.paraSlotCountArgs as ∧
    (TagSizeInvArgs orig as → TagSizeInvArgs orig as') ∧ (TagFreshArgs as → TagFreshArgs as') :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.1, h2.2⟩

/-- ID lists, `paraSlotCount`, `TagSizeInv`, and `TagFresh` are invariant under `tySubstTag`. -/
theorem tySubstTag_invs {orig : List DLALTerm} (σ : Nat → DLALType) :
    (∀ tt : TagTerm,
      allTagIds (tySubstTag σ tt) = allTagIds tt ∧ allParaBIds (tySubstTag σ tt) = allParaBIds tt ∧
      (∀ j, capIds j (tySubstTag σ tt) = capIds j tt) ∧
      ownBoundIds (tySubstTag σ tt) = ownBoundIds tt ∧ paraSlotCount (tySubstTag σ tt) = paraSlotCount tt ∧
      (TagSizeInv orig tt → TagSizeInv orig (tySubstTag σ tt)) ∧
      (TagFresh tt → TagFresh (tySubstTag σ tt))) ∧
    (∀ as : List (Sum (Nat × List Nat) TagTerm),
      allTagIdsArgs (tySubstTagArgs σ as) = allTagIdsArgs as ∧
      allParaBIdsArgs (tySubstTagArgs σ as) = allParaBIdsArgs as ∧
      (∀ j, capIdsArgs j (tySubstTagArgs σ as) = capIdsArgs j as) ∧
      ownBoundIdsArgs (tySubstTagArgs σ as) = ownBoundIdsArgs as ∧
      paraSlotCount.paraSlotCountArgs (tySubstTagArgs σ as) = paraSlotCount.paraSlotCountArgs as ∧
      (TagSizeInvArgs orig as → TagSizeInvArgs orig (tySubstTagArgs σ as)) ∧
      (TagFreshArgs as → TagFreshArgs (tySubstTagArgs σ as))) := by
  have hids : (∀ (tt : TagTerm) (σ : Nat → DLALType), TagIdTuple (tySubstTag σ tt) tt) ∧
      (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (σ : Nat → DLALType),
        TagIdTupleArgs (tySubstTagArgs σ as) as) := by
    refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      simp_all [TagIdTuple, TagIdTupleArgs, tySubstTag, tySubstTagArgs, allTagIds, allTagIdsArgs,
        allParaBIds, allParaBIdsArgs, capIds, capIdsArgs, ownBoundIds, ownBoundIdsArgs, paraSlotCount,
        paraSlotCount.paraSlotCountArgs]
  have hinv : (∀ (tt : TagTerm) (σ : Nat → DLALType),
        (TagSizeInv orig tt → TagSizeInv orig (tySubstTag σ tt)) ∧
        (TagFresh tt → TagFresh (tySubstTag σ tt))) ∧
      (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (σ : Nat → DLALType),
        (TagSizeInvArgs orig as → TagSizeInvArgs orig (tySubstTagArgs σ as)) ∧
        (TagFreshArgs as → TagFreshArgs (tySubstTagArgs σ as))) := by
    refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_
      (fun _ _ _ _ ih p => ⟨fun hs => ⟨(ih p).1 hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
          by simpa [fullSize_tySubstTerm.1] using hs.2.2.2.2⟩,
        fun hf => ⟨(ih p).2 hf.1, by simpa [(hids.2 _ _).2.1] using hf.2⟩⟩) ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      simp_all [tySubstTag, tySubstTagArgs, TagSizeInv, TagSizeInvArgs, TagFresh, TagFreshArgs,
        fullSize_tySubstTerm.1] <;> simp_all [TagIdTuple, TagIdTupleArgs,
        (fun x y => (hids.1 x y).1), (fun x y => (hids.1 x y).2.1), (fun x y => (hids.1 x y).2.2.2.1),
        (fun x y => (hids.2 x y).1), (fun x y => (hids.2 x y).2.1), (fun x y => (hids.2 x y).2.2.2.1)]
  exact ⟨fun tt => tagInv_pack (hids.1 tt σ) (hinv.1 tt σ),
    fun as => tagInvArgs_pack (hids.2 as σ) (hinv.2 as σ)⟩

/-- ID lists, `paraSlotCount`, `TagSizeInv`, and `TagFresh` are invariant under `renLinTag`. -/
theorem renLinTag_invs {orig : List DLALTerm} :
    (∀ (tt : TagTerm) (ρ : Nat → Nat),
      allTagIds (renLinTag ρ tt) = allTagIds tt ∧ allParaBIds (renLinTag ρ tt) = allParaBIds tt ∧
      (∀ j, capIds j (renLinTag ρ tt) = capIds j tt) ∧
      ownBoundIds (renLinTag ρ tt) = ownBoundIds tt ∧ paraSlotCount (renLinTag ρ tt) = paraSlotCount tt ∧
      (TagSizeInv orig tt → TagSizeInv orig (renLinTag ρ tt)) ∧
      (TagFresh tt → TagFresh (renLinTag ρ tt))) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat),
      allTagIdsArgs (renLinTagArgs ρ as) = allTagIdsArgs as ∧
      allParaBIdsArgs (renLinTagArgs ρ as) = allParaBIdsArgs as ∧
      (∀ j, capIdsArgs j (renLinTagArgs ρ as) = capIdsArgs j as) ∧
      ownBoundIdsArgs (renLinTagArgs ρ as) = ownBoundIdsArgs as ∧
      paraSlotCount.paraSlotCountArgs (renLinTagArgs ρ as) = paraSlotCount.paraSlotCountArgs as ∧
      (TagSizeInvArgs orig as → TagSizeInvArgs orig (renLinTagArgs ρ as)) ∧
      (TagFreshArgs as → TagFreshArgs (renLinTagArgs ρ as))) := by
  have hids : (∀ (tt : TagTerm) (ρ : Nat → Nat), TagIdTuple (renLinTag ρ tt) tt) ∧
      (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat), TagIdTupleArgs (renLinTagArgs ρ as) as) := by
    refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      simp_all [TagIdTuple, TagIdTupleArgs, renLinTag, renLinTagArgs, allTagIds, allTagIdsArgs,
        allParaBIds, allParaBIdsArgs, capIds, capIdsArgs, ownBoundIds, ownBoundIdsArgs, paraSlotCount,
        paraSlotCount.paraSlotCountArgs]
  have hinv : (∀ (tt : TagTerm) (ρ : Nat → Nat),
        (TagSizeInv orig tt → TagSizeInv orig (renLinTag ρ tt)) ∧ (TagFresh tt → TagFresh (renLinTag ρ tt))) ∧
      (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat),
        (TagSizeInvArgs orig as → TagSizeInvArgs orig (renLinTagArgs ρ as)) ∧
        (TagFreshArgs as → TagFreshArgs (renLinTagArgs ρ as))) := by
    refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_
      (fun _ _ _ _ ih p => ⟨fun hs => ⟨(ih p).1 hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, by simpa using hs.2.2.2.2⟩,
        fun hf => ⟨(ih p).2 hf.1, by simpa [(hids.2 _ _).2.1] using hf.2⟩⟩) ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      simp_all [renLinTag, renLinTagArgs, TagSizeInv, TagSizeInvArgs, TagFresh, TagFreshArgs] <;>
      simp_all [TagIdTuple, TagIdTupleArgs, (fun x y => (hids.1 x y).1), (fun x y => (hids.1 x y).2.1),
        (fun x y => (hids.1 x y).2.2.2.1), (fun x y => (hids.2 x y).1), (fun x y => (hids.2 x y).2.1),
        (fun x y => (hids.2 x y).2.2.2.1)]
  exact ⟨fun tt ρ => tagInv_pack (hids.1 tt ρ) (hinv.1 tt ρ),
    fun as ρ => tagInvArgs_pack (hids.2 as ρ) (hinv.2 as ρ)⟩

/-- ID lists, `paraSlotCount`, `TagSizeInv`, and `TagFresh` are invariant under `tyRenameTag`. -/
theorem tyRenameTag_invs {orig : List DLALTerm} :
    (∀ (tt : TagTerm) (ξ : Nat → Nat),
      allTagIds (tyRenameTag ξ tt) = allTagIds tt ∧ allParaBIds (tyRenameTag ξ tt) = allParaBIds tt ∧
      (∀ j, capIds j (tyRenameTag ξ tt) = capIds j tt) ∧
      ownBoundIds (tyRenameTag ξ tt) = ownBoundIds tt ∧ paraSlotCount (tyRenameTag ξ tt) = paraSlotCount tt ∧
      (TagSizeInv orig tt → TagSizeInv orig (tyRenameTag ξ tt)) ∧
      (TagFresh tt → TagFresh (tyRenameTag ξ tt))) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ξ : Nat → Nat),
      allTagIdsArgs (tyRenameTagArgs ξ as) = allTagIdsArgs as ∧
      allParaBIdsArgs (tyRenameTagArgs ξ as) = allParaBIdsArgs as ∧
      (∀ j, capIdsArgs j (tyRenameTagArgs ξ as) = capIdsArgs j as) ∧
      ownBoundIdsArgs (tyRenameTagArgs ξ as) = ownBoundIdsArgs as ∧
      paraSlotCount.paraSlotCountArgs (tyRenameTagArgs ξ as) = paraSlotCount.paraSlotCountArgs as ∧
      (TagSizeInvArgs orig as → TagSizeInvArgs orig (tyRenameTagArgs ξ as)) ∧
      (TagFreshArgs as → TagFreshArgs (tyRenameTagArgs ξ as))) := by
  have hids : (∀ (tt : TagTerm) (ξ : Nat → Nat), TagIdTuple (tyRenameTag ξ tt) tt) ∧
      (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ξ : Nat → Nat), TagIdTupleArgs (tyRenameTagArgs ξ as) as) := by
    refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      simp_all [TagIdTuple, TagIdTupleArgs, tyRenameTag, tyRenameTagArgs, allTagIds, allTagIdsArgs,
        allParaBIds, allParaBIdsArgs, capIds, capIdsArgs, ownBoundIds, ownBoundIdsArgs, paraSlotCount,
        paraSlotCount.paraSlotCountArgs]
  have hinv : (∀ (tt : TagTerm) (ξ : Nat → Nat),
        (TagSizeInv orig tt → TagSizeInv orig (tyRenameTag ξ tt)) ∧ (TagFresh tt → TagFresh (tyRenameTag ξ tt))) ∧
      (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ξ : Nat → Nat),
        (TagSizeInvArgs orig as → TagSizeInvArgs orig (tyRenameTagArgs ξ as)) ∧
        (TagFreshArgs as → TagFreshArgs (tyRenameTagArgs ξ as))) := by
    refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_
      (fun _ _ _ _ ih p => ⟨fun hs => ⟨(ih p).1 hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
          by simpa [fullSize_tyRenameTerm.1] using hs.2.2.2.2⟩,
        fun hf => ⟨(ih p).2 hf.1, by simpa [(hids.2 _ _).2.1] using hf.2⟩⟩) ?_ ?_ ?_ ?_ ?_ <;> intros <;>
      simp_all [tyRenameTag, tyRenameTagArgs, TagSizeInv, TagSizeInvArgs, TagFresh, TagFreshArgs,
        fullSize_tyRenameTerm.1] <;> simp_all [TagIdTuple, TagIdTupleArgs, (fun x y => (hids.1 x y).1),
        (fun x y => (hids.1 x y).2.1), (fun x y => (hids.1 x y).2.2.2.1),
        (fun x y => (hids.2 x y).1), (fun x y => (hids.2 x y).2.1), (fun x y => (hids.2 x y).2.2.2.1)]
  exact ⟨fun tt ξ => tagInv_pack (hids.1 tt ξ) (hinv.1 tt ξ),
    fun as ξ => tagInvArgs_pack (hids.2 as ξ) (hinv.2 as ξ)⟩

/-- Tracking `capIds` preimages through `renImpTag`. -/
theorem mem_capIds_renImpTag :
    (∀ (tt : TagTerm) (ρ : Nat → Nat) (k y : Nat),
      y ∈ capIds k (renImpTag ρ tt) → ∃ i, ρ i = k ∧ y ∈ capIds i tt) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat) (k y : Nat),
      y ∈ capIdsArgs k (renImpTagArgs ρ as) → ∃ i, ρ i = k ∧ y ∈ capIdsArgs i as) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ hy; simp [renImpTag, capIds] at hy
  · intro _ _ ih; exact ih
  · intro _ _ ihf iha ρ k y hy; simp only [renImpTag, capIds, List.mem_append] at hy
    exact hy.elim (fun h => (ihf ρ k y h).imp fun _ ⟨hi, h⟩ => ⟨hi, List.mem_append_left _ h⟩)
      (fun h => (iha ρ k y h).imp fun _ ⟨hi, h⟩ => ⟨hi, List.mem_append_right _ h⟩)
  · intro _ _ ih ρ k y hy
    obtain ⟨i, hi, hyi⟩ := ih (liftRen 1 ρ) (k + 1) y hy
    cases i with | zero => simp [liftRen] at hi | succ n =>
      simp only [liftRen, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel] at hi; exact ⟨n, by omega, hyi⟩
  · intro _ src _ _ ih ρ k y hy; simp only [renImpTag, capIds, List.mem_append] at hy
    rcases hy with hsrc | hf
    · cases src with
      | none => simp at hsrc
      | some j => simp only [Option.map_some] at hsrc; by_cases hjk : ρ j = k
                  · simp only [hjk, beq_self_eq_true, ↓reduceIte] at hsrc
                    exact ⟨j, hjk, List.mem_append_left _ (by simp [hsrc])⟩
                  · simp [beq_false_of_ne hjk] at hsrc
    · exact (ih ρ k y hf).imp fun _ ⟨hi, h⟩ => ⟨hi, List.mem_append_right _ h⟩
  · intro _ _ _ _ ihas; exact ihas
  · intro _ ih; exact ih
  · intro _ _ ih; exact ih
  · intro _ _ _ hy; simp [renImpTagArgs, capIdsArgs] at hy
  · intro j _ _ ihas ρ k y hy; simp only [renImpTagArgs, capIdsArgs, List.mem_append] at hy
    rcases hy with hj | has
    · by_cases hjk : ρ j = k
      · simp only [hjk, beq_self_eq_true, ↓reduceIte] at hj; exact ⟨j, hjk, List.mem_append_left _ (by simp [hj])⟩
      · simp [beq_false_of_ne hjk] at hj
    · exact (ihas ρ k y has).imp fun _ ⟨hi, h⟩ => ⟨hi, List.mem_append_right _ h⟩
  · intro _ _ ihu ihas ρ k y hy; simp only [renImpTagArgs, capIdsArgs, List.mem_append] at hy
    exact hy.elim (fun h => (ihu ρ k y h).imp fun _ ⟨hi, h⟩ => ⟨hi, List.mem_append_left _ h⟩)
      (fun h => (ihas ρ k y h).imp fun _ ⟨hi, h⟩ => ⟨hi, List.mem_append_right _ h⟩)

/-- `capIds 0 (renImpTag Nat.succ tt)` is always empty. -/
theorem capIds_renImpTag_succ_zero (tt : TagTerm) : capIds 0 (renImpTag Nat.succ tt) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro y hy
  obtain ⟨_, hi, _⟩ := mem_capIds_renImpTag.1 tt Nat.succ 0 y hy; omega

/-- `slotOrigSum` is invariant under `renImpTagArgs`. -/
private theorem slotOrigSum_renImpTagArgs (orig : List DLALTerm) (ρ : Nat → Nat) :
    ∀ as, slotOrigSum orig (renImpTagArgs ρ as) = slotOrigSum orig as
  | [] => rfl
  | .inl _ :: as => by simp [renImpTagArgs, slotOrigSum, slotOrigSum_renImpTagArgs orig ρ as]
  | .inr _ :: as => by simp [renImpTagArgs, slotOrigSum, slotOrigSum_renImpTagArgs orig ρ as]

/-- ID preservation and `ownBoundIds` contraction under `renImpTag`. -/
theorem renImpTag_invs {orig : List DLALTerm} :
    (∀ (tt : TagTerm) (ρ : Nat → Nat),
      allTagIds (renImpTag ρ tt) = allTagIds tt ∧ allParaBIds (renImpTag ρ tt) = allParaBIds tt ∧
      (∀ y, y ∈ ownBoundIds (renImpTag ρ tt) → y ∈ ownBoundIds tt) ∧
      paraSlotCount (renImpTag ρ tt) = paraSlotCount tt ∧
      (TagSizeInv orig tt → TagSizeInv orig (renImpTag ρ tt)) ∧
      (TagFresh tt → TagFresh (renImpTag ρ tt))) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (ρ : Nat → Nat),
      allTagIdsArgs (renImpTagArgs ρ as) = allTagIdsArgs as ∧
      allParaBIdsArgs (renImpTagArgs ρ as) = allParaBIdsArgs as ∧
      (∀ y, y ∈ ownBoundIdsArgs (renImpTagArgs ρ as) → y ∈ ownBoundIdsArgs as) ∧
      paraSlotCount.paraSlotCountArgs (renImpTagArgs ρ as) = paraSlotCount.paraSlotCountArgs as ∧
      (TagSizeInvArgs orig as → TagSizeInvArgs orig (renImpTagArgs ρ as)) ∧
      (TagFreshArgs as → TagFreshArgs (renImpTagArgs ρ as))) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact ⟨rfl, rfl, fun _ h => h, rfl, id, id⟩
  · intro _ _ ih; exact ih
  · intro _ _ ihf iha ρ; have hf := ihf ρ; have ha := iha ρ
    refine ⟨by simp [renImpTag, allTagIds, hf.1, ha.1], by simp [renImpTag, allParaBIds, hf.2.1, ha.2.1],
      fun y hy => by
        simp only [renImpTag, ownBoundIds, List.mem_append] at hy ⊢
        exact hy.elim (Or.inl ∘ hf.2.2.1 y) (Or.inr ∘ ha.2.2.1 y),
      by simp [renImpTag, paraSlotCount, hf.2.2.2.1, ha.2.2.2.1], fun hs => ⟨hf.2.2.2.2.1 hs.1, ha.2.2.2.2.1 hs.2⟩,
      fun h => ⟨hf.2.2.2.2.2 h.1, ha.2.2.2.2.2 h.2.1, fun y h1 h2 => h.2.2.1 y (hf.1 ▸ h1) (ha.2.2.1 y h2),
        fun y h1 h2 => h.2.2.2.1 y (ha.1 ▸ h1) (hf.2.2.1 y h2), hf.2.1 ▸ ha.2.1 ▸ h.2.2.2.2⟩⟩
  · intro _ b ih ρ; have h := ih (liftRen 1 ρ)
    refine ⟨h.1, h.2.1, fun y hy => ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    simp only [renImpTag, ownBoundIds, List.mem_append] at hy ⊢
    rcases hy with hcap | hob
    · obtain ⟨i, hi, hyi⟩ := mem_capIds_renImpTag.1 b (liftRen 1 ρ) 0 y hcap
      cases i with | zero => exact Or.inl hyi | succ _ => simp [liftRen] at hi
    · exact Or.inr (h.2.2.1 y hob)
  · intro _ _ _ _ ih ρ; have h := ih ρ
    exact ⟨by simp [renImpTag, allTagIds, h.1], h.2.1, h.2.2.1, h.2.2.2.1,
      fun hs => ⟨h.2.2.2.2.1 hs.1, hs.2⟩, fun hf => ⟨h.2.2.2.2.2 hf.1, fun y h1 h2 => hf.2 y h1 (h.2.2.1 y h2)⟩⟩
  · intro args _ _ _ ihas ρ; have h := ihas ρ
    exact ⟨by simp [renImpTag, allTagIds, h.1], by simp [renImpTag, allParaBIds, h.2.1], h.2.2.1,
      by simp [renImpTag, paraSlotCount, h.2.2.2.1],
      fun hs => ⟨h.2.2.2.2.1 hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, by simpa [slotOrigSum_renImpTagArgs] using hs.2.2.2.2⟩,
      fun hf => ⟨h.2.2.2.2.2 hf.1, h.2.1 ▸ hf.2⟩⟩
  · intro _ ih; exact ih
  · intro _ _ ih; exact ih
  · intro _; exact ⟨rfl, rfl, fun _ h => h, rfl, id, id⟩
  · intro _ _ _ ihas ρ; have h := ihas ρ
    exact ⟨by simp [renImpTagArgs, allTagIdsArgs, h.1], h.2.1, h.2.2.1,
      by simp [renImpTagArgs, paraSlotCount.paraSlotCountArgs, h.2.2.2.1],
      fun hs => ⟨hs.1, hs.2.1, h.2.2.2.2.1 hs.2.2⟩, h.2.2.2.2.2⟩
  · intro _ _ ihu ihas ρ; have hu := ihu ρ; have ha := ihas ρ
    refine ⟨by simp [renImpTagArgs, allTagIdsArgs, hu.1, ha.1],
      by simp [renImpTagArgs, allParaBIdsArgs, hu.2.1, ha.2.1],
      fun y hy => by
        simp only [renImpTagArgs, ownBoundIdsArgs, List.mem_append] at hy ⊢
        exact hy.elim (Or.inl ∘ hu.2.2.1 y) (Or.inr ∘ ha.2.2.1 y),
      by simp [renImpTagArgs, paraSlotCount.paraSlotCountArgs, hu.2.2.2.1, ha.2.2.2.1],
      fun hs => ⟨hu.2.2.2.2.1 hs.1, ha.2.2.2.2.1 hs.2⟩,
      fun h => ⟨hu.2.2.2.2.2 h.1, ha.2.2.2.2.2 h.2.1, fun y h1 h2 => h.2.2.1 y (hu.1 ▸ h1) (ha.2.2.1 y h2),
        fun y h1 h2 => h.2.2.2.1 y (ha.1 ▸ h1) (hu.2.2.1 y h2), hu.2.1 ▸ ha.2.1 ▸ h.2.2.2.2⟩⟩

/-- Shifting `singleLinTagSubst` across intuitionistic binders. -/
private theorem shiftImpTagSubst_single (k : Nat) (u : TagTerm) :
    shiftImpTagSubst (singleLinTagSubst k u) = singleLinTagSubst k (renImpTag Nat.succ u) := by
  funext x; dsimp [shiftImpTagSubst, singleLinTagSubst]
  split
  · rfl
  · split <;> rfl

/-- Shifting `singleLinTagSubst` across type binders. -/
private theorem shiftTyTagSubst_single (k : Nat) (u : TagTerm) :
    shiftTyTagSubst (singleLinTagSubst k u) = singleLinTagSubst k (tyRenameTag Nat.succ u) := by
  funext x; dsimp [shiftTyTagSubst, singleLinTagSubst]
  split
  · rfl
  · split <;> rfl

/-- When `occLin k (tagErase tt) = 0`, `substLinTag (singleLinTagSubst k u)` ignores `u`. -/
theorem substLinTag_occ_zero_eq :
    (∀ (tt : TagTerm) (k : Nat) (u₁ u₂ : TagTerm), occLin k (tagErase tt) = 0 →
      substLinTag (singleLinTagSubst k u₁) tt = substLinTag (singleLinTagSubst k u₂) tt) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (k : Nat) (u₁ u₂ : TagTerm),
      occLinArgs k (tagEraseArgs as) = 0 →
      substLinTagArgs (singleLinTagSubst k u₁) as = substLinTagArgs (singleLinTagSubst k u₂) as) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k u₁ u₂ h
    simp only [tagErase, occLin, beq_iff_eq] at h
    have hik : i ≠ k := fun heq => by subst heq; simp at h
    simp [substLinTag, singleLinTagSubst, beq_false_of_ne hik]
  · intro A b ih k u₁ u₂ h
    simpa [substLinTag, liftLinTagSubst_single] using
      ih (k + 1) (renLinTag Nat.succ u₁) (renLinTag Nat.succ u₂) h
  · intro f a ihf iha k u₁ u₂ h; simp only [tagErase, occLin] at h
    simp [substLinTag, ihf k u₁ u₂ (by omega), iha k u₁ u₂ (by omega)]
  · intro A b ih k u₁ u₂ h
    simpa [substLinTag, shiftImpTagSubst_single] using
      ih k (renImpTag Nat.succ u₁) (renImpTag Nat.succ u₂) h
  · intro f impSrc a ids ih k u₁ u₂ h; simp only [tagErase, occLin] at h; simp [substLinTag, ih k u₁ u₂ h]
  · intro args b bIds dead ihas k u₁ u₂ h; simp only [tagErase, occLin] at h
    simp [substLinTag, ihas k u₁ u₂ h]
  · intro b ih k u₁ u₂ h
    simpa [substLinTag, shiftTyTagSubst_single] using
      ih k (tyRenameTag Nat.succ u₁) (tyRenameTag Nat.succ u₂) h
  · intro f B ih k u₁ u₂ h; simp [substLinTag, ih k u₁ u₂ h]
  · intro _ _ _ _; rfl
  · intro j sIds as ihas k u₁ u₂ h; simp [substLinTagArgs, ihas k u₁ u₂ h]
  · intro u' as ihu ihas k u₁ u₂ h; simp only [tagEraseArgs, occLinArgs] at h
    simp [substLinTagArgs, ihu k u₁ u₂ (by omega), ihas k u₁ u₂ (by omega)]

/-- Membership tracking for `capIds` under arbitrary linear substitution `substLinTag σ`. -/
theorem substLinTag_mem_cap :
    (∀ (tt : TagTerm) (σ : Nat → TagTerm) (j : Nat) (R : List Nat),
      (∀ x y, y ∈ capIds j (σ x) → y ∈ R) →
      ∀ y, y ∈ capIds j (substLinTag σ tt) → y ∈ capIds j tt ∨ y ∈ R) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (σ : Nat → TagTerm) (j : Nat) (R : List Nat),
      (∀ x y, y ∈ capIds j (σ x) → y ∈ R) →
      ∀ y, y ∈ capIdsArgs j (substLinTagArgs σ as) → y ∈ capIdsArgs j as ∨ y ∈ R) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _ _ _ hσ y hy; exact Or.inr (hσ i y hy)
  · intro _ _ ih σ j R hσ y hy
    refine ih (liftLinTagSubst σ) j R (fun x y' hy' => match x with
      | 0 => by simp [liftLinTagSubst, capIds] at hy'
      | n + 1 => by dsimp [liftLinTagSubst] at hy'
                    rw [((renLinTag_invs (orig := [])).1 (σ n) Nat.succ).2.2.1 j] at hy'; exact hσ n y' hy') y hy
  · intro _ _ ihf iha σ j R hσ y hy; simp only [substLinTag, capIds, List.mem_append] at hy ⊢
    exact hy.elim (fun h => (ihf σ j R hσ y h).imp Or.inl id) (fun h => (iha σ j R hσ y h).imp Or.inr id)
  · intro _ _ ih σ j R hσ y hy
    refine ih (shiftImpTagSubst σ) (j + 1) R (fun x y' hy' => ?_) y hy
    obtain ⟨i, hi, hyi⟩ := mem_capIds_renImpTag.1 (σ x) Nat.succ (j + 1) y' hy'
    have hij : i = j := by omega
    subst hij; exact hσ x y' hyi
  · intro _ _ _ _ ih σ j R hσ y hy; simp only [substLinTag, capIds, List.mem_append] at hy ⊢
    exact hy.elim (Or.inl ∘ Or.inl) (fun h => (ih σ j R hσ y h).imp Or.inr id)
  · intro _ _ _ _ ihas; exact ihas
  · intro _ ih σ j R hσ y hy
    refine ih (shiftTyTagSubst σ) j R (fun x y' hy' => ?_) y hy
    dsimp [shiftTyTagSubst] at hy'
    rw [((tyRenameTag_invs (orig := [])).1 (σ x) Nat.succ).2.2.1 j] at hy'; exact hσ x y' hy'
  · intro _ _ ih; exact ih
  · intro _ _ _ _ y hy; exact Or.inl hy
  · intro _ _ _ ihas σ j R hσ y hy; simp only [substLinTagArgs, capIdsArgs, List.mem_append] at hy ⊢
    exact hy.elim (Or.inl ∘ Or.inl) (fun h => (ihas σ j R hσ y h).imp Or.inr id)
  · intro _ _ ihu ihas σ j R hσ y hy; simp only [substLinTagArgs, capIdsArgs, List.mem_append] at hy ⊢
    exact hy.elim (fun h => (ihu σ j R hσ y h).imp Or.inl id) (fun h => (ihas σ j R hσ y h).imp Or.inr id)

/-- Membership tracking for `allTagIds`, `allParaBIds`, and `ownBoundIds` under `substLinTag σ`. -/
theorem substLinTag_mem_ids :
    (∀ (tt : TagTerm) (σ : Nat → TagTerm) (Rt Rp Ro : List Nat),
      (∀ x y, y ∈ allTagIds (σ x) → y ∈ Rt) → (∀ x y, y ∈ allParaBIds (σ x) → y ∈ Rp) →
      (∀ x y, y ∈ ownBoundIds (σ x) → y ∈ Ro) →
      (∀ y, y ∈ allTagIds (substLinTag σ tt) → y ∈ allTagIds tt ∨ y ∈ Rt) ∧
      (∀ y, y ∈ allParaBIds (substLinTag σ tt) → y ∈ allParaBIds tt ∨ y ∈ Rp) ∧
      (∀ y, y ∈ ownBoundIds (substLinTag σ tt) → y ∈ ownBoundIds tt ∨ y ∈ Ro)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (σ : Nat → TagTerm) (Rt Rp Ro : List Nat),
      (∀ x y, y ∈ allTagIds (σ x) → y ∈ Rt) → (∀ x y, y ∈ allParaBIds (σ x) → y ∈ Rp) →
      (∀ x y, y ∈ ownBoundIds (σ x) → y ∈ Ro) →
      (∀ y, y ∈ allTagIdsArgs (substLinTagArgs σ as) → y ∈ allTagIdsArgs as ∨ y ∈ Rt) ∧
      (∀ y, y ∈ allParaBIdsArgs (substLinTagArgs σ as) → y ∈ allParaBIdsArgs as ∨ y ∈ Rp) ∧
      (∀ y, y ∈ ownBoundIdsArgs (substLinTagArgs σ as) → y ∈ ownBoundIdsArgs as ∨ y ∈ Ro)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ Rt Rp Ro ht hp ho; exact ⟨fun _ h => Or.inr (ht i _ h), fun _ h => Or.inr (hp i _ h),
      fun _ h => Or.inr (ho i _ h)⟩
  · intro _ _ ih σ Rt Rp Ro ht hp ho
    refine ih (liftLinTagSubst σ) Rt Rp Ro
      (fun x y hy => by
        cases x with
        | zero => simp [liftLinTagSubst, allTagIds] at hy
        | succ n =>
          dsimp only [liftLinTagSubst] at hy
          rw [((renLinTag_invs (orig := [])).1 (σ n) Nat.succ).1] at hy; exact ht n y hy)
      (fun x y hy => by
        cases x with
        | zero => simp [liftLinTagSubst, allParaBIds] at hy
        | succ n =>
          dsimp only [liftLinTagSubst] at hy
          rw [((renLinTag_invs (orig := [])).1 (σ n) Nat.succ).2.1] at hy; exact hp n y hy)
      (fun x y hy => by
        cases x with
        | zero => simp [liftLinTagSubst, ownBoundIds] at hy
        | succ n =>
          dsimp only [liftLinTagSubst] at hy
          rw [((renLinTag_invs (orig := [])).1 (σ n) Nat.succ).2.2.2.1] at hy; exact ho n y hy)
  · intro _ _ ihf iha σ Rt Rp Ro ht hp ho
    have hf := ihf σ Rt Rp Ro ht hp ho; have ha := iha σ Rt Rp Ro ht hp ho
    simp only [substLinTag, allTagIds, allParaBIds, ownBoundIds, List.mem_append]
    exact ⟨fun y h => h.elim (fun h => (hf.1 y h).imp Or.inl id) (fun h => (ha.1 y h).imp Or.inr id),
      fun y h => h.elim (fun h => (hf.2.1 y h).imp Or.inl id) (fun h => (ha.2.1 y h).imp Or.inr id),
      fun y h => h.elim (fun h => (hf.2.2 y h).imp Or.inl id) (fun h => (ha.2.2 y h).imp Or.inr id)⟩
  · intro _ b ih σ Rt Rp Ro ht hp ho
    have hb := ih (shiftImpTagSubst σ) Rt Rp Ro
      (fun x y hy => by
        dsimp only [shiftImpTagSubst] at hy
        rw [((renImpTag_invs (orig := [])).1 (σ x) Nat.succ).1] at hy; exact ht x y hy)
      (fun x y hy => by
        dsimp only [shiftImpTagSubst] at hy
        rw [((renImpTag_invs (orig := [])).1 (σ x) Nat.succ).2.1] at hy; exact hp x y hy)
      (fun x y hy => ho x y (((renImpTag_invs (orig := [])).1 (σ x) Nat.succ).2.2.1 y hy))
    refine ⟨hb.1, hb.2.1, fun y hy => ?_⟩
    simp only [substLinTag, ownBoundIds, List.mem_append] at hy ⊢
    rcases hy with hcap | hob
    · rcases substLinTag_mem_cap.1 b (shiftImpTagSubst σ) 0 []
        (fun x y' hy' => by simp [shiftImpTagSubst, capIds_renImpTag_succ_zero] at hy') y hcap with h1 | h2
      · exact Or.inl (Or.inl h1)
      · simp at h2
    · exact (hb.2.2 y hob).imp Or.inr id
  · intro _ _ _ _ ih σ Rt Rp Ro ht hp ho; have hf := ih σ Rt Rp Ro ht hp ho
    simp only [substLinTag, allTagIds, List.mem_append]
    exact ⟨fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (hf.1 y h).imp Or.inr id), hf.2.1, hf.2.2⟩
  · intro _ _ _ _ ihas σ Rt Rp Ro ht hp ho; have ha := ihas σ Rt Rp Ro ht hp ho
    simp only [substLinTag, allTagIds, allParaBIds, List.mem_append]
    exact ⟨fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (ha.1 y h).imp Or.inr id),
      fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (ha.2.1 y h).imp Or.inr id), ha.2.2⟩
  · intro _ ih σ Rt Rp Ro ht hp ho
    exact ih (shiftTyTagSubst σ) Rt Rp Ro
      (fun x y hy => by
        dsimp [shiftTyTagSubst] at hy
        rw [((tyRenameTag_invs (orig := [])).1 (σ x) Nat.succ).1] at hy; exact ht x y hy)
      (fun x y hy => by
        dsimp [shiftTyTagSubst] at hy
        rw [((tyRenameTag_invs (orig := [])).1 (σ x) Nat.succ).2.1] at hy; exact hp x y hy)
      (fun x y hy => by
        dsimp [shiftTyTagSubst] at hy
        rw [((tyRenameTag_invs (orig := [])).1 (σ x) Nat.succ).2.2.2.1] at hy; exact ho x y hy)
  · intro _ _ ih; exact ih
  · intro _ _ _ _ _ _ _; exact ⟨fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl⟩
  · intro _ _ _ ihas σ Rt Rp Ro ht hp ho; have ha := ihas σ Rt Rp Ro ht hp ho
    simp only [substLinTagArgs, allTagIdsArgs, List.mem_append]
    exact ⟨fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (ha.1 y h).imp Or.inr id), ha.2.1, ha.2.2⟩
  · intro _ _ ihu ihas σ Rt Rp Ro ht hp ho
    have hu := ihu σ Rt Rp Ro ht hp ho; have ha := ihas σ Rt Rp Ro ht hp ho
    simp only [substLinTagArgs, allTagIdsArgs, allParaBIdsArgs, ownBoundIdsArgs, List.mem_append]
    exact ⟨fun y h => h.elim (fun h => (hu.1 y h).imp Or.inl id) (fun h => (ha.1 y h).imp Or.inr id),
      fun y h => h.elim (fun h => (hu.2.1 y h).imp Or.inl id) (fun h => (ha.2.1 y h).imp Or.inr id),
      fun y h => h.elim (fun h => (hu.2.2 y h).imp Or.inl id) (fun h => (ha.2.2 y h).imp Or.inr id)⟩

/-- Helper lemma extracting ID bounds for `singleLinTagSubst k u`. -/
private theorem singleLinTagSubst_ids (k : Nat) (u : TagTerm) :
    (∀ x y, y ∈ allTagIds (singleLinTagSubst k u x) → y ∈ allTagIds u) ∧
    (∀ x y, y ∈ allParaBIds (singleLinTagSubst k u x) → y ∈ allParaBIds u) ∧
    (∀ x y, y ∈ ownBoundIds (singleLinTagSubst k u x) → y ∈ ownBoundIds u) ∧
    (∀ j x y, y ∈ capIds j (singleLinTagSubst k u x) → y ∈ capIds j u) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x y h => ?_, fun j x y h => ?_⟩ <;>
    (dsimp [singleLinTagSubst] at h; split at h; · simp [allTagIds, allParaBIds, ownBoundIds, capIds] at h
     · split at h; exact h; simp [allTagIds, allParaBIds, ownBoundIds, capIds] at h)

/-- Transfer three-way list disjointness from bounding supersets to substituted ID lists. -/
private theorem subst_pair_disj
    {Xt Xp Xo Yt Yp Yo Rt₁ Rp₁ Ro₁ Rt₂ Rp₂ Ro₂ : List Nat}
    (hx1 : ∀ z, z ∈ Xt → z ∈ Rt₁) (hx2 : ∀ z, z ∈ Xp → z ∈ Rp₁) (hx3 : ∀ z, z ∈ Xo → z ∈ Ro₁)
    (hy1 : ∀ z, z ∈ Yt → z ∈ Rt₂) (hy2 : ∀ z, z ∈ Yp → z ∈ Rp₂) (hy3 : ∀ z, z ∈ Yo → z ∈ Ro₂)
    (h1 : ListDisj Rt₁ Ro₂) (h2 : ListDisj Rt₂ Ro₁) (h3 : ListDisj Rp₁ Rp₂) :
    ListDisj Xt Yo ∧ ListDisj Yt Xo ∧ ListDisj Xp Yp :=
  ⟨fun z hz1 hz2 => h1 z (hx1 z hz1) (hy3 z hz2),
   fun z hz1 hz2 => h2 z (hy1 z hz1) (hx3 z hz2),
   fun z hz1 hz2 => h3 z (hx2 z hz1) (hy2 z hz2)⟩

/-- Single `k`-substitution adds at most `u`'s IDs across `TagTerm` and argument spines. -/
private theorem mem_ids_single (k : Nat) (u : TagTerm) :
    (∀ tt y, y ∈ allTagIds (substLinTag (singleLinTagSubst k u) tt) → y ∈ allTagIds tt ++ allTagIds u) ∧
    (∀ tt y, y ∈ allParaBIds (substLinTag (singleLinTagSubst k u) tt) → y ∈ allParaBIds tt ++ allParaBIds u) ∧
    (∀ tt y, y ∈ ownBoundIds (substLinTag (singleLinTagSubst k u) tt) → y ∈ ownBoundIds tt ++ ownBoundIds u) ∧
    (∀ as y, y ∈ allTagIdsArgs (substLinTagArgs (singleLinTagSubst k u) as) → y ∈ allTagIdsArgs as ++ allTagIds u) ∧
    (∀ as y, y ∈ allParaBIdsArgs (substLinTagArgs (singleLinTagSubst k u) as) →
      y ∈ allParaBIdsArgs as ++ allParaBIds u) ∧
    (∀ as y, y ∈ ownBoundIdsArgs (substLinTagArgs (singleLinTagSubst k u) as) →
      y ∈ ownBoundIdsArgs as ++ ownBoundIds u) := by
  have hs := singleLinTagSubst_ids k u
  exact ⟨fun tt y h => List.mem_append.mpr ((substLinTag_mem_ids.1 tt _ _ _ _ hs.1 hs.2.1 hs.2.2.1).1 y h),
    fun tt y h => List.mem_append.mpr ((substLinTag_mem_ids.1 tt _ _ _ _ hs.1 hs.2.1 hs.2.2.1).2.1 y h),
    fun tt y h => List.mem_append.mpr ((substLinTag_mem_ids.1 tt _ _ _ _ hs.1 hs.2.1 hs.2.2.1).2.2 y h),
    fun as y h => List.mem_append.mpr ((substLinTag_mem_ids.2 as _ _ _ _ hs.1 hs.2.1 hs.2.2.1).1 y h),
    fun as y h => List.mem_append.mpr ((substLinTag_mem_ids.2 as _ _ _ _ hs.1 hs.2.1 hs.2.2.1).2.1 y h),
    fun as y h => List.mem_append.mpr ((substLinTag_mem_ids.2 as _ _ _ _ hs.1 hs.2.1 hs.2.2.1).2.2 y h)⟩

/-- Substitution by `.var 0` introduces no new origin IDs. -/
private theorem mem_ids_zero (k : Nat) :
    (∀ tt y, y ∈ allTagIds (substLinTag (singleLinTagSubst k (.var 0)) tt) → y ∈ allTagIds tt) ∧
    (∀ tt y, y ∈ allParaBIds (substLinTag (singleLinTagSubst k (.var 0)) tt) → y ∈ allParaBIds tt) ∧
    (∀ tt y, y ∈ ownBoundIds (substLinTag (singleLinTagSubst k (.var 0)) tt) → y ∈ ownBoundIds tt) ∧
    (∀ as y, y ∈ allTagIdsArgs (substLinTagArgs (singleLinTagSubst k (.var 0)) as) → y ∈ allTagIdsArgs as) ∧
    (∀ as y, y ∈ allParaBIdsArgs (substLinTagArgs (singleLinTagSubst k (.var 0)) as) → y ∈ allParaBIdsArgs as) ∧
    (∀ as y, y ∈ ownBoundIdsArgs (substLinTagArgs (singleLinTagSubst k (.var 0)) as) → y ∈ ownBoundIdsArgs as) := by
  have h := mem_ids_single k (.var 0)
  simp only [allTagIds, allParaBIds, ownBoundIds, List.append_nil] at h
  exact h

/-- Empty ID sets for `.var 0` satisfy every disjointness predicate trivially. -/
private theorem disj_var0_r {Rt : List Nat} : ListDisj Rt (ownBoundIds (.var 0)) :=
  fun _ _ h => by simp [ownBoundIds] at h

/-- Empty `allTagIds` for `.var 0` is disjoint from any ID list. -/
private theorem disj_var0_l {Ro : List Nat} : ListDisj (allTagIds (.var 0)) Ro :=
  fun _ h => by simp [allTagIds] at h

/-- Empty `allParaBIds` for `.var 0` is disjoint from any ID list. -/
private theorem disj_var0_p {Rp : List Nat} : ListDisj Rp (allParaBIds (.var 0)) :=
  fun _ _ h => by simp [allParaBIds] at h

/-- Single affine linear substitution on `TagTerm` preserves `TagSizeInv`, `TagFresh`, and bounds
`paraSlotCount`. -/
theorem substLinTag_single {orig : List DLALTerm} :
    (∀ (tt : TagTerm) (k : Nat) (u : TagTerm),
      TagSizeInv orig tt → TagFresh tt → TagSizeInv orig u → TagFresh u →
      occLin k (tagErase tt) ≤ 1 → ListDisj (allTagIds tt) (ownBoundIds u) →
      ListDisj (allTagIds u) (ownBoundIds tt) → ListDisj (allParaBIds tt) (allParaBIds u) →
      let tt' := substLinTag (singleLinTagSubst k u) tt
      TagSizeInv orig tt' ∧ TagFresh tt' ∧ paraSlotCount tt' ≤ paraSlotCount tt + paraSlotCount u) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (k : Nat) (u : TagTerm),
      TagSizeInvArgs orig as → TagFreshArgs as → TagSizeInv orig u → TagFresh u →
      occLinArgs k (tagEraseArgs as) ≤ 1 → ListDisj (allTagIdsArgs as) (ownBoundIds u) →
      ListDisj (allTagIds u) (ownBoundIdsArgs as) → ListDisj (allParaBIdsArgs as) (allParaBIds u) →
      let as' := substLinTagArgs (singleLinTagSubst k u) as
      TagSizeInvArgs orig as' ∧ TagFreshArgs as' ∧
      paraSlotCount.paraSlotCountArgs as' ≤ paraSlotCount.paraSlotCountArgs as + paraSlotCount u) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k u _ _ hsu hfu _ _ _ _; dsimp [substLinTag, singleLinTagSubst]
    split
    · exact ⟨trivial, trivial, Nat.zero_le _⟩
    · split
      · exact ⟨hsu, hfu, by simp [paraSlotCount]⟩
      · exact ⟨trivial, trivial, Nat.zero_le _⟩
  · intro A b ih k u hs hf hsu hfu hocc d1 d2 d3
    have hr := (renLinTag_invs (orig := orig)).1 u Nat.succ
    have h := ih (k + 1) (renLinTag Nat.succ u) hs hf (hr.2.2.2.2.2.1 hsu) (hr.2.2.2.2.2.2 hfu)
      hocc (by rw [hr.2.2.2.1]; exact d1) (by rw [hr.1]; exact d2) (by rw [hr.2.1]; exact d3)
    simp only [substLinTag, liftLinTagSubst_single, TagSizeInv, TagFresh, paraSlotCount]
    exact ⟨h.1, h.2.1, by simp only [hr.2.2.2.2.1] at h; exact h.2.2⟩
  · intro f a ihf iha k u hs hf hsu hfu hocc d1 d2 d3
    simp only [tagErase, occLin] at hocc
    simp only [allTagIds, ownBoundIds, allParaBIds, listDisj_append_left, listDisj_append_right] at d1 d2 d3
    have hs1 := mem_ids_single k u; have hz := mem_ids_zero k
    rcases Nat.eq_zero_or_pos (occLin k (tagErase f)) with hf0 | hfpos
    · have heq := substLinTag_occ_zero_eq.1 f k u (.var 0) hf0
      have hf' := ihf k (.var 0) hs.1 hf.1 trivial trivial (by omega) disj_var0_r disj_var0_l disj_var0_p
      have ha' := iha k u hs.2 hf.2.1 hsu hfu (by omega) d1.2 d2.2 d3.2
      have hd := subst_pair_disj (hz.1 f) (hz.2.1 f) (hz.2.2.1 f) (hs1.1 a) (hs1.2.1 a) (hs1.2.2.1 a)
        (listDisj_append_right.mpr ⟨hf.2.2.1, d1.1⟩) (listDisj_append_left.mpr ⟨hf.2.2.2.1, d2.1⟩)
        (listDisj_append_right.mpr ⟨hf.2.2.2.2, d3.1⟩)
      dsimp only [substLinTag, TagSizeInv, TagFresh, paraSlotCount] at hf' ha' ⊢
      rw [heq]; exact ⟨⟨hf'.1, ha'.1⟩, ⟨hf'.2.1, ha'.2.1, hd.1, hd.2.1, hd.2.2⟩, by change _ ≤ _; omega⟩
    · have ha0 : occLin k (tagErase a) = 0 := by omega
      have heq := substLinTag_occ_zero_eq.1 a k u (.var 0) ha0
      have hf' := ihf k u hs.1 hf.1 hsu hfu (by omega) d1.1 d2.1 d3.1
      have ha' := iha k (.var 0) hs.2 hf.2.1 trivial trivial (by omega) disj_var0_r disj_var0_l disj_var0_p
      have hd := subst_pair_disj (hs1.1 f) (hs1.2.1 f) (hs1.2.2.1 f) (hz.1 a) (hz.2.1 a) (hz.2.2.1 a)
        (listDisj_append_left.mpr ⟨hf.2.2.1, d2.2⟩) (listDisj_append_right.mpr ⟨hf.2.2.2.1, d1.2⟩)
        (listDisj_append_left.mpr ⟨hf.2.2.2.2, listDisj_symm d3.2⟩)
      dsimp only [substLinTag, TagSizeInv, TagFresh, paraSlotCount] at hf' ha' ⊢
      rw [heq]; exact ⟨⟨hf'.1, ha'.1⟩, ⟨hf'.2.1, ha'.2.1, hd.1, hd.2.1, hd.2.2⟩, by change _ ≤ _; omega⟩
  · intro A b ih k u hs hf hsu hfu hocc d1 d2 d3
    have hr := (renImpTag_invs (orig := orig)).1 u Nat.succ
    simp only [ownBoundIds, listDisj_append_right] at d2
    have h := ih k (renImpTag Nat.succ u) hs hf (hr.2.2.2.2.1 hsu) (hr.2.2.2.2.2 hfu) hocc
      (fun x hx hy => d1 x hx (hr.2.2.1 _ hy)) (by rw [hr.1]; exact d2.2) (by rw [hr.2.1]; exact d3)
    simp only [substLinTag, shiftImpTagSubst_single, TagSizeInv, TagFresh, paraSlotCount]
    exact ⟨h.1, h.2.1, by simp only [hr.2.2.2.1] at h; exact h.2.2⟩
  · intro f impSrc a ids ih k u hs hf hsu hfu hocc d1 d2 d3
    simp only [allTagIds, listDisj_append_left] at d1
    have hf' := ih k u hs.1 hf.1 hsu hfu hocc d1.2 d2 d3
    have hfm := (mem_ids_single k u).2.2.1 f
    exact ⟨⟨hf'.1, hs.2⟩, ⟨hf'.2.1, fun y hy1 hy2 =>
      (List.mem_append.mp (hfm y hy2)).elim (hf.2 y hy1) (d1.1 y hy1)⟩, hf'.2.2⟩
  · intro args b bIds dead ihas k u hs hf hsu hfu hocc d1 d2 d3
    simp only [allTagIds, allParaBIds, listDisj_append_left] at d1 d3
    have ha' := ihas k u hs.1 hf.1 hsu hfu hocc d1.2 d2 d3.2
    have ham := (mem_ids_single k u).2.2.2.2.1 args
    refine ⟨⟨ha'.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, by simp [slotOrigSum_substLinTagArgs, hs.2.2.2.2]⟩,
      ⟨ha'.2.1, fun y hy1 hy2 => (List.mem_append.mp (ham y hy2)).elim (hf.2 y hy1) (d3.1 y hy1)⟩, ?_⟩
    simp only [substLinTag, paraSlotCount] at ha' ⊢; omega
  · intro b ih k u hs hf hsu hfu hocc d1 d2 d3
    have hr := (tyRenameTag_invs (orig := orig)).1 u Nat.succ
    have h := ih k (tyRenameTag Nat.succ u) hs hf (hr.2.2.2.2.2.1 hsu) (hr.2.2.2.2.2.2 hfu)
      hocc (by rw [hr.2.2.2.1]; exact d1) (by rw [hr.1]; exact d2) (by rw [hr.2.1]; exact d3)
    simp only [substLinTag, shiftTyTagSubst_single, TagSizeInv, TagFresh, paraSlotCount]
    exact ⟨h.1, h.2.1, by simp only [hr.2.2.2.2.1] at h; exact h.2.2⟩
  · intro _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial, Nat.zero_le _⟩
  · intro j sIds as ihas k u hs hf hsu hfu hocc d1 d2 d3
    simp only [allTagIdsArgs, listDisj_append_left] at d1
    have ha' := ihas k u hs.2.2 hf hsu hfu hocc d1.2 d2 d3
    refine ⟨⟨hs.1, hs.2.1, ha'.1⟩, ha'.2.1, ?_⟩
    simp only [substLinTagArgs, paraSlotCount.paraSlotCountArgs] at ha' ⊢; omega
  · intro u' as ihu ihas k u hs hf hsu hfu hocc d1 d2 d3
    simp only [tagEraseArgs, occLinArgs] at hocc
    simp only [allTagIdsArgs, ownBoundIdsArgs, allParaBIdsArgs, listDisj_append_left, listDisj_append_right] at d1 d2 d3
    have hs1 := mem_ids_single k u; have hz := mem_ids_zero k; have hps0 : paraSlotCount (.var 0) = 0 := rfl
    rcases Nat.eq_zero_or_pos (occLin k (tagErase u')) with hu0 | hupos
    · have heq := substLinTag_occ_zero_eq.1 u' k u (.var 0) hu0
      have hu' := ihu k (.var 0) hs.1 hf.1 trivial trivial (by omega) disj_var0_r disj_var0_l disj_var0_p
      have ha' := ihas k u hs.2 hf.2.1 hsu hfu (by omega) d1.2 d2.2 d3.2
      have hd := subst_pair_disj (hz.1 u') (hz.2.1 u') (hz.2.2.1 u')
        (hs1.2.2.2.1 as) (hs1.2.2.2.2.1 as) (hs1.2.2.2.2.2 as)
        (listDisj_append_right.mpr ⟨hf.2.2.1, d1.1⟩) (listDisj_append_left.mpr ⟨hf.2.2.2.1, d2.1⟩)
        (listDisj_append_right.mpr ⟨hf.2.2.2.2, d3.1⟩)
      dsimp only [substLinTagArgs, TagSizeInvArgs, TagFreshArgs, paraSlotCount.paraSlotCountArgs] at hu' ha' ⊢
      rw [heq]; exact ⟨⟨hu'.1, ha'.1⟩, ⟨hu'.2.1, ha'.2.1, hd.1, hd.2.1, hd.2.2⟩, by omega⟩
    · have ha0 : occLinArgs k (tagEraseArgs as) = 0 := by omega
      have heq := substLinTag_occ_zero_eq.2 as k u (.var 0) ha0
      have hu' := ihu k u hs.1 hf.1 hsu hfu (by omega) d1.1 d2.1 d3.1
      have ha' := ihas k (.var 0) hs.2 hf.2.1 trivial trivial (by omega) disj_var0_r disj_var0_l disj_var0_p
      have hd := subst_pair_disj (hs1.1 u') (hs1.2.1 u') (hs1.2.2.1 u')
        (hz.2.2.2.1 as) (hz.2.2.2.2.1 as) (hz.2.2.2.2.2 as)
        (listDisj_append_left.mpr ⟨hf.2.2.1, d2.2⟩) (listDisj_append_right.mpr ⟨hf.2.2.2.1, d1.2⟩)
        (listDisj_append_left.mpr ⟨hf.2.2.2.2, listDisj_symm d3.2⟩)
      dsimp only [substLinTagArgs, TagSizeInvArgs, TagFreshArgs, paraSlotCount.paraSlotCountArgs] at hu' ha' ⊢
      rw [heq]; exact ⟨⟨hu'.1, ha'.1⟩, ⟨hu'.2.1, ha'.2.1, hd.1, hd.2.1, hd.2.2⟩, by omega⟩

/-- Prepending index `0` shifts `sumFin` by `c`. -/
private theorem sumFin_cons (n c : Nat) (f : Nat → Nat) :
    sumFin (n + 1) (fun | 0 => c | i + 1 => f i) = c + sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, sumFin]; dsimp only; omega

/-- Left-embed a `capIds` image disjunction into a list append. -/
private theorem capCase_l {m k : Nat} {src : Option Nat} {a1 b1 a2 b2 ak bk ids : List Nat} {y : Nat}
    (h : (m < k ∧ y ∈ a1) ∨ (k ≤ m ∧ y ∈ a2) ∨ (src = some m ∧ (y ∈ ak ∨ y ∈ ids))) :
    (m < k ∧ (y ∈ a1 ∨ y ∈ b1)) ∨ (k ≤ m ∧ (y ∈ a2 ∨ y ∈ b2)) ∨
    (src = some m ∧ ((y ∈ ak ∨ y ∈ bk) ∨ y ∈ ids)) := by
  rcases h with ⟨hm, ha⟩ | ⟨hm, ha⟩ | ⟨hs, ha | hi⟩
  · exact Or.inl ⟨hm, Or.inl ha⟩
  · exact Or.inr (Or.inl ⟨hm, Or.inl ha⟩)
  · exact Or.inr (Or.inr ⟨hs, Or.inl (Or.inl ha)⟩)
  · exact Or.inr (Or.inr ⟨hs, Or.inr hi⟩)

/-- Right-embed a `capIds` image disjunction into a list append. -/
private theorem capCase_r {m k : Nat} {src : Option Nat} {a1 b1 a2 b2 ak bk ids : List Nat} {y : Nat}
    (h : (m < k ∧ y ∈ b1) ∨ (k ≤ m ∧ y ∈ b2) ∨ (src = some m ∧ (y ∈ bk ∨ y ∈ ids))) :
    (m < k ∧ (y ∈ a1 ∨ y ∈ b1)) ∨ (k ≤ m ∧ (y ∈ a2 ∨ y ∈ b2)) ∨
    (src = some m ∧ ((y ∈ ak ∨ y ∈ bk) ∨ y ∈ ids)) := by
  rcases h with ⟨hm, ha⟩ | ⟨hm, ha⟩ | ⟨hs, ha | hi⟩
  · exact Or.inl ⟨hm, Or.inr ha⟩
  · exact Or.inr (Or.inl ⟨hm, Or.inr ha⟩)
  · exact Or.inr (Or.inr ⟨hs, Or.inl (Or.inr ha)⟩)
  · exact Or.inr (Or.inr ⟨hs, Or.inr hi⟩)

/-- Tracking all origin ID sets and slot counts across `substImpTag`. -/
theorem substImpTag_ids :
    (∀ (tt : TagTerm) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) (idsArg : List Nat),
      let tt' := substImpTag k impSrc arg idsArg tt
      allParaBIds tt' = allParaBIds tt ∧ paraSlotCount tt' = paraSlotCount tt ∧
      (∀ y, y ∈ allTagIds tt' → y ∈ allTagIds tt ∨ y ∈ idsArg) ∧
      (∀ m y, y ∈ capIds m tt' → (m < k ∧ y ∈ capIds m tt) ∨ (k ≤ m ∧ y ∈ capIds (m + 1) tt) ∨
        (impSrc = some m ∧ (y ∈ capIds k tt ∨ y ∈ idsArg))) ∧
      (∀ y, y ∈ ownBoundIds tt' → y ∈ ownBoundIds tt)) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (k : Nat) (impSrc : Option Nat)
        (arg : DLALTerm) (idsArg : List Nat),
      let tp := substImpTagPara k impSrc arg idsArg as
      allParaBIdsArgs tp.1 = allParaBIdsArgs as ∧
      paraSlotCount.paraSlotCountArgs tp.1 + tp.2.2.length = paraSlotCount.paraSlotCountArgs as ∧
      (∀ y, y ∈ allTagIdsArgs tp.1 → y ∈ allTagIdsArgs as ∨ y ∈ idsArg) ∧
      (∀ y, y ∈ tp.2.2.flatten → y ∈ allTagIdsArgs as ∨ y ∈ idsArg) ∧
      (∀ m y, y ∈ capIdsArgs m tp.1 →
        (m < k ∧ y ∈ capIdsArgs m as) ∨ (k ≤ m ∧ y ∈ capIdsArgs (m + 1) as) ∨
        (impSrc = some m ∧ (y ∈ capIdsArgs k as ∨ y ∈ idsArg))) ∧
      (∀ y, y ∈ ownBoundIdsArgs tp.1 → y ∈ ownBoundIdsArgs as)) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; exact ⟨rfl, rfl, fun _ h => Or.inl h,
      fun _ _ h => by simp [substImpTag, capIds] at h, fun _ h => h⟩
  · intro _ _ ih k impSrc arg idsArg; exact ih k impSrc arg idsArg
  · intro _ _ ihf iha k impSrc arg idsArg
    have hf := ihf k impSrc arg idsArg; have ha := iha k impSrc arg idsArg
    simp only [substImpTag, allParaBIds, paraSlotCount, allTagIds, capIds, ownBoundIds, List.mem_append]
    exact ⟨by rw [hf.1, ha.1], by omega,
      fun y h => h.elim (fun h => (hf.2.2.1 y h).imp Or.inl id) (fun h => (ha.2.2.1 y h).imp Or.inr id),
      fun m y h => h.elim (fun h => capCase_l (hf.2.2.2.1 m y h)) (fun h => capCase_r (ha.2.2.2.1 m y h)),
      fun y h => h.elim (Or.inl ∘ hf.2.2.2.2 y) (Or.inr ∘ ha.2.2.2.2 y)⟩
  · intro _ b ih k impSrc arg idsArg; have h := ih (k + 1) (impSrc.map Nat.succ) arg idsArg
    refine ⟨h.1, h.2.1, h.2.2.1, fun m y hy => ?_, fun y hy => ?_⟩
    · rcases h.2.2.2.1 (m + 1) y hy with hlt | hge | heq
      · exact Or.inl ⟨by omega, hlt.2⟩
      · exact Or.inr (Or.inl ⟨by omega, hge.2⟩)
      · cases impSrc with | none => simp at heq | some _ =>
          simp only [Option.map_some, Option.some.injEq] at heq; exact Or.inr (Or.inr ⟨congrArg some (by omega), heq.2⟩)
    · simp only [substImpTag, ownBoundIds, List.mem_append] at hy ⊢
      rcases hy with hcap | hob
      · rcases h.2.2.2.1 0 y hcap with hlt | hge | heq
        · exact Or.inl hlt.2
        · omega
        · cases impSrc <;> simp at heq
      · exact Or.inr (h.2.2.2.2 y hob)
  · intro _ src _ ids ih k impSrc arg idsArg; have hf := ih k impSrc arg idsArg
    cases src with
    | none => simp only [substImpTag, allParaBIds, paraSlotCount, allTagIds, capIds, ownBoundIds, List.mem_append]
              exact ⟨hf.1, hf.2.1, fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (hf.2.2.1 y h).imp Or.inr id),
                fun m y h => h.elim (fun h => nomatch h) (fun h => capCase_r (hf.2.2.2.1 m y h)), hf.2.2.2.2⟩
    | some j =>
      by_cases hjk : j = k
      · subst hjk; simp only [substImpTag, beq_self_eq_true, ↓reduceIte, allParaBIds, paraSlotCount,
          allTagIds, capIds, ownBoundIds, List.mem_append]
        refine ⟨hf.1, hf.2.1, fun y h => h.elim (fun h => h.imp Or.inl id) (fun h => (hf.2.2.1 y h).imp Or.inr id),
          fun m y h => h.elim (fun hs => ?_) (fun h => capCase_r (hf.2.2.2.1 m y h)), hf.2.2.2.2⟩
        cases impSrc with
        | none => simp at hs
        | some d =>
          by_cases hdm : d = m
          · subst hdm; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hs
            exact Or.inr (Or.inr ⟨rfl, hs.imp Or.inl id⟩)
          · simp [beq_false_of_ne hdm] at hs
      · have hne : (j == k) = false := beq_false_of_ne hjk
        simp only [substImpTag, hne, Bool.false_eq_true, ↓reduceIte, allParaBIds, paraSlotCount,
          allTagIds, capIds, ownBoundIds, List.mem_append]
        refine ⟨hf.1, hf.2.1, fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (hf.2.2.1 y h).imp Or.inr id),
          fun m y h => h.elim (fun hs => ?_) (fun h => capCase_r (hf.2.2.2.1 m y h)), hf.2.2.2.2⟩
        by_cases hlt : j < k
        · simp only [hlt, ↓reduceIte] at hs; by_cases hjm : j = m
          · subst hjm; simp only [beq_self_eq_true, ↓reduceIte] at hs ⊢; exact Or.inl ⟨hlt, Or.inl hs⟩
          · simp [beq_false_of_ne hjm] at hs
        · simp only [hlt, ↓reduceIte] at hs; by_cases hjm : j - 1 = m
          · have hjm' : j = m + 1 := by omega
            simp only [hjm, beq_self_eq_true, ↓reduceIte] at hs
            exact Or.inr (Or.inl ⟨by omega, Or.inl (by simp [hjm', hs])⟩)
          · simp [beq_false_of_ne hjm] at hs
  · intro args b bIds dead ihas k impSrc arg idsArg; have ha := ihas k impSrc arg idsArg
    simp only [substImpTag, allParaBIds, paraSlotCount, allTagIds, capIds, ownBoundIds,
      List.flatten_append, List.length_append, List.mem_append]
    refine ⟨congrArg (bIds ++ ·) ha.1, by omega, fun y h => ?_, ha.2.2.2.2.1, ha.2.2.2.2.2⟩
    rcases h with (hb | (hd | hfd)) | hat
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact Or.inl (Or.inl (Or.inr hd))
    · exact (ha.2.2.2.1 y hfd).imp Or.inr id
    · exact (ha.2.2.1 y hat).imp Or.inr id
  · intro _ ih k impSrc arg idsArg; exact ih k impSrc (tyShiftTerm arg) idsArg
  · intro _ _ ih k impSrc arg idsArg; exact ih k impSrc arg idsArg
  · intro _ _ _ _; exact ⟨rfl, rfl, fun _ h => by simp [substImpTagPara, allTagIdsArgs] at h,
      fun _ h => by simp [substImpTagPara] at h, fun _ _ h => by simp [substImpTagPara, capIdsArgs] at h, fun _ h => h⟩
  · intro j sIds as ihas k impSrc arg idsArg; have ha := ihas k impSrc arg idsArg
    by_cases hjk : j = k
    · subst hjk
      cases impSrc with
      | none =>
        simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte, allParaBIdsArgs,
          paraSlotCount.paraSlotCountArgs, allTagIdsArgs, capIdsArgs, ownBoundIdsArgs, List.length_cons,
          List.flatten_cons, List.mem_append]
        exact ⟨ha.1, by omega, fun y h => (ha.2.2.1 y h).imp Or.inr id,
          fun y h => h.elim (fun hs => hs.imp Or.inl id) (fun hfl => (ha.2.2.2.1 y hfl).imp Or.inr id),
          fun m y h => capCase_r (ha.2.2.2.2.1 m y h), ha.2.2.2.2.2⟩
      | some dst =>
        simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte, allParaBIdsArgs,
          paraSlotCount.paraSlotCountArgs, allTagIdsArgs, capIdsArgs, ownBoundIdsArgs, List.mem_append]
        refine ⟨ha.1, by omega, fun y h => h.elim (fun hs => hs.imp Or.inl id) (fun h => (ha.2.2.1 y h).imp Or.inr id),
          fun y h => (ha.2.2.2.1 y h).imp Or.inr id,
          fun m y h => h.elim (fun hs => ?_) (fun h => capCase_r (ha.2.2.2.2.1 m y h)), ha.2.2.2.2.2⟩
        by_cases hdm : dst = m
        · subst hdm; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hs
          exact Or.inr (Or.inr ⟨rfl, hs.imp Or.inl id⟩)
        · simp [beq_false_of_ne hdm] at hs
    · have hne : (j == k) = false := beq_false_of_ne hjk
      simp only [substImpTagPara, hne, Bool.false_eq_true, ↓reduceIte, allParaBIdsArgs,
        paraSlotCount.paraSlotCountArgs, allTagIdsArgs, capIdsArgs, ownBoundIdsArgs, List.mem_append]
      refine ⟨ha.1, by omega, fun y h => h.elim (Or.inl ∘ Or.inl) (fun h => (ha.2.2.1 y h).imp Or.inr id),
        fun y h => (ha.2.2.2.1 y h).imp Or.inr id,
        fun m y h => h.elim (fun h => ?_) (fun h => capCase_r (ha.2.2.2.2.1 m y h)), ha.2.2.2.2.2⟩
      by_cases hlt : j < k
      · simp only [hlt, ↓reduceIte] at h; by_cases hjm : j = m
        · subst hjm; simp only [beq_self_eq_true, ↓reduceIte] at h ⊢; exact Or.inl ⟨hlt, Or.inl h⟩
        · simp [beq_false_of_ne hjm] at h
      · simp only [hlt, ↓reduceIte] at h; by_cases hjm : j - 1 = m
        · have hjm' : j = m + 1 := by omega
          simp only [hjm, beq_self_eq_true, ↓reduceIte] at h
          exact Or.inr (Or.inl ⟨by omega, Or.inl (by simp [hjm', h])⟩)
        · simp [beq_false_of_ne hjm] at h
  · intro u as ihu ihas k impSrc arg idsArg; have hu := ihu k impSrc arg idsArg; have ha := ihas k impSrc arg idsArg
    simp only [substImpTagPara, allParaBIdsArgs, paraSlotCount.paraSlotCountArgs, allTagIdsArgs,
      capIdsArgs, ownBoundIdsArgs, List.mem_append]
    exact ⟨by rw [hu.1, ha.1], by omega,
      fun y h => h.elim (fun hu' => (hu.2.2.1 y hu').imp Or.inl id) (fun ha' => (ha.2.2.1 y ha').imp Or.inr id),
      fun y hfl => (ha.2.2.2.1 y hfl).imp Or.inr id,
      fun m y h => h.elim (fun h1 => capCase_l (hu.2.2.2.1 m y h1)) (fun h2 => capCase_r (ha.2.2.2.2.1 m y h2)),
      fun y h => h.elim (Or.inl ∘ hu.2.2.2.2 y) (Or.inr ∘ ha.2.2.2.2.2 y)⟩

/-- `occLin` is invariant under type variable renaming `tyRenameTerm`. -/
theorem occLin_tyRenameTerm :
    (∀ (t : DLALTerm) (ξ : Nat → Nat) (x : Nat), occLin x (tyRenameTerm ξ t) = occLin x t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (ξ : Nat → Nat) (x : Nat),
      occLinArgs x (tyRenameTermArgs ξ as) = occLinArgs x as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
    simp_all [tyRenameTerm, tyRenameTermArgs, occLin, occLinArgs]

/-- Spine-wise `substImpTagPara` admits an `extra` weight function for `fullSize_substLin_le_sumFin`. -/
theorem substImpTagPara_bound {orig : List DLALTerm} :
    ∀ (as : List (Sum (Nat × List Nat) TagTerm)) (k : Nat) (impSrc : Option Nat)
      (arg : DLALTerm) (idsArg : List Nat),
    fullSize arg ≤ origSum orig idsArg →
    let tp := substImpTagPara k impSrc arg idsArg as
    ∃ extra : Nat → Nat,
      (∀ x, fullSize (tp.2.1 x) ≤ 1 + extra x) ∧ (∀ x, as.length ≤ x → extra x = 0) ∧
      slotOrigSum orig as + sumFin as.length extra ≤
        slotOrigSum orig tp.1 + deadOrigSum orig tp.2.2
  | [], _, _, _, _, _ => ⟨fun _ => 0, fun _ => by simp [substImpTagPara, fullSize], fun _ _ => rfl,
      by simp [substImpTagPara, slotOrigSum, deadOrigSum, sumFin]⟩
  | .inl (j, sIds) :: as', k, impSrc, arg, idsArg, harg => by
      obtain ⟨extra', hex', hlen', hsum'⟩ := substImpTagPara_bound as' k impSrc arg idsArg harg
      by_cases hjk : j = k
      · subst hjk
        refine ⟨fun | 0 => origSum orig idsArg | n + 1 => extra' n, fun x => ?_, fun x hx => ?_, ?_⟩
        · cases x with
          | zero => cases impSrc <;> simpa [substImpTagPara] using Nat.le_trans harg (Nat.le_add_left _ _)
          | succ n => cases impSrc <;> simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte,
              fullSize_renLin.1] <;> exact hex' n
        · cases x with
          | zero => simp at hx
          | succ n => exact hlen' n (by simp at hx; omega)
        · cases impSrc with
          | none =>
              simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte, slotOrigSum, deadOrigSum,
                List.map_cons, List.sum_cons, origSum_append, List.length_cons, sumFin_cons] at hsum' ⊢
              omega
          | some _ =>
              simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte, slotOrigSum, deadOrigSum,
                origSum_append, List.length_cons, sumFin_cons] at hsum' ⊢
              omega
      · have hne : (j == k) = false := beq_false_of_ne hjk
        refine ⟨fun | 0 => 0 | n + 1 => extra' n, fun x => ?_, fun x hx => ?_, ?_⟩
        · cases x with
          | zero => simp [substImpTagPara, hne, fullSize]
          | succ n => simp only [substImpTagPara, hne, Bool.false_eq_true, ↓reduceIte,
              fullSize_renLin.1]; exact hex' n
        · cases x with
          | zero => simp at hx
          | succ n => exact hlen' n (by simp at hx; omega)
        · simp only [substImpTagPara, hne, Bool.false_eq_true, ↓reduceIte, slotOrigSum,
            List.length_cons, sumFin_cons]; omega
  | .inr u :: as', k, impSrc, arg, idsArg, harg => by
      obtain ⟨extra', hex', hlen', hsum'⟩ := substImpTagPara_bound as' k impSrc arg idsArg harg
      refine ⟨fun | 0 => 0 | n + 1 => extra' n, fun x => ?_, fun x hx => ?_, ?_⟩
      · cases x with
        | zero => simp [substImpTagPara, fullSize]
        | succ n => simp only [substImpTagPara, fullSize_renLin.1]; exact hex' n
      · cases x with
        | zero => simp at hx
        | succ n => exact hlen' n (by simp at hx; omega)
      · simp only [substImpTagPara, slotOrigSum, List.length_cons, sumFin_cons]; omega

/-- Intuitionistic substitution preserves `TagSizeInv`, `TagFresh`, and `paraSlotCount` when
`idsArg` is disjoint from `capIds k tt` and `ownBoundIds tt`. -/
theorem substImpTag_preserves {orig : List DLALTerm} :
    (∀ (tt : TagTerm) (k : Nat) (impSrc : Option Nat) (arg : DLALTerm) (idsArg : List Nat),
      TagSizeInv orig tt → TagFresh tt → AffineBoxes (tagErase tt) →
      idsArg.Nodup → (∀ x, x ∈ idsArg → x < orig.length) →
      fullSize arg ≤ origSum orig idsArg → (∀ i, occLin i arg ≤ 1) →
      ListDisj idsArg (capIds k tt) → ListDisj idsArg (ownBoundIds tt) →
      let tt' := substImpTag k impSrc arg idsArg tt
      TagSizeInv orig tt' ∧ TagFresh tt' ∧ paraSlotCount tt' = paraSlotCount tt) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (k : Nat) (impSrc : Option Nat)
        (arg : DLALTerm) (idsArg : List Nat),
      TagSizeInvArgs orig as → TagFreshArgs as → AffineBoxes.AffineBoxesArgs (tagEraseArgs as) →
      idsArg.Nodup → (∀ x, x ∈ idsArg → x < orig.length) →
      fullSize arg ≤ origSum orig idsArg → (∀ i, occLin i arg ≤ 1) →
      ListDisj idsArg (capIdsArgs k as) → ListDisj idsArg (ownBoundIdsArgs as) →
      let tp := substImpTagPara k impSrc arg idsArg as
      TagSizeInvArgs orig tp.1 ∧ TagFreshArgs tp.1 ∧
      (∀ s, s ∈ tp.2.2 → s.Nodup ∧ (∀ x, x ∈ s → x < orig.length)) ∧
      paraSlotCount.paraSlotCountArgs tp.1 + tp.2.2.length = paraSlotCount.paraSlotCountArgs as) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial, rfl⟩
  · intro _ _ ih k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    dsimp only [tagErase, AffineBoxes] at haff
    exact ih k impSrc arg idsArg hs hf haff.2 hn hb hsz hocc dcap down
  · intro f a ihf iha k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    simp only [capIds, ownBoundIds, listDisj_append_right] at dcap down
    have hf' := ihf k impSrc arg idsArg hs.1 hf.1 haff.1 hn hb hsz hocc dcap.1 down.1
    have ha' := iha k impSrc arg idsArg hs.2 hf.2.1 haff.2 hn hb hsz hocc dcap.2 down.2
    have hif := substImpTag_ids.1 f k impSrc arg idsArg; have hia := substImpTag_ids.1 a k impSrc arg idsArg
    refine ⟨⟨hf'.1, ha'.1⟩, ⟨hf'.2.1, ha'.2.1, fun y hy1 hy2 => ?_, fun y hy1 hy2 => ?_, ?_⟩,
      by simp [substImpTag, paraSlotCount, hf'.2.2, ha'.2.2]⟩
    · exact (hif.2.2.1 y hy1).elim (fun h => hf.2.2.1 y h (hia.2.2.2.2 y hy2))
        (fun h => down.2 y h (hia.2.2.2.2 y hy2))
    · exact (hia.2.2.1 y hy1).elim (fun h => hf.2.2.2.1 y h (hif.2.2.2.2 y hy2))
        (fun h => down.1 y h (hif.2.2.2.2 y hy2))
    · rw [hif.1, hia.1]; exact hf.2.2.2.2
  · intro _ _ ih k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    simp only [ownBoundIds, listDisj_append_right] at down
    exact ih (k + 1) (impSrc.map Nat.succ) arg idsArg hs hf haff hn hb hsz hocc dcap down.2
  · intro f src a ids ih k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    simp only [capIds, listDisj_append_right] at dcap
    have hf' := ih k impSrc arg idsArg hs.1 hf.1 haff.2 hn hb hsz hocc dcap.2 down
    have hif := substImpTag_ids.1 f k impSrc arg idsArg
    cases src with
    | none =>
        refine ⟨⟨hf'.1, hs.2⟩, ⟨hf'.2.1, fun y h1 h2 => hf.2 y h1 (hif.2.2.2.2 y h2)⟩, hf'.2.2⟩
    | some j =>
        by_cases hjk : j = k
        · subst hjk; simp only [beq_self_eq_true, ↓reduceIte] at dcap
          have hnd : (ids ++ idsArg).Nodup := nodup_append_of_disj hs.2.1 hn (listDisj_symm dcap.1)
          have hbd : ∀ x, x ∈ ids ++ idsArg → x < orig.length := fun x hx =>
            (List.mem_append.mp hx).elim (hs.2.2.1 x) (hb x)
          have hfs : fullSize (substLin0 arg a) ≤ origSum orig (ids ++ idsArg) := by
            have := fullSize_substLin0_le (a := arg) haff.1
            have hfa := hs.2.2.2
            simp only [origSum_append]; omega
          simp only [substImpTag, beq_self_eq_true, ↓reduceIte, TagSizeInv, TagFresh,
            paraSlotCount, hf'.2.2]
          refine ⟨⟨hf'.1, hnd, hbd, hfs⟩, ⟨hf'.2.1, fun y h1 h2 => ?_⟩, trivial⟩
          exact (List.mem_append.mp h1).elim (fun h => hf.2 y h (hif.2.2.2.2 y h2))
            (fun h => down y h (hif.2.2.2.2 y h2))
        · have hne : (j == k) = false := beq_false_of_ne hjk
          simp only [substImpTag, hne, Bool.false_eq_true, ↓reduceIte, TagSizeInv, TagFresh,
            paraSlotCount, hf'.2.2]
          exact ⟨⟨hf'.1, hs.2⟩, ⟨hf'.2.1, fun y h1 h2 => hf.2 y h1 (hif.2.2.2.2 y h2)⟩, trivial⟩
  · intro args _ _ _ ihas k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    have ha' := ihas k impSrc arg idsArg hs.1 hf.1 haff.2 hn hb hsz hocc dcap down
    have hia := substImpTag_ids.2 args k impSrc arg idsArg
    obtain ⟨extra, hex, hlen, hsum⟩ := substImpTagPara_bound args k impSrc arg idsArg hsz
    have hfull := fullSize_substLin_le_sumFin haff.1 hex hlen
    refine ⟨⟨ha'.1, hs.2.1, hs.2.2.1, fun s hs' => (List.mem_append.mp hs').elim (hs.2.2.2.1 s) (ha'.2.2.1 s),
        by have hbb := hs.2.2.2.2; simp only [deadOrigSum_append]; omega⟩,
      ⟨ha'.2.1, by rw [hia.1]; exact hf.2⟩,
      by simp only [substImpTag, paraSlotCount, List.length_append]; have := ha'.2.2.2; omega⟩
  · intro _ ih k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    exact ih k impSrc (tyShiftTerm arg) idsArg hs hf haff hn hb
      (by simpa [tyShiftTerm, fullSize_tyRenameTerm.1] using hsz)
      (fun i => by simpa [tyShiftTerm, occLin_tyRenameTerm.1] using hocc i) dcap down
  · intro _ _ ih k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    exact ih k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial, fun _ h => by simp [substImpTagPara] at h, rfl⟩
  · intro j sIds as ihas k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    simp only [capIdsArgs, listDisj_append_right] at dcap
    have ha' := ihas k impSrc arg idsArg hs.2.2 hf haff hn hb hsz hocc dcap.2 down
    by_cases hjk : j = k
    · subst hjk; simp only [beq_self_eq_true, ↓reduceIte] at dcap
      have hnd : (sIds ++ idsArg).Nodup := nodup_append_of_disj hs.1 hn (listDisj_symm dcap.1)
      have hbd : ∀ x, x ∈ sIds ++ idsArg → x < orig.length := fun x hx => (List.mem_append.mp hx).elim (hs.2.1 x) (hb x)
      cases impSrc with
      | none =>
        simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte, paraSlotCount.paraSlotCountArgs,
          List.length_cons] at ha' ⊢
        exact ⟨ha'.1, ha'.2.1, fun s h => (List.mem_cons.mp h).elim (· ▸ ⟨hnd, hbd⟩) (ha'.2.2.1 s), by omega⟩
      | some _ =>
        simp only [substImpTagPara, beq_self_eq_true, ↓reduceIte, TagSizeInvArgs, TagFreshArgs,
          paraSlotCount.paraSlotCountArgs] at ha' ⊢
        exact ⟨⟨hnd, hbd, ha'.1⟩, ha'.2.1, ha'.2.2.1, by omega⟩
    · have hne : (j == k) = false := beq_false_of_ne hjk
      simp only [substImpTagPara, hne, Bool.false_eq_true, ↓reduceIte, TagSizeInvArgs, TagFreshArgs,
        paraSlotCount.paraSlotCountArgs] at ha' ⊢
      exact ⟨⟨hs.1, hs.2.1, ha'.1⟩, ha'.2.1, ha'.2.2.1, by omega⟩
  · intro u as ihu ihas k impSrc arg idsArg hs hf haff hn hb hsz hocc dcap down
    simp only [capIdsArgs, ownBoundIdsArgs, listDisj_append_right] at dcap down
    have hu' := ihu k impSrc arg idsArg hs.1 hf.1 haff.1 hn hb hsz hocc dcap.1 down.1
    have ha' := ihas k impSrc arg idsArg hs.2 hf.2.1 haff.2 hn hb hsz hocc dcap.2 down.2
    have hiu := substImpTag_ids.1 u k impSrc arg idsArg; have hia := substImpTag_ids.2 as k impSrc arg idsArg
    refine ⟨⟨hu'.1, ha'.1⟩, ⟨hu'.2.1, ha'.2.1,
      fun y hy1 hy2 => (hiu.2.2.1 y hy1).elim
        (fun h => hf.2.2.1 y h (hia.2.2.2.2.2 y hy2)) (fun h => down.2 y h (hia.2.2.2.2.2 y hy2)),
      fun y hy1 hy2 => (hia.2.2.1 y hy1).elim
        (fun h => hf.2.2.2.1 y h (hiu.2.2.2.2 y hy2)) (fun h => down.1 y h (hiu.2.2.2.2 y hy2)),
      by rw [hiu.1, hia.1]; exact hf.2.2.2.2⟩,
      ha'.2.2.1, by simp [substImpTagPara, paraSlotCount.paraSlotCountArgs]; omega⟩

/-- Splitting `tagEraseArgs ts = pre ++ x :: post` lifts back to `ts = tPre ++ tX :: tPost`. -/
private theorem tagEraseArgs_split_append :
    ∀ (pre : List (Sum Nat DLALTerm)) {ts : List (Sum (Nat × List Nat) TagTerm)}
      {x : Sum Nat DLALTerm} {post : List (Sum Nat DLALTerm)},
      tagEraseArgs ts = pre ++ x :: post →
      ∃ tPre tX tPost, ts = tPre ++ tX :: tPost ∧
        tagEraseArgs tPre = pre ∧ tagEraseArgs [tX] = [x] ∧ tagEraseArgs tPost = post
  | [], [], _, _, h => by simp [tagEraseArgs] at h
  | [], tX :: tPost, x, post, h => by
      cases tX with
      | inl _ => simp [tagEraseArgs] at h; exact ⟨[], _, tPost, rfl, rfl, by simp [tagEraseArgs, h.1], h.2⟩
      | inr _ => simp [tagEraseArgs] at h; exact ⟨[], _, tPost, rfl, rfl, by simp [tagEraseArgs, h.1], h.2⟩
  | _ :: pre', [], _, _, h => by simp [tagEraseArgs] at h
  | p :: pre', t0 :: ts', x, post, h => by
      have hhd : tagEraseArgs [t0] = [p] ∧ tagEraseArgs ts' = pre' ++ x :: post := by
        cases t0 with
        | inl _ => simp [tagEraseArgs] at h ⊢; exact h
        | inr _ => simp [tagEraseArgs] at h ⊢; exact h
      obtain ⟨tPre, tX, tPost, rfl, h1, h2, h3⟩ := tagEraseArgs_split_append pre' hhd.2
      exact ⟨t0 :: tPre, tX, tPost, rfl, by cases t0 <;> simp_all [tagEraseArgs], h2, h3⟩

/-- Subset monotonicity of ID projections when replacing `.inr u` with `.inr u'` in a spine. -/
private theorem tagArgs_replace_subsets :
    ∀ (pre : List (Sum (Nat × List Nat) TagTerm)) (u u' : TagTerm) (post : List (Sum (Nat × List Nat) TagTerm)),
      (∀ y, y ∈ allTagIds u' → y ∈ allTagIds u) →
      (∀ y, y ∈ allParaBIds u' → y ∈ allParaBIds u) →
      (∀ y, y ∈ ownBoundIds u' → y ∈ ownBoundIds u) →
      (∀ y, y ∈ allTagIdsArgs (pre ++ .inr u' :: post) → y ∈ allTagIdsArgs (pre ++ .inr u :: post)) ∧
      (∀ y, y ∈ allParaBIdsArgs (pre ++ .inr u' :: post) → y ∈ allParaBIdsArgs (pre ++ .inr u :: post)) ∧
      (∀ y, y ∈ ownBoundIdsArgs (pre ++ .inr u' :: post) → y ∈ ownBoundIdsArgs (pre ++ .inr u :: post))
  | [], _, _, _, ht, hp, ho => by
      simp only [List.nil_append, allTagIdsArgs, allParaBIdsArgs, ownBoundIdsArgs, List.mem_append]
      exact ⟨fun _ h => h.imp (ht _) id, fun _ h => h.imp (hp _) id, fun _ h => h.imp (ho _) id⟩
  | .inl _ :: pre', u, u', post, ht, hp, ho => by
      have h := tagArgs_replace_subsets pre' u u' post ht hp ho
      simp only [List.cons_append, allTagIdsArgs, allParaBIdsArgs, ownBoundIdsArgs, List.mem_append]
      exact ⟨fun _ x => x.imp id (h.1 _), h.2.1, h.2.2⟩
  | .inr _ :: pre', u, u', post, ht, hp, ho => by
      have h := tagArgs_replace_subsets pre' u u' post ht hp ho
      simp only [List.cons_append, allTagIdsArgs, allParaBIdsArgs, ownBoundIdsArgs, List.mem_append]
      exact ⟨fun _ x => x.imp id (h.1 _), fun _ x => x.imp id (h.2.1 _), fun _ x => x.imp id (h.2.2 _)⟩

/-- Replacing `.inr u` with `.inr u'` in a `para` spine preserves `TagSizeInvArgs` and `TagFreshArgs`. -/
private theorem tagArgs_replace_inr {orig : List DLALTerm} :
    ∀ (pre : List (Sum (Nat × List Nat) TagTerm)) (u u' : TagTerm) (post : List (Sum (Nat × List Nat) TagTerm)),
      TagSizeInvArgs orig (pre ++ .inr u :: post) → TagFreshArgs (pre ++ .inr u :: post) →
      TagSizeInv orig u' → TagFresh u' →
      (∀ y, y ∈ allTagIds u' → y ∈ allTagIds u) →
      (∀ y, y ∈ allParaBIds u' → y ∈ allParaBIds u) →
      (∀ y, y ∈ ownBoundIds u' → y ∈ ownBoundIds u) →
      TagSizeInvArgs orig (pre ++ .inr u' :: post) ∧ TagFreshArgs (pre ++ .inr u' :: post)
  | [], _u, _u', _post, hs, hf, hsu', hfu', ht, hp, ho =>
      ⟨⟨hsu', hs.2⟩, ⟨hfu', hf.2.1, fun y h => hf.2.2.1 y (ht y h),
        fun y h1 h2 => hf.2.2.2.1 y h1 (ho y h2), fun y h => hf.2.2.2.2 y (hp y h)⟩⟩
  | .inl _ :: pre', u, u', post, hs, hf, hsu', hfu', ht, hp, ho =>
      let h := tagArgs_replace_inr pre' u u' post hs.2.2 hf hsu' hfu' ht hp ho
      ⟨⟨hs.1, hs.2.1, h.1⟩, h.2⟩
  | .inr _v :: pre', u, u', post, hs, hf, hsu', hfu', ht, hp, ho =>
      let h := tagArgs_replace_inr pre' u u' post hs.2 hf.2.1 hsu' hfu' ht hp ho
      let hsub := tagArgs_replace_subsets pre' u u' post ht hp ho
      ⟨⟨hs.1, h.1⟩, ⟨hf.1, h.2, fun y h1 h2 => hf.2.2.1 y h1 (hsub.2.2 y h2),
        fun y h1 h2 => hf.2.2.2.1 y (hsub.1 y h1) h2, fun y h1 h2 => hf.2.2.2.2 y h1 (hsub.2.1 y h2)⟩⟩

/-- Appending `tArgsU ++ post` preserves `TagSizeInvArgs` and `TagFreshArgs` under disjointness. -/
private theorem tagFreshArgs_splice_nil {orig : List DLALTerm} :
    ∀ (tArgsU post : List (Sum (Nat × List Nat) TagTerm)),
      TagSizeInvArgs orig tArgsU → TagFreshArgs tArgsU →
      TagSizeInvArgs orig post → TagFreshArgs post →
      ListDisj (allTagIdsArgs tArgsU) (ownBoundIdsArgs post) →
      ListDisj (allTagIdsArgs post) (ownBoundIdsArgs tArgsU) →
      ListDisj (allParaBIdsArgs tArgsU) (allParaBIdsArgs post) →
      TagSizeInvArgs orig (tArgsU ++ post) ∧ TagFreshArgs (tArgsU ++ post)
  | [], _, _, _, hs2, hf2, _, _, _ => ⟨hs2, hf2⟩
  | .inl _ :: xs, post, hs1, hf1, hs2, hf2, d1, d2, d3 =>
      let d1' := (listDisj_append_left.mp d1).2
      let h := tagFreshArgs_splice_nil xs post hs1.2.2 hf1 hs2 hf2 d1' d2 d3
      ⟨⟨hs1.1, hs1.2.1, h.1⟩, h.2⟩
  | .inr _v :: xs, post, hs1, hf1, hs2, hf2, d1, d2, d3 => by
      simp only [allTagIdsArgs, ownBoundIdsArgs, allParaBIdsArgs, listDisj_append_left,
        listDisj_append_right] at d1 d2 d3
      have h := tagFreshArgs_splice_nil xs post hs1.2 hf1.2.1 hs2 hf2 d1.2 d2.2 d3.2
      refine ⟨⟨hs1.1, h.1⟩, ⟨hf1.1, h.2, ?_, ?_, ?_⟩⟩
      · intro y h1 hy2
        rcases (List.mem_append.mp (ownBoundIdsArgs_append_iff xs post y |>.mp hy2)) with hxs | hpost
        · exact hf1.2.2.1 y h1 hxs
        · exact d1.1 y h1 hpost
      · intro y hy1 h2
        rcases (List.mem_append.mp (allTagIdsArgs_append_iff xs post y |>.mp hy1)) with hxs | hpost
        · exact hf1.2.2.2.1 y hxs h2
        · exact d2.1 y hpost h2
      · intro y h1 hy2
        rcases (List.mem_append.mp (allParaBIdsArgs_append_iff xs post y |>.mp hy2)) with hxs | hpost
        · exact hf1.2.2.2.2 y h1 hxs
        · exact d3.1 y h1 hpost
where
  -- Membership split helper for `ownBoundIdsArgs` across append.
  ownBoundIdsArgs_append_iff (a b : List (Sum (Nat × List Nat) TagTerm)) (y : Nat) :
      y ∈ ownBoundIdsArgs (a ++ b) ↔ y ∈ ownBoundIdsArgs a ++ ownBoundIdsArgs b := by
    induction a with
    | nil => simp [ownBoundIdsArgs]
    | cons x xs ih => cases x <;> simp [ownBoundIdsArgs, ih, List.mem_append]
  -- Membership split helper for `allTagIdsArgs` across append.
  allTagIdsArgs_append_iff (a b : List (Sum (Nat × List Nat) TagTerm)) (y : Nat) :
      y ∈ allTagIdsArgs (a ++ b) ↔ y ∈ allTagIdsArgs a ++ allTagIdsArgs b := by
    induction a with
    | nil => simp [allTagIdsArgs]
    | cons x xs ih => cases x <;> simp [allTagIdsArgs, ih, List.mem_append]
  -- Membership split helper for `allParaBIdsArgs` across append.
  allParaBIdsArgs_append_iff (a b : List (Sum (Nat × List Nat) TagTerm)) (y : Nat) :
      y ∈ allParaBIdsArgs (a ++ b) ↔ y ∈ allParaBIdsArgs a ++ allParaBIdsArgs b := by
    induction a with
    | nil => simp [allParaBIdsArgs]
    | cons x xs ih => cases x <;> simp [allParaBIdsArgs, ih, List.mem_append]

/-- Splicing inner `tArgsU` in place of `.inr (.para tArgsU bu bIdsU deadU)` preserves ID subsets,
`TagSizeInvArgs`, and `TagFreshArgs`. -/
private theorem tagArgs_splice_para {orig : List DLALTerm} :
    ∀ (pre tArgsU : List (Sum (Nat × List Nat) TagTerm)) (bu : DLALTerm) (bIdsU : List Nat)
      (deadU : List (List Nat)) (post : List (Sum (Nat × List Nat) TagTerm)),
      TagSizeInvArgs orig (pre ++ .inr (.para tArgsU bu bIdsU deadU) :: post) →
      TagFreshArgs (pre ++ .inr (.para tArgsU bu bIdsU deadU) :: post) →
      (TagSizeInvArgs orig (pre ++ tArgsU ++ post) ∧ TagFreshArgs (pre ++ tArgsU ++ post)) ∧
      (∀ y, y ∈ allTagIdsArgs (pre ++ tArgsU ++ post) →
        y ∈ allTagIdsArgs (pre ++ .inr (.para tArgsU bu bIdsU deadU) :: post)) ∧
      (∀ y, y ∈ allParaBIdsArgs (pre ++ tArgsU ++ post) →
        y ∈ allParaBIdsArgs (pre ++ .inr (.para tArgsU bu bIdsU deadU) :: post)) ∧
      (∀ y, y ∈ ownBoundIdsArgs (pre ++ tArgsU ++ post) →
        y ∈ ownBoundIdsArgs (pre ++ .inr (.para tArgsU bu bIdsU deadU) :: post))
  | [], tArgsU, _bu, _bIdsU, _deadU, post, hs, hf => by
      have h1 := tagFreshArgs_splice_nil tArgsU post hs.1.1 hf.1.1 hs.2 hf.2.1
        (fun y h1 h2 => hf.2.2.1 y (by simp [allTagIds, List.mem_append, h1]) h2)
        (fun y h1 h2 => hf.2.2.2.1 y h1 h2)
        (fun y h1 h2 => hf.2.2.2.2 y (by simp [allParaBIds, List.mem_append, h1]) h2)
      refine ⟨h1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.mp ((tagFreshArgs_splice_nil.allTagIdsArgs_append_iff tArgsU post y).mp hy) with h | h
        · simp [allTagIdsArgs, allTagIds, List.mem_append, h]
        · simp [allTagIdsArgs, List.mem_append, h]
      · rcases List.mem_append.mp ((tagFreshArgs_splice_nil.allParaBIdsArgs_append_iff tArgsU post y).mp hy) with h | h
        · simp [allParaBIdsArgs, allParaBIds, List.mem_append, h]
        · simp [allParaBIdsArgs, List.mem_append, h]
      · rcases List.mem_append.mp ((tagFreshArgs_splice_nil.ownBoundIdsArgs_append_iff tArgsU post y).mp hy) with h | h
        · simp [ownBoundIdsArgs, ownBoundIds, List.mem_append, h]
        · simp [ownBoundIdsArgs, List.mem_append, h]
  | .inl _p :: pre', tArgsU, bu, bIdsU, deadU, post, hs, hf => by
      have ihrec := tagArgs_splice_para pre' tArgsU bu bIdsU deadU post hs.2.2 hf
      simp only [List.cons_append, TagSizeInvArgs, TagFreshArgs, allTagIdsArgs, allParaBIdsArgs,
        ownBoundIdsArgs, List.mem_append] at ihrec ⊢
      exact ⟨⟨⟨hs.1, hs.2.1, ihrec.1.1⟩, ihrec.1.2⟩,
        fun y h => h.imp id (ihrec.2.1 y), ihrec.2.2.1, ihrec.2.2.2⟩
  | .inr _v :: pre', tArgsU, bu, bIdsU, deadU, post, hs, hf => by
      have ihrec := tagArgs_splice_para pre' tArgsU bu bIdsU deadU post hs.2 hf.2.1
      simp only [List.cons_append, List.append_assoc, TagSizeInvArgs, TagFreshArgs, allTagIdsArgs,
        allParaBIdsArgs, ownBoundIdsArgs, List.mem_append] at ihrec ⊢
      exact ⟨⟨⟨hs.1, ihrec.1.1⟩, ⟨hf.1, ihrec.1.2,
          fun y h1 h2 => hf.2.2.1 y h1 (ihrec.2.2.2 y h2),
          fun y h1 h2 => hf.2.2.2.1 y (ihrec.2.1 y h1) h2,
          fun y h1 h2 => hf.2.2.2.2 y h1 (ihrec.2.2.1 y h2)⟩⟩,
        fun y h => h.imp id (ihrec.2.1 y), fun y h => h.imp id (ihrec.2.2.1 y),
        fun y h => h.imp id (ihrec.2.2.2 y)⟩

/-- Top-level type instantiation on `TagTerm`. -/
def tySubstTagTop (B : DLALType) (tt : TagTerm) : TagTerm :=
  tySubstTag (fun | 0 => B | n + 1 => .tvar n) tt

/-- Extract `TagSizeInv orig u` from `TagSizeInvArgs orig (pre ++ .inr u :: post)`. -/
private theorem tagSizeInvArgs_inr_mem {orig : List DLALTerm} :
    ∀ (pre : List (Sum (Nat × List Nat) TagTerm)) {u : TagTerm}
      {post : List (Sum (Nat × List Nat) TagTerm)},
      TagSizeInvArgs orig (pre ++ .inr u :: post) → TagSizeInv orig u
  | [], _, _, hs => hs.1
  | .inl _ :: pre', _, _, hs => tagSizeInvArgs_inr_mem pre' hs.2.2
  | .inr _ :: pre', _, _, hs => tagSizeInvArgs_inr_mem pre' hs.2

/-- Extract `TagFresh u` from `TagFreshArgs (pre ++ .inr u :: post)`. -/
private theorem tagFreshArgs_inr_mem :
    ∀ (pre : List (Sum (Nat × List Nat) TagTerm)) {u : TagTerm}
      {post : List (Sum (Nat × List Nat) TagTerm)},
      TagFreshArgs (pre ++ .inr u :: post) → TagFresh u
  | [], _, _, hf => hf.1
  | .inl _ :: pre', _, _, hf => tagFreshArgs_inr_mem pre' hf
  | .inr _ :: pre', _, _, hf => tagFreshArgs_inr_mem pre' hf.2.1

/-- Membership lift `y ∈ allParaBIds u → y ∈ allParaBIdsArgs (pre ++ .inr u :: post)`. -/
private theorem allParaBIds_mem_splice :
    ∀ (pre : List (Sum (Nat × List Nat) TagTerm)) {u : TagTerm}
      {post : List (Sum (Nat × List Nat) TagTerm)} {y : Nat},
      y ∈ allParaBIds u → y ∈ allParaBIdsArgs (pre ++ .inr u :: post)
  | [], _, _, _, hy => List.mem_append_left _ hy
  | .inl _ :: pre', _, _, _, hy => allParaBIds_mem_splice pre' hy
  | .inr _ :: pre', _, _, _, hy => List.mem_append_right _ (allParaBIds_mem_splice pre' hy)

/-- `capIds` distributes over append in `para` argument spines. -/
@[simp] private theorem capIdsArgs_append (k : Nat) :
    ∀ as₁ as₂, capIdsArgs k (as₁ ++ as₂) = capIdsArgs k as₁ ++ capIdsArgs k as₂
  | [], _ => by simp [capIdsArgs]
  | .inl _ :: as₁, as₂ => by simp [capIdsArgs, capIdsArgs_append k as₁ as₂, List.append_assoc]
  | .inr _ :: as₁, as₂ => by simp [capIdsArgs, capIdsArgs_append k as₁ as₂, List.append_assoc]

/-- `capIds` distributes over replacing `.inr u` with `.inr u'` in a spine. -/
private theorem capIdsArgs_replace_inr (m : Nat)
    (pre : List (Sum (Nat × List Nat) TagTerm)) (u u' : TagTerm)
    (post : List (Sum (Nat × List Nat) TagTerm)) (hc : ∀ y, y ∈ capIds m u' → y ∈ capIds m u ∨ y ∈ ownBoundIds u) :
    ∀ y, y ∈ capIdsArgs m (pre ++ .inr u' :: post) →
      y ∈ capIdsArgs m (pre ++ .inr u :: post) ∨ y ∈ ownBoundIdsArgs (pre ++ .inr u :: post) := by
  intro y hy
  simp only [capIdsArgs_append, capIdsArgs, List.mem_append] at hy ⊢
  rcases hy with h1 | h2 | h3
  · exact Or.inl (Or.inl h1)
  · rcases hc y h2 with hcu | hou
    · exact Or.inl (Or.inr (Or.inl hcu))
    · refine Or.inr ?_
      induction pre with
      | nil => exact List.mem_append_left _ hou
      | cons x xs ihx => cases x with | inl _ => exact ihx | inr _ => exact List.mem_append_right _ ihx
  · exact Or.inl (Or.inr (Or.inr h3))

/-- Membership lift `y ∈ allTagIds u → y ∈ allTagIdsArgs (pre ++ .inr u :: post)`. -/
private theorem allTagIds_mem_splice :
    ∀ (pre : List (Sum (Nat × List Nat) TagTerm)) {u : TagTerm}
      {post : List (Sum (Nat × List Nat) TagTerm)} {y : Nat},
      y ∈ allTagIds u → y ∈ allTagIdsArgs (pre ++ .inr u :: post)
  | [], _, _, _, hy => List.mem_append_left _ hy
  | .inl _ :: pre', _, _, _, hy => List.mem_append_right _ (allTagIds_mem_splice pre' hy)
  | .inr _ :: pre', _, _, _, hy => List.mem_append_right _ (allTagIds_mem_splice pre' hy)

/-- Helper for splicing `bIdsU` into outer `para` body IDs without losing `ListDisj`. -/
private theorem para_bIdsU_disj_splice :
    ∀ (pre tArgsU : List (Sum (Nat × List Nat) TagTerm)) (bu : DLALTerm) (bIdsU : List Nat)
      (deadU : List (List Nat)) (post : List (Sum (Nat × List Nat) TagTerm)),
      TagFreshArgs (pre ++ .inr (.para tArgsU bu bIdsU deadU) :: post) →
      ListDisj bIdsU (allParaBIdsArgs (pre ++ tArgsU ++ post))
  | [], tArgsU, _bu, bIdsU, _deadU, post, hf => by
      intro y hy hy'
      rw [List.nil_append, tagFreshArgs_splice_nil.allParaBIdsArgs_append_iff, List.mem_append] at hy'
      rcases hy' with h1 | h2
      · exact hf.1.2 y hy h1
      · exact hf.2.2.2.2 y (by simp [allParaBIds, hy]) h2
  | .inl _ :: pre', tArgsU, bu, bIdsU, deadU, post, hf =>
      para_bIdsU_disj_splice pre' tArgsU bu bIdsU deadU post hf
  | .inr _v :: pre', tArgsU, bu, bIdsU, deadU, post, hf => by
      have ih := para_bIdsU_disj_splice pre' tArgsU bu bIdsU deadU post hf.2.1
      intro y hy hy'
      simp only [List.cons_append, allParaBIdsArgs, List.mem_append] at hy'
      rcases hy' with hv' | hrest
      · exact hf.2.2.2.2 y hv' (allParaBIds_mem_splice pre' (by simp [allParaBIds, hy]))
      · exact ih y hy hrest

/-- Every `StepAt0` on `tagErase tt` lifts to a `TagTerm` step preserving `TagSizeInv`,
`TagFresh`, `paraSlotCount`, and ID containment (`capIds` up to `ownBoundIds`). -/
theorem stepAt0_tag_lift {orig : List DLALTerm} :
    ∀ {Γ : ImpCtx} {Δ : LinCtx} {tt : TagTerm} {A : DLALType} {u' : DLALTerm},
      HasDLALType Γ Δ (tagErase tt) A → TagSizeInv orig tt → TagFresh tt →
      StepAt0 (tagErase tt) u' →
      ∃ tt', tagErase tt' = u' ∧ TagSizeInv orig tt' ∧ TagFresh tt' ∧
        paraSlotCount tt' ≤ paraSlotCount tt ∧
        (∀ y, y ∈ allTagIds tt' → y ∈ allTagIds tt) ∧
        (∀ y, y ∈ allParaBIds tt' → y ∈ allParaBIds tt) ∧
        (∀ y, y ∈ ownBoundIds tt' → y ∈ ownBoundIds tt) ∧
        (∀ m y, y ∈ capIds m tt' → y ∈ capIds m tt ∨ y ∈ ownBoundIds tt) := by
  intro Γ Δ tt A u' ht hs hf hstep
  generalize heq_t : tagErase tt = t at hstep
  induction hstep generalizing Γ Δ tt A with
  | step0 hs0 =>
      cases hs0 with
      | betaForall =>
          cases tt with
          | tApp tf B =>
              cases tf with
              | tLam tb =>
                  simp only [tagErase, DLALTerm.tApp.injEq, DLALTerm.tLam.injEq] at heq_t
                  rcases heq_t with ⟨htb, rfl⟩
                  have inv := (tySubstTag_invs (orig := orig) (fun | 0 => B | n + 1 => .tvar n)).1 tb
                  refine ⟨tySubstTagTop B tb, ?_, inv.2.2.2.2.2.1 hs, inv.2.2.2.2.2.2 hf,
                    by simp [tySubstTagTop, paraSlotCount, inv.2.2.2.2.1],
                    fun y hy => by simpa [tySubstTagTop, allTagIds, inv.1] using hy,
                    fun y hy => by simpa [tySubstTagTop, allParaBIds, inv.2.1] using hy,
                    fun y hy => by simpa [tySubstTagTop, ownBoundIds, inv.2.2.2.1] using hy,
                    fun m y hy => Or.inl (by simpa [tySubstTagTop, capIds, inv.2.2.1 m] using hy)⟩
                  rw [tySubstTagTop, tagErase_tySubstTag.1, htb, tySubstTermTop]
                  exact tySubstTerm_congr_all.1 _ _ _ fun x => by cases x <;> rfl
              | _ => simp [tagErase] at heq_t
          | _ => simp [tagErase] at heq_t
      | betaLin =>
          cases tt with
          | appLin tf ta =>
              cases tf with
              | lamLin _ tb =>
                  simp only [tagErase, DLALTerm.appLin.injEq, DLALTerm.lamLin.injEq] at heq_t
                  have hocc : occLin 0 (tagErase tb) ≤ 1 := by
                    cases ht with
                    | appLin _ hf' _ => cases hf' with | lamLin hb => exact (hasDLALType_occLin.1 hb 0).1
                  have hsl := substLinTag_single.1 tb 0 ta hs.1 hf.1 hs.2 hf.2.1 hocc
                    hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
                  have hm := mem_ids_single 0 ta
                  refine ⟨substLinTag (singleLinTagSubst 0 ta) tb, ?_, hsl.1, hsl.2.1,
                    by simpa [paraSlotCount] using hsl.2.2,
                    fun y hy => by simp only [allTagIds, List.mem_append]; exact List.mem_append.mp (hm.1 tb y hy),
                    fun y hy => by simp only [allParaBIds, List.mem_append]; exact List.mem_append.mp (hm.2.1 tb y hy),
                    fun y hy => by
                      simp only [ownBoundIds, List.mem_append]; exact List.mem_append.mp (hm.2.2.1 tb y hy),
                    fun m y hy => ?_⟩
                  · rw [tagErase_substLinTag.1, ← heq_t.1.2, ← heq_t.2]
                    exact substLin_congr_all.1 _ _ _ fun x => by cases x <;> rfl
                  · have hcap := substLinTag_mem_cap.1 tb (singleLinTagSubst 0 ta) m (capIds m ta)
                      (fun x y' hy' => by
                        dsimp [singleLinTagSubst] at hy'
                        cases x with
                        | zero => exact hy'
                        | succ n => simp [capIds] at hy') y hy
                    simpa [capIds, List.mem_append] using Or.inl hcap
              | _ => simp [tagErase] at heq_t
          | _ => simp [tagErase] at heq_t
      | betaImp =>
          cases tt with
          | appImp tf impSrc' a' ids =>
              cases tf with
              | lamImp _ tb =>
                  simp only [tagErase, DLALTerm.appImp.injEq, DLALTerm.lamImp.injEq] at heq_t
                  have haff : AffineBoxes (tagErase tb) := by
                    cases ht with
                    | appImp hf' _ => cases hf' with | lamImp hb => exact hasDLALType_affineBoxes hb
                  have hocc : ∀ i, occLin i a' ≤ 1 := by
                    cases ht with
                    | appImp _ ha =>
                        cases ha with
                        | closed ha' => exact fun i => (hasDLALType_occLin.1 ha' i).1
                        | cap _ ha' => exact fun i => (hasDLALType_occLin.1 ha' i).1
                  have hdisj := listDisj_append_right.mp hf.2
                  have hsp := substImpTag_preserves.1 tb 0 impSrc' a' ids hs.1 hf.1 haff
                    hs.2.1 hs.2.2.1 hs.2.2.2 hocc hdisj.1 hdisj.2
                  have hid := substImpTag_ids.1 tb 0 impSrc' a' ids
                  refine ⟨substImpTag 0 impSrc' a' ids tb, ?_, hsp.1, hsp.2.1,
                    by simpa [paraSlotCount] using Nat.le_of_eq hsp.2.2,
                    fun y hy => by
                      simp only [allTagIds, List.mem_append]
                      exact (hid.2.2.1 y hy).elim Or.inr Or.inl,
                    fun y hy => by simpa [allParaBIds, hid.1] using hy,
                    fun y hy => List.mem_append_right _ (hid.2.2.2.2 y hy),
                    fun m y hy => ?_⟩
                  · rw [tagErase_substImpTag.1, ← heq_t.1.2, ← heq_t.2.1, ← heq_t.2.2]; rfl
                  · simp only [capIds, ownBoundIds, List.mem_append]
                    rcases hid.2.2.2.1 m y hy with hlt | hge | heq
                    · omega
                    · exact Or.inl (Or.inr hge.2)
                    · rcases heq with ⟨rfl, hc | hi⟩
                      · exact Or.inr (Or.inl hc)
                      · exact Or.inl (Or.inl (by simp [hi]))
              | _ => simp [tagErase] at heq_t
          | _ => simp [tagErase] at heq_t
      | betaParaPara pre argsU bu post b =>
          cases tt with
          | para tArgs tb bIds dead =>
              simp only [tagErase, DLALTerm.para.injEq] at heq_t
              obtain ⟨tPre, tX, tPost, rfl, hpre, hx, hpost⟩ := tagEraseArgs_split_append pre heq_t.1
              have htx : ∃ tArgsU bIdsU deadU, tX = .inr (.para tArgsU bu bIdsU deadU) ∧
                  tagEraseArgs tArgsU = argsU := by
                cases tX with
                | inl _ => simp [tagEraseArgs] at hx
                | inr u =>
                    cases u with
                    | para tArgsU bu' bIdsU deadU =>
                        simp [tagEraseArgs, tagErase] at hx
                        exact ⟨tArgsU, bIdsU, deadU, by rw [hx.2], hx.1⟩
                    | _ => simp [tagEraseArgs, tagErase] at hx
              obtain ⟨tArgsU, bIdsU, deadU, rfl, hargsU⟩ := htx
              have hocc : ∀ i, occLin i tb ≤ 1 := by
                cases ht with | para _ hb => exact fun i => (hasDLALType_occLin.1 hb i).1
              have hsp := tagArgs_splice_para tPre tArgsU bu bIdsU deadU tPost hs.1 hf.1
              have hs_u := tagSizeInvArgs_inr_mem tPre hs.1
              have hbdU_in : ∀ y, y ∈ bIdsU →
                  y ∈ allParaBIdsArgs (tPre ++ .inr (.para tArgsU bu bIdsU deadU) :: tPost) :=
                fun y hy => allParaBIds_mem_splice tPre (by simp [allParaBIds, hy])
              have hsl : fullSize (paraMergeLin pre.length argsU.length bu tb) ≤
                  origSum orig (bIds ++ bIdsU) + slotOrigSum orig (tPre ++ tArgsU ++ tPost) +
                  deadOrigSum orig (deadU ++ dead) := by
                let extra : Nat → Nat := fun i => (if i == pre.length then 1 else 0) * fullSize bu
                dsimp only [paraMergeLin]
                have hfs := fullSize_substLin_le_sumFin (t := tb) (m := pre.length + 1)
                  (σ := paraMergeSubst pre.length argsU.length bu) (extra := extra) hocc
                  (fun i => by
                    dsimp only [paraMergeSubst, extra]
                    by_cases h1 : i < pre.length
                    · simp [h1, fullSize]
                    · by_cases h2 : i = pre.length
                      · subst h2; simp [fullSize_renLin.1]
                      · simp [h1, h2, fullSize])
                  (fun i hi => by simp [extra, show ¬ i = pre.length by omega])
                rw [sumFin_ite_eq (pre.length + 1) pre.length _] at hfs
                simp only [Nat.lt_succ_self, ↓reduceIte] at hfs
                have hb_le := hs.2.2.2.2; have hbu_le := hs_u.2.2.2.2
                simp only [origSum_append, slotOrigSum_append, slotOrigSum, deadOrigSum_append] at hb_le ⊢
                omega
              have hdisj_all : ListDisj (bIds ++ bIdsU) (allParaBIdsArgs (tPre ++ tArgsU ++ tPost)) :=
                listDisj_append_left.mpr
                  ⟨fun y hy1 hy2 => hf.2 y hy1 (hsp.2.2.1 y hy2),
                   para_bIdsU_disj_splice tPre tArgsU bu bIdsU deadU tPost hf.1⟩
              have hnd_all : (bIds ++ bIdsU).Nodup :=
                nodup_append_of_disj hs.2.1 hs_u.2.1 (fun y hy1 hy2 => hf.2 y hy1 (hbdU_in y hy2))
              have hlt_all : ∀ x, x ∈ bIds ++ bIdsU → x < orig.length :=
                fun x hx => (List.mem_append.mp hx).elim (hs.2.2.1 x) (hs_u.2.2.1 x)
              have hpsc : paraSlotCount (.para (tPre ++ tArgsU ++ tPost)
                    (paraMergeLin pre.length argsU.length bu tb) (bIds ++ bIdsU) (deadU ++ dead)) ≤
                  paraSlotCount (.para (tPre ++ .inr (.para tArgsU bu bIdsU deadU) :: tPost) tb bIds dead) := by
                simp only [paraSlotCount, paraSlotCountArgs_append, paraSlotCount.paraSlotCountArgs,
                  List.length_append]
                omega
              refine ⟨.para (tPre ++ tArgsU ++ tPost) (paraMergeLin pre.length argsU.length bu tb)
                  (bIds ++ bIdsU) (deadU ++ dead), ?_,
                ⟨hsp.1.1, hnd_all, hlt_all,
                  fun s hs' => (List.mem_append.mp hs').elim (hs_u.2.2.2.1 s) (hs.2.2.2.1 s), hsl⟩,
                ⟨hsp.1.2, hdisj_all⟩, hpsc,
                fun y hy => by
                  simp only [allTagIds, List.flatten_append, List.mem_append] at hy ⊢
                  rcases hy with ((h1 | h2) | (h3 | h4)) | h5
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inr (allTagIds_mem_splice tPre (by simp [allTagIds, List.mem_append, h2]))
                  · exact Or.inr (allTagIds_mem_splice tPre (by simp [allTagIds, List.mem_append, h3]))
                  · exact Or.inl (Or.inr h4)
                  · exact Or.inr (hsp.2.1 y h5),
                fun y hy => by
                  simp only [allParaBIds, List.mem_append] at hy ⊢
                  rcases hy with (h1 | h2) | h3
                  · exact Or.inl h1
                  · exact Or.inr (hbdU_in y h2)
                  · exact Or.inr (hsp.2.2.1 y h3),
                fun y hy => by simp only [ownBoundIds] at hy ⊢; exact hsp.2.2.2 y hy,
                fun m y hy => Or.inl (by
                  simp only [capIds, capIdsArgs_append, capIdsArgs, List.append_assoc] at hy ⊢; exact hy)⟩
              simp [tagErase, tagEraseArgs_append, hpre, hargsU, hpost, heq_t.2]
          | _ => simp [tagErase] at heq_t
  | lamLin _ ih =>
      cases tt with
      | lamLin A' tb =>
        simp only [tagErase, DLALTerm.lamLin.injEq] at heq_t; rcases heq_t with ⟨rfl, htb⟩
        cases ht with
        | lamLin hb =>
          obtain ⟨tb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hb hs hf htb
          exact ⟨.lamLin A' tb', by simp [tagErase, h1], h2, h3, h4, h5, h6, h7, h8⟩
      | _ => simp [tagErase] at heq_t
  | appLinL _ ih =>
      cases tt with
      | appLin tf ta =>
        simp only [tagErase, DLALTerm.appLin.injEq] at heq_t
        cases ht with
        | appLin _ hf' _ =>
          obtain ⟨tf', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hf' hs.1 hf.1 heq_t.1
          refine ⟨.appLin tf' ta, by simp [tagErase, h1, heq_t.2], ⟨h2, hs.2⟩,
            ⟨h3, hf.2.1, fun y ha hb => hf.2.2.1 y (h5 y ha) hb, fun y ha hb => hf.2.2.2.1 y ha (h7 y hb),
             fun y ha hb => hf.2.2.2.2 y (h6 y ha) hb⟩, by simp [paraSlotCount] at h4 ⊢; omega,
            fun y hy => by simp only [allTagIds, List.mem_append] at hy ⊢; exact hy.imp (h5 y) id,
            fun y hy => by simp only [allParaBIds, List.mem_append] at hy ⊢; exact hy.imp (h6 y) id,
            fun y hy => by simp only [ownBoundIds, List.mem_append] at hy ⊢; exact hy.imp (h7 y) id,
            fun m y hy => by
              simp only [capIds, ownBoundIds, List.mem_append] at hy ⊢
              exact hy.elim (fun h => (h8 m y h).imp Or.inl Or.inl) (Or.inl ∘ Or.inr)⟩
      | _ => simp [tagErase] at heq_t
  | appLinR _ ih =>
      cases tt with
      | appLin tf ta =>
        simp only [tagErase, DLALTerm.appLin.injEq] at heq_t
        cases ht with
        | appLin _ _ ha' =>
          obtain ⟨ta', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih ha' hs.2 hf.2.1 heq_t.2
          refine ⟨.appLin tf ta', by simp [tagErase, h1, heq_t.1], ⟨hs.1, h2⟩,
            ⟨hf.1, h3, fun y ha hb => hf.2.2.1 y ha (h7 y hb), fun y ha hb => hf.2.2.2.1 y (h5 y ha) hb,
             fun y ha hb => hf.2.2.2.2 y ha (h6 y hb)⟩, by simp [paraSlotCount] at h4 ⊢; omega,
            fun y hy => by simp only [allTagIds, List.mem_append] at hy ⊢; exact hy.imp id (h5 y),
            fun y hy => by simp only [allParaBIds, List.mem_append] at hy ⊢; exact hy.imp id (h6 y),
            fun y hy => by simp only [ownBoundIds, List.mem_append] at hy ⊢; exact hy.imp id (h7 y),
            fun m y hy => by
              simp only [capIds, ownBoundIds, List.mem_append] at hy ⊢
              exact hy.elim (Or.inl ∘ Or.inl) (fun h => (h8 m y h).imp Or.inr Or.inr)⟩
      | _ => simp [tagErase] at heq_t
  | lamImp _ ih =>
      cases tt with
      | lamImp A' tb =>
        simp only [tagErase, DLALTerm.lamImp.injEq] at heq_t; rcases heq_t with ⟨rfl, htb⟩
        cases ht with
        | lamImp hb =>
          obtain ⟨tb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hb hs hf htb
          exact ⟨.lamImp A' tb', by simp [tagErase, h1], h2, h3, h4, h5, h6,
            fun y hy => by
              simp only [ownBoundIds, List.mem_append] at hy ⊢; exact hy.elim (h8 0 y) (Or.inr ∘ h7 y),
            fun m y hy => by
              simp only [capIds, ownBoundIds, List.mem_append] at hy ⊢; exact (h8 (m + 1) y hy).imp id Or.inr⟩
      | _ => simp [tagErase] at heq_t
  | appImpL _ ih =>
      cases tt with
      | appImp tf impSrc' a' ids =>
        simp only [tagErase, DLALTerm.appImp.injEq] at heq_t
        cases ht with
        | appImp hf' _ =>
          obtain ⟨tf', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hf' hs.1 hf.1 heq_t.1
          refine ⟨.appImp tf' impSrc' a' ids, by simp [tagErase, h1, heq_t.2.1, heq_t.2.2], ⟨h2, hs.2⟩,
            ⟨h3, fun y ha hb => hf.2 y ha (h7 y hb)⟩, h4,
            fun y hy => by simp only [allTagIds, List.mem_append] at hy ⊢; exact hy.imp id (h5 y), h6, h7,
            fun m y hy => by
              simp only [capIds, ownBoundIds, List.mem_append] at hy ⊢
              exact hy.elim (Or.inl ∘ Or.inl) (fun h => (h8 m y h).imp Or.inr id)⟩
      | _ => simp [tagErase] at heq_t
  | @paraArg pre u _ post b _ ih =>
      cases tt with
      | para tArgs tb bIds dead =>
        cases ht with | para hargs _ =>
          simp only [tagErase, DLALTerm.para.injEq] at heq_t
          obtain ⟨tPre, tX, tPost, rfl, hpre, hx, hpost⟩ := tagEraseArgs_split_append pre heq_t.1
          have htx : ∃ tu, tX = .inr tu ∧ tagErase tu = u := by
            cases tX with
            | inl _ => simp [tagEraseArgs] at hx
            | inr tu => simp [tagEraseArgs] at hx; exact ⟨tu, rfl, hx⟩
          obtain ⟨tu, rfl, htu⟩ := htx; rw [heq_t.1] at hargs
          obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre hargs
          cases htail with | consLin _ hu _ =>
            obtain ⟨tu', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (htu ▸ hu)
              (tagSizeInvArgs_inr_mem tPre hs.1) (tagFreshArgs_inr_mem tPre hf.1) htu
            have hrep := tagArgs_replace_inr tPre tu tu' tPost hs.1 hf.1 h2 h3 h5 h6 h7
            have hsub := tagArgs_replace_subsets tPre tu tu' tPost h5 h6 h7
            have hpsc : paraSlotCount.paraSlotCountArgs (tPre ++ .inr tu' :: tPost) ≤
                paraSlotCount.paraSlotCountArgs (tPre ++ .inr tu :: tPost) := by
              simp only [paraSlotCountArgs_append, paraSlotCount.paraSlotCountArgs]; omega
            have hslot_eq : slotOrigSum orig (tPre ++ .inr tu' :: tPost) =
                slotOrigSum orig (tPre ++ .inr tu :: tPost) := by
              simp [slotOrigSum_append, slotOrigSum]
            refine ⟨.para (tPre ++ .inr tu' :: tPost) tb bIds dead,
              by simp [tagErase, tagEraseArgs_append, tagEraseArgs, hpre, h1, hpost, heq_t.2],
              ⟨hrep.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, by simpa [hslot_eq] using hs.2.2.2.2⟩,
              ⟨hrep.2, fun y ha hb => hf.2 y ha (hsub.2.1 y hb)⟩, by simp only [paraSlotCount] at hpsc ⊢; omega,
              fun y hy => by simp only [allTagIds, List.mem_append] at hy ⊢; exact hy.imp id (hsub.1 y),
              fun y hy => by simp only [allParaBIds, List.mem_append] at hy ⊢; exact hy.imp id (hsub.2.1 y),
              fun y hy => by simp only [ownBoundIds] at hy ⊢; exact hsub.2.2 y hy,
              fun m y hy => by
                simp only [capIds, ownBoundIds] at hy ⊢
                exact capIdsArgs_replace_inr m tPre tu tu' tPost (h8 m) y hy⟩
      | _ => simp [tagErase] at heq_t
  | tLam _ ih =>
      cases tt with
      | tLam tb =>
        simp only [tagErase, DLALTerm.tLam.injEq] at heq_t
        cases ht with
        | tLam hb =>
          obtain ⟨tb', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hb hs hf heq_t
          exact ⟨.tLam tb', by simp [tagErase, h1], h2, h3, h4, h5, h6, h7, h8⟩
      | _ => simp [tagErase] at heq_t
  | tApp _ ih =>
      cases tt with
      | tApp tf B' =>
        simp only [tagErase, DLALTerm.tApp.injEq] at heq_t; rcases heq_t with ⟨htf, rfl⟩
        cases ht with
        | tApp hf' =>
          obtain ⟨tf', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hf' hs hf htf
          exact ⟨.tApp tf' B', by simp [tagErase, h1], h2, h3, h4, h5, h6, h7, h8⟩
      | _ => simp [tagErase] at heq_t

mutual
  /-- Build an origin-tagged `TagTerm` together with its extended origin table `acc'`. -/
  def tagInitAux (t : DLALTerm) (acc : List DLALTerm) : TagTerm × List DLALTerm :=
    match t with
    | .var i => (.var i, acc)
    | .lamLin A b => let r := tagInitAux b acc; (.lamLin A r.1, r.2)
    | .appLin f a => let rf := tagInitAux f acc; let ra := tagInitAux a rf.2; (.appLin rf.1 ra.1, ra.2)
    | .lamImp A b => let r := tagInitAux b acc; (.lamImp A r.1, r.2)
    | .appImp f s a => let rf := tagInitAux f acc; (.appImp rf.1 s a [rf.2.length], rf.2 ++ [a])
    | .para args b => let ra := tagInitArgsAux args acc; (.para ra.1 b [ra.2.length] [], ra.2 ++ [b])
    | .tLam b => let r := tagInitAux b acc; (.tLam r.1, r.2)
    | .tApp f B => let r := tagInitAux f acc; (.tApp r.1 B, r.2)

  /-- Spine-wise origin-tagging builder `tagInitArgsAux`. -/
  def tagInitArgsAux (as : List (Sum Nat DLALTerm)) (acc : List DLALTerm) :
      List (Sum (Nat × List Nat) TagTerm) × List DLALTerm :=
    match as with
    | [] => ([], acc)
    | .inl j :: rest =>
        let rr := tagInitArgsAux rest acc
        (.inl (j, []) :: rr.1, rr.2)
    | .inr u :: rest =>
        let ru := tagInitAux u acc
        let rr := tagInitArgsAux rest ru.2
        (.inr ru.1 :: rr.1, rr.2)
end

/-- `origSum` of a singleton index `[idx]` when `orig[idx]? = some x`. -/
private theorem origSum_singleton {orig : List DLALTerm} {idx : Nat} {x : DLALTerm}
    (h : orig[idx]? = some x) : origSum orig [idx] = fullSize x := by
  simp [origSum, h]

/-- `ListDisj` from strict disjoint index intervals `[a, b)` and `[c, d)` with `b ≤ c`. -/
private theorem listDisj_of_bounds {xs ys : List Nat} {lo mid hi : Nat}
    (hx : ∀ z, z ∈ xs → lo ≤ z ∧ z < mid) (hy : ∀ z, z ∈ ys → mid ≤ z ∧ z < hi) :
    ListDisj xs ys := fun z hzx hzy => by
  have := (hx z hzx).2; have := (hy z hzy).1; omega

/-- `capIds m` is always a subset of `allTagIds`. -/
private theorem capIds_sub_allTagIds :
    (∀ (tt : TagTerm) (m y : Nat), y ∈ capIds m tt → y ∈ allTagIds tt) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (m y : Nat),
      y ∈ capIdsArgs m as → y ∈ allTagIdsArgs as) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ h; simp [capIds] at h
  · intro _ _ ih m y h; exact ih m y h
  · intro _ _ ihf iha m y h; simp only [capIds, allTagIds, List.mem_append] at h ⊢
    exact h.imp (ihf m y) (iha m y)
  · intro _ _ ih m y h; exact ih (m + 1) y h
  · intro _ src _ _ ih m y h; simp only [capIds, allTagIds, List.mem_append] at h ⊢
    rcases h with hsrc | hf
    · cases src with
      | none => simp at hsrc
      | some j => by_cases hjk : j = m <;> simp_all
    · exact Or.inr (ih m y hf)
  · intro _ _ _ _ ihas m y h; simp only [allTagIds, List.mem_append]; exact Or.inr (ihas m y h)
  · intro _ ih m y h; exact ih m y h
  · intro _ _ ih m y h; exact ih m y h
  · intro _ _ h; simp [capIdsArgs] at h
  · intro j _ _ ihas m y h; simp only [capIdsArgs, allTagIdsArgs, List.mem_append] at h ⊢
    rcases h with hp | hxs
    · by_cases hjk : j = m <;> simp_all
    · exact Or.inr (ihas m y hxs)
  · intro _ _ ihu ihas m y h; simp only [capIdsArgs, allTagIdsArgs, List.mem_append] at h ⊢
    exact h.imp (ihu m y) (ihas m y)

/-- `ownBoundIds` is always a subset of `allTagIds`. -/
private theorem ownBoundIds_sub_allTagIds :
    (∀ (tt : TagTerm) (y : Nat), y ∈ ownBoundIds tt → y ∈ allTagIds tt) ∧
    (∀ (as : List (Sum (Nat × List Nat) TagTerm)) (y : Nat),
      y ∈ ownBoundIdsArgs as → y ∈ allTagIdsArgs as) := by
  refine tagTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ hy; exact hy
  · intro _ _ ih y hy; exact ih y hy
  · intro _ _ ihf iha y hy; simp only [ownBoundIds, allTagIds, List.mem_append] at hy ⊢
    exact hy.imp (ihf y) (iha y)
  · intro _ b ih y hy; simp only [ownBoundIds, allTagIds, List.mem_append] at hy ⊢
    exact hy.elim (capIds_sub_allTagIds.1 b 0 y) (ih y)
  · intro _ _ _ _ ih y hy; exact List.mem_append_right _ (ih y hy)
  · intro _ _ _ _ ihas y hy; simp only [allTagIds, List.mem_append]
    exact Or.inr (ihas y hy)
  · intro _ ih y hy; exact ih y hy
  · intro _ _ ih y hy; exact ih y hy
  · intro _ hy; exact hy
  · intro _ _ _ ihas y hy; exact List.mem_append_right _ (ihas y hy)
  · intro _ _ ihu ihas y hy; simp only [ownBoundIdsArgs, allTagIdsArgs, List.mem_append] at hy ⊢
    exact hy.imp (ihu y) (ihas y)

/-- Invariant satisfied by `tagInitAux` and `tagInitArgsAux` across origin-table extension. -/
private theorem tagInitAux_spec :
    (∀ (t : DLALTerm) (acc : List DLALTerm),
      let r := tagInitAux t acc
      tagErase r.1 = t ∧ (∃ suf, r.2 = acc ++ suf) ∧
      (∀ z, z ∈ allTagIds r.1 → acc.length ≤ z ∧ z < r.2.length) ∧
      (∀ z, z ∈ allParaBIds r.1 → acc.length ≤ z ∧ z < r.2.length) ∧
      paraSlotCount r.1 = inlCount0 t ∧
      (r.2.map fullSize).sum = (acc.map fullSize).sum + box1BodySum t ∧
      (∀ ext, TagSizeInv (r.2 ++ ext) r.1) ∧ TagFresh r.1) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (acc : List DLALTerm),
      let r := tagInitArgsAux as acc
      tagEraseArgs r.1 = as ∧ (∃ suf, r.2 = acc ++ suf) ∧
      (∀ z, z ∈ allTagIdsArgs r.1 → acc.length ≤ z ∧ z < r.2.length) ∧
      (∀ z, z ∈ allParaBIdsArgs r.1 → acc.length ≤ z ∧ z < r.2.length) ∧
      paraSlotCount.paraSlotCountArgs r.1 = inlCount0Args as ∧
      (r.2.map fullSize).sum = (acc.map fullSize).sum + box1BodySumArgs as ∧
      (∀ ext, TagSizeInvArgs (r.2 ++ ext) r.1) ∧ TagFreshArgs r.1) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i acc
    refine ⟨rfl, ⟨[], by simp [tagInitAux]⟩, fun _ h => by simp [tagInitAux, allTagIds] at h,
      fun _ h => by simp [tagInitAux, allParaBIds] at h, rfl,
      by simp [tagInitAux, box1BodySum], fun _ => trivial, trivial⟩
  · intro _ _ ih acc
    simpa [tagInitAux, tagErase, allTagIds, allParaBIds, paraSlotCount, inlCount0, box1BodySum,
      TagSizeInv, TagFresh] using ih acc
  · intro f a ihf iha acc
    obtain ⟨hf1, ⟨sf, hsf⟩, hf3, hf4, hf5, hf6, hf7, hf8⟩ := ihf acc
    obtain ⟨ha1, ⟨sa, hsa⟩, ha3, ha4, ha5, ha6, ha7, ha8⟩ := iha (tagInitAux f acc).2
    have hlf : acc.length ≤ (tagInitAux f acc).2.length := by rw [hsf, List.length_append]; omega
    have hla : (tagInitAux f acc).2.length ≤ (tagInitAux a (tagInitAux f acc).2).2.length := by
      rw [hsa, List.length_append]; omega
    have hdisj1 := listDisj_of_bounds hf3 (fun z hz => ha3 z (ownBoundIds_sub_allTagIds.1 _ z hz))
    have hdisj2 := listDisj_symm (listDisj_of_bounds (fun z hz => hf3 z (ownBoundIds_sub_allTagIds.1 _ z hz)) ha3)
    have hdisj3 := listDisj_of_bounds hf4 ha4
    simp only [tagInitAux]
    refine ⟨by simp [tagErase, hf1, ha1], ⟨sf ++ sa, by rw [hsa, hsf, List.append_assoc]⟩,
      fun z hz => by
        simp only [allTagIds, List.mem_append] at hz
        rcases hz with hz | hz
        · exact ⟨(hf3 z hz).1, by have := (hf3 z hz).2; omega⟩
        · exact ⟨by have := (ha3 z hz).1; omega, (ha3 z hz).2⟩,
      fun z hz => by
        simp only [allParaBIds, List.mem_append] at hz
        rcases hz with hz | hz
        · exact ⟨(hf4 z hz).1, by have := (hf4 z hz).2; omega⟩
        · exact ⟨by have := (ha4 z hz).1; omega, (ha4 z hz).2⟩,
      by simp [paraSlotCount, inlCount0, hf5, ha5],
      by simp [box1BodySum, ha6, hf6, Nat.add_assoc],
      fun ext => ⟨by rw [hsa, List.append_assoc]; exact hf7 (sa ++ ext), ha7 ext⟩,
      ⟨hf8, ha8, hdisj1, hdisj2, hdisj3⟩⟩
  · intro _ _ ih acc
    simpa [tagInitAux, tagErase, allTagIds, allParaBIds, paraSlotCount, inlCount0, box1BodySum,
      TagSizeInv, TagFresh] using ih acc
  · intro f _ a ihf _ acc
    obtain ⟨hf1, ⟨sf, hsf⟩, hf3, hf4, hf5, hf6, hf7, hf8⟩ := ihf acc
    have hlf : acc.length ≤ (tagInitAux f acc).2.length := by rw [hsf, List.length_append]; omega
    have hdisj : ListDisj [(tagInitAux f acc).2.length] (ownBoundIds (tagInitAux f acc).1) := by
      intro z hz1 hz2; simp at hz1; subst hz1
      have := (hf3 _ (ownBoundIds_sub_allTagIds.1 _ _ hz2)).2; omega
    simp only [tagInitAux]
    refine ⟨by simp [tagErase, hf1], ⟨sf ++ [a], by simp [hsf, List.append_assoc]⟩,
      fun z hz => by
        simp only [allTagIds, List.mem_append, List.mem_singleton, List.length_append,
          List.length_singleton] at hz ⊢
        rcases hz with rfl | hz
        · omega
        · exact ⟨(hf3 z hz).1, by have := (hf3 z hz).2; omega⟩,
      fun z hz => by
        simp only [allParaBIds, List.length_append, List.length_singleton] at hz ⊢
        exact ⟨(hf4 z hz).1, by have := (hf4 z hz).2; omega⟩,
      by simp [paraSlotCount, inlCount0, hf5],
      by simp [box1BodySum, hf6, List.map_append, List.sum_append, Nat.add_assoc],
      fun ext => by
        have hget : ((tagInitAux f acc).2 ++ [a] ++ ext)[(tagInitAux f acc).2.length]? = some a := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        refine ⟨by simpa [List.append_assoc] using hf7 ([a] ++ ext), by simp,
          fun x hx => by simp at hx; subst hx; simp, ?_⟩
        rw [origSum_singleton hget]; exact Nat.le_refl _,
      ⟨hf8, hdisj⟩⟩
  · intro args b ihas _ acc
    obtain ⟨ha1, ⟨sa, hsa⟩, ha3, ha4, ha5, ha6, ha7, ha8⟩ := ihas acc
    have hla : acc.length ≤ (tagInitArgsAux args acc).2.length := by rw [hsa, List.length_append]; omega
    have hdisj : ListDisj [(tagInitArgsAux args acc).2.length] (allParaBIdsArgs (tagInitArgsAux args acc).1) := by
      intro z hz1 hz2; simp at hz1; subst hz1; have := (ha4 _ hz2).2; omega
    simp only [tagInitAux]
    refine ⟨by simp [tagErase, ha1], ⟨sa ++ [b], by simp [hsa, List.append_assoc]⟩,
      fun z hz => by
        simp only [allTagIds, List.flatten_nil, List.append_nil, List.mem_append,
          List.mem_singleton, List.length_append, List.length_singleton] at hz ⊢
        rcases hz with rfl | hz
        · omega
        · exact ⟨(ha3 z hz).1, by have := (ha3 z hz).2; omega⟩,
      fun z hz => by
        simp only [allParaBIds, List.mem_append, List.mem_singleton, List.length_append,
          List.length_singleton] at hz ⊢
        rcases hz with rfl | hz
        · omega
        · exact ⟨(ha4 z hz).1, by have := (ha4 z hz).2; omega⟩,
      by simp [paraSlotCount, inlCount0, ha5],
      by simp [box1BodySum, ha6, List.map_append, List.sum_append, Nat.add_assoc],
      fun ext => by
        have hget :
            ((tagInitArgsAux args acc).2 ++ [b] ++ ext)[(tagInitArgsAux args acc).2.length]? =
              some b := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        refine ⟨by simpa [List.append_assoc] using ha7 ([b] ++ ext), by simp,
          fun x hx => by simp at hx; subst hx; simp, fun _ h => by simp at h, ?_⟩
        rw [origSum_singleton hget]; exact Nat.le_add_right _ _,
      ⟨ha8, hdisj⟩⟩
  · intro _ ih acc
    simpa [tagInitAux, tagErase, allTagIds, allParaBIds, paraSlotCount, inlCount0, box1BodySum,
      TagSizeInv, TagFresh] using ih acc
  · intro _ _ ih acc
    simpa [tagInitAux, tagErase, allTagIds, allParaBIds, paraSlotCount, inlCount0, box1BodySum,
      TagSizeInv, TagFresh] using ih acc
  · intro acc
    refine ⟨rfl, ⟨[], by simp [tagInitArgsAux]⟩, fun _ h => by simp [tagInitArgsAux, allTagIdsArgs] at h,
      fun _ h => by simp [tagInitArgsAux, allParaBIdsArgs] at h, rfl,
      by simp [tagInitArgsAux, box1BodySumArgs], fun _ => trivial, trivial⟩
  · intro j _ ihas acc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ihas acc
    simp only [tagInitArgsAux, tagEraseArgs, allTagIdsArgs, allParaBIdsArgs,
      paraSlotCount.paraSlotCountArgs, inlCount0Args, box1BodySumArgs, TagSizeInvArgs, TagFreshArgs]
    exact ⟨congrArg (Sum.inl j :: ·) h1, h2, h3, h4, congrArg (1 + ·) h5, h6,
      fun ext => ⟨List.nodup_nil, fun _ h => by simp at h, h7 ext⟩, h8⟩
  · intro u as ihu ihas acc
    obtain ⟨hu1, ⟨su, hsu⟩, hu3, hu4, hu5, hu6, hu7, hu8⟩ := ihu acc
    obtain ⟨ha1, ⟨sa, hsa⟩, ha3, ha4, ha5, ha6, ha7, ha8⟩ := ihas (tagInitAux u acc).2
    have hlu : acc.length ≤ (tagInitAux u acc).2.length := by rw [hsu, List.length_append]; omega
    have hla : (tagInitAux u acc).2.length ≤ (tagInitArgsAux as (tagInitAux u acc).2).2.length := by
      rw [hsa, List.length_append]; omega
    have hdisj1 := listDisj_of_bounds hu3 (fun z hz => ha3 z (ownBoundIds_sub_allTagIds.2 _ z hz))
    have hdisj2 := listDisj_symm (listDisj_of_bounds (fun z hz => hu3 z (ownBoundIds_sub_allTagIds.1 _ z hz)) ha3)
    have hdisj3 := listDisj_of_bounds hu4 ha4
    simp only [tagInitArgsAux]
    refine ⟨by simp [tagEraseArgs, hu1, ha1], ⟨su ++ sa, by rw [hsa, hsu, List.append_assoc]⟩,
      fun z hz => by
        simp only [allTagIdsArgs, List.mem_append] at hz
        rcases hz with hz | hz
        · exact ⟨(hu3 z hz).1, by have := (hu3 z hz).2; omega⟩
        · exact ⟨by have := (ha3 z hz).1; omega, (ha3 z hz).2⟩,
      fun z hz => by
        simp only [allParaBIdsArgs, List.mem_append] at hz
        rcases hz with hz | hz
        · exact ⟨(hu4 z hz).1, by have := (hu4 z hz).2; omega⟩
        · exact ⟨by have := (ha4 z hz).1; omega, (ha4 z hz).2⟩,
      by simp [paraSlotCount.paraSlotCountArgs, inlCount0Args, hu5, ha5],
      by simp [box1BodySumArgs, ha6, hu6, Nat.add_assoc],
      fun ext => ⟨by rw [hsa, List.append_assoc]; exact hu7 (sa ++ ext), ha7 ext⟩,
      ⟨hu8, ha8, hdisj1, hdisj2, hdisj3⟩⟩

/-- Multi-step depth-`0` reduction count `StepAt0N`. -/
inductive StepAt0N : DLALTerm → Nat → DLALTerm → Prop where
  | refl (t : DLALTerm) : StepAt0N t 0 t
  | head {t u v : DLALTerm} {n : Nat} : StepAt0 t u → StepAt0N u n v → StepAt0N t (n + 1) v

/-- Every `StepAt0N` sequence embeds into `DLALStepsN` with exact step count. -/
theorem stepAt0N_to_dlalStepsN {t t' : DLALTerm} {n : Nat} (h : StepAt0N t n t') :
    DLALStepsN t n t' := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (stepAt0_to_dlalStep hs) ih

/-- Depth-`0` quadratic bound: any `n`-step `StepAt0N` sequence starting from a well-typed term `t`
ends at `u` satisfying `n + size0 u ≤ size0 t`, `n + box1BodySum u + 2 * size0 u ≤ (fullSize t + 2) ^ 2`. -/
theorem dlalStepsN_stepAt0_bound {Γ : ImpCtx} {Δ : LinCtx} {t u : DLALTerm} {A : DLALType} {n : Nat}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0N t n u) :
    n + size0 u ≤ size0 t ∧ n + box1BodySum u + 2 * size0 u ≤ (fullSize t + 2) ^ 2 := by
  let r := tagInitAux t []
  have hsp := tagInitAux_spec.1 t []
  have horig : (r.2.map fullSize).sum = box1BodySum t := by simpa using hsp.2.2.2.2.2.1
  have hinv₀ : TagSizeInv r.2 r.1 := by simpa using hsp.2.2.2.2.2.2.1 []
  have hfr₀ : TagFresh r.1 := hsp.2.2.2.2.2.2.2
  have hpsc₀ : paraSlotCount r.1 = inlCount0 t := hsp.2.2.2.2.1
  have hwalk : ∀ {k : Nat} {a b : DLALTerm}, StepAt0N a k b →
      ∀ {ta : TagTerm}, HasDLALType Γ Δ (tagErase ta) A → tagErase ta = a →
      TagSizeInv r.2 ta → TagFresh ta →
      k + size0 b ≤ size0 a ∧ ∃ tb, tagErase tb = b ∧ TagSizeInv r.2 tb ∧ TagFresh tb ∧
        paraSlotCount tb ≤ paraSlotCount ta := by
    intro k a b hseq
    induction hseq with
    | refl _ =>
        intro ta _ heq hsi hfi; exact ⟨by omega, ta, heq, hsi, hfi, Nat.le_refl _⟩
    | @head a₁ a₂ a₃ m hs1 _ ih =>
        intro ta hta heq hsi hfi
        have hdec := stepAt0_decreases_size0 hta (heq.symm ▸ hs1)
        rw [heq] at hdec
        obtain ⟨ta', heq', hsi', hfi', hpsc', _⟩ := stepAt0_tag_lift hta hsi hfi (heq.symm ▸ hs1)
        have hta' : HasDLALType Γ Δ (tagErase ta') A :=
          heq'.symm ▸ dlalStep_preserves_typing hta (stepAt0_to_dlalStep (heq.symm ▸ hs1))
        obtain ⟨hm, tb, heqb, hsib, hfib, hpscb⟩ := ih hta' heq' hsi' hfi'
        exact ⟨by omega, tb, heqb, hsib, hfib, Nat.le_trans hpscb hpsc'⟩
  obtain ⟨hsz, tb, heqb, hsib, hfib, hpscb⟩ :=
    hwalk hs (hsp.1.symm ▸ ht) hsp.1 hinv₀ hfr₀
  have hbox := box1BodySum_le_tag hsib hfib
  rw [heqb, horig] at hbox
  have hmul : (size0 u + paraSlotCount tb) * box1BodySum t ≤ (size0 t + inlCount0 t) * box1BodySum t :=
    Nat.mul_le_mul_right _ (by omega)
  have hfull := fullSize_eq_split.1 t
  have ham := four_mul_le_sq (size0 t + inlCount0 t + 2) (box1BodySum t + 2)
  have hsq : (size0 t + inlCount0 t + 2 + (box1BodySum t + 2)) *
      (size0 t + inlCount0 t + 2 + (box1BodySum t + 2)) ≤
      (2 * (fullSize t + 2)) * (2 * (fullSize t + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4sq : (2 * (fullSize t + 2)) * (2 * (fullSize t + 2)) = 4 * ((fullSize t + 2) ^ 2) := by
    calc (2 * (fullSize t + 2)) * (2 * (fullSize t + 2))
        = 2 * ((fullSize t + 2) * (2 * (fullSize t + 2))) := Nat.mul_assoc _ _ _
      _ = 2 * (2 * ((fullSize t + 2) * (fullSize t + 2))) := by rw [Nat.mul_left_comm (fullSize t + 2) 2]
      _ = 4 * ((fullSize t + 2) ^ 2) := by rw [Nat.pow_two, ← Nat.mul_assoc]
  have hmul2 : (size0 t + inlCount0 t + 2) * (box1BodySum t + 2) =
      (size0 t + inlCount0 t) * box1BodySum t + 2 * (size0 t + inlCount0 t) + 2 * box1BodySum t + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  exact ⟨hsz, by omega⟩

end PNP.DualLightAffineLogic
