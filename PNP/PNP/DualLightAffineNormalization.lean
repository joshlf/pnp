/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DualLightAffineNormalizationCore

/-!
# Dual Light Affine Logic (`DLAL`): Polynomial Normalization & Church–Rosser Confluence

This file proves the Baillot–Terui polynomial-time normalization theorem, strong normalization,
and Church–Rosser confluence for Dual Light Affine Logic (`DLAL`), building on
`PNP.DualLightAffineLogicCore` and `PNP.DualLightAffineNormalizationCore`:

- Patrick Baillot and Kazushige Terui (*LICS 2004* / *Information & Computation* 207(1):41–62,
  2009), *"Light types for polynomial time computation in lambda calculus"*;
- Jean-Yves Girard (1998), *Light Linear Logic*, and Andrea Asperti–Luca Roversi (2002),
  *Intuitionistic Light Affine Logic*;
- Yves Lafont (2004), *Soft Linear Logic and Polynomial Time*;
- Olivier Laurent's Coq `Yalla` style and Sebastien Heraud–David Nowak (*ITP 2011*, Coq
  `bellantonicook`).

## Contents
1. **Stratified Depth-`d` Polynomial Normalization**: `findStepAt0?`, `normalizeDepth`, and
   `dlal_poly_normalization` (`n ≤ (fullSize t + 2) ^ (2 ^ (boxDepth t + 1))`).
2. **Strong Normalization & Church–Rosser Confluence**: `dlal_strong_normalization`,
   `dlalStep_local_confluent`, `dlal_confluent`, and `dlal_unique_nf`.
-/

namespace PNP.DualLightAffineLogic

/-! ## Section 1: Depth-`0` Normalizer & Stratified Polynomial Normalization -/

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

/-- `DLALStepsN` congruence under linear abstraction `lamLin`. -/
theorem dlalStepsN_lamLin {A : DLALType} {b b' : DLALTerm} {n : Nat}
    (h : DLALStepsN b n b') : DLALStepsN (.lamLin A b) n (.lamLin A b') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.lamLin hs) ih

/-- `DLALStepsN` congruence under left linear application `appLinL`. -/
theorem dlalStepsN_appLinL {f f' a : DLALTerm} {n : Nat}
    (h : DLALStepsN f n f') : DLALStepsN (.appLin f a) n (.appLin f' a) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appLinL hs) ih

/-- `DLALStepsN` congruence under right linear application `appLinR`. -/
theorem dlalStepsN_appLinR {f a a' : DLALTerm} {n : Nat}
    (h : DLALStepsN a n a') : DLALStepsN (.appLin f a) n (.appLin f a') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appLinR hs) ih

/-- `DLALStepsN` congruence under intuitionistic abstraction `lamImp`. -/
theorem dlalStepsN_lamImp {A : DLALType} {b b' : DLALTerm} {n : Nat}
    (h : DLALStepsN b n b') : DLALStepsN (.lamImp A b) n (.lamImp A b') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.lamImp hs) ih

/-- `DLALStepsN` congruence under intuitionistic function `appImpL`. -/
theorem dlalStepsN_appImpL {f f' : DLALTerm} {impSrc : Option Nat} {a : DLALTerm} {n : Nat}
    (h : DLALStepsN f n f') : DLALStepsN (.appImp f impSrc a) n (.appImp f' impSrc a) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appImpL hs) ih

/-- `DLALStepsN` congruence under intuitionistic argument `appImpR`. -/
theorem dlalStepsN_appImpR {f : DLALTerm} {impSrc : Option Nat} {a a' : DLALTerm} {n : Nat}
    (h : DLALStepsN a n a') : DLALStepsN (.appImp f impSrc a) n (.appImp f impSrc a') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.appImpR hs) ih

/-- `DLALStepsN` congruence under a `para` linear argument slot. -/
theorem dlalStepsN_paraArg (pre : List (Sum Nat DLALTerm)) {u u' : DLALTerm}
    (post : List (Sum Nat DLALTerm)) (b : DLALTerm) {n : Nat} (h : DLALStepsN u n u') :
    DLALStepsN (.para (pre ++ .inr u :: post) b) n (.para (pre ++ .inr u' :: post) b) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.paraArg pre post b hs) ih

/-- `DLALStepsN` congruence under `para` body `paraBody`. -/
theorem dlalStepsN_paraBody {args : List (Sum Nat DLALTerm)} {b b' : DLALTerm} {n : Nat}
    (h : DLALStepsN b n b') : DLALStepsN (.para args b) n (.para args b') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.paraBody hs) ih

/-- `DLALStepsN` congruence under type abstraction `tLam`. -/
theorem dlalStepsN_tLam {b b' : DLALTerm} {n : Nat}
    (h : DLALStepsN b n b') : DLALStepsN (.tLam b) n (.tLam b') := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.tLam hs) ih

/-- `DLALStepsN` congruence under type application `tApp`. -/
theorem dlalStepsN_tApp {f f' : DLALTerm} {B : DLALType} {n : Nat}
    (h : DLALStepsN f n f') : DLALStepsN (.tApp f B) n (.tApp f' B) := by
  induction h with
  | refl _ => exact .refl _
  | head hs _ ih => exact .head (.tApp hs) ih

/-- `StepAt0`-normality predicate (no depth-`0` redex anywhere at modal depth `0`). -/
def IsStep0Normal (t : DLALTerm) : Prop := ∀ t', ¬ StepAt0 t t'

/-- Spine-wise `StepAt0`-normality predicate for `para` argument lists. -/
def IsStep0NormalArgs (args : List (Sum Nat DLALTerm)) : Prop :=
  ∀ x ∈ args, match x with
    | .inl _ => True
    | .inr u => (∀ argsU bu, u ≠ .para argsU bu) ∧ IsStep0Normal u

/-- Combinator selecting a `StepAt0` step for `appLin f a` from precomputed subterm steps `rf, ra`. -/
private def findAppLinStep (f a : DLALTerm) (rf ra : Option DLALTerm) : Option DLALTerm :=
  match f with
  | .lamLin _ b => some (substLin0 a b)
  | _ =>
      match rf with
      | some f' => some (.appLin f' a)
      | none => ra.map (.appLin f)

/-- Combinator selecting a `StepAt0` step for `appImp f impSrc a` from function step `rf`. -/
private def findAppImpStep (f : DLALTerm) (impSrc : Option Nat) (a : DLALTerm)
    (rf : Option DLALTerm) : Option DLALTerm :=
  match f with
  | .lamImp _ b => some (substImp0 impSrc a b)
  | _ => rf.map (fun f' => .appImp f' impSrc a)

/-- Combinator selecting a `StepAt0` step for `tApp f B` from function step `rf`. -/
private def findTAppStep (f : DLALTerm) (B : DLALType) (rf : Option DLALTerm) : Option DLALTerm :=
  match f with
  | .tLam b => some (tySubstTermTop B b)
  | _ => rf.map (.tApp · B)

mutual
  /-- Find the leftmost depth-`0` redex contractum inside `t`, if one exists. -/
  def findStepAt0? : DLALTerm → Option DLALTerm
    | .var _ => none
    | .lamLin A b => (findStepAt0? b).map (.lamLin A)
    | .appLin f a => findAppLinStep f a (findStepAt0? f) (findStepAt0? a)
    | .lamImp A b => (findStepAt0? b).map (.lamImp A)
    | .appImp f impSrc a => findAppImpStep f impSrc a (findStepAt0? f)
    | .para args b => findParaStep0 b [] args
    | .tLam b => (findStepAt0? b).map .tLam
    | .tApp f B => findTAppStep f B (findStepAt0? f)

  /-- Scan a `para` argument spine `pre ++ xs` for a `betaParaPara` or depth-`0` argument step. -/
  def findParaStep0 (b : DLALTerm) (pre : List (Sum Nat DLALTerm)) :
      List (Sum Nat DLALTerm) → Option DLALTerm
    | [] => none
    | .inl k :: rest => findParaStep0 b (pre ++ [.inl k]) rest
    | .inr u :: rest =>
        match u with
        | .para argsU bu => some (.para (pre ++ argsU ++ rest) (paraMergeLin pre.length argsU.length bu b))
        | _ =>
            match findStepAt0? u with
            | some u' => some (.para (pre ++ .inr u' :: rest) b)
            | none => findParaStep0 b (pre ++ [.inr u]) rest
end

private theorem findAppLinStep_sound {f a t' : DLALTerm} {rf ra : Option DLALTerm}
    (hf : ∀ f', rf = some f' → StepAt0 f f') (ha : ∀ a', ra = some a' → StepAt0 a a')
    (h : findAppLinStep f a rf ra = some t') : StepAt0 (.appLin f a) t' := by
  cases f with
  | lamLin A b => simp only [findAppLinStep, Option.some.injEq] at h; subst h; exact .step0 .betaLin
  | var _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppLinStep] at h
      cases rf with
      | some f' => simp only [Option.some.injEq] at h; subst h; exact .appLinL (hf _ rfl)
      | none =>
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨a', ha', rfl⟩; exact .appLinR (ha _ ha')

private theorem findAppImpStep_sound {f a t' : DLALTerm} {impSrc : Option Nat} {rf : Option DLALTerm}
    (hf : ∀ f', rf = some f' → StepAt0 f f')
    (h : findAppImpStep f impSrc a rf = some t') : StepAt0 (.appImp f impSrc a) t' := by
  cases f with
  | lamImp A b => simp only [findAppImpStep, Option.some.injEq] at h; subst h; exact .step0 .betaImp
  | var _ | lamLin _ _ | appLin _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppImpStep] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨f', hf', rfl⟩; exact .appImpL (hf _ hf')

private theorem findTAppStep_sound {f t' : DLALTerm} {B : DLALType} {rf : Option DLALTerm}
    (hf : ∀ f', rf = some f' → StepAt0 f f')
    (h : findTAppStep f B rf = some t') : StepAt0 (.tApp f B) t' := by
  cases f with
  | tLam b => simp only [findTAppStep, Option.some.injEq] at h; subst h; exact .step0 .betaForall
  | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tApp _ _ =>
      dsimp only [findTAppStep] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨f', hf', rfl⟩; exact .tApp (hf _ hf')

mutual
  /-- Soundness of `findStepAt0?`: every returned contractum is a valid `StepAt0` step. -/
  theorem findStepAt0?_sound : ∀ {t t' : DLALTerm}, findStepAt0? t = some t' → StepAt0 t t'
    | .var _, _, h => by simp [findStepAt0?] at h
    | .lamLin A b, t', h => by
        dsimp only [findStepAt0?] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb, rfl⟩; exact .lamLin (findStepAt0?_sound hb)
    | .appLin f a, t', h =>
        findAppLinStep_sound (fun _ hf => findStepAt0?_sound hf) (fun _ ha => findStepAt0?_sound ha) h
    | .lamImp A b, t', h => by
        dsimp only [findStepAt0?] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb, rfl⟩; exact .lamImp (findStepAt0?_sound hb)
    | .appImp f impSrc a, t', h =>
        findAppImpStep_sound (fun _ hf => findStepAt0?_sound hf) h
    | .para args b, t', h => findParaStep0_sound (pre := []) h
    | .tLam b, t', h => by
        dsimp only [findStepAt0?] at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb, rfl⟩; exact .tLam (findStepAt0?_sound hb)
    | .tApp f B, t', h =>
        findTAppStep_sound (fun _ hf => findStepAt0?_sound hf) h

  /-- Soundness of `findParaStep0`: any `some t'` returned scanning `xs` steps `.para (pre ++ xs) b`. -/
  theorem findParaStep0_sound :
      ∀ {b : DLALTerm} {pre xs : List (Sum Nat DLALTerm)} {t' : DLALTerm},
        findParaStep0 b pre xs = some t' → StepAt0 (.para (pre ++ xs) b) t'
    | _, _, [], _, h => by simp [findParaStep0] at h
    | b, pre, .inl k :: rest, t', h => by
        have h' := findParaStep0_sound (b := b) (pre := pre ++ [.inl k]) (xs := rest) h
        simpa [List.append_assoc] using h'
    | b, pre, .inr u :: rest, t', h => by
        cases u with
        | para argsU bu =>
            simp only [findParaStep0, Option.some.injEq] at h; subst h
            exact .step0 (.betaParaPara pre argsU bu rest b)
        | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ =>
            dsimp only [findParaStep0] at h
            cases hu : findStepAt0? _ with
            | some u' =>
                rw [hu] at h; simp only [Option.some.injEq] at h; subst h
                exact .paraArg pre rest b (findStepAt0?_sound hu)
            | none =>
                rw [hu] at h
                have h' := findParaStep0_sound (b := b) (pre := pre ++ [.inr _]) (xs := rest) h
                simpa [List.append_assoc] using h'
end

private theorem findAppLinStep_none {f a : DLALTerm} {rf ra : Option DLALTerm}
    (hf : rf = none → IsStep0Normal f) (ha : ra = none → IsStep0Normal a)
    (h : findAppLinStep f a rf ra = none) : IsStep0Normal (.appLin f a) := by
  intro t' hs
  cases f with
  | lamLin _ _ => simp [findAppLinStep] at h
  | var _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppLinStep] at h
      cases rf with
      | some _ => simp at h
      | none =>
          simp only [Option.map_eq_none_iff] at h
          cases hs with
          | step0 h0 => cases h0
          | appLinL hsf => exact hf rfl _ hsf
          | appLinR hsa => exact ha h _ hsa

private theorem findAppImpStep_none {f : DLALTerm} {impSrc : Option Nat} {a : DLALTerm}
    {rf : Option DLALTerm} (hf : rf = none → IsStep0Normal f)
    (h : findAppImpStep f impSrc a rf = none) : IsStep0Normal (.appImp f impSrc a) := by
  intro t' hs
  cases f with
  | lamImp _ _ => simp [findAppImpStep] at h
  | var _ | lamLin _ _ | appLin _ _ | appImp _ _ _ | para _ _ | tLam _ | tApp _ _ =>
      dsimp only [findAppImpStep] at h; simp only [Option.map_eq_none_iff] at h
      cases hs with
      | step0 h0 => cases h0
      | appImpL hsf => exact hf h _ hsf

private theorem findTAppStep_none {f : DLALTerm} {B : DLALType} {rf : Option DLALTerm}
    (hf : rf = none → IsStep0Normal f)
    (h : findTAppStep f B rf = none) : IsStep0Normal (.tApp f B) := by
  intro t' hs
  cases f with
  | tLam _ => simp [findTAppStep] at h
  | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | para _ _ | tApp _ _ =>
      dsimp only [findTAppStep] at h; simp only [Option.map_eq_none_iff] at h
      cases hs with
      | step0 h0 => cases h0
      | tApp hsf => exact hf h _ hsf

mutual
  /-- Completeness of `findStepAt0?`: `findStepAt0? t = none` certifies `IsStep0Normal t`. -/
  theorem findStepAt0?_none_normal : ∀ {t : DLALTerm}, findStepAt0? t = none → IsStep0Normal t
    | .var _, _, _, hs => by cases hs with | step0 h0 => cases h0
    | .lamLin _ _, h, _, hs => by
        dsimp only [findStepAt0?] at h; simp only [Option.map_eq_none_iff] at h
        cases hs with | step0 h0 => cases h0 | lamLin hs => exact findStepAt0?_none_normal h _ hs
    | .appLin _ _, h, _, hs =>
        findAppLinStep_none (fun hf => findStepAt0?_none_normal hf)
          (fun ha => findStepAt0?_none_normal ha) h _ hs
    | .lamImp _ _, h, _, hs => by
        dsimp only [findStepAt0?] at h; simp only [Option.map_eq_none_iff] at h
        cases hs with | step0 h0 => cases h0 | lamImp hs => exact findStepAt0?_none_normal h _ hs
    | .appImp _ _ _, h, _, hs =>
        findAppImpStep_none (fun hf => findStepAt0?_none_normal hf) h _ hs
    | .para args b, h, _, hs => by
        have hargs := findParaStep0_none h
        generalize hpt : DLALTerm.para args b = pt at hs
        cases hs with
        | step0 h0 =>
            cases h0 with
            | betaParaPara pre argsU bu post _ =>
                simp only [DLALTerm.para.injEq] at hpt
                have hmem : Sum.inr (DLALTerm.para argsU bu) ∈ args := by rw [hpt.1]; simp
                exact (hargs _ hmem).1 argsU bu rfl
            | _ => simp at hpt
        | @paraArg pre u u' post _ hsu =>
            simp only [DLALTerm.para.injEq] at hpt
            have hmem : Sum.inr u ∈ args := by rw [hpt.1]; simp
            exact (hargs _ hmem).2 u' hsu
        | _ => simp at hpt
    | .tLam _, h, _, hs => by
        dsimp only [findStepAt0?] at h; simp only [Option.map_eq_none_iff] at h
        cases hs with | step0 h0 => cases h0 | tLam hs => exact findStepAt0?_none_normal h _ hs
    | .tApp _ _, h, _, hs => findTAppStep_none (fun hf => findStepAt0?_none_normal hf) h _ hs

  /-- Completeness of `findParaStep0`: `none` guarantees every `.inr u ∈ xs` is non-`para` and
  `StepAt0`-normal. -/
  theorem findParaStep0_none :
      ∀ {b : DLALTerm} {pre xs : List (Sum Nat DLALTerm)},
        findParaStep0 b pre xs = none → IsStep0NormalArgs xs
    | _, _, [], _, _, hx => by simp at hx
    | b, pre, .inl k :: rest, h, x, hx => by
        rcases List.mem_cons.mp hx with rfl | hrest
        · trivial
        · exact findParaStep0_none (pre := pre ++ [.inl k])
            (by simpa [findParaStep0] using h) x hrest
    | b, pre, .inr u :: rest, h, x, hx => by
        cases u with
        | para _ _ => simp [findParaStep0] at h
        | var _ | lamLin _ _ | appLin _ _ | lamImp _ _ | appImp _ _ _ | tLam _ | tApp _ _ =>
            dsimp only [findParaStep0] at h
            cases hu : findStepAt0? _ with
            | some _ => rw [hu] at h; simp at h
            | none =>
                rw [hu] at h
                rcases List.mem_cons.mp hx with rfl | hrest
                · exact ⟨fun _ _ hne => by simp at hne, findStepAt0?_none_normal hu⟩
                · exact findParaStep0_none (pre := pre ++ [.inr _]) h x hrest
end

/-- Fuel-bounded depth-`0` normalizer returning `(nf, steps)`. -/
def normalizeDepth0Fuel : Nat → DLALTerm → DLALTerm × Nat
  | 0, t => (t, 0)
  | n + 1, t =>
      match findStepAt0? t with
      | none => (t, 0)
      | some t' =>
          let r := normalizeDepth0Fuel n t'
          (r.1, r.2 + 1)

/-- Correctness of `normalizeDepth0Fuel`: when `size0 t ≤ fuel`, any well-typed `t` reduces in
depth `0` to a `StepAt0`-normal well-typed term preserving `boxDepth`. -/
theorem normalizeDepth0Fuel_spec :
    ∀ (fuel : Nat) {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
      HasDLALType Γ Δ t A → size0 t ≤ fuel →
      let r := normalizeDepth0Fuel fuel t
      StepAt0N t r.2 r.1 ∧ IsStep0Normal r.1 ∧ HasDLALType Γ Δ r.1 A
  | 0, _, _, t, _, _, hsz => by have := size0_pos t; omega
  | fuel + 1, Γ, Δ, t, A, ht, hsz => by
      dsimp only [normalizeDepth0Fuel]
      cases hfind : findStepAt0? t with
      | none =>
          exact ⟨.refl t, findStepAt0?_none_normal hfind, ht⟩
      | some t' =>
          have hs0 : StepAt0 t t' := findStepAt0?_sound hfind
          have hdec := stepAt0_decreases_size0 ht hs0
          have ht' : HasDLALType Γ Δ t' A := dlalStep_preserves_typing ht (stepAt0_to_dlalStep hs0)
          have ih := normalizeDepth0Fuel_spec fuel ht' (by omega)
          exact ⟨.head hs0 ih.1, ih.2.1, ih.2.2⟩

mutual
  /-- Predicate checking that all depth-`1` sealed bodies (`appImp` args and `para` bodies) are
  `DLALStep`-normal. -/
  def BoxesNormal : DLALTerm → Prop
    | .var _ => True
    | .lamLin _ b => BoxesNormal b
    | .appLin f a => BoxesNormal f ∧ BoxesNormal a
    | .lamImp _ b => BoxesNormal b
    | .appImp f _ a => BoxesNormal f ∧ IsDLALNormal a
    | .para args b => BoxesNormalArgs args ∧ IsDLALNormal b
    | .tLam b => BoxesNormal b
    | .tApp f _ => BoxesNormal f

  /-- Spine-wise `BoxesNormal` predicate for `para` argument lists. -/
  def BoxesNormalArgs : List (Sum Nat DLALTerm) → Prop
    | [] => True
    | .inl _ :: as => BoxesNormalArgs as
    | .inr u :: as => BoxesNormal u ∧ BoxesNormalArgs as
end

/-- `BoxesNormalArgs` distributes over list append. -/
@[simp] theorem boxesNormalArgs_append (as₁ as₂ : List (Sum Nat DLALTerm)) :
    BoxesNormalArgs (as₁ ++ as₂) ↔ BoxesNormalArgs as₁ ∧ BoxesNormalArgs as₂ := by
  induction as₁ with
  | nil => simp [BoxesNormalArgs]
  | cons x as₁ ih => cases x <;> simp [BoxesNormalArgs, ih, and_assoc]

/-- Combining depth-`0` normality (`IsStep0Normal`) and sealed-body normality (`BoxesNormal`) yields
full `IsDLALNormal`. -/
theorem isDLALNormal_of_step0_and_boxes {t : DLALTerm}
    (h0 : IsStep0Normal t) (hb : BoxesNormal t) : IsDLALNormal t := by
  intro t' hs
  induction hs with
  | step0 h0s => exact h0 _ (.step0 h0s)
  | lamLin _ ih =>
      exact ih (fun b' hb' => h0 _ (.lamLin hb')) hb
  | appLinL _ ih =>
      exact ih (fun f' hf' => h0 _ (.appLinL hf')) hb.1
  | appLinR _ ih =>
      exact ih (fun a' ha' => h0 _ (.appLinR ha')) hb.2
  | lamImp _ ih =>
      exact ih (fun b' hb' => h0 _ (.lamImp hb')) hb
  | appImpL _ ih =>
      exact ih (fun f' hf' => h0 _ (.appImpL hf')) hb.1
  | appImpR hs =>
      exact hb.2 _ hs
  | @paraArg pre u u' post b _ ih =>
      simp only [BoxesNormal, boxesNormalArgs_append, BoxesNormalArgs] at hb
      exact ih (fun w hw => h0 _ (.paraArg pre post b hw)) hb.1.2.1
  | paraBody hs =>
      exact hb.2 _ hs
  | tLam _ ih =>
      exact ih (fun b' hb' => h0 _ (.tLam hb')) hb
  | tApp _ ih =>
      exact ih (fun f' hf' => h0 _ (.tApp hf')) hb

mutual
  /-- Normalize all depth-`1` sealed bodies inside `t` using `inner` and accumulate total steps. -/
  def normalizeBoxes (inner : DLALTerm → DLALTerm × Nat) : DLALTerm → DLALTerm × Nat
    | .var i => (.var i, 0)
    | .lamLin A b => let r := normalizeBoxes inner b; (.lamLin A r.1, r.2)
    | .appLin f a =>
        let rf := normalizeBoxes inner f; let ra := normalizeBoxes inner a
        (.appLin rf.1 ra.1, rf.2 + ra.2)
    | .lamImp A b => let r := normalizeBoxes inner b; (.lamImp A r.1, r.2)
    | .appImp f s a =>
        let rf := normalizeBoxes inner f; let ra := inner a
        (.appImp rf.1 s ra.1, rf.2 + ra.2)
    | .para args b =>
        let ras := normalizeBoxesArgs inner args; let rb := inner b
        (.para ras.1 rb.1, ras.2 + rb.2)
    | .tLam b => let r := normalizeBoxes inner b; (.tLam r.1, r.2)
    | .tApp f B => let r := normalizeBoxes inner f; (.tApp r.1 B, r.2)

  /-- Spine-wise recursive call for `normalizeBoxes`. -/
  def normalizeBoxesArgs (inner : DLALTerm → DLALTerm × Nat) :
      List (Sum Nat DLALTerm) → List (Sum Nat DLALTerm) × Nat
    | [] => ([], 0)
    | .inl k :: as => let ras := normalizeBoxesArgs inner as; (.inl k :: ras.1, ras.2)
    | .inr u :: as =>
        let ru := normalizeBoxes inner u; let ras := normalizeBoxesArgs inner as
        (.inr ru.1 :: ras.1, ru.2 + ras.2)
end

/-- `normalizeBoxes` preserves the outermost term constructor kind (`lamLin`, `lamImp`, `tLam`, `para`). -/
private theorem normalizeBoxes_head_tags (inner : DLALTerm → DLALTerm × Nat) (t : DLALTerm) :
    ((∀ A b, t ≠ .lamLin A b) → ∀ A b, (normalizeBoxes inner t).1 ≠ .lamLin A b) ∧
    ((∀ A b, t ≠ .lamImp A b) → ∀ A b, (normalizeBoxes inner t).1 ≠ .lamImp A b) ∧
    ((∀ b, t ≠ .tLam b) → ∀ b, (normalizeBoxes inner t).1 ≠ .tLam b) ∧
    ((∀ args b, t ≠ .para args b) → ∀ args b, (normalizeBoxes inner t).1 ≠ .para args b) := by
  cases t <;> refine ⟨fun h0 A b h => ?_, fun h0 A b h => ?_, fun h0 b h => ?_, fun h0 args b h => ?_⟩ <;>
    first | exact h0 _ _ rfl | exact h0 _ rfl | simp [normalizeBoxes] at h

/-- `normalizeBoxes` preserves `IsStep0Normal` across depth `0`. -/
theorem normalizeBoxes_preserves_step0Normal (inner : DLALTerm → DLALTerm × Nat) :
    (∀ t : DLALTerm, IsStep0Normal t → IsStep0Normal (normalizeBoxes inner t).1) ∧
    (∀ as : List (Sum Nat DLALTerm),
      (∀ u, Sum.inr u ∈ as → (∀ argsU bu, u ≠ .para argsU bu) ∧ IsStep0Normal u) →
      ∀ x, Sum.inr x ∈ (normalizeBoxesArgs inner as).1 →
        (∀ argsU bu, x ≠ .para argsU bu) ∧ IsStep0Normal x) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _ _ hs; simp only [normalizeBoxes] at hs; cases hs with | step0 h0 => cases h0
  · intro A b ih h0 t' hs; simp only [normalizeBoxes] at hs
    cases hs with
    | step0 h0s => cases h0s
    | lamLin hs' => exact ih (fun b' hb' => h0 _ (.lamLin hb')) _ hs'
  · intro f a ihf iha h0 t' hs; simp only [normalizeBoxes] at hs
    have hnf : ∀ A b, f ≠ .lamLin A b := by rintro A b rfl; exact h0 _ (.step0 .betaLin)
    generalize hfx : (normalizeBoxes inner f).1 = fx at hs
    cases hs with
    | step0 h0s =>
        cases h0s with
        | betaLin => exact (normalizeBoxes_head_tags inner f).1 hnf _ _ hfx
    | appLinL hs' => exact ihf (fun f' hf' => h0 _ (.appLinL hf')) _ (hfx ▸ hs')
    | appLinR hs' => exact iha (fun a' ha' => h0 _ (.appLinR ha')) _ hs'
  · intro A b ih h0 t' hs; simp only [normalizeBoxes] at hs
    cases hs with
    | step0 h0s => cases h0s
    | lamImp hs' => exact ih (fun b' hb' => h0 _ (.lamImp hb')) _ hs'
  · intro f s a ihf _ h0 t' hs; simp only [normalizeBoxes] at hs
    have hnf : ∀ A b, f ≠ .lamImp A b := by rintro A b rfl; exact h0 _ (.step0 .betaImp)
    generalize hfx : (normalizeBoxes inner f).1 = fx at hs
    cases hs with
    | step0 h0s =>
        cases h0s with
        | betaImp => exact (normalizeBoxes_head_tags inner f).2.1 hnf _ _ hfx
    | appImpL hs' => exact ihf (fun f' hf' => h0 _ (.appImpL hf')) _ (hfx ▸ hs')
  · intro args b ihas _ h0 t' hs; simp only [normalizeBoxes] at hs
    have hargs : ∀ u, Sum.inr u ∈ args → (∀ argsU bu, u ≠ .para argsU bu) ∧ IsStep0Normal u := by
      intro u hu; obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hu
      refine ⟨?_, fun u' hu' => h0 _ (by rw [hsplit]; exact StepAt0.paraArg pre post b hu')⟩
      rintro argsU bu rfl; exact h0 _ (by rw [hsplit]; exact StepAt0.step0 (.betaParaPara pre argsU bu post b))
    have hna := ihas hargs
    generalize hax : (normalizeBoxesArgs inner args).1 = ax at hs
    cases hs with
    | step0 h0s =>
        cases h0s with
        | betaParaPara pre argsU bu post _ =>
            exact (hna _ (by rw [hax]; simp)).1 argsU bu rfl
    | paraArg pre post _ hsu =>
        exact (hna _ (by rw [hax]; simp)).2 _ hsu
  · intro b ih h0 t' hs; simp only [normalizeBoxes] at hs
    cases hs with
    | step0 h0s => cases h0s
    | tLam hs' => exact ih (fun b' hb' => h0 _ (.tLam hb')) _ hs'
  · intro f B ih h0 t' hs; simp only [normalizeBoxes] at hs
    have hnf : ∀ b, f ≠ .tLam b := by rintro b rfl; exact h0 _ (.step0 .betaForall)
    generalize hfx : (normalizeBoxes inner f).1 = fx at hs
    cases hs with
    | step0 h0s =>
        cases h0s with
        | betaForall => exact (normalizeBoxes_head_tags inner f).2.2.1 hnf _ hfx
    | tApp hs' => exact ih (fun f' hf' => h0 _ (.tApp hf')) _ (hfx ▸ hs')
  · intro _ x hx; simp [normalizeBoxesArgs] at hx
  · intro k as ihas h0 x hx
    simp only [normalizeBoxesArgs, List.mem_cons] at hx
    rcases hx with ⟨⟨⟩⟩ | hx'
    exact ihas (fun u hu => h0 u (List.mem_cons_of_mem _ hu)) x hx'
  · intro u as ihu ihas h0 x hx
    simp only [normalizeBoxesArgs, List.mem_cons] at hx
    have hu0 := h0 u List.mem_cons_self
    rcases hx with hx0 | hxs
    · cases hx0; exact ⟨(normalizeBoxes_head_tags inner u).2.2.2 hu0.1, ihu hu0.2⟩
    · exact ihas (fun v hv => h0 v (List.mem_cons_of_mem _ hv)) x hxs

mutual
  /-- Step-count potential for depth-`1` sealed bodies under exponent `M`. -/
  def box1StepSum (M : Nat) : DLALTerm → Nat
    | .var _ => 0
    | .lamLin _ b => box1StepSum M b
    | .appLin f a => box1StepSum M f + box1StepSum M a
    | .lamImp _ b => box1StepSum M b
    | .appImp f _ a => box1StepSum M f + (fullSize a + 2) ^ M
    | .para args b => box1StepSumArgs M args + (fullSize b + 2) ^ M
    | .tLam b => box1StepSum M b
    | .tApp f _ => box1StepSum M f

  /-- Spine-wise `box1StepSum` across `para` argument lists. -/
  def box1StepSumArgs (M : Nat) : List (Sum Nat DLALTerm) → Nat
    | [] => 0
    | .inl _ :: as => box1StepSumArgs M as
    | .inr u :: as => box1StepSum M u + box1StepSumArgs M as
end

/-- `box1StepSum M t ≤ (box1BodySum t + 2 * size0 t) ^ M` for any `M ≥ 1`. -/
theorem box1StepSum_le (M : Nat) (hM : 1 ≤ M) :
    (∀ t : DLALTerm, box1StepSum M t ≤ (box1BodySum t + 2 * size0 t) ^ M) ∧
    (∀ as : List (Sum Nat DLALTerm), box1StepSumArgs M as ≤ (box1BodySumArgs as + 2 * size0Args as) ^ M) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [box1StepSum]
  · intro _ b ih; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans ih (Nat.pow_le_pow_left (by omega) M)
  · intro f a ihf iha; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans (Nat.add_le_add ihf iha)
      (Nat.le_trans (pow_add_le_pow_sum hM) (Nat.pow_le_pow_left (by omega) M))
  · intro _ b ih; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans ih (Nat.pow_le_pow_left (by omega) M)
  · intro f s a ih _; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans (Nat.add_le_add_right ih _)
      (Nat.le_trans (pow_add_le_pow_sum hM) (Nat.pow_le_pow_left (by omega) M))
  · intro args b ih _; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans (Nat.add_le_add_right ih _)
      (Nat.le_trans (pow_add_le_pow_sum hM) (Nat.pow_le_pow_left (by omega) M))
  · intro b ih; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans ih (Nat.pow_le_pow_left (by omega) M)
  · intro f B ih; simp only [box1StepSum, box1BodySum, size0]
    exact Nat.le_trans ih (Nat.pow_le_pow_left (by omega) M)
  · simp [box1StepSumArgs]
  · intro _ _ ih; simp only [box1StepSumArgs, box1BodySumArgs, size0Args]; exact ih
  · intro u as ihu ihas; simp only [box1StepSumArgs, box1BodySumArgs, size0Args]
    exact Nat.le_trans (Nat.add_le_add ihu ihas)
      (Nat.le_trans (pow_add_le_pow_sum hM) (Nat.pow_le_pow_left (by omega) M))

/-- Correctness of `normalizeBoxes`: lifts depth-`≤ d` normalization of inner boxes to depth-`≤ d + 1`
reduction sequence, `BoxesNormal`, typing preservation, and `box1StepSum` step bound. -/
theorem normalizeBoxes_spec (d M : Nat) (inner : DLALTerm → DLALTerm × Nat)
    (hinner : ∀ {Γ : ImpCtx} {Δ : LinCtx} {u : DLALTerm} {A : DLALType},
      HasDLALType Γ Δ u A → boxDepth u ≤ d →
      let r := inner u
      DLALStepsN u r.2 r.1 ∧ IsDLALNormal r.1 ∧ HasDLALType Γ Δ r.1 A ∧ r.2 ≤ (fullSize u + 2) ^ M) :
    (∀ {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
      HasDLALType Γ Δ t A → boxDepth t ≤ d + 1 →
      let r := normalizeBoxes inner t
      DLALStepsN t r.2 r.1 ∧ BoxesNormal r.1 ∧ HasDLALType Γ Δ r.1 A ∧ r.2 ≤ box1StepSum M t) ∧
    (∀ {Γ : ImpCtx} {Δ : LinCtx} {as : List (Sum Nat DLALTerm)} {Bs : List DLALType},
      HasDLALArgs Γ Δ as Bs → boxDepthArgs as ≤ d + 1 →
      let r := normalizeBoxesArgs inner as
      (∀ pre b, DLALStepsN (.para (pre ++ as) b) r.2 (.para (pre ++ r.1) b)) ∧
        BoxesNormalArgs r.1 ∧ HasDLALArgs Γ Δ r.1 Bs ∧ r.2 ≤ box1StepSumArgs M as) := by
  have h :
      (∀ {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
        HasDLALType Γ Δ t A → boxDepth t ≤ d + 1 →
        let r := normalizeBoxes inner t
        DLALStepsN t r.2 r.1 ∧ BoxesNormal r.1 ∧ HasDLALType Γ Δ r.1 A ∧ r.2 ≤ box1StepSum M t) ∧
      (∀ {Γ : ImpCtx} {impSrc : Option Nat} {a : DLALTerm} {A : DLALType},
        HasDLALImpArg Γ impSrc a A → True) ∧
      (∀ {Γ : ImpCtx} {Δ : LinCtx} {as : List (Sum Nat DLALTerm)} {Bs : List DLALType},
        HasDLALArgs Γ Δ as Bs → boxDepthArgs as ≤ d + 1 →
        let r := normalizeBoxesArgs inner as
        (∀ pre b, DLALStepsN (.para (pre ++ as) b) r.2 (.para (pre ++ r.1) b)) ∧
          BoxesNormalArgs r.1 ∧ HasDLALArgs Γ Δ r.1 Bs ∧ r.2 ≤ box1StepSumArgs M as) := by
    refine HasDLALType.inductAll ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ _ _ hi _; exact ⟨.refl _, trivial, .var hi, Nat.zero_le _⟩
    · intro _ _ _ _ _ _ ih hbd
      obtain ⟨h1, h2, h3, h4⟩ := ih hbd
      exact ⟨dlalStepsN_lamLin h1, h2, .lamLin h3, h4⟩
    · intro _ _ _ _ _ _ _ _ hsp _ _ ihf iha hbd
      simp only [boxDepth] at hbd
      obtain ⟨hf1, hf2, hf3, hf4⟩ := ihf (by omega)
      obtain ⟨ha1, ha2, ha3, ha4⟩ := iha (by omega)
      simp only [normalizeBoxes, box1StepSum]
      exact ⟨(dlalStepsN_appLinL hf1).trans (dlalStepsN_appLinR ha1), ⟨hf2, ha2⟩,
        .appLin hsp hf3 ha3, Nat.add_le_add hf4 ha4⟩
    · intro _ _ _ _ _ _ ih hbd
      obtain ⟨h1, h2, h3, h4⟩ := ih hbd
      exact ⟨dlalStepsN_lamImp h1, h2, .lamImp h3, h4⟩
    · intro _ _ _ _ _ _ _ hf ha ihf _ hbd
      simp only [boxDepth] at hbd
      obtain ⟨hf1, hf2, hf3, hf4⟩ := ihf (by omega)
      cases ha with
      | closed hca =>
          obtain ⟨ha1, ha2, ha3, ha4⟩ := hinner hca (by omega)
          simp only [normalizeBoxes, box1StepSum]
          exact ⟨(dlalStepsN_appImpL hf1).trans (dlalStepsN_appImpR ha1), ⟨hf2, ha2⟩,
            .appImp hf3 (.closed ha3), Nat.add_le_add hf4 ha4⟩
      | cap hk hca =>
          obtain ⟨ha1, ha2, ha3, ha4⟩ := hinner hca (by omega)
          simp only [normalizeBoxes, box1StepSum]
          exact ⟨(dlalStepsN_appImpL hf1).trans (dlalStepsN_appImpR ha1), ⟨hf2, ha2⟩,
            .appImp hf3 (.cap hk ha3), Nat.add_le_add hf4 ha4⟩
    · intro _ _ _ _ b _ hargs hb ihas ihb hbd
      simp only [boxDepth] at hbd
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ihas (by omega)
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hinner hb (by omega)
      simp only [normalizeBoxes, box1StepSum]
      have hpa := ha1 [] b
      simp only [List.nil_append] at hpa
      exact ⟨hpa.trans (dlalStepsN_paraBody hb1), ⟨ha2, hb2⟩, .para ha3 hb3, Nat.add_le_add ha4 hb4⟩
    · intro _ _ _ _ _ ih hbd
      obtain ⟨h1, h2, h3, h4⟩ := ih hbd
      exact ⟨dlalStepsN_tLam h1, h2, .tLam h3, h4⟩
    · intro _ _ _ _ _ _ ih hbd
      obtain ⟨h1, h2, h3, h4⟩ := ih hbd
      exact ⟨dlalStepsN_tApp h1, h2, .tApp h3, h4⟩
    · intros; trivial
    · intros; trivial
    · intro _ _ _; exact ⟨fun _ _ => .refl _, trivial, .nil, Nat.zero_le _⟩
    · intro _ _ k _ _ _ hk _ ihas hbd
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ihas hbd
      simp only [normalizeBoxesArgs, box1StepSumArgs]
      refine ⟨fun pre b => ?_, ha2, .consImp hk ha3, ha4⟩
      have ha := ha1 (pre ++ [.inl k]) b
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ha
      exact ha
    · intro _ _ _ _ u _ _ _ hsp _ _ ihu ihas hbd
      simp only [boxDepthArgs] at hbd
      obtain ⟨hu1, hu2, hu3, hu4⟩ := ihu (by omega)
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ihas (by omega)
      simp only [normalizeBoxesArgs, box1StepSumArgs]
      refine ⟨fun pre b => ?_, ⟨hu2, ha2⟩, .consLin hsp hu3 ha3, Nat.add_le_add hu4 ha4⟩
      have ha := ha1 (pre ++ [.inr (normalizeBoxes inner u).1]) b
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ha
      exact (dlalStepsN_paraArg pre _ b hu1).trans ha
  exact ⟨h.1, h.2.2⟩

/-- Depth-`d` stratified `DLAL` normalizer reducing depth `0` first and then recursively normalizing
depth-`1` sealed bodies at depth `d - 1`. -/
def normalizeDepth : Nat → DLALTerm → DLALTerm × Nat
  | 0, t => normalizeDepth0Fuel (size0 t) t
  | d + 1, t =>
      let r0 := normalizeDepth0Fuel (size0 t) t
      let r1 := normalizeBoxes (normalizeDepth d) r0.1
      (r1.1, r0.2 + r1.2)

/-- Soundness and exponential-tower-free polynomial step bound for `normalizeDepth d`. -/
theorem normalizeDepth_spec :
    ∀ (d : Nat) {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
      HasDLALType Γ Δ t A → boxDepth t ≤ d →
      let r := normalizeDepth d t
      DLALStepsN t r.2 r.1 ∧ IsDLALNormal r.1 ∧ HasDLALType Γ Δ r.1 A ∧
        r.2 ≤ (fullSize t + 2) ^ (2 ^ (d + 1))
  | 0, Γ, Δ, t, A, ht, hd => by
      dsimp only [normalizeDepth]
      have h0 := normalizeDepth0Fuel_spec (size0 t) ht (Nat.le_refl _)
      have hsteps := stepAt0N_to_dlalStepsN h0.1
      have hbd := Nat.le_trans (dlalSteps_boxDepth_le hsteps.toDLALSteps) hd
      have hnorm : IsDLALNormal (normalizeDepth0Fuel (size0 t) t).1 := fun t' hs =>
        h0.2.1 t' (stepAt0_of_boxDepth_zero hs (by omega))
      have hbnd := (dlalStepsN_stepAt0_bound ht h0.1).2
      refine ⟨hsteps, hnorm, h0.2.2, ?_⟩
      simpa using Nat.le_trans (by omega) hbnd
  | d + 1, Γ, Δ, t, A, ht, hd => by
      dsimp only [normalizeDepth]
      have h0 := normalizeDepth0Fuel_spec (size0 t) ht (Nat.le_refl _)
      have hbnd0 := (dlalStepsN_stepAt0_bound ht h0.1).2
      have hsteps0 := stepAt0N_to_dlalStepsN h0.1
      have hbd0 : boxDepth (normalizeDepth0Fuel (size0 t) t).1 ≤ d + 1 :=
        Nat.le_trans (dlalSteps_boxDepth_le hsteps0.toDLALSteps) hd
      have hbox := (normalizeBoxes_spec d (2 ^ (d + 1)) (normalizeDepth d)
        (normalizeDepth_spec d)).1 h0.2.2 hbd0
      have hstep0_nf := (normalizeBoxes_preserves_step0Normal (normalizeDepth d)).1 _ h0.2.1
      have hnorm := isDLALNormal_of_step0_and_boxes hstep0_nf hbox.2.1
      have hM : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hX : 1 ≤ box1BodySum (normalizeDepth0Fuel (size0 t) t).1 +
          2 * size0 (normalizeDepth0Fuel (size0 t) t).1 := by
        have := size0_pos (normalizeDepth0Fuel (size0 t) t).1; omega
      have hbox_le := Nat.le_trans hbox.2.2.2 ((box1StepSum_le (2 ^ (d + 1)) hM).1 _)
      have hpow := pow_add_ge_pow_add
        (X := box1BodySum (normalizeDepth0Fuel (size0 t) t).1 +
          2 * size0 (normalizeDepth0Fuel (size0 t) t).1)
        (Y := (normalizeDepth0Fuel (size0 t) t).2) (M := 2 ^ (d + 1)) hX hM
      have hbase : ((box1BodySum (normalizeDepth0Fuel (size0 t) t).1 +
            2 * size0 (normalizeDepth0Fuel (size0 t) t).1) +
            (normalizeDepth0Fuel (size0 t) t).2) ^ (2 ^ (d + 1)) ≤
          ((fullSize t + 2) ^ 2) ^ (2 ^ (d + 1)) :=
        Nat.pow_le_pow_left (by omega) _
      have hexp : ((fullSize t + 2) ^ 2) ^ (2 ^ (d + 1)) =
          (fullSize t + 2) ^ (2 ^ (d + 1 + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ (2 : Nat) (d + 1), Nat.mul_comm (2 ^ (d + 1)) 2]
      exact ⟨hsteps0.trans hbox.1, hnorm, hbox.2.2.1, by omega⟩

/-- **Baillot–Terui Polynomial-Time Normalization (`DLAL`, LICS 2004 / I&C 2009):**
Every well-typed `DLAL` term `t` of syntactic size `fullSize t` and `§`-depth `boxDepth t`
normalizes to a typing-preserving normal form in at most `(fullSize t + 2) ^ (2 ^ (boxDepth t + 1))`
`β`/`§`-reduction steps. -/
theorem dlal_poly_normalization {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) :
    ∃ nf n, DLALStepsN t n nf ∧ IsDLALNormal nf ∧
      HasDLALType Γ Δ nf A ∧ n ≤ (fullSize t + 2) ^ (2 ^ (boxDepth t + 1)) :=
  let r := normalizeDepth (boxDepth t) t
  have h := normalizeDepth_spec (boxDepth t) ht (Nat.le_refl _)
  ⟨r.1, r.2, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## Section 2: Strong Normalization & Church–Rosser Confluence -/

mutual
  /-- Syntactic `size0` aggregated at exact `§`-depth `d` (`size0` at `d = 0`). -/
  def sizeAtDepth : Nat → DLALTerm → Nat
    | 0, t => size0 t
    | _ + 1, .var _ => 0
    | d + 1, .lamLin _ b | d + 1, .lamImp _ b | d + 1, .tLam b => sizeAtDepth (d + 1) b
    | d + 1, .appLin f a => sizeAtDepth (d + 1) f + sizeAtDepth (d + 1) a
    | d + 1, .appImp f _ a => sizeAtDepth (d + 1) f + sizeAtDepth d a
    | d + 1, .para args b => sizeAtDepthArgs (d + 1) args + sizeAtDepth d b
    | d + 1, .tApp f _ => sizeAtDepth (d + 1) f

  /-- Spine-wise `sizeAtDepth` across `para` argument lists. -/
  def sizeAtDepthArgs : Nat → List (Sum Nat DLALTerm) → Nat
    | _, [] => 0
    | d, .inl _ :: as => sizeAtDepthArgs d as
    | d, .inr u :: as => sizeAtDepth d u + sizeAtDepthArgs d as
end

/-- `sizeAtDepth 0` coincides with `size0`. -/
@[simp] theorem sizeAtDepth_zero (t : DLALTerm) : sizeAtDepth 0 t = size0 t := by
  cases t <;> rfl

/-- `sizeAtDepthArgs 0` coincides with `size0Args`. -/
@[simp] theorem sizeAtDepthArgs_zero : ∀ as : List (Sum Nat DLALTerm), sizeAtDepthArgs 0 as = size0Args as
  | [] => rfl
  | .inl _ :: as => sizeAtDepthArgs_zero as
  | .inr u :: as => by simp [sizeAtDepthArgs, size0Args, sizeAtDepthArgs_zero as]

/-- `sizeAtDepthArgs` distributes over list append. -/
@[simp] theorem sizeAtDepthArgs_append (d : Nat) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    sizeAtDepthArgs d (as₁ ++ as₂) = sizeAtDepthArgs d as₁ + sizeAtDepthArgs d as₂ := by
  induction as₁ with
  | nil => simp [sizeAtDepthArgs]
  | cons x as₁ ih => cases x <;> simp [sizeAtDepthArgs, ih, Nat.add_assoc]

/-- Bounded lexicographic order on `Nat → Nat` depth-weight vectors. -/
def VecLt : Nat → (Nat → Nat) → (Nat → Nat) → Prop
  | 0, _, _ => False
  | k + 1, a, b => a 0 < b 0 ∨ (a 0 = b 0 ∧ VecLt k (fun j => a (j + 1)) (fun j => b (j + 1)))

/-- Well-foundedness of bounded lexicographic order `VecLt k`. -/
theorem vecLt_wf : ∀ k : Nat, WellFounded (VecLt k)
  | 0 => ⟨fun _ => .intro _ fun _ h => False.elim h⟩
  | k + 1 =>
      ⟨fun f => by
        have go : ∀ n, ∀ f : Nat → Nat, f 0 = n → Acc (VecLt (k + 1)) f := by
          intro n
          have hn : Acc (· < ·) n := Nat.lt_wfRel.wf.apply n
          induction hn with
          | intro n _ ihn =>
              have go2 : ∀ g₀ : Nat → Nat, Acc (VecLt k) g₀ →
                  ∀ f : Nat → Nat, f 0 = n → (fun j => f (j + 1)) = g₀ → Acc (VecLt (k + 1)) f := by
                intro g₀ hg₀
                induction hg₀ with
                | intro g₀ _ ihg =>
                    intro f hf0 hfg
                    refine .intro f fun h hh => ?_
                    rcases hh with hlt | ⟨heq, htail⟩
                    · exact ihn (h 0) (hf0 ▸ hlt) h rfl
                    · exact ihg (fun j => h (j + 1)) (hfg ▸ htail) h (heq.trans hf0) rfl
              intro f hf0
              exact go2 _ ((vecLt_wf k).apply _) f hf0 rfl
        exact go (f 0) f rfl⟩

/-- Constructing `VecLt k a b` from the least differing depth `d < k`. -/
private theorem vecLt_of_diff : ∀ {k d : Nat} {a b : Nat → Nat},
    d < k → (∀ j, j < d → a j = b j) → a d < b d → VecLt k a b
  | 0, _, _, _, hd, _, _ => by omega
  | _ + 1, 0, _, _, _, _, hlt => Or.inl hlt
  | k + 1, d + 1, a, b, hd, heq, hlt =>
      Or.inr ⟨heq 0 (Nat.zero_lt_succ _),
        vecLt_of_diff (by omega) (fun j hj => heq (j + 1) (Nat.succ_lt_succ hj)) hlt⟩

/-- Every single-step `DLALStep` on a well-typed term strictly decreases `(fun j => sizeAtDepth j t)`
at some depth `d ≤ boxDepth t` while leaving all shallower depths `< d` invariant. -/
theorem dlalStep_sizeAtDepth {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : DLALStep t t') :
    ∃ d ≤ boxDepth t, (∀ j, j < d → sizeAtDepth j t' = sizeAtDepth j t) ∧
      sizeAtDepth d t' < sizeAtDepth d t := by
  induction hs generalizing Γ Δ A with
  | step0 hs0 =>
      have hdec := stepAt0_decreases_size0 ht (.step0 hs0)
      exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by simp only [sizeAtDepth_zero]; omega⟩
  | lamLin _ ih =>
      cases ht with
      | lamLin hb =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hb
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, hd, fun j hj => ?_, hlt⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => exact heq (m + 1) hj
  | appLinL _ ih =>
      cases ht with
      | appLin _ hf _ =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hf
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, Nat.le_trans hd (by simp only [boxDepth]; omega), fun j hj => ?_, by
                simp only [sizeAtDepth]; omega⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => simp only [sizeAtDepth, heq (m + 1) hj]
  | appLinR _ ih =>
      cases ht with
      | appLin _ _ ha =>
          obtain ⟨d, hd, heq, hlt⟩ := ih ha
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, Nat.le_trans hd (by simp only [boxDepth]; omega), fun j hj => ?_, by
                simp only [sizeAtDepth]; omega⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => simp only [sizeAtDepth, heq (m + 1) hj]
  | lamImp _ ih =>
      cases ht with
      | lamImp hb =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hb
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, hd, fun j hj => ?_, hlt⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => exact heq (m + 1) hj
  | appImpL _ ih =>
      cases ht with
      | appImp hf _ =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hf
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, Nat.le_trans hd (by simp only [boxDepth]; omega), fun j hj => ?_, by
                simp only [sizeAtDepth]; omega⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => simp only [sizeAtDepth, heq (m + 1) hj]
  | @appImpR f impSrc a a' hs' ih =>
      cases ht with
      | appImp _ ha =>
          have hsub : ∃ d ≤ boxDepth a, (∀ j, j < d → sizeAtDepth j a' = sizeAtDepth j a) ∧
              sizeAtDepth d a' < sizeAtDepth d a := by
            cases ha with | closed hca => exact ih hca | cap _ hca => exact ih hca
          obtain ⟨d, hd, heq, hlt⟩ := hsub
          refine ⟨d + 1, by simp only [boxDepth]; omega, fun j hj => ?_, by
            simp only [sizeAtDepth]; omega⟩
          cases j with
          | zero => rfl
          | succ m => simp only [sizeAtDepth, heq m (by omega)]
  | @paraArg pre u _ post b _ ih =>
      cases ht with
      | para hargs _ =>
          obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre hargs
          cases htail with
          | consLin _ hu _ =>
              obtain ⟨d, hd, heq, hlt⟩ := ih hu
              have hbd : boxDepth u ≤ boxDepth (.para (pre ++ .inr u :: post) b) := by
                simp only [boxDepth, boxDepthArgs_append, boxDepthArgs]; omega
              cases d with
              | zero =>
                  exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                    simp only [sizeAtDepth_zero, size0, size0Args_append, size0Args] at hlt ⊢; omega⟩
              | succ k =>
                  refine ⟨k + 1, Nat.le_trans hd hbd, fun j hj => ?_, by
                    simp only [sizeAtDepth, sizeAtDepthArgs_append, sizeAtDepthArgs]; omega⟩
                  cases j with
                  | zero =>
                      have := heq 0 (by omega)
                      simp only [sizeAtDepth_zero, size0, size0Args_append, size0Args] at this ⊢; omega
                  | succ m =>
                      simp only [sizeAtDepth, sizeAtDepthArgs_append, sizeAtDepthArgs, heq (m + 1) hj]
  | paraBody _ ih =>
      cases ht with
      | para _ hb =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hb
          refine ⟨d + 1, by simp only [boxDepth]; omega, fun j hj => ?_, by
            simp only [sizeAtDepth]; omega⟩
          cases j with
          | zero => rfl
          | succ m => simp only [sizeAtDepth, heq m (by omega)]
  | tLam _ ih =>
      cases ht with
      | tLam hb =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hb
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, hd, fun j hj => ?_, hlt⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => exact heq (m + 1) hj
  | tApp _ ih =>
      cases ht with
      | tApp hf =>
          obtain ⟨d, hd, heq, hlt⟩ := ih hf
          cases d with
          | zero =>
              exact ⟨0, Nat.zero_le _, fun _ hj => by omega, by
                simp only [sizeAtDepth_zero, size0] at hlt ⊢; omega⟩
          | succ k =>
              refine ⟨k + 1, hd, fun j hj => ?_, hlt⟩
              cases j with
              | zero => have := heq 0 (by omega); simp only [sizeAtDepth_zero, size0] at this ⊢; omega
              | succ m => exact heq (m + 1) hj

/-- **Strong Normalization for Well-Typed `DLAL` Terms:**
Every reduction sequence from a well-typed `DLAL` term terminates (`Acc (flip DLALStep) t`). -/
theorem dlal_strong_normalization {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) : Acc (fun y x => DLALStep x y) t := by
  let M := boxDepth t
  have go : ∀ v : Nat → Nat, Acc (VecLt (M + 1)) v →
      ∀ u : DLALTerm, (fun j => sizeAtDepth j u) = v →
      HasDLALType Γ Δ u A → boxDepth u ≤ M → Acc (fun y x => DLALStep x y) u := by
    intro v hv
    induction hv with
    | intro v _ ih =>
        intro u huv hu hbd
        refine .intro u fun u' hs => ?_
        obtain ⟨d, hd, heq, hlt⟩ := dlalStep_sizeAtDepth hu hs
        have hv' : VecLt (M + 1) (fun j => sizeAtDepth j u') v := by
          rw [← huv]
          exact vecLt_of_diff (by omega) heq hlt
        exact ih _ hv' u' rfl (dlalStep_preserves_typing hu hs)
          (Nat.le_trans (dlalStep_boxDepth_le hs) hbd)
  exact go _ ((vecLt_wf (M + 1)).apply _) t rfl ht (Nat.le_refl M)

/-- Composition law for `renImp` and `renImpArgs`. -/
private theorem renImp_comp_all :
    (∀ t ρ₁ ρ₂, renImp ρ₁ (renImp ρ₂ t) = renImp (fun x => ρ₁ (ρ₂ x)) t) ∧
    (∀ as ρ₁ ρ₂, renImpArgs ρ₁ (renImpArgs ρ₂ as) = renImpArgs (fun x => ρ₁ (ρ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ρ₁ ρ₂; simp [renImp, ih ρ₁ ρ₂]
  · intro _ _ ihf iha ρ₁ ρ₂; simp [renImp, ihf ρ₁ ρ₂, iha ρ₁ ρ₂]
  · intro A b ih ρ₁ ρ₂
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (renImp_congr_all.1 b _ _ fun x => ?_))
    cases x <;> simp [liftRen]
  · intro f s a ihf _ ρ₁ ρ₂
    have hs : Option.map ρ₁ (Option.map ρ₂ s) = Option.map (fun x => ρ₁ (ρ₂ x)) s := by cases s <;> rfl
    simp [renImp, ihf ρ₁ ρ₂, hs]
  · intro _ _ ihas _ ρ₁ ρ₂; simp [renImp, ihas ρ₁ ρ₂]
  · intro _ ih ρ₁ ρ₂; simp [renImp, ih ρ₁ ρ₂]
  · intro _ _ ih ρ₁ ρ₂; simp [renImp, ih ρ₁ ρ₂]
  · intro _ _; rfl
  · intro _ _ ihas ρ₁ ρ₂; simp [renImpArgs, ihas ρ₁ ρ₂]
  · intro _ _ ihu ihas ρ₁ ρ₂; simp [renImpArgs, ihu ρ₁ ρ₂, ihas ρ₁ ρ₂]

private theorem renLin_renImp_all :
    (∀ t ρ₁ ρ₂, renLin ρ₁ (renImp ρ₂ t) = renImp ρ₂ (renLin ρ₁ t)) ∧
    (∀ as ρ₁ ρ₂, renLinArgs ρ₁ (renImpArgs ρ₂ as) = renImpArgs ρ₂ (renLinArgs ρ₁ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renLin, renImp, renLinArgs, renImpArgs]

private theorem renLin_tyRenameTerm_all :
    (∀ t ρ ξ, renLin ρ (tyRenameTerm ξ t) = tyRenameTerm ξ (renLin ρ t)) ∧
    (∀ as ρ ξ, renLinArgs ρ (tyRenameTermArgs ξ as) = tyRenameTermArgs ξ (renLinArgs ρ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renLin, tyRenameTerm, renLinArgs, tyRenameTermArgs]

private theorem renImp_tyRenameTerm_all :
    (∀ t ρ ξ, renImp ρ (tyRenameTerm ξ t) = tyRenameTerm ξ (renImp ρ t)) ∧
    (∀ as ρ ξ, renImpArgs ρ (tyRenameTermArgs ξ as) = tyRenameTermArgs ξ (renImpArgs ρ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renImp, tyRenameTerm, renImpArgs, tyRenameTermArgs]

private theorem tyRenameTerm_tySubstTerm_all :
    (∀ t ξ σ, tyRenameTerm ξ (tySubstTerm σ t) = tySubstTerm (fun x => renTy ξ (σ x)) t) ∧
    (∀ as ξ σ, tyRenameTermArgs ξ (tySubstTermArgs σ as) = tySubstTermArgs (fun x => renTy ξ (σ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_7 =>
    intro b ih ξ σ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (tySubstTerm_congr_all.1 b _ _ fun x => ?_))
    cases x with
    | zero => rfl
    | succ n => simp only [liftTyRen, liftTySubst, tyShift, renTy_comp]; exact renTy_congr (fun _ => rfl) (σ n)
  all_goals intros <;> simp_all [tyRenameTerm, tySubstTerm, tyRenameTermArgs, tySubstTermArgs, renTy_substTy]

private theorem tySubstTerm_tyRenameTerm_all :
    (∀ t σ ξ, tySubstTerm σ (tyRenameTerm ξ t) = tySubstTerm (fun x => σ (ξ x)) t) ∧
    (∀ as σ ξ, tySubstTermArgs σ (tyRenameTermArgs ξ as) = tySubstTermArgs (fun x => σ (ξ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_7 =>
    intro b ih σ ξ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (tySubstTerm_congr_all.1 b _ _ fun x => ?_))
    cases x with | zero => rfl | succ n => simp [liftTySubst, liftTyRen, show ¬ n + 1 < 1 by omega]
  all_goals intros <;> simp_all [tySubstTerm, tyRenameTerm, tySubstTermArgs, tyRenameTermArgs, substTy_renTy]

private theorem tySubstTerm_comp_all :
    (∀ t σ₁ σ₂, tySubstTerm σ₁ (tySubstTerm σ₂ t) = tySubstTerm (fun x => substTy σ₁ (σ₂ x)) t) ∧
    (∀ as σ₁ σ₂, tySubstTermArgs σ₁ (tySubstTermArgs σ₂ as) =
      tySubstTermArgs (fun x => substTy σ₁ (σ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_7 =>
    intro b ih σ₁ σ₂
    refine congrArg DLALTerm.tLam ((ih _ _).trans (tySubstTerm_congr_all.1 b _ _ fun x => ?_))
    cases x with
    | zero => rfl
    | succ n => simp only [liftTySubst, tyShift]; exact (substTy_renTy _ _ _).trans (renTy_substTy _ _ _).symm
  all_goals intros <;> simp_all [tySubstTerm, tySubstTermArgs, substTy_comp]

private theorem renLin_tySubstTerm_all :
    (∀ t ρ σ, renLin ρ (tySubstTerm σ t) = tySubstTerm σ (renLin ρ t)) ∧
    (∀ as ρ σ, renLinArgs ρ (tySubstTermArgs σ as) = tySubstTermArgs σ (renLinArgs ρ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renLin, tySubstTerm, renLinArgs, tySubstTermArgs]

private theorem renImp_tySubstTerm_all :
    (∀ t ρ σ, renImp ρ (tySubstTerm σ t) = tySubstTerm σ (renImp ρ t)) ∧
    (∀ as ρ σ, renImpArgs ρ (tySubstTermArgs σ as) = tySubstTermArgs σ (renImpArgs ρ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp_all [renImp, tySubstTerm, renImpArgs, tySubstTermArgs]

private theorem renLin_substLin_all :
    (∀ t ρ σ, renLin ρ (substLin σ t) = substLin (fun x => renLin ρ (σ x)) t) ∧
    (∀ as ρ σ, renLinArgs ρ (substLinArgs σ as) = substLinArgs (fun x => renLin ρ (σ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_2 =>
    intro A b ih ρ σ
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    cases x with
    | zero => rfl
    | succ n =>
        have hlt : ¬ n + 1 < 1 := by omega
        simp only [liftRen, liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel, renLin_comp_all.1]
        exact renLin_congr_all.1 (σ n) _ _ fun _ => rfl
  case refine_4 =>
    intro A b ih ρ σ
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    simp [shiftImpInLinSubst, renLin_renImp_all.1]
  case refine_7 =>
    intro b ih ρ σ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    simp [tyShiftTerm, renLin_tyRenameTerm_all.1]
  all_goals intros <;> simp_all [renLin, substLin, renLinArgs, substLinArgs]

private theorem substLin_renLin_all :
    (∀ t σ ρ, substLin σ (renLin ρ t) = substLin (fun x => σ (ρ x)) t) ∧
    (∀ as σ ρ, substLinArgs σ (renLinArgs ρ as) = substLinArgs (fun x => σ (ρ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_2 =>
    intro A b ih σ ρ
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    cases x with | zero => rfl | succ n => rfl
  case refine_4 =>
    intro A b ih σ ρ
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => rfl))
  all_goals intros <;> simp_all [substLin, renLin, substLinArgs, renLinArgs]

private theorem renImp_substLin_all :
    (∀ t ρ σ, renImp ρ (substLin σ t) = substLin (fun x => renImp ρ (σ x)) (renImp ρ t)) ∧
    (∀ as ρ σ, renImpArgs ρ (substLinArgs σ as) = substLinArgs (fun x => renImp ρ (σ x)) (renImpArgs ρ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_2 =>
    intro A b ih ρ σ
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_))
    cases x with | zero => rfl | succ n => simp [liftLinSubst, renLin_renImp_all.1]
  case refine_4 =>
    intro A b ih ρ σ
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_))
    simp only [shiftImpInLinSubst, renImp_comp_all.1]
    exact renImp_congr_all.1 (σ x) _ _ fun y => by simp [liftRen]
  case refine_7 =>
    intro b ih ρ σ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_))
    simp [tyShiftTerm, renImp_tyRenameTerm_all.1]
  all_goals intros <;> simp_all [renImp, substLin, renImpArgs, substLinArgs]

private theorem tySubstTerm_substLin_all :
    (∀ t τ σ, tySubstTerm τ (substLin σ t) =
      substLin (fun x => tySubstTerm τ (σ x)) (tySubstTerm τ t)) ∧
    (∀ as τ σ, tySubstTermArgs τ (substLinArgs σ as) =
      substLinArgs (fun x => tySubstTerm τ (σ x)) (tySubstTermArgs τ as)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih τ σ
    refine congrArg (DLALTerm.lamLin (substTy τ A)) ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_))
    cases x with | zero => rfl | succ n => simp [liftLinSubst, renLin_tySubstTerm_all.1]
  · intro f a ihf iha τ σ; simp [tySubstTerm, substLin, ihf τ σ, iha τ σ]
  · intro A b ih τ σ
    refine congrArg (DLALTerm.lamImp (substTy τ A)) ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_))
    simp [shiftImpInLinSubst, renImp_tySubstTerm_all.1]
  · intro _ _ _ ihf _ τ σ; simp [tySubstTerm, substLin, ihf τ σ]
  · intro _ _ ihas _ τ σ; simp [tySubstTerm, substLin, ihas τ σ]
  · intro b ih τ σ
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_))
    simp only [tyShiftTerm, tyRenameTerm_tySubstTerm_all.1, tySubstTerm_tyRenameTerm_all.1]
    exact tySubstTerm_congr_all.1 (σ x) _ _ fun _ => rfl
  · intro _ _ ih τ σ; simp [tySubstTerm, substLin, ih τ σ]
  · intro _ _; rfl
  · intro _ _ ihas τ σ; simp [tySubstTermArgs, substLinArgs, ihas τ σ]
  · intro _ _ ihu ihas τ σ; simp [tySubstTermArgs, substLinArgs, ihu τ σ, ihas τ σ]

private theorem substLin_substLin_all :
    (∀ t σ₁ σ₂, substLin σ₁ (substLin σ₂ t) = substLin (fun x => substLin σ₁ (σ₂ x)) t) ∧
    (∀ as σ₁ σ₂, substLinArgs σ₁ (substLinArgs σ₂ as) = substLinArgs (fun x => substLin σ₁ (σ₂ x)) as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro A b ih σ₁ σ₂
    refine congrArg (DLALTerm.lamLin A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    cases x with
    | zero => rfl
    | succ n =>
        have hlt : ¬ n + 1 < 1 := by omega
        simp only [liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel]
        rw [substLin_renLin_all.1, renLin_substLin_all.1]
        rfl
  · intro f a ihf iha σ₁ σ₂; simp [substLin, ihf σ₁ σ₂, iha σ₁ σ₂]
  · intro A b ih σ₁ σ₂
    refine congrArg (DLALTerm.lamImp A) ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    exact (renImp_substLin_all.1 (σ₂ x) Nat.succ σ₁).symm
  · intro _ _ _ ihf _ σ₁ σ₂; simp [substLin, ihf σ₁ σ₂]
  · intro _ _ ihas _ σ₁ σ₂; simp [substLin, ihas σ₁ σ₂]
  · intro b ih σ₁ σ₂
    refine congrArg DLALTerm.tLam ((ih _ _).trans (substLin_congr_all.1 b _ _ fun x => ?_))
    simp only [tyShiftTerm, tyRenameTerm_eq_tySubstTerm_all.1, tySubstTerm_substLin_all.1]
  · intro _ _ ih σ₁ σ₂; simp [substLin, ih σ₁ σ₂]
  · intro _ _; rfl
  · intro _ _ ihas σ₁ σ₂; simp [substLinArgs, ihas σ₁ σ₂]
  · intro _ _ ihu ihas σ₁ σ₂; simp [substLinArgs, ihu σ₁ σ₂, ihas σ₁ σ₂]

/-- Lifting equivalence `liftRen 1 (liftRen k ρ) = liftRen (k + 1) ρ`. -/
private theorem liftRen_succ_liftRen (k : Nat) (ρ : Nat → Nat) (x : Nat) :
    liftRen 1 (liftRen k ρ) x = liftRen (k + 1) ρ x := by
  cases x with
  | zero => simp [liftRen]
  | succ n =>
      have h0 : ¬ n + 1 < 1 := by omega
      simp only [liftRen, h0, ↓reduceIte, Nat.add_sub_cancel]
      split <;> split <;> simp <;> omega

private theorem renLinArgs_len (ρ : Nat → Nat) :
    ∀ as : List (Sum Nat DLALTerm), (renLinArgs ρ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (renLinArgs_len ρ as)
  | .inr _ :: as => congrArg Nat.succ (renLinArgs_len ρ as)

private theorem renImpArgs_len (ρ : Nat → Nat) :
    ∀ as : List (Sum Nat DLALTerm), (renImpArgs ρ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (renImpArgs_len ρ as)
  | .inr _ :: as => congrArg Nat.succ (renImpArgs_len ρ as)

private theorem tySubstTermArgs_len (σ : Nat → DLALType) :
    ∀ as : List (Sum Nat DLALTerm), (tySubstTermArgs σ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (tySubstTermArgs_len σ as)
  | .inr _ :: as => congrArg Nat.succ (tySubstTermArgs_len σ as)

private theorem substLinArgs_len (σ : Nat → DLALTerm) :
    ∀ as : List (Sum Nat DLALTerm), (substLinArgs σ as).length = as.length
  | [] => rfl
  | .inl _ :: as => congrArg Nat.succ (substLinArgs_len σ as)
  | .inr _ :: as => congrArg Nat.succ (substLinArgs_len σ as)

private theorem renLinArgs_append (ρ : Nat → Nat) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    renLinArgs ρ (as₁ ++ as₂) = renLinArgs ρ as₁ ++ renLinArgs ρ as₂ := by
  induction as₁ with | nil => rfl | cons x xs ih => cases x <;> simp [renLinArgs, ih]

private theorem renImpArgs_append (ρ : Nat → Nat) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    renImpArgs ρ (as₁ ++ as₂) = renImpArgs ρ as₁ ++ renImpArgs ρ as₂ := by
  induction as₁ with | nil => rfl | cons x xs ih => cases x <;> simp [renImpArgs, ih]

private theorem tySubstTermArgs_append (σ : Nat → DLALType) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    tySubstTermArgs σ (as₁ ++ as₂) = tySubstTermArgs σ as₁ ++ tySubstTermArgs σ as₂ := by
  induction as₁ with | nil => rfl | cons x xs ih => cases x <;> simp [tySubstTermArgs, ih]

private theorem substLinArgs_append (σ : Nat → DLALTerm) (as₁ as₂ : List (Sum Nat DLALTerm)) :
    substLinArgs σ (as₁ ++ as₂) = substLinArgs σ as₁ ++ substLinArgs σ as₂ := by
  induction as₁ with | nil => rfl | cons x xs ih => cases x <;> simp [substLinArgs, ih]

private theorem renLin_substImp_all :
    (∀ t ρ k s arg, renLin ρ (substImp k s arg t) = substImp k s arg (renLin ρ t)) ∧
    (∀ as ρ k s arg,
      (substImpPara k s arg (renLinArgs ρ as)).1 = renLinArgs ρ (substImpPara k s arg as).1 ∧
      (substImpPara k s arg (renLinArgs ρ as)).2 = (substImpPara k s arg as).2) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro _ _ ih ρ k s arg; simp [renLin, substImp, ih]
  · intro _ _ ihf iha ρ k s arg; simp [renLin, substImp, ihf, iha]
  · intro _ _ ih ρ k s arg; simp [renLin, substImp, ih]
  · intro f src a ihf _ ρ k s arg
    cases src with
    | none => simp [renLin, substImp, ihf]
    | some j => by_cases hjk : j = k <;> simp [renLin, substImp, hjk, ihf]
  · intro as b ihas _ ρ k s arg
    have h := ihas ρ k s arg
    simp only [renLin, substImp, h.1, h.2]
  · intro _ ih ρ k s arg; simp [renLin, substImp, ih]
  · intro _ _ ih ρ k s arg; simp [renLin, substImp, ih]
  · intro _ _ _ _; exact ⟨rfl, rfl⟩
  · intro j as ihas ρ k s arg
    have h := ihas ρ k s arg
    dsimp only [renLinArgs, substImpPara]
    by_cases hjk : j = k
    · cases s <;> simp [hjk, h.1, h.2, renLinArgs]
    · simp [hjk, h.1, h.2, renLinArgs]
  · intro u as ihu ihas ρ k s arg
    have hu := ihu ρ k s arg; have ha := ihas ρ k s arg
    simp only [renLinArgs, substImpPara, hu, ha.1, ha.2, and_self]

private theorem substImp_renImp_insert_all :
    (∀ t k s arg, substImp k s arg (renImp (liftRen k Nat.succ) t) = t) ∧
    (∀ as k s arg,
      (substImpPara k s arg (renImpArgs (liftRen k Nat.succ) as)).1 = as ∧
      ∀ i, (substImpPara k s arg (renImpArgs (liftRen k Nat.succ) as)).2 i = .var i) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro _ _ ih k s arg; simp [renImp, substImp, ih]
  · intro _ _ ihf iha k s arg; simp [renImp, substImp, ihf, iha]
  · intro _ _ ih k s arg
    simp only [renImp, substImp]
    rw [renImp_congr_all.1 _ _ _ (liftRen_succ_liftRen k Nat.succ), ih]
  · intro f src a ihf _ k s arg
    cases src with
    | none => simp [renImp, substImp, ihf]
    | some j =>
        by_cases hjk : j < k
        · have hl : liftRen k Nat.succ j = j := by simp [liftRen, hjk]
          simp [renImp, substImp, hl, show j ≠ k by omega, hjk, ihf]
        · have hl : liftRen k Nat.succ j = j + 1 := by simp [liftRen, hjk]; omega
          have hne : j + 1 ≠ k := by omega
          have hnl : ¬ j + 1 < k := by omega
          simp [renImp, substImp, hl, hne, hnl, ihf]
  · intro as b ihas _ k s arg
    have h := ihas k s arg
    simp only [renImp, substImp, h.1]
    congr 1
    exact (substLin_congr_all.1 b _ _ h.2).trans (substLin_id_all.1 b)
  · intro _ ih k s arg; simp [renImp, substImp, ih]
  · intro _ _ ih k s arg; simp [renImp, substImp, ih]
  · intro _ _ _; exact ⟨rfl, fun _ => rfl⟩
  · intro j as ihas k s arg
    have h := ihas k s arg
    dsimp only [renImpArgs, substImpPara]
    by_cases hjk : j < k
    · have hl : liftRen k Nat.succ j = j := by simp [liftRen, hjk]
      simp only [hl, show j ≠ k by omega, ↓reduceIte, hjk, h.1]
      refine ⟨trivial, fun i => ?_⟩
      cases i with
      | zero => rfl
      | succ m => simp [h.2 m, renLin]
    · have hl : liftRen k Nat.succ j = j + 1 := by simp [liftRen, hjk]; omega
      have hne : j + 1 ≠ k := by omega
      have hnl : ¬ j + 1 < k := by omega
      simp only [hl, hne, ↓reduceIte, hnl, Nat.add_sub_cancel, h.1]
      refine ⟨trivial, fun i => ?_⟩
      cases i with
      | zero => rfl
      | succ m => simp [h.2 m, renLin]
  · intro u as ihu ihas k s arg
    have hu := ihu k s arg; have ha := ihas k s arg
    simp only [renImpArgs, substImpPara, hu, ha.1]
    refine ⟨trivial, fun i => ?_⟩
    cases i with
    | zero => rfl
    | succ m => simp [ha.2 m, renLin]

private theorem tySubstTerm_substImp_all :
    (∀ t τ k s arg,
      tySubstTerm τ (substImp k s arg t) = substImp k s (tySubstTerm τ arg) (tySubstTerm τ t)) ∧
    (∀ as τ k s arg,
      (substImpPara k s (tySubstTerm τ arg) (tySubstTermArgs τ as)).1 =
        tySubstTermArgs τ (substImpPara k s arg as).1 ∧
      ∀ i, (substImpPara k s (tySubstTerm τ arg) (tySubstTermArgs τ as)).2 i =
        tySubstTerm τ ((substImpPara k s arg as).2 i)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro _ _ ih τ k s arg; simp [tySubstTerm, substImp, ih]
  · intro _ _ ihf iha τ k s arg; simp [tySubstTerm, substImp, ihf, iha]
  · intro _ _ ih τ k s arg; simp [tySubstTerm, substImp, ih]
  · intro f src a ihf _ τ k s arg
    cases src with
    | none => simp [tySubstTerm, substImp, ihf]
    | some j =>
        by_cases hjk : j = k
        · simp only [tySubstTerm, substImp, hjk, ↓reduceIte, ihf]
          congr 1
          simp only [substLin0, tySubstTerm_substLin_all.1]
          exact substLin_congr_all.1 _ _ _ fun x => by cases x <;> rfl
        · simp [tySubstTerm, substImp, hjk, ihf]
  · intro as b ihas _ τ k s arg
    have h := ihas τ k s arg
    simp only [tySubstTerm, substImp, h.1]
    congr 1
    exact (tySubstTerm_substLin_all.1 b τ _).trans (substLin_congr_all.1 _ _ _ fun x => (h.2 x).symm)
  · intro b ih τ k s arg
    have heq : tyShiftTerm (tySubstTerm τ arg) = tySubstTerm (liftTySubst τ) (tyShiftTerm arg) := by
      simp only [tyShiftTerm, tyRenameTerm_tySubstTerm_all.1, tySubstTerm_tyRenameTerm_all.1]
      exact tySubstTerm_congr_all.1 arg _ _ fun _ => rfl
    simp [tySubstTerm, substImp, ih, heq]
  · intro _ _ ih τ k s arg; simp [tySubstTerm, substImp, ih]
  · intro _ _ _ _; exact ⟨rfl, fun _ => rfl⟩
  · intro j as ihas τ k s arg
    have h := ihas τ k s arg
    dsimp only [tySubstTermArgs, substImpPara]
    by_cases hjk : j = k
    · cases s with
      | none =>
          simp only [hjk, ↓reduceIte]
          refine ⟨h.1, fun i => ?_⟩
          cases i with | zero => rfl | succ m => exact h.2 m
      | some dst =>
          simp only [hjk, ↓reduceIte, tySubstTermArgs]
          refine ⟨congrArg (Sum.inl dst :: ·) h.1, fun i => ?_⟩
          cases i with
          | zero => rfl
          | succ m => simp [renLin_tySubstTerm_all.1, h.2 m]
    · simp only [hjk, ↓reduceIte, tySubstTermArgs]
      refine ⟨congrArg (_ :: ·) h.1, fun i => ?_⟩
      cases i with
      | zero => rfl
      | succ m => simp [renLin_tySubstTerm_all.1, h.2 m]
  · intro u as ihu ihas τ k s arg
    have hu := ihu τ k s arg; have ha := ihas τ k s arg
    simp only [tySubstTermArgs, substImpPara, hu, ha.1]
    refine ⟨trivial, fun i => ?_⟩
    cases i with
    | zero => rfl
    | succ m => simp [renLin_tySubstTerm_all.1, ha.2 m]

private theorem renImp_substImp_lift_all :
    (∀ t ρ k s arg,
      renImp (liftRen k ρ) (substImp k s arg t) =
        substImp k (s.map (liftRen k ρ)) arg (renImp (liftRen (k + 1) ρ) t)) ∧
    (∀ as ρ k s arg,
      (substImpPara k (s.map (liftRen k ρ)) arg (renImpArgs (liftRen (k + 1) ρ) as)).1 =
        renImpArgs (liftRen k ρ) (substImpPara k s arg as).1 ∧
      (substImpPara k (s.map (liftRen k ρ)) arg (renImpArgs (liftRen (k + 1) ρ) as)).2 =
        (substImpPara k s arg as).2) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro _ _ ih ρ k s arg; simp [renImp, substImp, ih]
  · intro _ _ ihf iha ρ k s arg; simp [renImp, substImp, ihf, iha]
  · intro A b ih ρ k s arg
    have ih' := ih ρ (k + 1) (s.map Nat.succ) arg
    have hs : Option.map Nat.succ (Option.map (liftRen k ρ) s) =
        Option.map (liftRen (k + 1) ρ) (Option.map Nat.succ s) := by
      cases s with
      | none => rfl
      | some j =>
          simp only [Option.map_some, Option.some.injEq, liftRen]
          split <;> split <;> try omega
          · rw [show j.succ - (k + 1) = j - k by omega]; omega
    simp only [renImp, substImp]
    congr 1
    rw [renImp_congr_all.1 _ _ _ (liftRen_succ_liftRen k ρ), ih', hs,
      renImp_congr_all.1 _ _ _ (liftRen_succ_liftRen (k + 1) ρ)]
  · intro f src a ihf _ ρ k s arg
    cases src with
    | none => simp [renImp, substImp, ihf]
    | some j =>
        by_cases hjk : j = k
        · subst hjk
          have hj1 : liftRen (j + 1) ρ j = j := by simp [liftRen]
          simp [renImp, substImp, hj1, ihf]
        · by_cases hlt : j < k
          · have hj1 : liftRen (k + 1) ρ j = j := by simp [liftRen, show j < k + 1 by omega]
            have hjl : liftRen k ρ j = j := by simp [liftRen, hlt]
            simp [renImp, substImp, hjk, hlt, hj1, hjl, ihf]
          · have hj1 : liftRen (k + 1) ρ j = ρ (j - (k + 1)) + (k + 1) := by
              simp [liftRen, show ¬ j < k + 1 by omega]
            have hne : ρ (j - (k + 1)) + (k + 1) ≠ k := by omega
            have hnl : ¬ ρ (j - (k + 1)) + (k + 1) < k := by omega
            have hlk : liftRen k ρ (j - 1) = ρ (j - 1 - k) + k := by
              simp [liftRen, show ¬ j - 1 < k by omega]
            have hsub : ρ (j - (k + 1)) + (k + 1) - 1 = ρ (j - 1 - k) + k := by
              rw [show j - (k + 1) = j - 1 - k by omega]; omega
            simp [renImp, substImp, hjk, hlt, hj1, hne, hnl, hlk, hsub, ihf]
  · intro as b ihas _ ρ k s arg
    have h := ihas ρ k s arg
    simp only [renImp, substImp, h.1, h.2]
  · intro _ ih ρ k s arg; simp [renImp, substImp, ih]
  · intro _ _ ih ρ k s arg; simp [renImp, substImp, ih]
  · intro _ _ _ _; exact ⟨rfl, rfl⟩
  · intro j as ihas ρ k s arg
    have h := ihas ρ k s arg
    dsimp only [renImpArgs, substImpPara]
    by_cases hjk : j = k
    · subst hjk
      have hj1 : liftRen (j + 1) ρ j = j := by simp [liftRen]
      cases s with
      | none =>
          simp only [hj1, ↓reduceIte, h.1]
          refine ⟨rfl, ?_⟩
          funext x; cases x with | zero => rfl | succ m => exact congrFun h.2 m
      | some dst =>
          simp only [hj1, ↓reduceIte, renImpArgs, h.1]
          refine ⟨rfl, ?_⟩
          funext x; cases x with | zero => rfl | succ m => exact congrArg (renLin Nat.succ) (congrFun h.2 m)
    · by_cases hlt : j < k
      · have hj1 : liftRen (k + 1) ρ j = j := by simp [liftRen, show j < k + 1 by omega]
        have hjl : liftRen k ρ j = j := by simp [liftRen, hlt]
        simp [hjk, hlt, hj1, hjl, h.1, h.2, renImpArgs]
      · have hj1 : liftRen (k + 1) ρ j = ρ (j - (k + 1)) + (k + 1) := by
          simp [liftRen, show ¬ j < k + 1 by omega]
        have hne : ρ (j - (k + 1)) + (k + 1) ≠ k := by omega
        have hnl : ¬ ρ (j - (k + 1)) + (k + 1) < k := by omega
        have hlk : liftRen k ρ (j - 1) = ρ (j - 1 - k) + k := by
          simp [liftRen, show ¬ j - 1 < k by omega]
        have hsub : ρ (j - (k + 1)) + (k + 1) - 1 = ρ (j - 1 - k) + k := by
          rw [show j - (k + 1) = j - 1 - k by omega]; omega
        simp [hjk, hlt, hj1, hne, hnl, hlk, hsub, h.1, h.2, renImpArgs]
  · intro u as ihu ihas ρ k s arg
    have hu := ihu ρ k s arg; have ha := ihas ρ k s arg
    simp only [renImpArgs, substImpPara, hu, ha.1, ha.2, and_self]

/-- Single-step reduction is preserved by linear variable renaming `renLin`. -/
theorem dlalStep_renLin {t t' : DLALTerm} (ρ : Nat → Nat) (hs : DLALStep t t') :
    DLALStep (renLin ρ t) (renLin ρ t') := by
  induction hs generalizing ρ with
  | step0 hs0 =>
      cases hs0 with
      | @betaForall b B =>
          rw [renLin, renLin, tySubstTermTop, renLin_tySubstTerm_all.1]; exact .step0 .betaForall
      | @betaLin A b a =>
          have heq : renLin ρ (substLin0 a b) =
              substLin0 (renLin ρ a) (renLin (liftRen 1 ρ) b) := by
            simp only [substLin0, renLin_substLin_all.1, substLin_renLin_all.1]
            exact substLin_congr_all.1 b _ _ fun x => by
              cases x with | zero => rfl | succ n => rfl
          rw [renLin, renLin, heq]; exact .step0 .betaLin
      | @betaImp A b impSrc a =>
          have heq : renLin ρ (substImp0 impSrc a b) = substImp0 impSrc a (renLin ρ b) :=
            renLin_substImp_all.1 b ρ 0 impSrc a
          rw [renLin, renLin, heq]; exact .step0 .betaImp
      | @betaParaPara pre argsU bu post b =>
          simp only [renLin, renLinArgs_append, renLinArgs]
          rw [← renLinArgs_len ρ pre, ← renLinArgs_len ρ argsU]
          exact .step0 (.betaParaPara _ _ bu _ b)
  | lamLin _ ih => exact .lamLin (ih _)
  | appLinL _ ih => exact .appLinL (ih _)
  | appLinR _ ih => exact .appLinR (ih _)
  | lamImp _ ih => exact .lamImp (ih _)
  | appImpL _ ih => exact .appImpL (ih _)
  | appImpR h => exact .appImpR h
  | paraArg pre post b _ ih =>
      simp only [renLin, renLinArgs_append, renLinArgs]; exact .paraArg _ _ b (ih ρ)
  | paraBody h => exact .paraBody h
  | tLam _ ih => exact .tLam (ih _)
  | tApp _ ih => exact .tApp (ih _)

/-- Single-step reduction is preserved by intuitionistic variable renaming `renImp`. -/
theorem dlalStep_renImp {t t' : DLALTerm} (ρ : Nat → Nat) (hs : DLALStep t t') :
    DLALStep (renImp ρ t) (renImp ρ t') := by
  induction hs generalizing ρ with
  | step0 hs0 =>
      cases hs0 with
      | @betaForall b B =>
          rw [renImp, renImp, tySubstTermTop, renImp_tySubstTerm_all.1]; exact .step0 .betaForall
      | @betaLin A b a =>
          have heq : renImp ρ (substLin0 a b) = substLin0 (renImp ρ a) (renImp ρ b) := by
            simp only [substLin0, renImp_substLin_all.1]
            exact substLin_congr_all.1 _ _ _ fun x => by cases x <;> rfl
          rw [renImp, renImp, heq]; exact .step0 .betaLin
      | @betaImp A b impSrc a =>
          have heq : renImp ρ (substImp0 impSrc a b) =
              substImp0 (impSrc.map ρ) a (renImp (liftRen 1 ρ) b) := by
            have h := renImp_substImp_lift_all.1 b ρ 0 impSrc a
            simpa [substImp0, liftRen] using h
          rw [renImp, renImp, heq]; exact .step0 .betaImp
      | @betaParaPara pre argsU bu post b =>
          simp only [renImp, renImpArgs_append, renImpArgs]
          rw [← renImpArgs_len ρ pre, ← renImpArgs_len ρ argsU]
          exact .step0 (.betaParaPara _ _ bu _ b)
  | lamLin _ ih => exact .lamLin (ih _)
  | appLinL _ ih => exact .appLinL (ih _)
  | appLinR _ ih => exact .appLinR (ih _)
  | lamImp _ ih => exact .lamImp (ih _)
  | appImpL _ ih => exact .appImpL (ih _)
  | appImpR h => exact .appImpR h
  | paraArg pre post b _ ih =>
      simp only [renImp, renImpArgs_append, renImpArgs]; exact .paraArg _ _ b (ih ρ)
  | paraBody h => exact .paraBody h
  | tLam _ ih => exact .tLam (ih _)
  | tApp _ ih => exact .tApp (ih _)

/-- Single-step reduction is preserved by type substitution `tySubstTerm`. -/
theorem dlalStep_tySubstTerm {t t' : DLALTerm} (σ : Nat → DLALType) (hs : DLALStep t t') :
    DLALStep (tySubstTerm σ t) (tySubstTerm σ t') := by
  induction hs generalizing σ with
  | step0 hs0 =>
      cases hs0 with
      | @betaForall b B =>
          have heq : tySubstTerm σ (tySubstTermTop B b) =
              tySubstTermTop (substTy σ B) (tySubstTerm (liftTySubst σ) b) := by
            simp only [tySubstTermTop, tySubstTerm_comp_all.1]
            exact tySubstTerm_congr_all.1 b _ _ fun x => by
              cases x with
              | zero => rfl
              | succ n => simp [liftTySubst, tyShift, substTy, substTy_renTy]
          rw [tySubstTerm, tySubstTerm, heq]; exact .step0 .betaForall
      | @betaLin A b a =>
          have heq : tySubstTerm σ (substLin0 a b) =
              substLin0 (tySubstTerm σ a) (tySubstTerm σ b) := by
            simp only [substLin0, tySubstTerm_substLin_all.1]
            exact substLin_congr_all.1 _ _ _ fun x => by cases x <;> rfl
          rw [tySubstTerm, tySubstTerm, heq]; exact .step0 .betaLin
      | @betaImp A b impSrc a =>
          simp only [tySubstTerm, substImp0, tySubstTerm_substImp_all.1]
          exact .step0 .betaImp
      | @betaParaPara pre argsU bu post b =>
          have hmg : tySubstTerm σ (paraMergeLin pre.length argsU.length bu b) =
              paraMergeLin (tySubstTermArgs σ pre).length (tySubstTermArgs σ argsU).length
                (tySubstTerm σ bu) (tySubstTerm σ b) := by
            rw [tySubstTermArgs_len σ pre, tySubstTermArgs_len σ argsU]
            simp only [paraMergeLin, tySubstTerm_substLin_all.1]
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            dsimp only [paraMergeSubst]
            split
            · rfl
            · split
              · exact (renLin_tySubstTerm_all.1 _ _ _).symm
              · rfl
          simp only [tySubstTerm, tySubstTermArgs_append, tySubstTermArgs, hmg]
          exact .step0 (.betaParaPara _ _ _ _ _)
  | lamLin _ ih => exact .lamLin (ih _)
  | appLinL _ ih => exact .appLinL (ih _)
  | appLinR _ ih => exact .appLinR (ih _)
  | lamImp _ ih => exact .lamImp (ih _)
  | appImpL _ ih => exact .appImpL (ih _)
  | appImpR _ ih => exact .appImpR (ih _)
  | paraArg pre post b _ ih =>
      simp only [tySubstTerm, tySubstTermArgs_append, tySubstTermArgs]; exact .paraArg _ _ _ (ih σ)
  | paraBody _ ih => exact .paraBody (ih _)
  | tLam _ ih => exact .tLam (ih _)
  | tApp _ ih => exact .tApp (ih _)

private theorem renImp_liftSucc_substImp_all :
    (∀ t c k s arg, c ≤ k →
      renImp (liftRen c Nat.succ) (substImp k s arg t) =
        substImp (k + 1) (s.map (liftRen c Nat.succ)) arg (renImp (liftRen c Nat.succ) t)) ∧
    (∀ as c k s arg, c ≤ k →
      (substImpPara (k + 1) (s.map (liftRen c Nat.succ)) arg (renImpArgs (liftRen c Nat.succ) as)).1 =
        renImpArgs (liftRen c Nat.succ) (substImpPara k s arg as).1 ∧
      (substImpPara (k + 1) (s.map (liftRen c Nat.succ)) arg (renImpArgs (liftRen c Nat.succ) as)).2 =
        (substImpPara k s arg as).2) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _; rfl
  · intro _ _ ih c k s arg hck; simp [renImp, substImp, ih c k s arg hck]
  · intro _ _ ihf iha c k s arg hck; simp [renImp, substImp, ihf c k s arg hck, iha c k s arg hck]
  · intro A b ih c k s arg hck
    have ih' := ih (c + 1) (k + 1) (s.map Nat.succ) arg (by omega)
    have hs : Option.map Nat.succ (Option.map (liftRen c Nat.succ) s) =
        Option.map (liftRen (c + 1) Nat.succ) (Option.map Nat.succ s) := by
      cases s with
      | none => rfl
      | some j =>
          simp only [Option.map_some, Option.some.injEq, liftRen]
          split <;> split <;> try omega
    simp only [renImp, substImp]
    congr 1
    rw [renImp_congr_all.1 _ _ _ (liftRen_succ_liftRen c Nat.succ), ih', hs,
      renImp_congr_all.1 _ _ _ (liftRen_succ_liftRen c Nat.succ)]
  · intro f src a ihf _ c k s arg hck
    have hf := ihf c k s arg hck
    cases src with
    | none => simp [renImp, substImp, hf]
    | some j =>
        by_cases hjk : j = k
        · subst hjk
          have hl : liftRen c Nat.succ j = j + 1 := by simp [liftRen, show ¬ j < c by omega]; omega
          simp [renImp, substImp, hl, hf]
        · by_cases hlt : j < k
          · have h1 : liftRen c Nat.succ j < k + 1 := by simp only [liftRen]; split <;> omega
            have hne : liftRen c Nat.succ j ≠ k + 1 := by omega
            simp [renImp, substImp, hjk, hlt, h1, hne, hf]
          · have hl : liftRen c Nat.succ j = j + 1 := by simp [liftRen, show ¬ j < c by omega]; omega
            have hnl : ¬ j - 1 < c := by omega
            have hl2 : liftRen c Nat.succ (j - 1) = j := by simp [liftRen, hnl]; omega
            simp [renImp, substImp, hjk, hlt, hl,
              show ¬ j + 1 < k + 1 by omega, hl2, hf]
  · intro as b ihas _ c k s arg hck
    have h := ihas c k s arg hck
    simp only [renImp, substImp, h.1, h.2]
  · intro _ ih c k s arg hck; simp [renImp, substImp, ih c k s (tyShiftTerm arg) hck]
  · intro _ _ ih c k s arg hck; simp [renImp, substImp, ih c k s arg hck]
  · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  · intro j as ihas c k s arg hck
    by_cases hjk : j = k
    · subst hjk
      have hl : liftRen c Nat.succ j = j + 1 := by simp [liftRen, show ¬ j < c by omega]; omega
      cases s with
      | none =>
          have h := ihas c j none arg hck
          refine ⟨?_, ?_⟩
          · dsimp only [renImpArgs, substImpPara]; simp only [hl, ↓reduceIte, Option.map_none]
            exact h.1
          · funext x; cases x with
            | zero => dsimp only [renImpArgs, substImpPara]; simp only [hl, ↓reduceIte, Option.map_none]
            | succ m =>
                dsimp only [renImpArgs, substImpPara]
                simp only [hl, ↓reduceIte, Option.map_none]
                exact congrFun h.2 m
      | some dst =>
          have h := ihas c j (some dst) arg hck
          refine ⟨?_, ?_⟩
          · dsimp only [renImpArgs, substImpPara]
            simp only [hl, ↓reduceIte, Option.map_some, renImpArgs]
            exact congrArg (Sum.inl (liftRen c Nat.succ dst) :: ·) h.1
          · funext x; cases x with
            | zero => dsimp only [renImpArgs, substImpPara]; simp only [hl, ↓reduceIte, Option.map_some]
            | succ m =>
                dsimp only [renImpArgs, substImpPara]
                simp only [hl, ↓reduceIte, Option.map_some]
                exact congrArg (renLin Nat.succ) (congrFun h.2 m)
    · by_cases hlt : j < k
      · have h := ihas c k s arg hck
        have h1 : liftRen c Nat.succ j < k + 1 := by simp only [liftRen]; split <;> omega
        have hne : liftRen c Nat.succ j ≠ k + 1 := by omega
        refine ⟨?_, ?_⟩
        · dsimp only [renImpArgs, substImpPara]
          simp only [hjk, hlt, hne, h1, ↓reduceIte, renImpArgs, h.1]
        · funext x; cases x with
          | zero => dsimp only [renImpArgs, substImpPara]; simp only [hjk, hne, ↓reduceIte]
          | succ m =>
              dsimp only [renImpArgs, substImpPara]; simp only [hjk, hne, ↓reduceIte]
              exact congrArg (renLin Nat.succ) (congrFun h.2 m)
      · have h := ihas c k s arg hck
        have hl : liftRen c Nat.succ j = j + 1 := by simp [liftRen, show ¬ j < c by omega]; omega
        have hne : j + 1 ≠ k + 1 := by omega
        have hnl : ¬ j + 1 < k + 1 := by omega
        have hnlc : ¬ j - 1 < c := by omega
        have hl2 : liftRen c Nat.succ (j - 1) = j := by simp [liftRen, hnlc]; omega
        refine ⟨?_, ?_⟩
        · dsimp only [renImpArgs, substImpPara]
          simp only [hjk, hlt, hl, hne, hnl, ↓reduceIte, Nat.add_sub_cancel, hl2, renImpArgs, h.1]
        · funext x; cases x with
          | zero => dsimp only [renImpArgs, substImpPara]; simp only [hjk, hl, hne, ↓reduceIte]
          | succ m =>
              dsimp only [renImpArgs, substImpPara]; simp only [hjk, hl, hne, ↓reduceIte]
              exact congrArg (renLin Nat.succ) (congrFun h.2 m)
  · intro u as ihu ihas c k s arg hck
    have hu := ihu c k s arg hck; have ha := ihas c k s arg hck
    refine ⟨?_, ?_⟩
    · dsimp only [renImpArgs, substImpPara]; simp only [hu, ha.1]
    · funext x; cases x with
      | zero => rfl
      | succ m =>
          dsimp only [renImpArgs, substImpPara]
          exact congrArg (renLin Nat.succ) (congrFun ha.2 m)

private theorem substImp_substLin_all :
    (∀ t σ k s arg,
      substImp k s arg (substLin σ t) =
        substLin (fun x => substImp k s arg (σ x)) (substImp k s arg t)) ∧
    (∀ as σ k s arg,
      (substImpPara k s arg (substLinArgs σ as)).1 =
        substLinArgs (fun x => substImp k s arg (σ x)) (substImpPara k s arg as).1 ∧
      ∀ i, (substImpPara k s arg (substLinArgs σ as)).2 i = (substImpPara k s arg as).2 i) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _; rfl
  · intro A b ih σ k s arg
    simp only [substImp, substLin]
    congr 1
    refine (ih _ _ _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_)
    cases x with
    | zero => rfl
    | succ n =>
        have hlt : ¬ n + 1 < 1 := by omega
        simp only [liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel, renLin_substImp_all.1]
  · intro _ _ ihf iha σ k s arg; simp [substImp, substLin, ihf, iha]
  · intro A b ih σ k s arg
    simp only [substImp, substLin]
    congr 1
    refine (ih _ _ _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_)
    have h := renImp_liftSucc_substImp_all.1 (σ x) 0 k s arg (Nat.zero_le k)
    simpa [shiftImpInLinSubst, liftRen] using h.symm
  · intro f src a ihf _ σ k s arg
    cases src with
    | none => simp [substImp, substLin, ihf]
    | some j => by_cases hjk : j = k <;> simp [substImp, substLin, hjk, ihf]
  · intro as b ihas _ σ k s arg
    have h := ihas σ k s arg
    simp only [substImp, substLin, h.1]
    congr 1
    exact substLin_congr_all.1 b _ _ h.2
  · intro b ih σ k s arg
    simp only [substImp, substLin]
    congr 1
    refine (ih _ _ _ _).trans (substLin_congr_all.1 _ _ _ fun x => ?_)
    have h := tySubstTerm_substImp_all.1 (σ x) (fun v => .tvar (v + 1)) k s arg
    rw [← tyRenameTerm_eq_tySubstTerm_all.1] at h
    simpa only [tyShiftTerm, tyShift, tyRenameTerm_eq_tySubstTerm_all.1] using h.symm
  · intro _ _ ih σ k s arg; simp [substImp, substLin, ih]
  · intro _ _ _ _; exact ⟨rfl, fun _ => rfl⟩
  · intro j as ihas σ k s arg
    have h := ihas σ k s arg
    dsimp only [substLinArgs, substImpPara]
    by_cases hjk : j = k
    · cases s with
      | none =>
          simp only [hjk, ↓reduceIte, h.1]
          refine ⟨trivial, fun i => ?_⟩
          cases i with | zero => rfl | succ m => exact h.2 m
      | some dst =>
          simp only [hjk, ↓reduceIte, substLinArgs, h.1]
          refine ⟨trivial, fun i => ?_⟩
          cases i with | zero => rfl | succ m => exact congrArg (renLin Nat.succ) (h.2 m)
    · simp only [hjk, ↓reduceIte, substLinArgs, h.1]
      refine ⟨trivial, fun i => ?_⟩
      cases i with | zero => rfl | succ m => exact congrArg (renLin Nat.succ) (h.2 m)
  · intro u as ihu ihas σ k s arg
    have hu := ihu σ k s arg; have ha := ihas σ k s arg
    simp only [substLinArgs, substImpPara, hu, ha.1]
    refine ⟨trivial, fun i => ?_⟩
    cases i with | zero => rfl | succ m => exact congrArg (renLin Nat.succ) (ha.2 m)

/-- Single-step reduction is preserved by linear substitution `substLin`. -/
theorem dlalStep_substLin {t t' : DLALTerm} (σ : Nat → DLALTerm) (hs : DLALStep t t') :
    DLALStep (substLin σ t) (substLin σ t') := by
  induction hs generalizing σ with
  | step0 hs0 =>
      cases hs0 with
      | @betaForall b B =>
          have heq : substLin σ (tySubstTermTop B b) =
              tySubstTermTop B (substLin (fun x => tyShiftTerm (σ x)) b) := by
            simp only [tySubstTermTop, tySubstTerm_substLin_all.1]
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            simp only [tyShiftTerm, tySubstTerm_tyRenameTerm_all.1]
            exact (tySubstTerm_id_all.1 (σ x)).symm
          rw [substLin, substLin, heq]; exact .step0 .betaForall
      | @betaLin A b a =>
          have heq : substLin σ (substLin0 a b) = substLin0 (substLin σ a) (substLin (liftLinSubst 1 σ) b) := by
            simp only [substLin0, substLin_substLin_all.1]
            refine substLin_congr_all.1 b _ _ fun x => ?_
            cases x with
            | zero => rfl
            | succ n =>
                have hlt : ¬ n + 1 < 1 := by omega
                simp only [liftLinSubst, hlt, ↓reduceIte, Nat.add_sub_cancel, substLin_renLin_all.1]
                exact (substLin_id_all.1 (σ n)).symm
          rw [substLin, substLin, heq]; exact .step0 .betaLin
      | @betaImp A b impSrc a =>
          have heq : substLin σ (substImp0 impSrc a b) =
              substImp0 impSrc a (substLin (shiftImpInLinSubst σ) b) := by
            simp only [substImp0, substImp_substLin_all.1]
            refine substLin_congr_all.1 _ _ _ fun x => ?_
            have h := substImp_renImp_insert_all.1 (σ x) 0 impSrc a
            simpa [shiftImpInLinSubst, liftRen] using h.symm
          rw [substLin, substLin, heq]; exact .step0 .betaImp
      | @betaParaPara pre argsU bu post b =>
          simp only [substLin, substLinArgs_append, substLinArgs]
          rw [← substLinArgs_len σ pre, ← substLinArgs_len σ argsU]
          exact .step0 (.betaParaPara _ _ bu _ b)
  | lamLin _ ih => exact .lamLin (ih _)
  | appLinL _ ih => exact .appLinL (ih _)
  | appLinR _ ih => exact .appLinR (ih _)
  | lamImp _ ih => exact .lamImp (ih _)
  | appImpL _ ih => exact .appImpL (ih _)
  | appImpR h => exact .appImpR h
  | paraArg pre post b _ ih =>
      simp only [substLin, substLinArgs_append, substLinArgs]; exact .paraArg _ _ b (ih σ)
  | paraBody h => exact .paraBody h
  | tLam _ ih => exact .tLam (ih _)
  | tApp _ ih => exact .tApp (ih _)

private theorem dlalSteps_lift (f : DLALTerm → DLALTerm) (hf : ∀ {x y}, DLALStep x y → DLALStep (f x) (f y))
    {x y : DLALTerm} (h : DLALSteps x y) : DLALSteps (f x) (f y) := by
  induction h with | refl => exact .refl _ | head s _ ih => exact .head (hf s) ih

private theorem dlalSteps_renLin {t t' : DLALTerm} (ρ : Nat → Nat) (h : DLALSteps t t') :
    DLALSteps (renLin ρ t) (renLin ρ t') := dlalSteps_lift _ (dlalStep_renLin ρ) h

private theorem dlalSteps_renImp {t t' : DLALTerm} (ρ : Nat → Nat) (h : DLALSteps t t') :
    DLALSteps (renImp ρ t) (renImp ρ t') := dlalSteps_lift _ (dlalStep_renImp ρ) h

private theorem dlalSteps_tyRenameTerm {t t' : DLALTerm} (ξ : Nat → Nat) (h : DLALSteps t t') :
    DLALSteps (tyRenameTerm ξ t) (tyRenameTerm ξ t') := by
  rw [tyRenameTerm_eq_tySubstTerm_all.1, tyRenameTerm_eq_tySubstTerm_all.1]
  exact dlalSteps_lift _ (dlalStep_tySubstTerm _) h

private theorem dlalSteps_lamLin {A b b'} (h : DLALSteps b b') : DLALSteps (.lamLin A b) (.lamLin A b') :=
  dlalSteps_lift _ .lamLin h

private theorem dlalSteps_appLinL {f f' a} (h : DLALSteps f f') : DLALSteps (.appLin f a) (.appLin f' a) :=
  dlalSteps_lift _ .appLinL h

private theorem dlalSteps_appLinR {f a a'} (h : DLALSteps a a') : DLALSteps (.appLin f a) (.appLin f a') :=
  dlalSteps_lift _ .appLinR h

private theorem dlalSteps_lamImp {A b b'} (h : DLALSteps b b') : DLALSteps (.lamImp A b) (.lamImp A b') :=
  dlalSteps_lift _ .lamImp h

private theorem dlalSteps_appImpL {f f' s a} (h : DLALSteps f f') : DLALSteps (.appImp f s a) (.appImp f' s a) :=
  dlalSteps_lift _ .appImpL h

private theorem dlalSteps_appImpR {f s a a'} (h : DLALSteps a a') : DLALSteps (.appImp f s a) (.appImp f s a') :=
  dlalSteps_lift _ .appImpR h

private theorem dlalSteps_paraArg {pre u u' post b} (h : DLALSteps u u') :
    DLALSteps (.para (pre ++ .inr u :: post) b) (.para (pre ++ .inr u' :: post) b) :=
  dlalSteps_lift _ (.paraArg pre post b) h

private theorem dlalSteps_paraBody {args b b'} (h : DLALSteps b b') : DLALSteps (.para args b) (.para args b') :=
  dlalSteps_lift _ .paraBody h

private theorem dlalSteps_tLam {b b'} (h : DLALSteps b b') : DLALSteps (.tLam b) (.tLam b') :=
  dlalSteps_lift _ .tLam h

private theorem dlalSteps_tApp {f f' B} (h : DLALSteps f f') : DLALSteps (.tApp f B) (.tApp f' B) :=
  dlalSteps_lift _ .tApp h

/-- Multi-step congruence of `substLin` across term-substitution steps. -/
theorem dlalSteps_substLin_arg :
    (∀ (b : DLALTerm) {σ₁ σ₂ : Nat → DLALTerm},
      (∀ x, DLALSteps (σ₁ x) (σ₂ x)) → DLALSteps (substLin σ₁ b) (substLin σ₂ b)) ∧
    (∀ (as : List (Sum Nat DLALTerm)) {σ₁ σ₂ : Nat → DLALTerm},
      (∀ x, DLALSteps (σ₁ x) (σ₂ x)) →
      ∀ pre b, DLALSteps (.para (pre ++ substLinArgs σ₁ as) b) (.para (pre ++ substLinArgs σ₂ as) b)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _ _ h; exact h i
  · intro _ _ ih _ _ h
    refine dlalSteps_lamLin (ih fun x => ?_)
    cases x with | zero => exact .refl _ | succ n => exact dlalSteps_renLin _ (h n)
  · intro _ _ ihf iha _ _ h; exact (dlalSteps_appLinL (ihf h)).trans (dlalSteps_appLinR (iha h))
  · intro _ _ ih _ _ h; exact dlalSteps_lamImp (ih fun x => dlalSteps_renImp _ (h x))
  · intro _ _ _ ihf _ _ _ h; exact dlalSteps_appImpL (ihf h)
  · intro as b ihas _ _ _ h
    have h0 := ihas h [] b
    simp only [List.nil_append] at h0
    exact h0
  · intro _ ih _ _ h; exact dlalSteps_tLam (ih fun x => dlalSteps_tyRenameTerm _ (h x))
  · intro _ _ ih _ _ h; exact dlalSteps_tApp (ih h)
  · intro _ _ _ _ _; exact .refl _
  · intro k _ ihas _ _ h pre b
    have := ihas h (pre ++ [.inl k]) b
    simpa only [List.append_assoc, List.cons_append, List.nil_append, substLinArgs] using this
  · intro u as ihu ihas σ₁ σ₂ h pre b
    have h1 := dlalSteps_paraArg (pre := pre) (post := substLinArgs σ₁ as) (b := b) (ihu h)
    have h2 := ihas h (pre ++ [.inr (substLin σ₂ u)]) b
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    exact h1.trans h2

private theorem dlalSteps_substLin0 {a a' b b' : DLALTerm}
    (ha : DLALSteps a a') (hb : DLALSteps b b') :
    DLALSteps (substLin0 a b) (substLin0 a' b') := by
  have h1 : DLALSteps (substLin0 a b) (substLin0 a b') := by
    induction hb with
    | refl => exact .refl _
    | head s _ ih => exact .head (dlalStep_substLin _ s) ih
  have h2 : DLALSteps (substLin0 a b') (substLin0 a' b') :=
    dlalSteps_substLin_arg.1 b' fun x => by cases x with | zero => exact ha | succ n => exact .refl _
  exact h1.trans h2

private theorem linScoped_renLin_shift :
    (∀ (t : DLALTerm) {m : Nat} (ρ : Nat → Nat) (k : Nat),
      linScoped m t = true → (∀ x, x < m → ρ x < k) → linScoped k (renLin ρ t) = true) ∧
    (∀ (as : List (Sum Nat DLALTerm)) {m : Nat} (ρ : Nat → Nat) (k : Nat),
      linScopedArgs m as = true → (∀ x, x < m → ρ x < k) → linScopedArgs k (renLinArgs ρ as) = true) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m ρ k hm hρ; simp only [renLin, linScoped, decide_eq_true_eq] at hm ⊢; exact hρ i hm
  · intro A b ih m ρ k hm hρ
    refine ih (m := m + 1) (liftRen 1 ρ) (k + 1) hm fun x hx => ?_
    cases x with
    | zero => simp [liftRen]
    | succ n =>
        have hlt : ¬ n + 1 < 1 := by omega
        simp only [liftRen, hlt, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.succ_lt_succ (hρ n (by omega))
  · intro _ _ ihf iha m ρ k hm hρ
    simp only [renLin, linScoped, Bool.and_eq_true] at hm ⊢
    exact ⟨ihf ρ k hm.1 hρ, iha ρ k hm.2 hρ⟩
  · intro _ _ ih m ρ k hm hρ; exact ih ρ k hm hρ
  · intro _ _ _ ihf _ m ρ k hm hρ
    simp only [renLin, linScoped, Bool.and_eq_true] at hm ⊢
    exact ⟨ihf ρ k hm.1 hρ, hm.2⟩
  · intro _ _ ihas _ m ρ k hm hρ
    simp only [renLin, linScoped, Bool.and_eq_true, renLinArgs_len] at hm ⊢
    exact ⟨ihas ρ k hm.1 hρ, hm.2⟩
  · intro _ ih m ρ k hm hρ; exact ih ρ k hm hρ
  · intro _ _ ih m ρ k hm hρ; exact ih ρ k hm hρ
  · intro _ _ _ _ _; rfl
  · intro _ _ ihas m ρ k hm hρ; exact ihas ρ k hm hρ
  · intro _ _ ihu ihas m ρ k hm hρ
    simp only [renLinArgs, linScopedArgs, Bool.and_eq_true] at hm ⊢
    exact ⟨ihu ρ k hm.1 hρ, ihas ρ k hm.2 hρ⟩

private theorem linScoped_tyRenameTerm_all :
    (∀ t ξ m, linScoped m (tyRenameTerm ξ t) = linScoped m t) ∧
    (∀ as ξ m, linScopedArgs m (tyRenameTermArgs ξ as) = linScopedArgs m as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro _ _ ih ξ m; exact ih ξ (m + 1)
  · intro _ _ ihf iha ξ m; simp [linScoped, tyRenameTerm, ihf ξ m, iha ξ m]
  · intro _ _ ih ξ m; exact ih ξ m
  · intro _ s _ ihf iha ξ m; simp [linScoped, tyRenameTerm, ihf ξ m, iha ξ _]
  · intro as _ ihas ihb ξ m
    simp [linScoped, tyRenameTerm, ihas ξ m, ihb ξ as.length]
  · intro _ ih ξ m; exact ih (liftTyRen 1 ξ) m
  · intro _ _ ih ξ m; exact ih ξ m
  · intro _ _; rfl
  · intro _ _ ihas ξ m; exact ihas ξ m
  · intro _ _ ihu ihas ξ m; simp [linScopedArgs, tyRenameTermArgs, ihu ξ m, ihas ξ m]

private theorem substLin_drop_ren (g σ : Nat → DLALTerm) (u : DLALTerm) (hg : ∀ i, g (i + 1) = σ i) :
    substLin g (renLin Nat.succ u) = substLin σ u :=
  (substLin_renLin_all.1 u g Nat.succ).trans (substLin_congr_all.1 u _ _ hg)

private theorem substLin_lift_ren (g σ : Nat → DLALTerm) (u : DLALTerm)
    (hg : ∀ i, g (i + 1) = renLin Nat.succ (σ i)) :
    substLin g (renLin Nat.succ u) = renLin Nat.succ (substLin σ u) :=
  (substLin_renLin_all.1 u g Nat.succ).trans
    ((substLin_congr_all.1 u _ _ hg).trans (renLin_substLin_all.1 u Nat.succ σ).symm)

private theorem substImpPara_append (k : Nat) (s : Option Nat) (arg : DLALTerm)
    (as₁ as₂ : List (Sum Nat DLALTerm)) :
    (substImpPara k s arg (as₁ ++ as₂)).1 =
      (substImpPara k s arg as₁).1 ++ (substImpPara k s arg as₂).1 ∧
    ∀ x, (substImpPara k s arg (as₁ ++ as₂)).2 x =
      if x < as₁.length then (substImpPara k s arg as₁).2 x
      else renLin (· + (substImpPara k s arg as₁).1.length) ((substImpPara k s arg as₂).2 (x - as₁.length)) := by
  induction as₁ with
  | nil =>
      refine ⟨rfl, fun x => ?_⟩
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substImpPara, Nat.add_zero]
      exact (renLin_id_all.1 _).symm
  | cons hd tl ih =>
      cases hd with
      | inl j =>
          dsimp only [List.cons_append, substImpPara]
          by_cases hjk : j = k
          · subst hjk; cases s with
            | none =>
                refine ⟨by simp [ih.1], fun x => ?_⟩
                cases x with
                | zero => simp
                | succ m =>
                    simp only [List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ↓reduceIte]
                    rw [ih.2 m]
            | some dst =>
                refine ⟨by simp [ih.1], fun x => ?_⟩
                cases x with
                | zero => simp
                | succ m =>
                    simp only [List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ↓reduceIte]
                    rw [ih.2 m]
                    by_cases hm_lt : m < tl.length
                    · simp [hm_lt]
                    · simp only [hm_lt, ↓reduceIte, renLin_comp_all.1]
                      exact renLin_congr_all.1 _ _ _ fun i => by omega
          · refine ⟨by simp [hjk, ih.1], fun x => ?_⟩
            cases x with
            | zero => simp [hjk]
            | succ m =>
                simp only [hjk, ↓reduceIte, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
                rw [ih.2 m]; split
                · rfl
                · simp only [renLin_comp_all.1]
                  exact renLin_congr_all.1 _ _ _ fun i => by omega
      | inr u =>
          dsimp only [List.cons_append, substImpPara]
          refine ⟨by simp [ih.1], fun x => ?_⟩
          cases x with
          | zero => simp
          | succ m =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
              rw [ih.2 m]; split
              · rfl
              · simp only [renLin_comp_all.1]
                exact renLin_congr_all.1 _ _ _ fun i => by omega

private theorem substLin_congr_scoped_all :
    (∀ (t : DLALTerm) (m : Nat) (σ₁ σ₂ : Nat → DLALTerm),
      linScoped m t = true → (∀ i, i < m → σ₁ i = σ₂ i) → substLin σ₁ t = substLin σ₂ t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (m : Nat) (σ₁ σ₂ : Nat → DLALTerm),
      linScopedArgs m as = true → (∀ i, i < m → σ₁ i = σ₂ i) →
      substLinArgs σ₁ as = substLinArgs σ₂ as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m σ₁ σ₂ hm hσ; simp only [linScoped, decide_eq_true_eq] at hm; exact hσ i hm
  · intro A b ih m σ₁ σ₂ hm hσ
    refine congrArg (DLALTerm.lamLin A) (ih (m + 1) _ _ hm fun i hi => ?_)
    cases i with | zero => rfl | succ n => simp [liftLinSubst, hσ n (by omega)]
  · intro _ _ ihf iha m σ₁ σ₂ hm hσ
    simp only [linScoped, Bool.and_eq_true] at hm
    simp [substLin, ihf m σ₁ σ₂ hm.1 hσ, iha m σ₁ σ₂ hm.2 hσ]
  · intro A b ih m σ₁ σ₂ hm hσ
    exact congrArg (DLALTerm.lamImp A) (ih m _ _ hm fun i hi => by simp [shiftImpInLinSubst, hσ i hi])
  · intro _ _ _ ihf _ m σ₁ σ₂ hm hσ
    simp only [linScoped, Bool.and_eq_true] at hm; simp [substLin, ihf m σ₁ σ₂ hm.1 hσ]
  · intro _ _ ihas _ m σ₁ σ₂ hm hσ
    simp only [linScoped, Bool.and_eq_true] at hm; simp [substLin, ihas m σ₁ σ₂ hm.1 hσ]
  · intro _ ih m σ₁ σ₂ hm hσ
    exact congrArg DLALTerm.tLam (ih m _ _ hm fun i hi => by simp [hσ i hi])
  · intro _ B ih m σ₁ σ₂ hm hσ; exact congrArg (fun f' => DLALTerm.tApp f' B) (ih m σ₁ σ₂ hm hσ)
  · intro _ _ _ _ _; rfl
  · intro k as ihas m σ₁ σ₂ hm hσ; exact congrArg (Sum.inl k :: ·) (ihas m σ₁ σ₂ hm hσ)
  · intro _ _ ihu ihas m σ₁ σ₂ hm hσ
    simp only [linScopedArgs, Bool.and_eq_true] at hm
    simp [substLinArgs, ihu m σ₁ σ₂ hm.1 hσ, ihas m σ₁ σ₂ hm.2 hσ]

private theorem substImpPara_linScoped (as : List (Sum Nat DLALTerm)) (k : Nat) (s : Option Nat)
    (arg : DLALTerm) (ha : linScoped (if s.isSome then 1 else 0) arg = true) :
    ∀ x, x < as.length → linScoped (substImpPara k s arg as).1.length ((substImpPara k s arg as).2 x) = true := by
  induction as with
  | nil => intro _ hx; simp at hx
  | cons hd tl ih =>
      intro x hx
      cases hd with
      | inl j =>
          by_cases hjk : j = k
          · subst hjk; cases s with
            | none =>
                simp only [substImpPara, ↓reduceIte]
                cases x with
                | zero => exact linScoped_mono _ (Nat.zero_le _) ha
                | succ n => exact ih n (by simp at hx; omega)
            | some dst =>
                simp only [substImpPara, ↓reduceIte]
                cases x with
                | zero => exact linScoped_mono _ (Nat.succ_le_succ (Nat.zero_le _)) ha
                | succ n =>
                    exact linScoped_renLin_shift.1 _ Nat.succ _ (ih n (by simp at hx; omega))
                      (fun _ hx' => Nat.succ_lt_succ hx')
          · simp only [substImpPara, hjk, ↓reduceIte]
            cases x with
            | zero => simp [linScoped]
            | succ n =>
                exact linScoped_renLin_shift.1 _ Nat.succ _ (ih n (by simp at hx; omega))
                  (fun _ hx' => Nat.succ_lt_succ hx')
      | inr u =>
          dsimp only [substImpPara]
          cases x with
          | zero => simp [linScoped]
          | succ n =>
              exact linScoped_renLin_shift.1 _ Nat.succ _ (ih n (by simp at hx; omega))
                (fun _ hx' => Nat.succ_lt_succ hx')

private theorem substLin_var_eq_renLin (t : DLALTerm) (ρ : Nat → Nat) :
    substLin (fun i => .var (ρ i)) t = renLin ρ t := by
  have h1 := substLin_renLin_all.1 t (fun i => DLALTerm.var i) ρ
  rw [substLin_id_all.1] at h1
  exact h1.symm

private theorem substImp_para_merge (pre argsU post : List (Sum Nat DLALTerm))
    (bu b : DLALTerm) (k : Nat) (s : Option Nat) (arg : DLALTerm)
    (harg : linScoped (if s.isSome then 1 else 0) arg = true)
    (hbu : linScoped argsU.length bu = true) :
    substLin (substImpPara k s arg (pre ++ argsU ++ post)).2 (paraMergeLin pre.length argsU.length bu b) =
      paraMergeLin (substImpPara k s arg pre).1.length (substImpPara k s arg argsU).1.length
        (substLin (substImpPara k s arg argsU).2 bu)
        (substLin (substImpPara k s arg (pre ++ .inr (.para argsU bu) :: post)).2 b) := by
  simp only [paraMergeLin, substLin_substLin_all.1]
  refine substLin_congr_all.1 b _ _ fun x => ?_
  have hap1 := substImpPara_append k s arg pre (argsU ++ post)
  have hap2 := substImpPara_append k s arg argsU post
  have hap3 := substImpPara_append k s arg pre (.inr (.para argsU bu) :: post)
  rcases Nat.lt_trichotomy x pre.length with hlt | heq | hgt
  · have hfix : paraMergeSubst pre.length argsU.length bu x = .var x := by simp [paraMergeSubst, hlt]
    rw [hfix, substLin, List.append_assoc, hap1.2 x, hap3.2 x]
    simp only [hlt, ↓reduceIte]
    have hscp := substImpPara_linScoped pre k s arg harg x hlt
    refine (substLin_eq_of_linScoped _ (substImpPara k s arg pre).1.length _ hscp fun i hi => ?_).symm
    simp [paraMergeSubst, hi]
  · subst heq
    have hm1 : paraMergeSubst pre.length argsU.length bu pre.length = renLin (· + pre.length) bu := by
      simp [paraMergeSubst]
    have hx3 : (substImpPara k s arg (pre ++ .inr (.para argsU bu) :: post)).2 pre.length =
        .var (substImpPara k s arg pre).1.length := by
      have hnl : ¬ pre.length < pre.length := Nat.lt_irrefl _
      rw [hap3.2 pre.length]
      simp only [hnl, ↓reduceIte, Nat.sub_self, substImpPara, renLin, Nat.zero_add]
    have hm2 : paraMergeSubst (substImpPara k s arg pre).1.length (substImpPara k s arg argsU).1.length
        (substLin (substImpPara k s arg argsU).2 bu) (substImpPara k s arg pre).1.length =
        renLin (· + (substImpPara k s arg pre).1.length) (substLin (substImpPara k s arg argsU).2 bu) := by
      simp [paraMergeSubst]
    rw [hm1, hx3, substLin, hm2, substLin_renLin_all.1, renLin_substLin_all.1]
    refine substLin_congr_scoped_all.1 bu argsU.length _ _ hbu fun i hi => ?_
    have hnl : ¬ i + pre.length < pre.length := by omega
    rw [List.append_assoc, hap1.2 (i + pre.length)]
    simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
    rw [hap2.2 i]
    simp only [hi, ↓reduceIte]
  · obtain ⟨m, rfl⟩ : ∃ m, x = pre.length + 1 + m := ⟨x - (pre.length + 1), by omega⟩
    have hm1 : paraMergeSubst pre.length argsU.length bu (pre.length + 1 + m) =
        .var (pre.length + (argsU.length + m)) := by
      simp only [paraMergeSubst, show ¬ (pre.length + 1 + m) < pre.length by omega, ↓reduceIte,
        show pre.length + 1 + m ≠ pre.length by omega]
      congr 1; omega
    have hnl1 : ¬ pre.length + (argsU.length + m) < pre.length := by omega
    have hnl2 : ¬ argsU.length + m < argsU.length := by omega
    have hnl3 : ¬ pre.length + 1 + m < pre.length := by omega
    rw [hm1, substLin, List.append_assoc, hap1.2]
    simp only [hnl1, ↓reduceIte]
    rw [show pre.length + (argsU.length + m) - pre.length = argsU.length + m by omega, hap2.2]
    simp only [hnl2, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hap3.2 (pre.length + 1 + m)]
    simp only [hnl3, ↓reduceIte, show pre.length + 1 + m - pre.length = m + 1 by omega]
    dsimp only [substImpPara]
    simp only [renLin_comp_all.1, substLin_renLin_all.1]
    rw [← substLin_var_eq_renLin]
    refine substLin_congr_all.1 _ _ _ fun i => ?_
    have hgt' : ¬ i + 1 + (substImpPara k s arg pre).1.length < (substImpPara k s arg pre).1.length := by omega
    have hne' : i + 1 + (substImpPara k s arg pre).1.length ≠ (substImpPara k s arg pre).1.length := by omega
    simp only [paraMergeSubst, hgt', hne', ↓reduceIte]
    congr 1; omega

mutual
  private def impArgLinScoped : DLALTerm → Bool
    | .var _ => true
    | .lamLin _ b => impArgLinScoped b
    | .appLin f a => impArgLinScoped f && impArgLinScoped a
    | .lamImp _ b => impArgLinScoped b
    | .appImp f src a =>
        impArgLinScoped f && impArgLinScoped a && linScoped (if src.isSome then 1 else 0) a
    | .para args b => impArgLinScopedArgs args && impArgLinScoped b
    | .tLam b => impArgLinScoped b
    | .tApp f _ => impArgLinScoped f

  private def impArgLinScopedArgs : List (Sum Nat DLALTerm) → Bool
    | [] => true
    | .inl _ :: as => impArgLinScopedArgs as
    | .inr u :: as => impArgLinScoped u && impArgLinScopedArgs as
end

private theorem hasDLALType_impArgLinScoped :
    (∀ {Γ Δ t A}, HasDLALType Γ Δ t A → impArgLinScoped t = true) ∧
    (∀ {Γ impSrc a A}, HasDLALImpArg Γ impSrc a A → impArgLinScoped a = true) ∧
    (∀ {Γ Δ args Bs}, HasDLALArgs Γ Δ args Bs → impArgLinScopedArgs args = true) :=
  HasDLALType.inductAll
    (P := fun _ _ t _ _ => impArgLinScoped t = true)
    (Pimp := fun _ _ a _ _ => impArgLinScoped a = true)
    (Pargs := fun _ _ args _ _ => impArgLinScopedArgs args = true)
    (fun _ => rfl) (fun _ ih => ih) (fun _ _ _ ihf iha => by simp [impArgLinScoped, ihf, iha])
    (fun _ ih => ih)
    (fun _ ha ihf iha => by simp [impArgLinScoped, ihf, iha, (hasDLALType_scoped.2.1 ha).1])
    (fun _ _ ihas ihb => by simp [impArgLinScoped, ihas, ihb])
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ iha => iha) (fun _ _ iha => iha)
    rfl (fun _ _ ihas => ihas) (fun _ _ _ ihu ihas => by simp [impArgLinScopedArgs, ihu, ihas])

private def substSrcImp (k : Nat) (s₁ s₂ : Option Nat) : Option Nat :=
  match s₂ with
  | none => none
  | some j => if j = k then s₁ else some (if j < k then j else j - 1)

private def substArgImp (k : Nat) (a₁ : DLALTerm) (s₂ : Option Nat) (a₂ : DLALTerm) : DLALTerm :=
  match s₂ with
  | some j => if j = k then substLin0 a₁ a₂ else a₂
  | none => a₂

private theorem substSrcImp_map_succ (k : Nat) (s₁ s₂ : Option Nat) :
    substSrcImp (k + 1) (s₁.map Nat.succ) (s₂.map Nat.succ) = (substSrcImp k s₁ s₂).map Nat.succ := by
  cases s₂ with
  | none => rfl
  | some j =>
      simp only [Option.map_some, substSrcImp]
      by_cases hjk : j = k
      · subst hjk; simp
      · by_cases hlt : j < k
        · simp [hjk, hlt]
        · simp [hjk, hlt, show ¬ j + 1 < k + 1 by omega]; omega

private theorem substArgImp_map_succ (k : Nat) (a₁ : DLALTerm) (s₂ : Option Nat) (a₂ : DLALTerm) :
    substArgImp (k + 1) a₁ (s₂.map Nat.succ) a₂ = substArgImp k a₁ s₂ a₂ := by
  cases s₂ with
  | none => rfl
  | some j => simp [substArgImp]

private theorem substArgImp_tyShift (k : Nat) (a₁ : DLALTerm) (s₂ : Option Nat) (a₂ : DLALTerm) :
    substArgImp k (tyShiftTerm a₁) s₂ (tyShiftTerm a₂) = tyShiftTerm (substArgImp k a₁ s₂ a₂) := by
  cases s₂ with
  | none => rfl
  | some j =>
      by_cases hjk : j = k
      · subst hjk
        simp only [substArgImp, ↓reduceIte, substLin0, tyShiftTerm, tyRenameTerm_eq_tySubstTerm_all.1,
          tySubstTerm_substLin_all.1]
        exact substLin_congr_all.1 _ _ _ fun x => by cases x <;> rfl
      · simp [substArgImp, hjk]

private theorem substImp_substImp_all :
    (∀ t c k s₁ a₁ s₂ a₂, c ≤ k → impArgLinScoped t = true →
      linScoped (if s₁.isSome then 1 else 0) a₁ = true →
      linScoped (if s₂.isSome then 1 else 0) a₂ = true →
      substImp k s₁ a₁ (substImp c s₂ a₂ t) =
        substImp c (substSrcImp k s₁ s₂) (substArgImp k a₁ s₂ a₂)
          (substImp (k + 1) (s₁.map (liftRen c Nat.succ)) a₁ t)) ∧
    (∀ as c k s₁ a₁ s₂ a₂, c ≤ k → impArgLinScopedArgs as = true →
      linScoped (if s₁.isSome then 1 else 0) a₁ = true →
      linScoped (if s₂.isSome then 1 else 0) a₂ = true →
      (substImpPara c (substSrcImp k s₁ s₂) (substArgImp k a₁ s₂ a₂)
          (substImpPara (k + 1) (s₁.map (liftRen c Nat.succ)) a₁ as).1).1 =
        (substImpPara k s₁ a₁ (substImpPara c s₂ a₂ as).1).1 ∧
      ∀ x, substLin (substImpPara k s₁ a₁ (substImpPara c s₂ a₂ as).1).2
             ((substImpPara c s₂ a₂ as).2 x) =
           substLin (substImpPara c (substSrcImp k s₁ s₂) (substArgImp k a₁ s₂ a₂)
             (substImpPara (k + 1) (s₁.map (liftRen c Nat.succ)) a₁ as).1).2
             ((substImpPara (k + 1) (s₁.map (liftRen c Nat.succ)) a₁ as).2 x)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _; rfl
  · intro _ _ ih c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂; exact congrArg _ (ih c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂)
  · intro _ _ ihf iha c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    simp only [impArgLinScoped, Bool.and_eq_true] at ht
    simp [substImp, ihf c k s₁ a₁ s₂ a₂ hck ht.1 ha₁ ha₂, iha c k s₁ a₁ s₂ a₂ hck ht.2 ha₁ ha₂]
  · intro A b ih c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    have ha₁' : linScoped (if (s₁.map Nat.succ).isSome then 1 else 0) a₁ = true := by cases s₁ <;> exact ha₁
    have ha₂' : linScoped (if (s₂.map Nat.succ).isSome then 1 else 0) a₂ = true := by cases s₂ <;> exact ha₂
    have h := ih (c + 1) (k + 1) (s₁.map Nat.succ) a₁ (s₂.map Nat.succ) a₂ (by omega) ht ha₁' ha₂'
    have hs1 : Option.map Nat.succ (Option.map (liftRen c Nat.succ) s₁) =
        Option.map (liftRen (c + 1) Nat.succ) (Option.map Nat.succ s₁) := by
      cases s₁ with
      | none => rfl
      | some j =>
          simp only [Option.map_some, Option.some.injEq, liftRen]
          split <;> split <;> omega
    rw [substImp, substImp, substImp, substImp, ← substSrcImp_map_succ, ← substArgImp_map_succ, hs1]
    exact congrArg (DLALTerm.lamImp A) h
  · intro f src a ihf _ c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    simp only [impArgLinScoped, Bool.and_eq_true] at ht
    have hf := ihf c k s₁ a₁ s₂ a₂ hck ht.1.1 ha₁ ha₂
    cases src with
    | none => simp [substImp, hf]
    | some j =>
        by_cases hjc : j = c
        · subst hjc
          have hne : j ≠ k + 1 := by omega
          have hlt : j < k + 1 := by omega
          simp only [substImp, ↓reduceIte, hne, hlt, hf]
          cases s₂ with
          | none => simp [substSrcImp, substArgImp]
          | some d =>
              by_cases hdk : d = k
              · subst hdk
                simp only [substSrcImp, substArgImp, ↓reduceIte, substLin0, substLin_substLin_all.1]
                congr 1
                refine substLin_congr_scoped_all.1 a 1 _ _ ht.2 fun i hi => ?_
                cases i with | zero => rfl | succ _ => omega
              · simp [substSrcImp, substArgImp, hdk]
        · by_cases hjc_lt : j < c
          · have hlt' : j < k := by omega
            have hne1 : j ≠ k + 1 := by omega
            have hlt1 : j < k + 1 := by omega
            simp [substImp, hjc, hjc_lt, hlt', hne1, hlt1, show j ≠ k by omega, hf]
          · by_cases hjk1 : j = k + 1
            · subst hjk1
              have hne_c : k + 1 ≠ c := by omega
              have hnl_c : ¬ k + 1 < c := by omega
              simp only [substImp, hne_c, hnl_c, ↓reduceIte, Nat.add_sub_cancel, hf]
              cases s₁ with
              | none => simp [substSrcImp]
              | some d =>
                  have hd1 : liftRen c Nat.succ d ≠ c := by simp only [liftRen]; split <;> omega
                  have hd2 : (if liftRen c Nat.succ d < c then liftRen c Nat.succ d
                      else liftRen c Nat.succ d - 1) = d := by
                    simp only [liftRen]
                    split
                    · simp [*]
                    · have hnl : ¬ (Nat.succ (d - c) + c < c) := by omega
                      simp only [hnl, ↓reduceIte]; omega
                  simp [hd1, hd2]
            · by_cases hjlt1 : j < k + 1
              · have hj1lt : j - 1 < k := by omega
                have hj1ne : j - 1 ≠ k := by omega
                simp [substImp, hjc, hjc_lt, hjk1, hjlt1, hj1ne, hj1lt, hf]
              · have hne2 : j - 1 ≠ k := by omega
                have hnl2 : ¬ j - 1 < k := by omega
                have hnl3 : ¬ j - 1 < c := by omega
                have hne3 : j - 1 ≠ c := by omega
                simp [substImp, hjc, hjc_lt, hjk1, hjlt1, hne2, hnl2, hne3, hnl3, hf]
  · intro as b ihas _ c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    simp only [impArgLinScoped, Bool.and_eq_true] at ht
    have h := ihas c k s₁ a₁ s₂ a₂ hck ht.1 ha₁ ha₂
    simp only [substImp, h.1, substLin_substLin_all.1]
    congr 1
    exact substLin_congr_all.1 b _ _ h.2
  · intro b ih c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    have ha₁' : linScoped (if s₁.isSome then 1 else 0) (tyShiftTerm a₁) = true := by
      simpa [tyShiftTerm] using (linScoped_tyRenameTerm_all.1 a₁ Nat.succ _).trans ha₁
    have ha₂' : linScoped (if s₂.isSome then 1 else 0) (tyShiftTerm a₂) = true := by
      simpa [tyShiftTerm] using (linScoped_tyRenameTerm_all.1 a₂ Nat.succ _).trans ha₂
    have h := ih c k s₁ (tyShiftTerm a₁) s₂ (tyShiftTerm a₂) hck ht ha₁' ha₂'
    simpa only [substImp, substArgImp_tyShift] using congrArg DLALTerm.tLam h
  · intro _ B ih c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    exact congrArg (fun f' => DLALTerm.tApp f' B) (ih c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂)
  · intro _ _ _ _ _ _ _ _ _ _; exact ⟨rfl, fun _ => rfl⟩
  · intro j as ihas c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    have h := ihas c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    by_cases hjc : j = c
    · subst hjc
      have hne1 : j ≠ k + 1 := by omega
      have hlt1 : j < k + 1 := by omega
      cases s₂ with
      | none =>
          simp only [substImpPara, substSrcImp, substArgImp, ↓reduceIte, hne1, hlt1] at h ⊢
          refine ⟨h.1, fun x => ?_⟩
          cases x with
          | zero => exact substLin_zero ha₂ _
          | succ m =>
              dsimp only
              rw [substLin_drop_ren _ _ _ fun _ => rfl]
              exact h.2 m
      | some d =>
          by_cases hdk : d = k
          · subst hdk
            cases s₁ with
            | none =>
                simp only [substImpPara, substSrcImp, substArgImp, ↓reduceIte, hne1, hlt1] at h ⊢
                refine ⟨h.1, fun x => ?_⟩
                cases x with
                | zero =>
                    exact substLin_congr_scoped_all.1 a₂ 1 _ _ ha₂ fun i hi => by
                      cases i with | zero => rfl | succ _ => omega
                | succ m =>
                    dsimp only
                    rw [substLin_drop_ren _ _ _ fun _ => rfl, substLin_drop_ren _ _ _ fun _ => rfl]
                    exact h.2 m
            | some dst =>
                simp only [substImpPara, substSrcImp, substArgImp, ↓reduceIte, hne1, hlt1] at h ⊢
                refine ⟨congrArg (Sum.inl dst :: ·) h.1, fun x => ?_⟩
                cases x with
                | zero =>
                    exact substLin_congr_scoped_all.1 a₂ 1 _ _ ha₂ fun i hi => by
                      cases i with | zero => rfl | succ _ => omega
                | succ m =>
                    exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
                      ((congrArg (renLin Nat.succ) (h.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)
          · simp only [substImpPara, substSrcImp, substArgImp, hdk, ↓reduceIte, hne1, hlt1] at h ⊢
            refine ⟨congrArg (_ :: ·) h.1, fun x => ?_⟩
            cases x with
            | zero => exact substLin_eq_of_linScoped a₂ 1 _ ha₂ fun i hi => by cases i <;> first | rfl | omega
            | succ m =>
                exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
                  ((congrArg (renLin Nat.succ) (h.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)
    · by_cases hjc_lt : j < c
      · have hne1 : j ≠ k + 1 := by omega
        have hlt1 : j < k + 1 := by omega
        have hnek : j ≠ k := by omega
        have hjk_lt : j < k := by omega
        simp only [substImpPara, hjc, ↓reduceIte, hjc_lt, hne1, hlt1, hnek, hjk_lt]
        refine ⟨congrArg (_ :: ·) h.1, fun x => ?_⟩
        cases x with
        | zero => rfl
        | succ m =>
            exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
              ((congrArg (renLin Nat.succ) (h.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)
      · by_cases hjk1 : j = k + 1
        · subst hjk1
          have hne_c : k + 1 ≠ c := by omega
          have hnl_c : ¬ k + 1 < c := by omega
          cases s₁ with
          | none =>
              simp only [substImpPara, hne_c, hnl_c, ↓reduceIte, Nat.add_sub_cancel, Option.map_none]
              refine ⟨h.1, fun x => ?_⟩
              cases x with
              | zero => exact (substLin_zero ha₁ _).symm
              | succ m => exact (substLin_drop_ren _ _ _ fun _ => rfl).trans (h.2 m)
          | some d =>
              have hd1 : liftRen c Nat.succ d ≠ c := by simp only [liftRen]; split <;> omega
              have hd2 : (if liftRen c Nat.succ d < c then liftRen c Nat.succ d
                  else liftRen c Nat.succ d - 1) = d := by
                simp only [liftRen]
                split
                · simp [*]
                · have hnl : ¬ (Nat.succ (d - c) + c < c) := by omega
                  simp only [hnl, ↓reduceIte]; omega
              simp only [substImpPara, hne_c, hnl_c, ↓reduceIte, Nat.add_sub_cancel, Option.map_some, hd1, hd2]
              refine ⟨congrArg (Sum.inl d :: ·) h.1, fun x => ?_⟩
              cases x with
              | zero =>
                  exact (substLin_eq_of_linScoped a₁ 1 _ ha₁ fun i hi => by cases i <;> first | rfl | omega).symm
              | succ m =>
                  exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
                    ((congrArg (renLin Nat.succ) (h.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)
        · by_cases hjlt1 : j < k + 1
          · have hjk : j - 1 ≠ k := by omega
            have hj1lt : j - 1 < k := by omega
            simp only [substImpPara, hjc, ↓reduceIte, hjc_lt, hjk1, hjlt1, hjk, hj1lt]
            refine ⟨congrArg (_ :: ·) h.1, fun x => ?_⟩
            cases x with
            | zero => rfl
            | succ m =>
                exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
                  ((congrArg (renLin Nat.succ) (h.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)
          · have hjk : j - 1 ≠ k := by omega
            have hj1nl : ¬ j - 1 < k := by omega
            have hjc2 : j - 1 ≠ c := by omega
            have hj2nl : ¬ j - 1 < c := by omega
            simp only [substImpPara, hjc, ↓reduceIte, hjc_lt, hjk1, hjlt1, hjk, hj1nl, hjc2, hj2nl]
            refine ⟨congrArg (Sum.inl (j - 1 - 1) :: ·) h.1, fun x => ?_⟩
            cases x with
            | zero => rfl
            | succ m =>
                exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
                  ((congrArg (renLin Nat.succ) (h.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)
  · intro u as ihu ihas c k s₁ a₁ s₂ a₂ hck ht ha₁ ha₂
    simp only [impArgLinScopedArgs, Bool.and_eq_true] at ht
    have hu := ihu c k s₁ a₁ s₂ a₂ hck ht.1 ha₁ ha₂
    have ha := ihas c k s₁ a₁ s₂ a₂ hck ht.2 ha₁ ha₂
    dsimp only [substImpPara]
    refine ⟨by rw [hu, ha.1], fun x => ?_⟩
    cases x with
    | zero => rfl
    | succ m =>
        exact (substLin_lift_ren _ _ _ fun _ => rfl).trans
          ((congrArg (renLin Nat.succ) (ha.2 m)).trans (substLin_lift_ren _ _ _ fun _ => rfl).symm)

private theorem substImpPara_snd_inr_indep (pre post : List (Sum Nat DLALTerm)) (k : Nat) (s : Option Nat)
    (arg u u' : DLALTerm) :
    (substImpPara k s arg (pre ++ .inr u :: post)).2 =
      (substImpPara k s arg (pre ++ .inr u' :: post)).2 := by
  funext x
  rw [(substImpPara_append k s arg pre (.inr u :: post)).2 x,
    (substImpPara_append k s arg pre (.inr u' :: post)).2 x]
  split
  · rfl
  · cases x - pre.length <;> rfl

private theorem dlalArgs_length_eq {Γ Δ args Bs} (h : HasDLALArgs Γ Δ args Bs) :
    args.length = Bs.length :=
  (HasDLALType.inductAll
    (P := fun _ _ _ _ _ => True) (Pimp := fun _ _ _ _ _ => True)
    (Pargs := fun _ _ args Bs _ => args.length = Bs.length)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial)
    rfl (fun _ _ ih => congrArg Nat.succ ih) (fun _ _ _ _ ih => congrArg Nat.succ ih)).2.2 h

/-- Single-step reduction is preserved by intuitionistic substitution `substImp`. -/
theorem dlalStep_substImp {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) {k : Nat} {s : Option Nat} {arg : DLALTerm}
    (harg : linScoped (if s.isSome then 1 else 0) arg = true) (hs : DLALStep t t') :
    DLALStep (substImp k s arg t) (substImp k s arg t') := by
  induction hs generalizing Γ Δ A k s arg with
  | step0 hs0 =>
      cases hs0 with
      | @betaForall b B =>
          have hsh : tySubstTerm (fun | 0 => B | n + 1 => .tvar n) (tyShiftTerm arg) = arg := by
            simp only [tyShiftTerm, tySubstTerm_tyRenameTerm_all.1]
            exact tySubstTerm_id_all.1 arg
          have heq : substImp k s arg (tySubstTermTop B b) =
              tySubstTermTop B (substImp k s (tyShiftTerm arg) b) := by
            have h1 := tySubstTerm_substImp_all.1 b (fun | 0 => B | n + 1 => .tvar n) k s (tyShiftTerm arg)
            rw [hsh] at h1
            exact h1.symm
          rw [substImp, substImp, heq]; exact .step0 .betaForall
      | @betaLin A' b a =>
          have heq : substImp k s arg (substLin0 a b) =
              substLin0 (substImp k s arg a) (substImp k s arg b) := by
            simp only [substLin0, substImp_substLin_all.1]
            exact substLin_congr_all.1 _ _ _ fun x => by cases x <;> rfl
          rw [substImp, substImp, heq]; exact .step0 .betaLin
      | @betaImp A' b impSrc a =>
          cases ht with
          | appImp hf ha =>
              cases hf with
              | lamImp hb =>
                  have hb_scp := hasDLALType_impArgLinScoped.1 hb
                  have ha_scp := (hasDLALType_scoped.2.1 ha).1
                  have heq := substImp_substImp_all.1 b 0 k s arg impSrc a (Nat.zero_le k) hb_scp harg ha_scp
                  have hs1 : s.map (liftRen 0 Nat.succ) = s.map Nat.succ := by
                    cases s <;> simp
                  rw [hs1] at heq
                  simp only [substImp0] at heq ⊢
                  cases impSrc with
                  | none =>
                      dsimp only [substImp]
                      simp only [substSrcImp, substArgImp] at heq
                      rw [heq]; exact .step0 .betaImp
                  | some j =>
                      by_cases hjk : j = k
                      · subst hjk
                        dsimp only [substImp]
                        simp only [↓reduceIte, substSrcImp, substArgImp] at heq ⊢
                        rw [heq]; exact .step0 .betaImp
                      · dsimp only [substImp]
                        simp only [hjk, ↓reduceIte, substSrcImp, substArgImp] at heq ⊢
                        rw [heq]; exact .step0 .betaImp
      | @betaParaPara pre argsU bu post b =>
          cases ht with
          | para hargs _ =>
              obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre hargs
              cases htail with
              | consLin _ hu _ =>
                  cases hu with
                  | para hargsU hbu =>
                      have hbu_scp := (hasDLALType_scoped.1 hbu).1
                      rw [List.length_map, ← dlalArgs_length_eq hargsU] at hbu_scp
                      have hap1 := substImpPara_append k s arg pre (.inr (.para argsU bu) :: post)
                      have hap2 := substImpPara_append k s arg pre (argsU ++ post)
                      have hap3 := substImpPara_append k s arg argsU post
                      have heq := substImp_para_merge pre argsU post bu b k s arg harg hbu_scp
                      dsimp only [substImp]
                      rw [heq, hap1.1]
                      dsimp only [substImpPara]
                      rw [List.append_assoc, hap2.1, hap3.1, ← List.append_assoc]
                      exact .step0 (.betaParaPara _ _ _ _ _)
  | lamLin _ ih => cases ht with | lamLin hb => exact .lamLin (ih hb harg)
  | appLinL _ ih => cases ht with | appLin _ hf _ => exact .appLinL (ih hf harg)
  | appLinR _ ih => cases ht with | appLin _ _ ha => exact .appLinR (ih ha harg)
  | lamImp _ ih =>
      cases ht with
      | lamImp hb =>
          have harg' : linScoped (if (s.map Nat.succ).isSome then 1 else 0) arg = true := by cases s <;> exact harg
          exact .lamImp (ih hb harg')
  | @appImpL _ _ impSrc _ _ ih =>
      cases ht with
      | appImp hf _ =>
          cases impSrc with
          | none => exact .appImpL (ih hf harg)
          | some j =>
              by_cases hjk : j = k
              · simp only [substImp, hjk, ↓reduceIte]; exact .appImpL (ih hf harg)
              · simp only [substImp, hjk, ↓reduceIte]; exact .appImpL (ih hf harg)
  | appImpR hs' ih =>
      cases ht with
      | appImp _ ha =>
          dsimp only [substImp]
          cases ha with
          | closed _ => exact .appImpR hs'
          | @cap _ j _ _ _ =>
              by_cases hjk : j = k
              · simp only [hjk, ↓reduceIte]; exact .appImpR (dlalStep_substLin _ hs')
              · simp only [hjk, ↓reduceIte]; exact .appImpR hs'
  | @paraArg pre u u' post b hs' ih =>
      cases ht with
      | para hargs _ =>
          obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre hargs
          cases htail with
          | consLin _ hu _ =>
              have hap1 := substImpPara_append k s arg pre (.inr u :: post)
              have hap2 := substImpPara_append k s arg pre (.inr u' :: post)
              have hsnd := substImpPara_snd_inr_indep pre post k s arg u u'
              simp only [substImp, hap1.1, hap2.1, hsnd]
              exact .paraArg _ _ _ (ih hu harg)
  | paraBody hs' _ => exact .paraBody (dlalStep_substLin _ hs')
  | tLam _ ih =>
      cases ht with
      | tLam hb =>
          have harg' : linScoped (if s.isSome then 1 else 0) (tyShiftTerm arg) = true := by
            simpa [tyShiftTerm] using (linScoped_tyRenameTerm_all.1 arg Nat.succ _).trans harg
          exact .tLam (ih hb harg')
  | tApp _ ih => cases ht with | tApp hf => exact .tApp (ih hf harg)

private theorem dlalStep_tyShift {t t' : DLALTerm} (hs : DLALStep t t') :
    DLALStep (tyShiftTerm t) (tyShiftTerm t') := by
  rw [tyShiftTerm, tyRenameTerm_eq_tySubstTerm_all.1, tyShiftTerm, tyRenameTerm_eq_tySubstTerm_all.1]
  exact dlalStep_tySubstTerm _ hs

private theorem dlalSteps_substImp_arg_all :
    (∀ (t a a' : DLALTerm) (k : Nat) (s : Option Nat),
      DLALStep a a' → DLALSteps (substImp k s a t) (substImp k s a' t)) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (a a' : DLALTerm) (k : Nat) (s : Option Nat),
      DLALStep a a' →
      (∀ pre b, DLALSteps (.para (pre ++ (substImpPara k s a as).1) b)
                          (.para (pre ++ (substImpPara k s a' as).1) b)) ∧
      ∀ x, DLALSteps ((substImpPara k s a as).2 x) ((substImpPara k s a' as).2 x)) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _; exact .refl _
  · intro _ _ ih a a' k s ha; exact dlalSteps_lamLin (ih a a' k s ha)
  · intro _ _ ihf iha a a' k s ha
    exact (dlalSteps_appLinL (ihf a a' k s ha)).trans (dlalSteps_appLinR (iha a a' k s ha))
  · intro _ _ ih a a' k s ha; exact dlalSteps_lamImp (ih a a' (k + 1) (s.map Nat.succ) ha)
  · intro _ src _ ihf _ a a' k s ha
    cases src with
    | none => exact dlalSteps_appImpL (ihf a a' k s ha)
    | some j =>
        by_cases hjk : j = k
        · simp only [substImp, hjk, ↓reduceIte]
          exact (dlalSteps_appImpL (ihf a a' k s ha)).trans
            (dlalSteps_appImpR (dlalSteps_substLin0 (.single ha) (.refl _)))
        · simp only [substImp, hjk, ↓reduceIte]; exact dlalSteps_appImpL (ihf a a' k s ha)
  · intro as b ihas _ a a' k s ha
    have h := ihas a a' k s ha
    have h1 : DLALSteps (.para (substImpPara k s a as).1 (substLin (substImpPara k s a as).2 b))
                        (.para (substImpPara k s a as).1 (substLin (substImpPara k s a' as).2 b)) :=
      dlalSteps_paraBody (dlalSteps_substLin_arg.1 b h.2)
    have h2 := h.1 [] (substLin (substImpPara k s a' as).2 b)
    simp only [List.nil_append] at h2
    exact h1.trans h2
  · intro _ ih a a' k s ha; exact dlalSteps_tLam (ih _ _ k s (dlalStep_tyShift ha))
  · intro _ _ ih a a' k s ha; exact dlalSteps_tApp (ih a a' k s ha)
  · intro _ _ _ _ _; exact ⟨fun _ _ => .refl _, fun _ => .refl _⟩
  · intro j as ihas a a' k s ha
    have h := ihas a a' k s ha
    by_cases hjk : j = k
    · subst hjk
      cases s with
      | none =>
          simp only [substImpPara, ↓reduceIte]
          refine ⟨fun pre b => h.1 pre b, fun x => ?_⟩
          cases x with | zero => exact .single ha | succ m => exact h.2 m
      | some dst =>
          refine ⟨fun pre b => ?_, fun x => ?_⟩
          · simp only [substImpPara, ↓reduceIte]
            have := h.1 (pre ++ [.inl dst]) b
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
          · simp only [substImpPara, ↓reduceIte]
            cases x with | zero => exact .single ha | succ m => exact dlalSteps_renLin _ (h.2 m)
    · refine ⟨fun pre b => ?_, fun x => ?_⟩
      · dsimp only [substImpPara]
        simp only [hjk, ↓reduceIte]
        have := h.1 (pre ++ [.inl (if j < k then j else j - 1)]) b
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
      · simp only [substImpPara, hjk, ↓reduceIte]
        cases x with | zero => exact .refl _ | succ m => exact dlalSteps_renLin _ (h.2 m)
  · intro u as ihu ihas a a' k s ha
    have hu := ihu a a' k s ha
    have h := ihas a a' k s ha
    refine ⟨fun pre b => ?_, fun x => ?_⟩
    · dsimp only [substImpPara]
      have h1 := dlalSteps_paraArg (pre := pre) (post := (substImpPara k s a as).1) (b := b) hu
      have h2 := h.1 (pre ++ [.inr (substImp k s a' u)]) b
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
      exact h1.trans h2
    · cases x with | zero => exact .refl _ | succ m => exact dlalSteps_renLin _ (h.2 m)

/-- Multi-step congruence of `substImp` when its intuitionistic argument steps. -/
theorem dlalSteps_substImp_arg {a a' : DLALTerm} (ha : DLALStep a a')
    (t : DLALTerm) (k : Nat) (s : Option Nat) :
    DLALSteps (substImp k s a t) (substImp k s a' t) :=
  dlalSteps_substImp_arg_all.1 t a a' k s ha

private theorem list_split_two_inr {α : Type} :
    ∀ {pre₁ pre₂ post₁ post₂ : List α} {x y : α},
      pre₁ ++ x :: post₁ = pre₂ ++ y :: post₂ →
      (pre₁ = pre₂ ∧ x = y ∧ post₁ = post₂) ∨
      (∃ mid, pre₂ = pre₁ ++ x :: mid ∧ post₁ = mid ++ y :: post₂) ∨
      (∃ mid, pre₁ = pre₂ ++ y :: mid ∧ post₂ = mid ++ x :: post₁) := by
  intro pre₁
  induction pre₁ with
  | nil =>
      intro pre₂ post₁ post₂ x y h
      cases pre₂ with
      | nil => simp only [List.nil_append, List.cons.injEq] at h; exact .inl ⟨rfl, h⟩
      | cons z zs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact .inr (.inl ⟨zs, by rw [h.1]; rfl, h.2⟩)
  | cons a as ih =>
      intro pre₂ post₁ post₂ x y h
      cases pre₂ with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact .inr (.inr ⟨as, by rw [h.1]; rfl, h.2.symm⟩)
      | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at h
          rcases ih h.2 with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
          · exact .inl ⟨by rw [h.1], rfl, rfl⟩
          · exact .inr (.inl ⟨mid, by rw [h.1]; rfl, rfl⟩)
          · exact .inr (.inr ⟨mid, by rw [h.1]; rfl, rfl⟩)

private theorem paraMergeSubst_disjoint (pre argsU mid argsV : List (Sum Nat DLALTerm)) (bu bv b : DLALTerm)
    (hbu : linScoped argsU.length bu = true) :
    paraMergeLin (pre.length + argsU.length + mid.length) argsV.length bv
        (paraMergeLin pre.length argsU.length bu b) =
      paraMergeLin pre.length argsU.length bu
        (paraMergeLin (pre.length + 1 + mid.length) argsV.length bv b) := by
  simp only [paraMergeLin, substLin_substLin_all.1]
  refine substLin_congr_all.1 b _ _ fun x => ?_
  rcases Nat.lt_trichotomy x pre.length with hlt | heq | hgt
  · have hl1 : paraMergeSubst pre.length argsU.length bu x = .var x := by simp [paraMergeSubst, hlt]
    have hl2 : paraMergeSubst (pre.length + argsU.length + mid.length) argsV.length bv x = .var x := by
      simp [paraMergeSubst, show x < pre.length + argsU.length + mid.length by omega]
    have hr1 : paraMergeSubst (pre.length + 1 + mid.length) argsV.length bv x = .var x := by
      simp [paraMergeSubst, show x < pre.length + 1 + mid.length by omega]
    rw [hl1, substLin, hl2, hr1, substLin, hl1]
  · subst heq
    have hl1 : paraMergeSubst pre.length argsU.length bu pre.length = renLin (· + pre.length) bu := by
      simp [paraMergeSubst]
    have hr1 : paraMergeSubst (pre.length + 1 + mid.length) argsV.length bv pre.length = .var pre.length := by
      simp [paraMergeSubst, show pre.length < pre.length + 1 + mid.length by omega]
    rw [hl1, hr1, substLin, hl1]
    have hscp := linScoped_renLin_shift.1 bu (· + pre.length) (pre.length + argsU.length + mid.length) hbu
      (fun _ hx => by omega)
    refine substLin_eq_of_linScoped _ (pre.length + argsU.length + mid.length) _ hscp fun i hi => ?_
    simp [paraMergeSubst, hi]
  · obtain ⟨k, rfl⟩ : ∃ k, x = pre.length + 1 + k := ⟨x - (pre.length + 1), by omega⟩
    rcases Nat.lt_trichotomy k mid.length with hkm | rfl | hkm
    · have hl1 : paraMergeSubst pre.length argsU.length bu (pre.length + 1 + k) =
          .var (pre.length + argsU.length + k) := by
        simp only [paraMergeSubst, show ¬ (pre.length + 1 + k) < pre.length by omega, ↓reduceIte,
          show pre.length + 1 + k ≠ pre.length by omega]
        congr 1; omega
      have hl2 : paraMergeSubst (pre.length + argsU.length + mid.length) argsV.length bv
          (pre.length + argsU.length + k) = .var (pre.length + argsU.length + k) := by
        simp [paraMergeSubst, show pre.length + argsU.length + k < pre.length + argsU.length + mid.length by omega]
      have hr1 : paraMergeSubst (pre.length + 1 + mid.length) argsV.length bv (pre.length + 1 + k) =
          .var (pre.length + 1 + k) := by
        simp [paraMergeSubst, show pre.length + 1 + k < pre.length + 1 + mid.length by omega]
      rw [hl1, substLin, hl2, hr1, substLin, hl1]
    · have hl1 : paraMergeSubst pre.length argsU.length bu (pre.length + 1 + mid.length) =
          .var (pre.length + argsU.length + mid.length) := by
        simp only [paraMergeSubst, show ¬ (pre.length + 1 + mid.length) < pre.length by omega, ↓reduceIte,
          show pre.length + 1 + mid.length ≠ pre.length by omega]
        congr 1; omega
      have hl2 : paraMergeSubst (pre.length + argsU.length + mid.length) argsV.length bv
          (pre.length + argsU.length + mid.length) = renLin (· + (pre.length + argsU.length + mid.length)) bv := by
        simp [paraMergeSubst]
      have hr1 : paraMergeSubst (pre.length + 1 + mid.length) argsV.length bv (pre.length + 1 + mid.length) =
          renLin (· + (pre.length + 1 + mid.length)) bv := by
        simp [paraMergeSubst]
      rw [hl1, substLin, hl2, hr1, substLin_renLin_all.1, ← substLin_var_eq_renLin]
      refine substLin_congr_all.1 bv _ _ fun i => ?_
      simp only [paraMergeSubst, show ¬ i + (pre.length + 1 + mid.length) < pre.length by omega, ↓reduceIte,
        show i + (pre.length + 1 + mid.length) ≠ pre.length by omega]
      congr 1; omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = mid.length + 1 + j := ⟨k - (mid.length + 1), by omega⟩
      have hl1 : paraMergeSubst pre.length argsU.length bu (pre.length + 1 + (mid.length + 1 + j)) =
          .var (pre.length + argsU.length + mid.length + 1 + j) := by
        simp only [paraMergeSubst, show ¬ (pre.length + 1 + (mid.length + 1 + j)) < pre.length by omega,
          ↓reduceIte, show pre.length + 1 + (mid.length + 1 + j) ≠ pre.length by omega]
        congr 1; omega
      have hl2 : paraMergeSubst (pre.length + argsU.length + mid.length) argsV.length bv
          (pre.length + argsU.length + mid.length + 1 + j) =
          .var (pre.length + argsU.length + mid.length + argsV.length + j) := by
        simp only [paraMergeSubst,
          show ¬ (pre.length + argsU.length + mid.length + 1 + j) < pre.length + argsU.length + mid.length by omega,
          ↓reduceIte,
          show pre.length + argsU.length + mid.length + 1 + j ≠ pre.length + argsU.length + mid.length by omega]
        congr 1; omega
      have hr1 : paraMergeSubst (pre.length + 1 + mid.length) argsV.length bv
          (pre.length + 1 + (mid.length + 1 + j)) = .var (pre.length + 1 + mid.length + argsV.length + j) := by
        simp only [paraMergeSubst,
          show ¬ (pre.length + 1 + (mid.length + 1 + j)) < pre.length + 1 + mid.length by omega, ↓reduceIte,
          show pre.length + 1 + (mid.length + 1 + j) ≠ pre.length + 1 + mid.length by omega]
        congr 1; omega
      have hr2 : paraMergeSubst pre.length argsU.length bu (pre.length + 1 + mid.length + argsV.length + j) =
          .var (pre.length + argsU.length + mid.length + argsV.length + j) := by
        simp only [paraMergeSubst, show ¬ (pre.length + 1 + mid.length + argsV.length + j) < pre.length by omega,
          ↓reduceIte, show pre.length + 1 + mid.length + argsV.length + j ≠ pre.length by omega]
        congr 1; omega
      rw [hl1, substLin, hl2, hr1, substLin, hr2]

private theorem paraMergeSubst_assoc (p u1 W u2 : Nat) (bw bu b : DLALTerm) :
    paraMergeLin (p + u1) W bw (paraMergeLin p (u1 + 1 + u2) bu b) =
      paraMergeLin p (u1 + W + u2) (paraMergeLin u1 W bw bu) b := by
  simp only [paraMergeLin, substLin_substLin_all.1]
  refine substLin_congr_all.1 b _ _ fun x => ?_
  rcases Nat.lt_trichotomy x p with hlt | heq | hgt
  · have hl1 : paraMergeSubst p (u1 + 1 + u2) bu x = .var x := by simp [paraMergeSubst, hlt]
    have hl2 : paraMergeSubst (p + u1) W bw x = .var x := by simp [paraMergeSubst, show x < p + u1 by omega]
    have hr : paraMergeSubst p (u1 + W + u2) (substLin (paraMergeSubst u1 W bw) bu) x = .var x := by
      simp [paraMergeSubst, hlt]
    rw [hl1, substLin, hl2, hr]
  · rw [heq]
    have hl1 : paraMergeSubst p (u1 + 1 + u2) bu p = renLin (· + p) bu := by simp [paraMergeSubst]
    have hr : paraMergeSubst p (u1 + W + u2) (substLin (paraMergeSubst u1 W bw) bu) p =
        renLin (· + p) (substLin (paraMergeSubst u1 W bw) bu) := by simp [paraMergeSubst]
    rw [hl1, hr, substLin_renLin_all.1, renLin_substLin_all.1]
    refine substLin_congr_all.1 bu _ _ fun i => ?_
    rcases Nat.lt_trichotomy i u1 with hi | hei | hi
    · simp [paraMergeSubst, hi, show i + p < p + u1 by omega, renLin]
    · subst hei
      have hl2 : paraMergeSubst (p + i) W bw (i + p) = renLin (· + (p + i)) bw := by
        rw [Nat.add_comm i p]
        simp only [paraMergeSubst, Nat.lt_irrefl, ↓reduceIte]
      have hr2 : paraMergeSubst i W bw i = renLin (· + i) bw := by simp [paraMergeSubst]
      rw [hl2, hr2, renLin_comp_all.1]
      exact renLin_congr_all.1 bw _ _ fun j => by omega
    · simp only [paraMergeSubst, show ¬ i < u1 by omega, show i ≠ u1 by omega, ↓reduceIte,
        show ¬ i + p < p + u1 by omega, show i + p ≠ p + u1 by omega, renLin]
      congr 1; omega
  · obtain ⟨m, rfl⟩ : ∃ m, x = p + 1 + m := ⟨x - (p + 1), by omega⟩
    have hl1 : paraMergeSubst p (u1 + 1 + u2) bu (p + 1 + m) = .var (p + u1 + 1 + u2 + m) := by
      simp only [paraMergeSubst, show ¬ (p + 1 + m) < p by omega, ↓reduceIte,
        show p + 1 + m ≠ p by omega]
      congr 1; omega
    have hl2 : paraMergeSubst (p + u1) W bw (p + u1 + 1 + u2 + m) = .var (p + u1 + W + u2 + m) := by
      simp only [paraMergeSubst, show ¬ (p + u1 + 1 + u2 + m) < p + u1 by omega, ↓reduceIte,
        show p + u1 + 1 + u2 + m ≠ p + u1 by omega]
      congr 1; omega
    have hr : paraMergeSubst p (u1 + W + u2) (substLin (paraMergeSubst u1 W bw) bu) (p + 1 + m) =
        .var (p + u1 + W + u2 + m) := by
      simp only [paraMergeSubst, show ¬ (p + 1 + m) < p by omega, ↓reduceIte,
        show p + 1 + m ≠ p by omega]
      congr 1; omega
    rw [hl1, substLin, hl2, hr]

private theorem dlalStep_para_inv {args : List (Sum Nat DLALTerm)} {b t' : DLALTerm}
    (hs : DLALStep (.para args b) t') :
    (∃ pre argsU bu post, args = pre ++ .inr (.para argsU bu) :: post ∧
      t' = .para (pre ++ argsU ++ post) (paraMergeLin pre.length argsU.length bu b)) ∨
    (∃ pre u u' post, args = pre ++ .inr u :: post ∧ DLALStep u u' ∧
      t' = .para (pre ++ .inr u' :: post) b) ∨
    (∃ b', DLALStep b b' ∧ t' = .para args b') := by
  cases hs with
  | step0 h0 =>
      cases h0 with
      | betaParaPara pre argsU bu post _ => exact .inl ⟨pre, argsU, bu, post, rfl, rfl⟩
  | paraArg pre post _ h => exact .inr (.inl ⟨pre, _, _, post, rfl, h, rfl⟩)
  | paraBody h => exact .inr (.inr ⟨_, h, rfl⟩)

private theorem betaForall_step_join {b : DLALTerm} {B : DLALType} {t₂ : DLALTerm}
    (hs₂ : DLALStep (.tApp (.tLam b) B) t₂) :
    ∃ w, DLALSteps (tySubstTermTop B b) w ∧ DLALSteps t₂ w := by
  cases hs₂ with
  | step0 h2 => cases h2 with | betaForall => exact ⟨_, .refl _, .refl _⟩
  | tApp hf =>
      cases hf with
      | step0 h0 => cases h0
      | tLam hb => exact ⟨_, .single (dlalStep_tySubstTerm _ hb), .single (.step0 .betaForall)⟩

private theorem betaLin_step_join {A : DLALType} {b a t₂ : DLALTerm}
    (hs₂ : DLALStep (.appLin (.lamLin A b) a) t₂) :
    ∃ w, DLALSteps (substLin0 a b) w ∧ DLALSteps t₂ w := by
  cases hs₂ with
  | step0 h2 => cases h2 with | betaLin => exact ⟨_, .refl _, .refl _⟩
  | appLinL hf =>
      cases hf with
      | step0 h0 => cases h0
      | lamLin hb => exact ⟨_, .single (dlalStep_substLin _ hb), .single (.step0 .betaLin)⟩
  | appLinR ha => exact ⟨_, dlalSteps_substLin0 (.single ha) (.refl _), .single (.step0 .betaLin)⟩

private theorem betaImp_step_join {Γ : ImpCtx} {Δ : LinCtx} {A C : DLALType}
    {b a : DLALTerm} {impSrc : Option Nat} {t₂ : DLALTerm}
    (ht : HasDLALType Γ Δ (.appImp (.lamImp A b) impSrc a) C)
    (hs₂ : DLALStep (.appImp (.lamImp A b) impSrc a) t₂) :
    ∃ w, DLALSteps (substImp0 impSrc a b) w ∧ DLALSteps t₂ w := by
  cases hs₂ with
  | step0 h2 => cases h2 with | betaImp => exact ⟨_, .refl _, .refl _⟩
  | appImpL hf =>
      cases hf with
      | step0 h0 => cases h0
      | lamImp hb =>
          cases ht with
          | appImp hfT haT =>
              cases hfT with
              | lamImp hbT =>
                  have ha_scp := (hasDLALType_scoped.2.1 haT).1
                  exact ⟨_, .single (dlalStep_substImp hbT ha_scp hb), .single (.step0 .betaImp)⟩
  | appImpR ha => exact ⟨_, dlalSteps_substImp_arg ha b 0 impSrc, .single (.step0 .betaImp)⟩

private theorem betaParaPara_step_join {Γ : ImpCtx} {Δ : LinCtx} {A : DLALType}
    {pre argsU post : List (Sum Nat DLALTerm)} {bu b t₂ : DLALTerm}
    (ht : HasDLALType Γ Δ (.para (pre ++ .inr (.para argsU bu) :: post) b) A)
    (hs₂ : DLALStep (.para (pre ++ .inr (.para argsU bu) :: post) b) t₂) :
    ∃ w, DLALSteps (.para (pre ++ argsU ++ post) (paraMergeLin pre.length argsU.length bu b)) w ∧
         DLALSteps t₂ w := by
  have hbu_scp : linScoped argsU.length bu = true := by
    cases ht with
    | para hargs _ =>
        obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre hargs
        cases htail with
        | consLin _ hu _ =>
            cases hu with
            | para hargsU hbu =>
                have h := (hasDLALType_scoped.1 hbu).1
                rw [List.length_map, ← dlalArgs_length_eq hargsU] at h
                exact h
  rcases dlalStep_para_inv hs₂ with
      ⟨pre₂, argsV, bv, post₂, h_eq, rfl⟩ |
      ⟨pre₂, u₂, u₂', post₂, h_eq, hs_u, rfl⟩ |
      ⟨b', hb, rfl⟩
  · rcases list_split_two_inr h_eq with ⟨rfl, heq, rfl⟩ | ⟨mid, rfl, hpost⟩ | ⟨mid, rfl, hpost⟩
    · cases heq; exact ⟨_, .refl _, .refl _⟩
    · rw [hpost]
      refine ⟨.para (pre ++ argsU ++ mid ++ argsV ++ post₂)
          (paraMergeLin (pre.length + argsU.length + mid.length) argsV.length bv
            (paraMergeLin pre.length argsU.length bu b)), ?_, ?_⟩
      · have hs := DLALStep.step0 (.betaParaPara (pre ++ argsU ++ mid) argsV bv post₂
            (paraMergeLin pre.length argsU.length bu b))
        have hlen_l : (pre ++ argsU ++ mid).length = pre.length + argsU.length + mid.length := by
          simp [List.length_append]; omega
        rw [hlen_l] at hs
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
      · have hs := DLALStep.step0 (.betaParaPara pre argsU bu (mid ++ argsV ++ post₂)
            (paraMergeLin (pre.length + 1 + mid.length) argsV.length bv b))
        have hdisj := paraMergeSubst_disjoint pre argsU mid argsV bu bv b hbu_scp
        have hlen_p : (pre ++ .inr (.para argsU bu) :: mid).length = pre.length + 1 + mid.length := by
          simp [List.length_append, List.length_cons]; omega
        rw [← hdisj] at hs
        rw [hlen_p]
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
    · rw [hpost]
      have hbv_scp : linScoped argsV.length bv = true := by
        cases ht with
        | para hargs _ =>
            rw [List.append_assoc] at hargs
            obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre₂ hargs
            cases htail with
            | consLin _ hu _ =>
                cases hu with
                | para hargsV hbv =>
                    have h := (hasDLALType_scoped.1 hbv).1
                    rw [List.length_map, ← dlalArgs_length_eq hargsV] at h
                    exact h
      refine ⟨.para (pre₂ ++ argsV ++ mid ++ argsU ++ post)
          (paraMergeLin (pre₂.length + argsV.length + mid.length) argsU.length bu
            (paraMergeLin pre₂.length argsV.length bv b)), ?_, ?_⟩
      · have hs := DLALStep.step0 (.betaParaPara pre₂ argsV bv (mid ++ argsU ++ post)
            (paraMergeLin (pre₂.length + 1 + mid.length) argsU.length bu b))
        have hdisj := paraMergeSubst_disjoint pre₂ argsV mid argsU bv bu b hbv_scp
        have hlen_p : (pre₂ ++ .inr (.para argsV bv) :: mid).length = pre₂.length + 1 + mid.length := by
          simp [List.length_append, List.length_cons]; omega
        rw [← hdisj] at hs
        rw [hlen_p]
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
      · have hs := DLALStep.step0 (.betaParaPara (pre₂ ++ argsV ++ mid) argsU bu post
            (paraMergeLin pre₂.length argsV.length bv b))
        have hlen_l : (pre₂ ++ argsV ++ mid).length = pre₂.length + argsV.length + mid.length := by
          simp [List.length_append]; omega
        rw [hlen_l] at hs
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
  · rcases list_split_two_inr h_eq with ⟨rfl, heq, rfl⟩ | ⟨mid, rfl, hpost⟩ | ⟨mid, rfl, hpost⟩
    · cases heq
      rcases dlalStep_para_inv hs_u with
          ⟨preW, argsW, bw, postW, rfl, rfl⟩ |
          ⟨preU, v, v', postU, rfl, h_arg, rfl⟩ |
          ⟨bu', h_bu, rfl⟩
      · refine ⟨.para (pre ++ preW ++ argsW ++ postW ++ post)
            (paraMergeLin (pre.length + preW.length) argsW.length bw
              (paraMergeLin pre.length (preW ++ .inr (.para argsW bw) :: postW).length bu b)),
            ?_, ?_⟩
        · have hs := DLALStep.step0 (.betaParaPara (pre ++ preW) argsW bw (postW ++ post)
              (paraMergeLin pre.length (preW ++ .inr (.para argsW bw) :: postW).length bu b))
          simp only [List.length_append, List.append_assoc] at hs ⊢
          exact .single hs
        · have hs := DLALStep.step0 (.betaParaPara pre (preW ++ argsW ++ postW)
              (paraMergeLin preW.length argsW.length bw bu) post b)
          have hass := paraMergeSubst_assoc pre.length preW.length argsW.length postW.length bw bu b
          have hlen1 : (preW ++ .inr (.para argsW bw) :: postW).length = preW.length + 1 + postW.length := by
            simp [List.length_append, List.length_cons]; omega
          have hlen2 : (preW ++ argsW ++ postW).length = preW.length + argsW.length + postW.length := by
            simp [List.length_append]; omega
          rw [hlen1, hass, ← hlen2]
          simp only [List.append_assoc] at hs ⊢
          exact .single hs
      · refine ⟨.para (pre ++ (preU ++ .inr v' :: postU) ++ post)
            (paraMergeLin pre.length (preU ++ .inr v' :: postU).length bu b), ?_, ?_⟩
        · have hs := DLALStep.paraArg (pre ++ preU) (postU ++ post)
              (paraMergeLin pre.length (preU ++ .inr v' :: postU).length bu b) h_arg
          simp only [List.length_append, List.length_cons, List.append_assoc] at hs ⊢
          exact .single hs
        · exact .single (.step0 (.betaParaPara pre (preU ++ .inr v' :: postU) bu post b))
      · refine ⟨.para (pre ++ argsU ++ post) (paraMergeLin pre.length argsU.length bu' b), ?_, ?_⟩
        · refine dlalSteps_paraBody (dlalSteps_substLin_arg.1 b fun x => ?_)
          simp only [paraMergeSubst]
          split
          · exact .refl _
          · split
            · exact dlalSteps_renLin _ (.single h_bu)
            · exact .refl _
        · exact .single (.step0 (.betaParaPara pre argsU bu' post b))
    · rw [hpost]
      refine ⟨.para (pre ++ argsU ++ mid ++ .inr u₂' :: post₂)
          (paraMergeLin pre.length argsU.length bu b), ?_, ?_⟩
      · have hs := DLALStep.paraArg (pre ++ argsU ++ mid) post₂
            (paraMergeLin pre.length argsU.length bu b) hs_u
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
      · have hs := DLALStep.step0 (.betaParaPara pre argsU bu (mid ++ .inr u₂' :: post₂) b)
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
    · rw [hpost]
      refine ⟨.para (pre₂ ++ .inr u₂' :: mid ++ argsU ++ post)
          (paraMergeLin (pre₂ ++ .inr u₂' :: mid).length argsU.length bu b), ?_, ?_⟩
      · have hs := DLALStep.paraArg pre₂ (mid ++ argsU ++ post)
            (paraMergeLin (pre₂ ++ .inr u₂' :: mid).length argsU.length bu b) hs_u
        simp only [List.length_append, List.length_cons, List.append_assoc] at hs ⊢
        exact .single hs
      · have hs := DLALStep.step0 (.betaParaPara (pre₂ ++ .inr u₂' :: mid) argsU bu post b)
        simp only [List.append_assoc] at hs ⊢
        exact .single hs
  · exact ⟨.para (pre ++ argsU ++ post) (paraMergeLin pre.length argsU.length bu b'),
      .single (.paraBody (dlalStep_substLin _ hb)),
      .single (.step0 (.betaParaPara pre argsU bu post b'))⟩

/-- Well-typed DLAL reduction is locally confluent (diamond join in `DLALSteps`). -/
theorem dlalStep_local_confluent {Γ : ImpCtx} {Δ : LinCtx} {t t₁ t₂ : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs₁ : DLALStep t t₁) (hs₂ : DLALStep t t₂) :
    ∃ w, DLALSteps t₁ w ∧ DLALSteps t₂ w := by
  induction hs₁ generalizing Γ Δ A t₂ with
  | step0 h1 =>
      cases h1 with
      | betaForall => exact betaForall_step_join hs₂
      | betaLin => exact betaLin_step_join hs₂
      | betaImp => exact betaImp_step_join ht hs₂
      | betaParaPara _ _ _ _ _ => exact betaParaPara_step_join ht hs₂
  | @lamLin A' b b' hs₁' ih =>
      cases hs₂ with
      | step0 h0 => cases h0
      | lamLin hs₂' =>
          cases ht with
          | lamLin hb =>
              obtain ⟨w, hw1, hw2⟩ := ih hb hs₂'
              exact ⟨.lamLin A' w, dlalSteps_lamLin hw1, dlalSteps_lamLin hw2⟩
  | @appLinL f f' a hs₁' ih =>
      cases hs₂ with
      | step0 h0 =>
          cases h0 with
          | betaLin =>
              obtain ⟨w, hw2, hw1⟩ := betaLin_step_join (.appLinL hs₁')
              exact ⟨w, hw1, hw2⟩
      | appLinL hs₂' =>
          cases ht with
          | appLin _ hf _ =>
              obtain ⟨w, hw1, hw2⟩ := ih hf hs₂'
              exact ⟨.appLin w a, dlalSteps_appLinL hw1, dlalSteps_appLinL hw2⟩
      | appLinR hs₂' =>
          exact ⟨.appLin f' _, .single (.appLinR hs₂'), .single (.appLinL hs₁')⟩
  | @appLinR f a a' hs₁' ih =>
      cases hs₂ with
      | step0 h0 =>
          cases h0 with
          | betaLin =>
              obtain ⟨w, hw2, hw1⟩ := betaLin_step_join (.appLinR hs₁')
              exact ⟨w, hw1, hw2⟩
      | appLinL hs₂' =>
          exact ⟨.appLin _ a', .single (.appLinL hs₂'), .single (.appLinR hs₁')⟩
      | appLinR hs₂' =>
          cases ht with
          | appLin _ _ ha =>
              obtain ⟨w, hw1, hw2⟩ := ih ha hs₂'
              exact ⟨.appLin f w, dlalSteps_appLinR hw1, dlalSteps_appLinR hw2⟩
  | @lamImp A' b b' hs₁' ih =>
      cases hs₂ with
      | step0 h0 => cases h0
      | lamImp hs₂' =>
          cases ht with
          | lamImp hb =>
              obtain ⟨w, hw1, hw2⟩ := ih hb hs₂'
              exact ⟨.lamImp A' w, dlalSteps_lamImp hw1, dlalSteps_lamImp hw2⟩
  | @appImpL f f' src a hs₁' ih =>
      cases hs₂ with
      | step0 h0 =>
          cases h0 with
          | betaImp =>
              obtain ⟨w, hw2, hw1⟩ := betaImp_step_join ht (.appImpL hs₁')
              exact ⟨w, hw1, hw2⟩
      | appImpL hs₂' =>
          cases ht with
          | appImp hf _ =>
              obtain ⟨w, hw1, hw2⟩ := ih hf hs₂'
              exact ⟨.appImp w src a, dlalSteps_appImpL hw1, dlalSteps_appImpL hw2⟩
      | appImpR hs₂' =>
          exact ⟨.appImp f' src _, .single (.appImpR hs₂'), .single (.appImpL hs₁')⟩
  | @appImpR f src a a' hs₁' ih =>
      cases hs₂ with
      | step0 h0 =>
          cases h0 with
          | betaImp =>
              obtain ⟨w, hw2, hw1⟩ := betaImp_step_join ht (.appImpR hs₁')
              exact ⟨w, hw1, hw2⟩
      | appImpL hs₂' =>
          exact ⟨.appImp _ src a', .single (.appImpL hs₂'), .single (.appImpR hs₁')⟩
      | appImpR hs₂' =>
          cases ht with
          | appImp _ ha =>
              obtain ⟨w, hw1, hw2⟩ := by
                cases ha with
                | closed hca => exact ih hca hs₂'
                | cap _ hca => exact ih hca hs₂'
              exact ⟨.appImp f src w, dlalSteps_appImpR hw1, dlalSteps_appImpR hw2⟩
  | @paraArg pre₁ u₁ u₁' post₁ b hs₁' ih =>
      rcases dlalStep_para_inv hs₂ with
          ⟨pre₂, argsU, bu, post₂, h_eq, rfl⟩ |
          ⟨pre₂, u₂, u₂', post₂, h_eq, hs₂', rfl⟩ |
          ⟨b', hs₂', rfl⟩
      · have h_step : DLALStep (.para (pre₂ ++ .inr (.para argsU bu) :: post₂) b)
            (.para (pre₁ ++ .inr u₁' :: post₁) b) := by
          rw [← h_eq]; exact .paraArg pre₁ post₁ b hs₁'
        have ht' : HasDLALType Γ Δ (.para (pre₂ ++ .inr (.para argsU bu) :: post₂) b) A := by
          rw [← h_eq]; exact ht
        obtain ⟨w, hw2, hw1⟩ := betaParaPara_step_join ht' h_step
        exact ⟨w, hw1, hw2⟩
      · rcases list_split_two_inr h_eq with ⟨rfl, heq, rfl⟩ | ⟨mid, rfl, hpost⟩ | ⟨mid, rfl, hpost⟩
        · cases heq
          have hjoin : ∃ w, DLALSteps u₁' w ∧ DLALSteps u₂' w := by
            cases ht with
            | para hargs _ =>
                obtain ⟨_, _, _, _, _, _, _, htail⟩ := HasDLALArgs.split_append pre₁ hargs
                cases htail with | consLin _ hu _ => exact ih hu hs₂'
          obtain ⟨w, hw1, hw2⟩ := hjoin
          exact ⟨.para (pre₁ ++ .inr w :: post₁) b, dlalSteps_paraArg hw1, dlalSteps_paraArg hw2⟩
        · rw [hpost]
          refine ⟨.para (pre₁ ++ .inr u₁' :: mid ++ .inr u₂' :: post₂) b, ?_, ?_⟩
          · have hs := DLALStep.paraArg (pre₁ ++ .inr u₁' :: mid) post₂ b hs₂'
            simp only [List.append_assoc, List.cons_append] at hs ⊢
            exact .single hs
          · have hs := DLALStep.paraArg pre₁ (mid ++ .inr u₂' :: post₂) b hs₁'
            simp only [List.append_assoc, List.cons_append] at hs ⊢
            exact .single hs
        · rw [hpost]
          refine ⟨.para (pre₂ ++ .inr u₂' :: mid ++ .inr u₁' :: post₁) b, ?_, ?_⟩
          · have hs := DLALStep.paraArg pre₂ (mid ++ .inr u₁' :: post₁) b hs₂'
            simp only [List.append_assoc, List.cons_append] at hs ⊢
            exact .single hs
          · have hs := DLALStep.paraArg (pre₂ ++ .inr u₂' :: mid) post₁ b hs₁'
            simp only [List.append_assoc, List.cons_append] at hs ⊢
            exact .single hs
      · exact ⟨.para (pre₁ ++ .inr u₁' :: post₁) b', .single (.paraBody hs₂'),
          .single (.paraArg pre₁ post₁ b' hs₁')⟩
  | @paraBody args b b' hs₁' ih =>
      cases hs₂ with
      | step0 h0 =>
          cases h0 with
          | betaParaPara pre argsU bu post _ =>
              obtain ⟨w, hw2, hw1⟩ := betaParaPara_step_join ht (.paraBody hs₁')
              exact ⟨w, hw1, hw2⟩
      | paraArg pre post _ hs₂' =>
          exact ⟨.para (pre ++ .inr _ :: post) b', .single (.paraArg pre post b' hs₂'),
            .single (.paraBody hs₁')⟩
      | paraBody hs₂' =>
          cases ht with
          | para _ hb =>
              obtain ⟨w, hw1, hw2⟩ := ih hb hs₂'
              exact ⟨.para args w, dlalSteps_paraBody hw1, dlalSteps_paraBody hw2⟩
  | @tLam b b' hs₁' ih =>
      cases hs₂ with
      | step0 h0 => cases h0
      | tLam hs₂' =>
          cases ht with
          | tLam hb =>
              obtain ⟨w, hw1, hw2⟩ := ih hb hs₂'
              exact ⟨.tLam w, dlalSteps_tLam hw1, dlalSteps_tLam hw2⟩
  | @tApp f f' B hs₁' ih =>
      cases hs₂ with
      | step0 h0 =>
          cases h0 with
          | betaForall =>
              obtain ⟨w, hw2, hw1⟩ := betaForall_step_join (.tApp hs₁')
              exact ⟨w, hw1, hw2⟩
      | tApp hs₂' =>
          cases ht with
          | tApp hf =>
              obtain ⟨w, hw1, hw2⟩ := ih hf hs₂'
              exact ⟨.tApp w B, dlalSteps_tApp hw1, dlalSteps_tApp hw2⟩

private theorem newman_of_sn {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (hacc : Acc (fun a b => DLALStep b a) t) (ht : HasDLALType Γ Δ t A)
    {t₁ t₂ : DLALTerm} (h₁ : DLALSteps t t₁) (h₂ : DLALSteps t t₂) :
    ∃ w, DLALSteps t₁ w ∧ DLALSteps t₂ w := by
  induction hacc generalizing t₁ t₂ with
  | intro x _ ih =>
      cases h₁ with
      | refl => exact ⟨t₂, h₂, .refl _⟩
      | @head _ a₁ _ hs₁ hr₁ =>
          cases h₂ with
          | refl => exact ⟨t₁, .refl _, .head hs₁ hr₁⟩
          | @head _ a₂ _ hs₂ hr₂ =>
              obtain ⟨u, hu1, hu2⟩ := dlalStep_local_confluent ht hs₁ hs₂
              obtain ⟨w₁, hw1a, hw1b⟩ := ih a₁ hs₁ (dlalStep_preserves_typing ht hs₁) hr₁ hu1
              obtain ⟨w₂, hw2a, hw2b⟩ := ih a₂ hs₂ (dlalStep_preserves_typing ht hs₂)
                (hu2.trans hw1b) hr₂
              exact ⟨w₂, hw1a.trans hw2a, hw2b⟩

/-- Church–Rosser / confluence on well-typed DLAL terms (`DLALSteps` diamond property). -/
theorem dlal_confluent {Γ : ImpCtx} {Δ : LinCtx} {t t₁ t₂ : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (h₁ : DLALSteps t t₁) (h₂ : DLALSteps t t₂) :
    ∃ w, DLALSteps t₁ w ∧ DLALSteps t₂ w :=
  newman_of_sn (dlal_strong_normalization ht) ht h₁ h₂

private theorem dlalSteps_normal_eq {nf w : DLALTerm} (hnf : IsDLALNormal nf) (h : DLALSteps nf w) :
    nf = w := by
  cases h with
  | refl => rfl
  | head hs _ => exact False.elim (hnf _ hs)

/-- Normal-form uniqueness on well-typed DLAL terms. -/
theorem dlal_unique_nf {Γ : ImpCtx} {Δ : LinCtx} {t nf₁ nf₂ : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (h₁ : DLALSteps t nf₁) (hn₁ : IsDLALNormal nf₁)
    (h₂ : DLALSteps t nf₂) (hn₂ : IsDLALNormal nf₂) :
    nf₁ = nf₂ := by
  obtain ⟨w, hw1, hw2⟩ := dlal_confluent ht h₁ h₂
  exact (dlalSteps_normal_eq hn₁ hw1).trans (dlalSteps_normal_eq hn₂ hw2).symm

end PNP.DualLightAffineLogic
