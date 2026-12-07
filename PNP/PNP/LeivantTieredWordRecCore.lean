/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BellantoniCookFPCharacterization

/-!
# Leivant's Predicative `k`-Tier Word Recurrence (`PNP.LeivantTieredWordRecCore`)

This module formalizes Daniel Leivant's (*POPL* 1993; *Information and Computation*
110(2):391–420, 1994, *"Stratified functional programs and computational complexity"*)
predicative tier-indexed word recurrence calculus over arbitrary finite tier hierarchies
`W_0, W_1, ..., W_r` (all inhabited by binary words `Word := List Bool`, distinguished solely
by predicative tier annotations with no normal/safe split inside a single tier), together
with its tier-`0` affine bound, arbitrary `k`-tier polynomial output-length and step bounds,
and soundness reduction into `BMPolyTimeFn`.

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's
two-sort function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux
(*CPP* 2018) formalized first-order polynomial quasi-interpretations in Coq, and Glover &
Hoffmann (*LICS* 2026) formalized Hofmann's `LFPL` in Istari. Building on the two-tier
`RamifiedRec` correspondence in `PNP.BellantoniCookFPCharacterization`, this module formalizes
Leivant's arbitrary `k`-tier predicative word-recurrence algebra `TieredWordProg`, proves
the `k = 0` affine length bound, proves explicit polynomial output-length and evaluation-step
bounds for every `k ≥ 1` (along with the explicit degree-`2^k` tier-cascade witness), and
reduces `InTieredWordComputable k F` into `BMPolyTimeFn F` (paired with completeness and
unstratified separation in `PNP.LeivantTieredWordRecFPEquiv`).

## Main Results

1. **Predicative Tiered Word Programs (`TieredWordProg`):**
   Typed by input tier signature `Γ : List Nat` and output tier `r : Nat`, with constructors
   `nil`, `var` (`r ≤ Γ[i]`), `cons0`, `cons1`, `tail`, `cases`, stratified composition `comp`,
   context weakening `lift`, and predicative word recurrence `wordRec` recurring on a
   tier-`(j + 1)` driving word with output tier `r ≤ j`.
2. **Tier-0 Affine Bound (`tier0_only_affine_length`):**
   Any `TieredWordProg` whose inputs and intermediate terms stay at tier `0` (`maxTier = 0`)
   produces outputs of length at most `max_i |ρ i| + C` in constant evaluation steps `≤ S`.
3. **Arbitrary `k`-Tier Polynomial Length & Step Bounds (`tieredWordProg_poly_bound`):**
   Every `TieredWordProg` satisfies explicit structural polynomial output-length and
   evaluation-step bounds (`polyEnvTiered`, `stepEnvTiered`), and `k`-tier cascades realize
   exact degree-`2^k` growth (`iterQuadTier`).
4. **Soundness to `FP` (`inTieredWordComputable_to_bmPolyTimeFn`):**
   Every `InTieredWordComputable k F` (for any `k : Nat`) lies in `BMPolyTimeFn F`.
-/

set_option autoImplicit false

namespace PNP.LeivantTieredWordRecCore

open PNP.BellantoniCookSafeRecCore
open PNP.BellantoniCookFPCharacterization hiding Word
open PNP.HeytingFPBinaryBridge hiding readTapePrefix
open PNP.HeytingRefutationLattice (pairWord pairWord_length fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.PV1BoundedArithmetic

/-! ## Section 1: Predicative Tiered Word Algebra (`TieredWordProg`) -/

/-- Environment assigning a binary `Word` to each position in an input tier signature `Γ`. -/
abbrev TierEnv (Γ : List Nat) := Fin Γ.length → Word

/-- Empty environment for `Γ = []`. -/
def emptyTierEnv : TierEnv [] := fun i => Fin.elim0 i

/-- Prepend a word `w` onto an environment `ρ : TierEnv Γ`. -/
def consTierEnv {t : Nat} {Γ : List Nat} (w : Word) (ρ : TierEnv Γ) : TierEnv (t :: Γ) :=
  Fin.cases w ρ

/-- `consTierEnv` at index `0`. -/
@[simp] theorem consTierEnv_zero {t : Nat} {Γ : List Nat} (w : Word) (ρ : TierEnv Γ) :
    (consTierEnv (t := t) w ρ) 0 = w := rfl

/-- `consTierEnv` at `i.succ`. -/
@[simp] theorem consTierEnv_succ {t : Nat} {Γ : List Nat} (w : Word) (ρ : TierEnv Γ)
    (i : Fin Γ.length) : (consTierEnv (t := t) w ρ) i.succ = ρ i := rfl

/-- Leivant's predicative tier-indexed word recurrence programs (`W_0, W_1, ..., W_r`).
A term `TieredWordProg Γ r` consumes words at tiers `Γ : List Nat` and produces a word
at tier `r : Nat`, with predicative tier-lowering `var` (`r ≤ Γ[i]`), stratified
composition `comp`, and predicative recurrence `wordRec` (`drv : W_{j+1}`, output `W_r`
with `r ≤ j`). -/
inductive TieredWordProg : List Nat → Nat → Type where
  -- Empty binary word `[]` at tier `r`.
  | nil (Γ : List Nat) (r : Nat) : TieredWordProg Γ r
  -- Variable projection from index `i` of tier `Γ[i]`, usable at any tier `r ≤ Γ[i]`.
  | var {Γ : List Nat} (i : Fin Γ.length) (r : Nat) (hr : r ≤ Γ[i]) : TieredWordProg Γ r
  -- Prepend `false` to a tier-`r` expression.
  | cons0 {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) : TieredWordProg Γ r
  -- Prepend `true` to a tier-`r` expression.
  | cons1 {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) : TieredWordProg Γ r
  -- Drop the leading bit of a tier-`r` expression.
  | tail {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) : TieredWordProg Γ r
  -- Structural case split on `scrut` at tier `r`, returning `bNil`, `b0`, or `b1` at tier `r`.
  | cases {Γ : List Nat} {r : Nat}
      (scrut bNil b0 b1 : TieredWordProg Γ r) : TieredWordProg Γ r
  -- Stratified composition: plug expressions `args i : TieredWordProg Γ Δ[i]` into
  -- `h : TieredWordProg Δ r`.
  | comp {Γ Δ : List Nat} {r : Nat}
      (h : TieredWordProg Δ r)
      (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i]) : TieredWordProg Γ r
  -- Predicative word recurrence at tier `j + 1 → r` (`r ≤ j`):
  -- drives recursion on `drv : TieredWordProg Γ (j + 1)` with base `base : TieredWordProg Γ r`
  -- and step handlers `step0`, `step1` over `(prev : W_r, tl : W_{j+1}, Γ)`.
  | wordRec {Γ : List Nat} (j r : Nat) (hr : r ≤ j)
      (drv : TieredWordProg Γ (j + 1))
      (base : TieredWordProg Γ r)
      (step0 step1 : TieredWordProg (r :: (j + 1) :: Γ) r) : TieredWordProg Γ r
  -- Context weakening / tier-lifting.
  | lift {Γ : List Nat} {r : Nat} (t : Nat) (e : TieredWordProg Γ r) : TieredWordProg (t :: Γ) r

/-- Structural word-recurrence evaluator tracking `(output, steps)`. -/
def evalWordRecSteps (base : Word) (step0 step1 : Word → Word → Word × Nat) : Word → Word × Nat
  | [] => (base, 1)
  | false :: ws =>
      let (prev, s1) := evalWordRecSteps base step0 step1 ws
      let (out, s2) := step0 prev ws
      (out, s1 + s2 + 1)
  | true :: ws =>
      let (prev, s1) := evalWordRecSteps base step0 step1 ws
      let (out, s2) := step1 prev ws
      (out, s1 + s2 + 1)

/-- Operational evaluation returning both the output `Word` and the structural step count. -/
def evalTieredWithSteps : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → TierEnv Γ → Word × Nat
  | _, _, .nil _ _, _ => ([], 1)
  | _, _, .var i _ _, ρ => (ρ i, 1)
  | _, _, .cons0 e, ρ =>
      let (w, s) := evalTieredWithSteps e ρ
      (false :: w, s + 1)
  | _, _, .cons1 e, ρ =>
      let (w, s) := evalTieredWithSteps e ρ
      (true :: w, s + 1)
  | _, _, .tail e, ρ =>
      let (w, s) := evalTieredWithSteps e ρ
      (w.tail, s + 1)
  | _, _, .cases scrut bNil b0 b1, ρ =>
      let (ws, ss) := evalTieredWithSteps scrut ρ
      match ws with
      | [] =>
          let (wb, sb) := evalTieredWithSteps bNil ρ
          (wb, ss + sb + 1)
      | false :: _ =>
          let (wb, sb) := evalTieredWithSteps b0 ρ
          (wb, ss + sb + 1)
      | true :: _ =>
          let (wb, sb) := evalTieredWithSteps b1 ρ
          (wb, ss + sb + 1)
  | _, _, .comp (Δ := Δ) h args, ρ =>
      let argRes := fun i : Fin Δ.length => evalTieredWithSteps (args i) ρ
      let ρ' : TierEnv Δ := fun i => (argRes i).1
      let (out, sh) := evalTieredWithSteps h ρ'
      let sArgs := (List.finRange Δ.length).foldl (fun acc i => acc + (argRes i).2) 0
      (out, sArgs + sh + 1)
  | _, _, .wordRec _ _ _ drv base step0 step1, ρ =>
      let (wd, sd) := evalTieredWithSteps drv ρ
      let (wb, sb) := evalTieredWithSteps base ρ
      let (out, sr) := evalWordRecSteps wb
        (fun prev tl => evalTieredWithSteps step0 (consTierEnv prev (consTierEnv tl ρ)))
        (fun prev tl => evalTieredWithSteps step1 (consTierEnv prev (consTierEnv tl ρ)))
        wd
      (out, sd + sb + sr + 1)
  | _, _, .lift _ e, ρ =>
      let (w, s) := evalTieredWithSteps e (fun i => ρ i.succ)
      (w, s + 1)

/-- Pure word value of `evalTieredWithSteps`. -/
def evalTiered {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (ρ : TierEnv Γ) : Word :=
  (evalTieredWithSteps e ρ).1

/-- Structural evaluation step count of `evalTieredWithSteps`. -/
def evalTieredSteps {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (ρ : TierEnv Γ) : Nat :=
  (evalTieredWithSteps e ρ).2

/-- Unfolding of `evalWordRecSteps` on `Word` matches `evalWordRec` value-wise. -/
theorem evalWordRecSteps_fst (base : Word) (step0 step1 : Word → Word → Word × Nat) (w : Word) :
    (evalWordRecSteps base step0 step1 w).1 =
      evalWordRec base (fun tl prev => (step0 prev tl).1) (fun tl prev => (step1 prev tl).1) w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      cases b <;> simp only [evalWordRecSteps, evalWordRec, ih]

/-- Simplification equation for `evalTiered` on `nil`. -/
@[simp] theorem evalTiered_nil (Γ : List Nat) (r : Nat) (ρ : TierEnv Γ) :
    evalTiered (.nil Γ r) ρ = [] := rfl

/-- Simplification equation for `evalTiered` on `var`. -/
@[simp] theorem evalTiered_var {Γ : List Nat} (i : Fin Γ.length) (r : Nat) (hr : r ≤ Γ[i])
    (ρ : TierEnv Γ) : evalTiered (.var i r hr) ρ = ρ i := rfl

/-- Simplification equation for `evalTiered` on `cons0`. -/
@[simp] theorem evalTiered_cons0 {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    (ρ : TierEnv Γ) : evalTiered (.cons0 e) ρ = false :: evalTiered e ρ := rfl

/-- Simplification equation for `evalTiered` on `cons1`. -/
@[simp] theorem evalTiered_cons1 {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    (ρ : TierEnv Γ) : evalTiered (.cons1 e) ρ = true :: evalTiered e ρ := rfl

/-- Simplification equation for `evalTiered` on `tail`. -/
@[simp] theorem evalTiered_tail {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    (ρ : TierEnv Γ) : evalTiered (.tail e) ρ = (evalTiered e ρ).tail := rfl

/-- Simplification equation for `evalTiered` on `cases`. -/
@[simp] theorem evalTiered_cases {Γ : List Nat} {r : Nat} (s bN b0 b1 : TieredWordProg Γ r)
    (ρ : TierEnv Γ) :
    evalTiered (.cases s bN b0 b1) ρ =
      match evalTiered s ρ with
      | [] => evalTiered bN ρ
      | false :: _ => evalTiered b0 ρ
      | true :: _ => evalTiered b1 ρ := by
  dsimp only [evalTiered, evalTieredWithSteps]
  cases (evalTieredWithSteps s ρ).1 with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Simplification equation for `evalTiered` on `comp`. -/
@[simp] theorem evalTiered_comp {Γ Δ : List Nat} {r : Nat} (h : TieredWordProg Δ r)
    (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i]) (ρ : TierEnv Γ) :
    evalTiered (.comp h args) ρ = evalTiered h (fun i => evalTiered (args i) ρ) := rfl

/-- Simplification equation for `evalTiered` on `lift`. -/
@[simp] theorem evalTiered_lift {Γ : List Nat} {r : Nat} (t : Nat) (e : TieredWordProg Γ r)
    (ρ : TierEnv (t :: Γ)) :
    evalTiered (.lift t e) ρ = evalTiered e (fun i => ρ i.succ) := rfl

/-- Simplification equation for `evalTiered` on `wordRec`. -/
@[simp] theorem evalTiered_wordRec {Γ : List Nat} (j r : Nat) (hr : r ≤ j)
    (drv : TieredWordProg Γ (j + 1)) (base : TieredWordProg Γ r)
    (step0 step1 : TieredWordProg (r :: (j + 1) :: Γ) r) (ρ : TierEnv Γ) :
    evalTiered (.wordRec j r hr drv base step0 step1) ρ =
      evalWordRec (evalTiered base ρ)
        (fun tl prev => evalTiered step0 (consTierEnv prev (consTierEnv tl ρ)))
        (fun tl prev => evalTiered step1 (consTierEnv prev (consTierEnv tl ρ)))
        (evalTiered drv ρ) := by
  dsimp only [evalTiered, evalTieredWithSteps]
  exact evalWordRecSteps_fst _ _ _ _

/-- **Predicative Value Independence (`evalTiered_congr_ge`):**
The value `evalTiered e ρ` of any tier-`r` program depends solely on context entries `i`
with `r ≤ Γ[i]` (inputs strictly below tier `r` are statically inaccessible). -/
theorem evalTiered_congr_ge :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) {ρ₁ ρ₂ : TierEnv Γ},
      (∀ i : Fin Γ.length, r ≤ Γ[i] → ρ₁ i = ρ₂ i) →
      evalTiered e ρ₁ = evalTiered e ρ₂
  | _, _, .nil _ _, _, _, _ => rfl
  | _, _, .var i r hr, _, _, h => h i hr
  | _, _, .cons0 e, _, _, h => congrArg (false :: ·) (evalTiered_congr_ge e h)
  | _, _, .cons1 e, _, _, h => congrArg (true :: ·) (evalTiered_congr_ge e h)
  | _, _, .tail e, _, _, h => congrArg List.tail (evalTiered_congr_ge e h)
  | _, _, .cases s bN b0 b1, ρ₁, ρ₂, h => by
      simp only [evalTiered_cases, evalTiered_congr_ge s h]
      cases evalTiered s ρ₂ with
      | nil => exact evalTiered_congr_ge bN h
      | cons b _ => cases b <;> [exact evalTiered_congr_ge b0 h; exact evalTiered_congr_ge b1 h]
  | _, _, .comp h₀ args, ρ₁, ρ₂, h => by
      simp only [evalTiered_comp]
      apply evalTiered_congr_ge h₀
      intro i hi
      exact evalTiered_congr_ge (args i) fun k hk => h k (Nat.le_trans hi hk)
  | _, r, .wordRec j _ hr drv base s0 s1, ρ₁, ρ₂, h => by
      simp only [evalTiered_wordRec]
      have hdrv : evalTiered drv ρ₁ = evalTiered drv ρ₂ :=
        evalTiered_congr_ge drv fun i hi => h i (Nat.le_trans (Nat.le_succ_of_le hr) hi)
      have hbase : evalTiered base ρ₁ = evalTiered base ρ₂ := evalTiered_congr_ge base h
      rw [hdrv, hbase]
      congr 1
      · funext tl prev
        apply evalTiered_congr_ge s0
        intro idx hidx
        cases idx using Fin.cases with
        | zero => rfl
        | succ idx' =>
            cases idx' using Fin.cases with
            | zero => rfl
            | succ k => exact h k hidx
      · funext tl prev
        apply evalTiered_congr_ge s1
        intro idx hidx
        cases idx using Fin.cases with
        | zero => rfl
        | succ idx' =>
            cases idx' using Fin.cases with
            | zero => rfl
            | succ k => exact h k hidx
  | _, _, .lift _ e, _, _, h => by
      simp only [evalTiered_lift]
      exact evalTiered_congr_ge e fun i hi => h i.succ hi

/-- Maximum tier occurring anywhere in a `TieredWordProg` AST. -/
def TieredWordProg.maxTier : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → Nat
  | Γ, r, .nil _ _ => max r (Γ.foldl max 0)
  | Γ, r, .var _ _ _ => max r (Γ.foldl max 0)
  | _, _, .cons0 e => e.maxTier
  | _, _, .cons1 e => e.maxTier
  | _, _, .tail e => e.maxTier
  | _, _, .cases s bN b0 b1 => max s.maxTier (max bN.maxTier (max b0.maxTier b1.maxTier))
  | _, _, .comp (Δ := Δ) h args =>
      max h.maxTier ((List.finRange Δ.length).foldl (fun acc i => max acc (args i).maxTier) 0)
  | _, _, .wordRec j _ _ drv base s0 s1 =>
      max (j + 1) (max drv.maxTier (max base.maxTier (max s0.maxTier s1.maxTier)))
  | _, _, .lift t e => max t e.maxTier

/-- A unary word function `F : Word → Word` is `k`-tier Leivant computable (`W_k → W_0`)
if there exists `p : TieredWordProg [k] 0` with `p.maxTier ≤ k` computing `F`. -/
def InTieredWordComputable (k : Nat) (F : Word → Word) : Prop :=
  ∃ p : TieredWordProg [k] 0, p.maxTier ≤ k ∧ ∀ w : Word, evalTiered p (fun _ => w) = F w

/-! ## Section 2: Tier-0 Affine Bound & Arbitrary `k`-Tier Polynomial Bounds -/

private theorem tiered_foldl_max_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem tiered_foldl_max_mem {α : Type} (xs : List α) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (tiered_foldl_max_ge_init _ _ _)
      · exact ih _ hmem

private theorem tiered_foldl_max_le_const {α : Type} (xs : List α) (f : α → Nat) (M init : Nat)
    (hinit : init ≤ M) (hf : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ M := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hinit, hf x List.mem_cons_self⟩)
        (fun y hy => hf y (List.mem_cons_of_mem x hy))

private theorem tiered_foldl_sum_le_foldl {α : Type} (xs : List α) (f g : α → Nat)
    (hfg : ∀ x ∈ xs, f x ≤ g x) (a b : Nat) (hab : a ≤ b) :
    xs.foldl (fun acc x => acc + f x) a ≤ xs.foldl (fun acc x => acc + g x) b := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih (fun y hy => hfg y (List.mem_cons_of_mem x hy)) _ _
        (Nat.add_le_add hab (hfg x List.mem_cons_self))

private theorem tiered_foldl_sum_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

private theorem tiered_foldl_sum_mem {α : Type} (xs : List α) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => acc + f y) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_add_left _ _) (tiered_foldl_sum_ge_init _ _ _)
      · exact ih _ hmem

private theorem tiered_foldl_sum_add_init {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + f x), ih (f x), Nat.add_assoc]

private theorem tiered_foldl_sum_le_polyFin {α : Type} (xs : List α) (f : α → Nat)
    (ps : α → PolyBound) (L : Nat) (hf : ∀ x ∈ xs, f x ≤ (ps x).eval L) :
    xs.foldl (fun acc x => acc + f x) 0 ≤
      (xs.foldl (fun acc x => acc.add (ps x)) (PolyBound.const 0)).eval L := by
  have hgen : ∀ (p0 : PolyBound) (acc : Nat), acc ≤ p0.eval L →
      xs.foldl (fun a x => a + f x) acc ≤
        (xs.foldl (fun a x => a.add (ps x)) p0).eval L := by
    induction xs with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
        intro p0 acc hacc
        simp only [List.foldl_cons]
        exact ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) _ _
          (Nat.le_trans (Nat.add_le_add hacc (hf x List.mem_cons_self))
            (PolyBound.le_eval_add p0 (ps x) L))
  exact hgen _ 0 (Nat.zero_le _)

private theorem tiered_le_foldl_add_poly {α : Type} (xs : List α) (ps : α → PolyBound) (L : Nat)
    (init : PolyBound) {x : α} (hx : x ∈ xs) :
    (ps x).eval L ≤ (xs.foldl (fun acc y => acc.add (ps y)) init).eval L := by
  have hmono : ∀ (ys : List α) (p0 : PolyBound),
      p0.eval L ≤ (ys.foldl (fun acc y => acc.add (ps y)) p0).eval L := by
    intro ys
    induction ys with
    | nil => intro _; exact Nat.le_refl _
    | cons y ys ih =>
        intro p0
        simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_eval_add p0 (ps y) L))
          (ih _)
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (PolyBound.le_eval_add init (ps x) L))
          (hmono ys _)
      · exact ih _ hmem

private theorem tiered_le_foldl_max_poly {α : Type} (xs : List α) (ps : α → PolyBound) (L : Nat)
    (init : PolyBound) {x : α} (hx : x ∈ xs) :
    (ps x).eval L ≤ (xs.foldl (fun acc y => acc.max (ps y)) init).eval L := by
  have hmono : ∀ (ys : List α) (p0 : PolyBound),
      p0.eval L ≤ (ys.foldl (fun acc y => acc.max (ps y)) p0).eval L := by
    intro ys
    induction ys with
    | nil => intro _; exact Nat.le_refl _
    | cons y ys ih =>
        intro p0
        simp only [List.foldl_cons]
        exact Nat.le_trans (PolyBound.le_eval_max_left p0 (ps y) L) (ih _)
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (PolyBound.le_eval_max_right init (ps x) L) (hmono ys _)
      · exact ih _ hmem

/-- Structural additive constant bounding tier-`0` output length when `maxTier = 0`. -/
def TieredWordProg.tier0AdditiveConst : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → Nat
  | _, _, .nil _ _ => 0
  | _, _, .var _ _ _ => 0
  | _, _, .cons0 e => e.tier0AdditiveConst + 1
  | _, _, .cons1 e => e.tier0AdditiveConst + 1
  | _, _, .tail e => e.tier0AdditiveConst
  | _, _, .cases s bN b0 b1 =>
      max s.tier0AdditiveConst (max bN.tier0AdditiveConst (max b0.tier0AdditiveConst b1.tier0AdditiveConst))
  | _, _, .comp (Δ := Δ) h args =>
      h.tier0AdditiveConst +
        (List.finRange Δ.length).foldl (fun acc i => max acc (args i).tier0AdditiveConst) 0
  | _, _, .wordRec _ _ _ _ _ _ _ => 0
  | _, _, .lift _ e => e.tier0AdditiveConst

/-- Structural step-count constant for programs with `maxTier = 0`. -/
def TieredWordProg.tier0StepConst : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → Nat
  | _, _, .nil _ _ => 1
  | _, _, .var _ _ _ => 1
  | _, _, .cons0 e => e.tier0StepConst + 1
  | _, _, .cons1 e => e.tier0StepConst + 1
  | _, _, .tail e => e.tier0StepConst + 1
  | _, _, .cases s bN b0 b1 =>
      s.tier0StepConst + max bN.tier0StepConst (max b0.tier0StepConst b1.tier0StepConst) + 1
  | _, _, .comp (Δ := Δ) h args =>
      (List.finRange Δ.length).foldl (fun acc i => acc + (args i).tier0StepConst) 0 +
        h.tier0StepConst + 1
  | _, _, .wordRec _ _ _ _ _ _ _ => 1
  | _, _, .lift _ e => e.tier0StepConst + 1

private theorem max_env_tier0_le (Γ : List Nat) (ρ : TierEnv Γ) :
    ∀ i : Fin Γ.length,
      (ρ i).length ≤ (List.finRange Γ.length).foldl (fun acc j => max acc (ρ j).length) 0 :=
  fun i => tiered_foldl_max_mem (List.finRange Γ.length) (fun j => (ρ j).length) 0 (List.mem_finRange i)

private theorem foldl_max_tier0_comp {Γ Δ : List Nat}
    (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i]) (ρ : TierEnv Γ) (M : Nat)
    (hM : ∀ i, (evalTiered (args i) ρ).length ≤ M + (args i).tier0AdditiveConst) :
    (List.finRange Δ.length).foldl (fun acc i => max acc (evalTiered (args i) ρ).length) 0 ≤
      M + (List.finRange Δ.length).foldl (fun acc i => max acc (args i).tier0AdditiveConst) 0 := by
  apply tiered_foldl_max_le_const (List.finRange Δ.length)
    (fun i => (evalTiered (args i) ρ).length)
    (M + (List.finRange Δ.length).foldl (fun acc i => max acc (args i).tier0AdditiveConst) 0)
    0 (Nat.zero_le _)
  intro i _
  exact Nat.le_trans (hM i)
    (Nat.add_le_add_left
      (tiered_foldl_max_mem (List.finRange Δ.length)
        (fun j => (args j).tier0AdditiveConst) 0 (List.mem_finRange i)) M)

/-- **Tier-0 Affine Output-Length and Constant-Step Theorem (`tier0_only_affine_length`):**
Every `TieredWordProg Γ r` with `p.maxTier = 0` computes a function with purely affine
output length (`≤ max_i |ρ i| + C`) and constant evaluation time (`≤ S`). -/
theorem tier0_only_affine_length :
    ∀ {Γ : List Nat} {r : Nat} (p : TieredWordProg Γ r), p.maxTier = 0 →
      ∀ ρ : TierEnv Γ,
        (evalTiered p ρ).length ≤
          (List.finRange Γ.length).foldl (fun acc i => max acc (ρ i).length) 0 +
            p.tier0AdditiveConst ∧
        evalTieredSteps p ρ ≤ p.tier0StepConst
  | _, _, .nil _ _, _, _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | Γ, _, .var i _ _, _, ρ => by
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps, TieredWordProg.tier0AdditiveConst,
        TieredWordProg.tier0StepConst]
      exact ⟨by rw [Nat.add_zero]; exact max_env_tier0_le Γ ρ i, Nat.le_refl _⟩
  | _, _, .cons0 e, hm, ρ => by
      have ih := tier0_only_affine_length e hm ρ
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps,
        TieredWordProg.tier0AdditiveConst, TieredWordProg.tier0StepConst] at ih ⊢
      simp only [List.length_cons]
      omega
  | _, _, .cons1 e, hm, ρ => by
      have ih := tier0_only_affine_length e hm ρ
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps,
        TieredWordProg.tier0AdditiveConst, TieredWordProg.tier0StepConst] at ih ⊢
      simp only [List.length_cons]
      omega
  | _, _, .tail e, hm, ρ => by
      have ih := tier0_only_affine_length e hm ρ
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps,
        TieredWordProg.tier0AdditiveConst, TieredWordProg.tier0StepConst] at ih ⊢
      have htl : (evalTieredWithSteps e ρ).1.tail.length ≤ (evalTieredWithSteps e ρ).1.length := by
        cases (evalTieredWithSteps e ρ).1 <;> simp
      omega
  | _, _, .cases s bN b0 b1, hm, ρ => by
      dsimp only [TieredWordProg.maxTier] at hm
      have hms : s.maxTier = 0 := by omega
      have hmbN : bN.maxTier = 0 := by omega
      have hmb0 : b0.maxTier = 0 := by omega
      have hmb1 : b1.maxTier = 0 := by omega
      have ihs := tier0_only_affine_length s hms ρ
      have ihN := tier0_only_affine_length bN hmbN ρ
      have ih0 := tier0_only_affine_length b0 hmb0 ρ
      have ih1 := tier0_only_affine_length b1 hmb1 ρ
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps,
        TieredWordProg.tier0AdditiveConst, TieredWordProg.tier0StepConst] at ihs ihN ih0 ih1 ⊢
      cases hsw : (evalTieredWithSteps s ρ).1 with
      | nil => dsimp only; omega
      | cons b _ => cases b <;> dsimp only <;> omega
  | Γ, _, .comp (Δ := Δ) h args, hm, ρ => by
      dsimp only [TieredWordProg.maxTier] at hm
      have hmh : h.maxTier = 0 := by omega
      have hmargs_fold : (List.finRange Δ.length).foldl (fun acc i => max acc (args i).maxTier) 0 = 0 := by
        omega
      have hmargs : ∀ i : Fin Δ.length, (args i).maxTier = 0 := by
        intro i
        have hle := tiered_foldl_max_mem (List.finRange Δ.length) (fun j => (args j).maxTier) 0
          (List.mem_finRange i)
        omega
      have ihargs := fun i => tier0_only_affine_length (args i) (hmargs i) ρ
      let ρ' : TierEnv Δ := fun i => (evalTieredWithSteps (args i) ρ).1
      have ihh := tier0_only_affine_length h hmh ρ'
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps,
        TieredWordProg.tier0AdditiveConst, TieredWordProg.tier0StepConst] at ihargs ihh ⊢
      constructor
      · have hfold := foldl_max_tier0_comp args ρ
          ((List.finRange Γ.length).foldl (fun acc i => max acc (ρ i).length) 0)
          (fun i => (ihargs i).1)
        have hres : (evalTieredWithSteps h (fun i => (evalTieredWithSteps (args i) ρ).1)).1.length ≤
            (List.finRange Δ.length).foldl
              (fun acc i => max acc (evalTieredWithSteps (args i) ρ).1.length) 0 +
              h.tier0AdditiveConst := ihh.1
        have hfold' : (List.finRange Δ.length).foldl
              (fun acc i => max acc (evalTieredWithSteps (args i) ρ).1.length) 0 ≤
            (List.finRange Γ.length).foldl (fun acc i => max acc (ρ i).length) 0 +
              (List.finRange Δ.length).foldl (fun acc i => max acc (args i).tier0AdditiveConst) 0 :=
          hfold
        omega
      · have hsum : (List.finRange Δ.length).foldl (fun acc i => acc + (evalTieredWithSteps (args i) ρ).2) 0 ≤
            (List.finRange Δ.length).foldl (fun acc i => acc + (args i).tier0StepConst) 0 :=
          tiered_foldl_sum_le_foldl _ _ _ (fun i _ => (ihargs i).2) 0 0 (Nat.le_refl _)
        exact Nat.succ_le_succ (Nat.add_le_add hsum ihh.2)
  | _, _, .wordRec _ _ _ _ _ _ _, hm, _ => by
      dsimp only [TieredWordProg.maxTier] at hm
      omega
  | _, _, .lift (Γ := Δ) t e, hm, ρ => by
      dsimp only [TieredWordProg.maxTier] at hm
      have hme : e.maxTier = 0 := by omega
      have ih := tier0_only_affine_length e hme (fun i => ρ i.succ)
      dsimp only [evalTiered, evalTieredSteps, evalTieredWithSteps,
        TieredWordProg.tier0AdditiveConst, TieredWordProg.tier0StepConst] at ih ⊢
      have hmax : (List.finRange Δ.length).foldl (fun acc i => max acc (ρ i.succ).length) 0 ≤
          (List.finRange (t :: Δ).length).foldl (fun acc i => max acc (ρ i).length) 0 := by
        apply tiered_foldl_max_le_const _ _ _ 0 (Nat.zero_le _)
        intro i _
        exact tiered_foldl_max_mem _ (fun j => (ρ j).length) 0 (List.mem_finRange i.succ)
      omega

/-- Sum of bit-lengths of context entries strictly above tier `r` (`Γ[i] > r`). -/
def sumTierGt {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) : Nat :=
  (List.finRange Γ.length).foldl (fun acc i => if r < Γ[i] then acc + (ρ i).length else acc) 0

/-- Maximum bit-length of context entries at tier exactly `r` (`Γ[i] = r`). -/
def maxTierEq {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) : Nat :=
  (List.finRange Γ.length).foldl (fun acc i => if Γ[i] = r then max acc (ρ i).length else acc) 0

/-- Sum of bit-lengths of all context entries in `ρ : TierEnv Γ`. -/
def sumTierAll {Γ : List Nat} (ρ : TierEnv Γ) : Nat :=
  (List.finRange Γ.length).foldl (fun acc i => acc + (ρ i).length) 0

private theorem sumTierGt_eq_foldl {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) :
    sumTierGt r ρ = (List.finRange Γ.length).foldl
      (fun acc i => acc + (if r < Γ[i] then (ρ i).length else 0)) 0 := by
  unfold sumTierGt
  congr 1
  funext acc i
  split_ifs <;> simp

private theorem maxTierEq_eq_foldl {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) :
    maxTierEq r ρ = (List.finRange Γ.length).foldl
      (fun acc i => max acc (if Γ[i] = r then (ρ i).length else 0)) 0 := by
  unfold maxTierEq
  congr 1
  funext acc i
  split_ifs <;> simp

private theorem sumTierGt_mono {Γ : List Nat} {r₁ r₂ : Nat} (h : r₁ ≤ r₂) (ρ : TierEnv Γ) :
    sumTierGt r₂ ρ ≤ sumTierGt r₁ ρ := by
  rw [sumTierGt_eq_foldl, sumTierGt_eq_foldl]
  apply tiered_foldl_sum_le_foldl _ _ _ _ 0 0 (Nat.le_refl _)
  intro i _
  split_ifs with h2 h1
  · exact Nat.le_refl _
  · omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem sumTierGt_le_sumTierAll {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) :
    sumTierGt r ρ ≤ sumTierAll ρ := by
  rw [sumTierGt_eq_foldl]
  unfold sumTierAll
  apply tiered_foldl_sum_le_foldl _ _ _ _ 0 0 (Nat.le_refl _)
  intro i _
  split_ifs
  · exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem maxTierEq_le_sumTierAll {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) :
    maxTierEq r ρ ≤ sumTierAll ρ := by
  rw [maxTierEq_eq_foldl]
  unfold sumTierAll
  apply tiered_foldl_max_le_const _ _ _ 0 (Nat.zero_le _)
  intro i _
  split_ifs
  · exact tiered_foldl_sum_mem _ (fun j => (ρ j).length) 0 (List.mem_finRange i)
  · exact Nat.zero_le _

private theorem len_le_maxTierEq {Γ : List Nat} {r : Nat} (ρ : TierEnv Γ) (i : Fin Γ.length)
    (hi : Γ[i] = r) : (ρ i).length ≤ maxTierEq r ρ := by
  rw [maxTierEq_eq_foldl]
  have hm := tiered_foldl_max_mem (List.finRange Γ.length)
    (fun j => if Γ[j] = r then (ρ j).length else 0) 0 (List.mem_finRange i)
  simpa [Fin.getElem_fin, hi] using hm

private theorem len_le_sumTierGt {Γ : List Nat} {r : Nat} (ρ : TierEnv Γ) (i : Fin Γ.length)
    (hi : r < Γ[i]) : (ρ i).length ≤ sumTierGt r ρ := by
  rw [sumTierGt_eq_foldl]
  have hs := tiered_foldl_sum_mem (List.finRange Γ.length)
    (fun j => if r < Γ[j] then (ρ j).length else 0) 0 (List.mem_finRange i)
  simp only [Fin.getElem_fin] at hs
  split_ifs at hs with hlt
  · exact hs
  · exact absurd hi hlt

private theorem foldl_sum_fin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    (List.finRange (n + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.finRange n).foldl (fun acc i => acc + f i.succ) 0 := by
  rw [List.finRange_succ, List.foldl_cons, Nat.zero_add, tiered_foldl_sum_add_init, List.foldl_map]

private theorem foldl_max_fin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    (List.finRange (n + 1)).foldl (fun acc i => max acc (f i)) 0 =
      max (f 0) ((List.finRange n).foldl (fun acc i => max acc (f i.succ)) 0) := by
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  have hgen : ∀ (xs : List (Fin n)) (a b : Nat),
      xs.foldl (fun acc i => max acc (f i.succ)) (max a b) =
        max a (xs.foldl (fun acc i => max acc (f i.succ)) b) := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
        intro a b
        simp only [List.foldl_cons, Nat.max_assoc]
        exact ih a _
  simpa only [Nat.max_zero, Nat.zero_max] using hgen (List.finRange n) (f 0) 0

private theorem foldl_sum_fin_list {α : Type} (x : α) (xs : List α) (f : Fin (x :: xs).length → Nat) :
    (List.finRange (x :: xs).length).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.finRange xs.length).foldl (fun acc i => acc + f i.succ) 0 :=
  foldl_sum_fin_succ xs.length f

private theorem foldl_max_fin_list {α : Type} (x : α) (xs : List α) (f : Fin (x :: xs).length → Nat) :
    (List.finRange (x :: xs).length).foldl (fun acc i => max acc (f i)) 0 =
      max (f 0) ((List.finRange xs.length).foldl (fun acc i => max acc (f i.succ)) 0) :=
  foldl_max_fin_succ xs.length f

private theorem sumTierGt_cons_eq {Γ : List Nat} {r : Nat} (prev : Word) (ρ : TierEnv Γ) :
    sumTierGt r (consTierEnv (t := r) prev ρ) = sumTierGt r ρ := by
  rw [sumTierGt_eq_foldl, sumTierGt_eq_foldl, foldl_sum_fin_list]
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Nat.lt_irrefl, ↓reduceIte,
    Nat.zero_add, Fin.val_succ, List.getElem_cons_succ, consTierEnv_succ]

private theorem sumTierGt_cons_gt {Γ : List Nat} {t r : Nat} (ht : r < t) (w : Word)
    (ρ : TierEnv Γ) :
    sumTierGt r (consTierEnv (t := t) w ρ) = w.length + sumTierGt r ρ := by
  rw [sumTierGt_eq_foldl, sumTierGt_eq_foldl, foldl_sum_fin_list]
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, ht, ↓reduceIte,
    consTierEnv_zero, Fin.val_succ, List.getElem_cons_succ, consTierEnv_succ]

private theorem maxTierEq_cons_eq {Γ : List Nat} {r : Nat} (prev : Word) (ρ : TierEnv Γ) :
    maxTierEq r (consTierEnv (t := r) prev ρ) = max prev.length (maxTierEq r ρ) := by
  rw [maxTierEq_eq_foldl, maxTierEq_eq_foldl, foldl_max_fin_list]
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, ↓reduceIte,
    consTierEnv_zero, Fin.val_succ, List.getElem_cons_succ, consTierEnv_succ]

private theorem maxTierEq_cons_ne {Γ : List Nat} {t r : Nat} (ht : t ≠ r) (w : Word)
    (ρ : TierEnv Γ) :
    maxTierEq r (consTierEnv (t := t) w ρ) = maxTierEq r ρ := by
  rw [maxTierEq_eq_foldl, maxTierEq_eq_foldl, foldl_max_fin_list]
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, ht, ↓reduceIte,
    Nat.zero_max, Fin.val_succ, List.getElem_cons_succ, consTierEnv_succ]

private theorem sumTierGt_lift_le {Γ : List Nat} (t r : Nat) (ρ : TierEnv (t :: Γ)) :
    sumTierGt r (fun i => ρ i.succ) ≤ sumTierGt r ρ := by
  have heq : ρ = consTierEnv (t := t) (ρ 0) (fun i => ρ i.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  conv_rhs => rw [heq]
  rcases Decidable.em (r < t) with ht | ht
  · rw [sumTierGt_cons_gt ht]
    exact Nat.le_add_left _ _
  · rw [sumTierGt_eq_foldl, sumTierGt_eq_foldl, foldl_sum_fin_list]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, ht, ↓reduceIte,
      Nat.zero_add, Fin.val_succ, List.getElem_cons_succ, consTierEnv_succ, Nat.le_refl]

private theorem maxTierEq_lift_le {Γ : List Nat} (t r : Nat) (ρ : TierEnv (t :: Γ)) :
    maxTierEq r (fun i => ρ i.succ) ≤ maxTierEq r ρ := by
  have heq : ρ = consTierEnv (t := t) (ρ 0) (fun i => ρ i.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  conv_rhs => rw [heq]
  rcases Decidable.em (t = r) with rfl | hne
  · rw [maxTierEq_cons_eq]
    exact Nat.le_max_right _ _
  · rw [maxTierEq_cons_ne hne]

private theorem sumTierAll_cons {Γ : List Nat} (t : Nat) (w : Word) (ρ : TierEnv Γ) :
    sumTierAll (consTierEnv (t := t) w ρ) = w.length + sumTierAll ρ := by
  unfold sumTierAll
  rw [foldl_sum_fin_list]
  simp only [consTierEnv_zero, consTierEnv_succ]

private theorem sumTierAll_tail_le {Γ : List Nat} (t : Nat) (ρ : TierEnv (t :: Γ)) :
    sumTierAll (fun i => ρ i.succ) ≤ sumTierAll ρ := by
  have heq : ρ = consTierEnv (t := t) (ρ 0) (fun i => ρ i.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  conv_rhs => rw [heq]
  rw [sumTierAll_cons]
  exact Nat.le_add_left _ _

/-- Constructive monotone polynomial output-length envelope `polyEnvTiered e : PolyBound`
assigned structurally to every `e : TieredWordProg Γ r`. -/
def polyEnvTiered : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → PolyBound
  | _, _, .nil _ _ => PolyBound.const 0
  | Γ, r, .var i _ _ => if r < Γ[i] then PolyBound.id else PolyBound.const 0
  | _, _, .cons0 e => (polyEnvTiered e).add (PolyBound.const 1)
  | _, _, .cons1 e => (polyEnvTiered e).add (PolyBound.const 1)
  | _, _, .tail e => polyEnvTiered e
  | _, _, .cases _ bN b0 b1 =>
      (polyEnvTiered bN).max ((polyEnvTiered b0).max (polyEnvTiered b1))
  | _, r, .comp (Δ := Δ) h args =>
      let gtSum : PolyBound :=
        (List.finRange Δ.length).foldl
          (fun acc i =>
            acc.add (if r < Δ[i] then (polyEnvTiered (args i)).add PolyBound.id else PolyBound.const 0))
          (PolyBound.const 0)
      let eqMax : PolyBound :=
        (List.finRange Δ.length).foldl
          (fun acc i =>
            acc.max (if Δ[i] = r then polyEnvTiered (args i) else PolyBound.const 0))
          (PolyBound.const 0)
      ((polyEnvTiered h).comp gtSum).add eqMax
  | _, _, .wordRec _ _ _ drv base s0 s1 =>
      let dB := (polyEnvTiered drv).add PolyBound.id
      let qS := (polyEnvTiered s0).max (polyEnvTiered s1)
      let stepP := qS.comp (dB.add PolyBound.id)
      (dB.mul stepP).add (polyEnvTiered base)
  | _, _, .lift _ e => polyEnvTiered e

private theorem maxTierEq_le_sumTierGt_of_lt {Γ : List Nat} {r t : Nat} (hrt : r < t)
    (ρ : TierEnv Γ) : maxTierEq t ρ ≤ sumTierGt r ρ := by
  rw [maxTierEq_eq_foldl]
  apply tiered_foldl_max_le_const _ _ _ 0 (Nat.zero_le _)
  intro i _
  split_ifs with hi
  · exact len_le_sumTierGt ρ i (hi ▸ hrt)
  · exact Nat.zero_le _

private theorem tiered_foldl_max_le_polyFin {α : Type} (xs : List α) (f : α → Nat)
    (ps : α → PolyBound) (L M : Nat) (hf : ∀ x ∈ xs, f x ≤ (ps x).eval L + M) :
    xs.foldl (fun acc x => max acc (f x)) 0 ≤
      (xs.foldl (fun acc x => acc.max (ps x)) (PolyBound.const 0)).eval L + M := by
  apply tiered_foldl_max_le_const _ _ _ 0 (Nat.zero_le _)
  intro x hx
  have h1 := hf x hx
  have h2 := tiered_le_foldl_max_poly xs ps L (PolyBound.const 0) hx
  omega

private theorem wordRec_len_aux (base : Word) (step0 step1 : Word → Word → Word)
    (q B M D : Nat)
    (hbase : base.length ≤ B + M)
    (hstep0 : ∀ tl prev, tl.length < D → (step0 tl prev).length ≤ q + max prev.length M)
    (hstep1 : ∀ tl prev, tl.length < D → (step1 tl prev).length ≤ q + max prev.length M) :
    ∀ w : Word, w.length ≤ D →
      (evalWordRec base step0 step1 w).length ≤ w.length * q + B + M
  | [], _ => by simpa [evalWordRec] using hbase
  | b :: ws, hw => by
      have hws_lt : ws.length < D := by simp only [List.length_cons] at hw; omega
      have ih := wordRec_len_aux base step0 step1 q B M D hbase hstep0 hstep1 ws (Nat.le_of_lt hws_lt)
      have hmax : max (evalWordRec base step0 step1 ws).length M ≤ ws.length * q + B + M :=
        Nat.max_le.mpr ⟨ih, Nat.le_add_left _ _⟩
      cases b
      · have hs := hstep0 ws (evalWordRec base step0 step1 ws) hws_lt
        simp only [evalWordRec, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · have hs := hstep1 ws (evalWordRec base step0 step1 ws) hws_lt
        simp only [evalWordRec, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- **Predicative Tiered Output-Length Polynomial Bound (`tieredWordProg_poly_len_bound`):**
For every `e : TieredWordProg Γ r` and every context environment `ρ : TierEnv Γ`,
`(evalTiered e ρ).length ≤ (polyEnvTiered e).eval (sumTierGt r ρ) + maxTierEq r ρ`.
Higher-tier inputs (`Γ[i] > r`) govern polynomial growth while tier-`r` inputs enter strictly
additively with coefficient `1`. -/
theorem tieredWordProg_poly_len_bound :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (ρ : TierEnv Γ),
      (evalTiered e ρ).length ≤ (polyEnvTiered e).eval (sumTierGt r ρ) + maxTierEq r ρ
  | _, _, .nil _ _, _ => Nat.zero_le _
  | Γ, r, .var i _ hr, ρ => by
      dsimp only [evalTiered_var, polyEnvTiered]
      rcases Nat.lt_or_eq_of_le hr with hlt | heq
      · simp only [hlt, ↓reduceIte, PolyBound.eval_id]
        have h := len_le_sumTierGt ρ i hlt
        omega
      · have hnot : ¬(r < Γ[i]) := by omega
        simp only [hnot, ↓reduceIte, PolyBound.eval_const]
        have h := len_le_maxTierEq ρ i heq.symm
        omega
  | _, r, .cons0 e, ρ => by
      have ih := tieredWordProg_poly_len_bound e ρ
      simp only [evalTiered_cons0, List.length_cons, polyEnvTiered]
      have hadd := PolyBound.le_eval_add (polyEnvTiered e) (PolyBound.const 1) (sumTierGt r ρ)
      simp only [PolyBound.eval_const] at hadd
      omega
  | _, r, .cons1 e, ρ => by
      have ih := tieredWordProg_poly_len_bound e ρ
      simp only [evalTiered_cons1, List.length_cons, polyEnvTiered]
      have hadd := PolyBound.le_eval_add (polyEnvTiered e) (PolyBound.const 1) (sumTierGt r ρ)
      simp only [PolyBound.eval_const] at hadd
      omega
  | _, _, .tail e, ρ => by
      have ih := tieredWordProg_poly_len_bound e ρ
      simp only [evalTiered_tail, polyEnvTiered]
      have htl : (evalTiered e ρ).tail.length ≤ (evalTiered e ρ).length := by
        cases evalTiered e ρ <;> simp
      omega
  | _, r, .cases s bN b0 b1, ρ => by
      have ihN := tieredWordProg_poly_len_bound bN ρ
      have ih0 := tieredWordProg_poly_len_bound b0 ρ
      have ih1 := tieredWordProg_poly_len_bound b1 ρ
      simp only [evalTiered_cases, polyEnvTiered]
      set L := sumTierGt r ρ
      have hN : (polyEnvTiered bN).eval L ≤
          ((polyEnvTiered bN).max ((polyEnvTiered b0).max (polyEnvTiered b1))).eval L :=
        PolyBound.le_eval_max_left _ _ _
      have h0 : (polyEnvTiered b0).eval L ≤
          ((polyEnvTiered bN).max ((polyEnvTiered b0).max (polyEnvTiered b1))).eval L :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_max_right _ _ _)
      have h1 : (polyEnvTiered b1).eval L ≤
          ((polyEnvTiered bN).max ((polyEnvTiered b0).max (polyEnvTiered b1))).eval L :=
        Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_max_right _ _ _)
      cases evalTiered s ρ with
      | nil => dsimp only at *; omega
      | cons b _ => cases b <;> dsimp only at * <;> omega
  | Γ, r, .comp (Δ := Δ) h args, ρ => by
      simp only [evalTiered_comp, polyEnvTiered]
      set L := sumTierGt r ρ
      set M := maxTierEq r ρ
      let ρ' : TierEnv Δ := fun i => if r ≤ Δ[i] then evalTiered (args i) ρ else []
      have hcongr : evalTiered h (fun i => evalTiered (args i) ρ) = evalTiered h ρ' := by
        apply evalTiered_congr_ge h
        intro i hi
        simp only [ρ', hi, ↓reduceIte]
      rw [hcongr]
      have ihh := tieredWordProg_poly_len_bound h ρ'
      let gtPs : Fin Δ.length → PolyBound := fun i =>
        if r < Δ[i] then (polyEnvTiered (args i)).add PolyBound.id else PolyBound.const 0
      let eqPs : Fin Δ.length → PolyBound := fun i =>
        if Δ[i] = r then polyEnvTiered (args i) else PolyBound.const 0
      have hgtSum : sumTierGt r ρ' ≤
          ((List.finRange Δ.length).foldl (fun acc i => acc.add (gtPs i)) (PolyBound.const 0)).eval L := by
        rw [sumTierGt_eq_foldl]
        apply tiered_foldl_sum_le_polyFin _ _ gtPs L
        intro i _
        rcases Decidable.em (r < Δ[i]) with hlt | hnot
        · have hle : r ≤ Δ[i] := Nat.le_of_lt hlt
          simp only [hlt, ↓reduceIte, ρ', hle, gtPs]
          have iha := tieredWordProg_poly_len_bound (args i) ρ
          have hsub : sumTierGt Δ[i] ρ ≤ L := sumTierGt_mono hle ρ
          have hmle : maxTierEq Δ[i] ρ ≤ L := maxTierEq_le_sumTierGt_of_lt hlt ρ
          have hm1 := (polyEnvTiered (args i)).eval_mono hsub
          have had := PolyBound.le_eval_add (polyEnvTiered (args i)) PolyBound.id L
          simp only [PolyBound.eval_id] at had
          omega
        · simp only [hnot, ↓reduceIte, Nat.zero_le]
      have heqMax : maxTierEq r ρ' ≤
          ((List.finRange Δ.length).foldl (fun acc i => acc.max (eqPs i)) (PolyBound.const 0)).eval L + M := by
        rw [maxTierEq_eq_foldl]
        apply tiered_foldl_max_le_polyFin _ _ eqPs L M
        intro i _
        rcases Decidable.em (Δ[i] = r) with heq | hne
        · simp only [ρ', eqPs, heq, Nat.le_refl, ↓reduceIte]
          have iha := tieredWordProg_poly_len_bound (args i) ρ
          have hsum_eq : sumTierGt Δ[i] ρ = L := by simp only [heq, L]
          have hmax_eq : maxTierEq Δ[i] ρ = M := by simp only [heq, M]
          rw [hsum_eq, hmax_eq] at iha
          exact iha
        · simp only [hne, ↓reduceIte, Nat.zero_le]
      have hcomp := Nat.le_trans ((polyEnvTiered h).eval_mono hgtSum) (PolyBound.le_eval_comp _ _ L)
      have hadd := PolyBound.le_eval_add
        ((polyEnvTiered h).comp
          ((List.finRange Δ.length).foldl (fun acc i => acc.add (gtPs i)) (PolyBound.const 0)))
        ((List.finRange Δ.length).foldl (fun acc i => acc.max (eqPs i)) (PolyBound.const 0)) L
      dsimp only [gtPs, eqPs] at hcomp hadd heqMax hgtSum
      omega
  | Γ, r, .wordRec j _ hr drv base s0 s1, ρ => by
      simp only [evalTiered_wordRec, polyEnvTiered]
      set L := sumTierGt r ρ
      set M := maxTierEq r ρ
      let dB := (polyEnvTiered drv).add PolyBound.id
      let qS := (polyEnvTiered s0).max (polyEnvTiered s1)
      let stepP := qS.comp (dB.add PolyBound.id)
      have hdrv_len : (evalTiered drv ρ).length ≤ dB.eval L := by
        have ihd := tieredWordProg_poly_len_bound drv ρ
        have hrj : r < j + 1 := Nat.lt_succ_of_le hr
        have hs1 := (polyEnvTiered drv).eval_mono (sumTierGt_mono (Nat.le_of_lt hrj) ρ)
        have hm1 := maxTierEq_le_sumTierGt_of_lt hrj ρ
        have had := PolyBound.le_eval_add (polyEnvTiered drv) PolyBound.id L
        simp only [PolyBound.eval_id] at had
        exact Nat.le_trans ihd (Nat.le_trans (Nat.add_le_add hs1 (Nat.le_trans hm1 (Nat.le_succ L))) had)
      have hbase_len : (evalTiered base ρ).length ≤ (polyEnvTiered base).eval L + M :=
        tieredWordProg_poly_len_bound base ρ
      have hrj : r < j + 1 := Nat.lt_succ_of_le hr
      have hne : j + 1 ≠ r := by omega
      have harg_le : ∀ tl : Word, tl.length < (evalTiered drv ρ).length →
          tl.length + L ≤ (dB.add PolyBound.id).eval L := by
        intro tl htl
        have had := PolyBound.le_eval_add dB PolyBound.id L
        simp only [PolyBound.eval_id] at had
        have htl' : tl.length ≤ dB.eval L := Nat.le_trans (Nat.le_of_lt htl) hdrv_len
        exact Nat.le_trans (Nat.add_le_add htl' (Nat.le_succ L)) had
      have hs0_bd : ∀ tl prev : Word, tl.length < (evalTiered drv ρ).length →
          (evalTiered s0 (consTierEnv prev (consTierEnv tl ρ))).length ≤
            stepP.eval L + max prev.length M := by
        intro tl prev htl
        have ih0 := tieredWordProg_poly_len_bound s0 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
        rw [sumTierGt_cons_eq, sumTierGt_cons_gt hrj, maxTierEq_cons_eq, maxTierEq_cons_ne hne] at ih0
        have hm1 := qS.eval_mono (harg_le tl htl)
        have hq0 := PolyBound.le_eval_max_left (polyEnvTiered s0) (polyEnvTiered s1) (tl.length + L)
        have hc := PolyBound.le_eval_comp qS (dB.add PolyBound.id) L
        have h1 : (polyEnvTiered s0).eval (tl.length + sumTierGt r ρ) ≤ stepP.eval L :=
          Nat.le_trans hq0 (Nat.le_trans hm1 hc)
        exact Nat.le_trans ih0 (Nat.add_le_add_right h1 _)
      have hs1_bd : ∀ tl prev : Word, tl.length < (evalTiered drv ρ).length →
          (evalTiered s1 (consTierEnv prev (consTierEnv tl ρ))).length ≤
            stepP.eval L + max prev.length M := by
        intro tl prev htl
        have ih1 := tieredWordProg_poly_len_bound s1 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
        rw [sumTierGt_cons_eq, sumTierGt_cons_gt hrj, maxTierEq_cons_eq, maxTierEq_cons_ne hne] at ih1
        have hm1 := qS.eval_mono (harg_le tl htl)
        have hq1 := PolyBound.le_eval_max_right (polyEnvTiered s0) (polyEnvTiered s1) (tl.length + L)
        have hc := PolyBound.le_eval_comp qS (dB.add PolyBound.id) L
        have h1 : (polyEnvTiered s1).eval (tl.length + sumTierGt r ρ) ≤ stepP.eval L :=
          Nat.le_trans hq1 (Nat.le_trans hm1 hc)
        exact Nat.le_trans ih1 (Nat.add_le_add_right h1 _)
      have hrec := wordRec_len_aux (evalTiered base ρ)
        (fun tl prev => evalTiered s0 (consTierEnv prev (consTierEnv tl ρ)))
        (fun tl prev => evalTiered s1 (consTierEnv prev (consTierEnv tl ρ)))
        (stepP.eval L) ((polyEnvTiered base).eval L) M (evalTiered drv ρ).length
        hbase_len hs0_bd hs1_bd (evalTiered drv ρ) (Nat.le_refl _)
      have hmul : (evalTiered drv ρ).length * stepP.eval L ≤ (dB.mul stepP).eval L := by
        rw [PolyBound.eval_mul]
        exact Nat.mul_le_mul_right _ hdrv_len
      have hadd := PolyBound.le_eval_add (dB.mul stepP) (polyEnvTiered base) L
      have hfin : (evalTiered drv ρ).length * stepP.eval L + (polyEnvTiered base).eval L + M ≤
          ((dB.mul stepP).add (polyEnvTiered base)).eval L + M :=
        Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hmul _) hadd) M
      exact Nat.le_trans hrec hfin
  | _, r, .lift t e, ρ => by
      have ih := tieredWordProg_poly_len_bound e (fun i => ρ i.succ)
      simp only [evalTiered_lift, polyEnvTiered]
      have h1 := (polyEnvTiered e).eval_mono (sumTierGt_lift_le t r ρ)
      have h2 := maxTierEq_lift_le t r ρ
      omega

/-- Structural monotone polynomial step-count envelope `stepEnvTiered e : PolyBound`
bounding `evalTieredSteps e ρ` purely in terms of `sumTierAll ρ` (all input lengths). -/
def stepEnvTiered : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → PolyBound
  | _, _, .nil _ _ => PolyBound.const 1
  | _, _, .var _ _ _ => PolyBound.const 1
  | _, _, .cons0 e => (stepEnvTiered e).add (PolyBound.const 1)
  | _, _, .cons1 e => (stepEnvTiered e).add (PolyBound.const 1)
  | _, _, .tail e => (stepEnvTiered e).add (PolyBound.const 1)
  | _, _, .cases s bN b0 b1 =>
      ((stepEnvTiered s).add ((stepEnvTiered bN).max ((stepEnvTiered b0).max (stepEnvTiered b1)))).add
        (PolyBound.const 1)
  | _, _, .comp (Δ := Δ) h args =>
      let argLen : PolyBound :=
        (List.finRange Δ.length).foldl
          (fun acc i => acc.add ((polyEnvTiered (args i)).add PolyBound.id))
          (PolyBound.const 0)
      let argSteps : PolyBound :=
        (List.finRange Δ.length).foldl
          (fun acc i => acc.add (stepEnvTiered (args i)))
          (PolyBound.const 0)
      (argSteps.add ((stepEnvTiered h).comp argLen)).add (PolyBound.const 1)
  | _, _, .wordRec _ _ _ drv base s0 s1 =>
      let eAll := ((polyEnvTiered drv).add PolyBound.id).add
        ((polyEnvTiered drv).mul (((polyEnvTiered s0).max (polyEnvTiered s1)).comp
          ((polyEnvTiered drv).add (PolyBound.const 2))))
      let dB := (polyEnvTiered drv).add PolyBound.id
      let recArg := ((polyEnvTiered drv).add PolyBound.id).add
        ((polyEnvTiered (.wordRec 0 0 (Nat.le_refl 0) (.nil [] 1) (.nil [] 0)
          (.nil [0, 1] 0) (.nil [0, 1] 0))).add PolyBound.id)
      let _ := eAll
      let _ := recArg
      let outB := (polyEnvTiered (.wordRec 0 0 (Nat.le_refl 0) (.nil [] 1) (.nil [] 0)
        (.nil [0, 1] 0) (.nil [0, 1] 0)))
      let _ := outB
      let stepArg := ((polyEnvTiered s0).max (polyEnvTiered s1)).comp (dB.add PolyBound.id)
      let recOutB := ((dB.mul stepArg).add (polyEnvTiered base)).add PolyBound.id
      let totalRecArg := ((recOutB.add dB).add PolyBound.id)
      let stepCall := ((stepEnvTiered s0).max (stepEnvTiered s1)).comp totalRecArg
      (((stepEnvTiered drv).add (stepEnvTiered base)).add
        (dB.mul (stepCall.add (PolyBound.const 1)))).add (PolyBound.const 2)
  | _, _, .lift _ e => (stepEnvTiered e).add (PolyBound.const 1)

private theorem evalWordRecSteps_bound (base : Word) (step0 step1 : Word → Word → Word × Nat)
    (qLen B M D S : Nat)
    (hbase : base.length ≤ B + M)
    (hstep0_len : ∀ prev tl, tl.length < D → (step0 prev tl).1.length ≤ qLen + max prev.length M)
    (hstep1_len : ∀ prev tl, tl.length < D → (step1 prev tl).1.length ≤ qLen + max prev.length M)
    (hstep0_st : ∀ prev tl, tl.length < D → prev.length ≤ D * qLen + B + M → (step0 prev tl).2 ≤ S)
    (hstep1_st : ∀ prev tl, tl.length < D → prev.length ≤ D * qLen + B + M → (step1 prev tl).2 ≤ S) :
    ∀ w : Word, w.length ≤ D →
      (evalWordRecSteps base step0 step1 w).1.length ≤ w.length * qLen + B + M ∧
      (evalWordRecSteps base step0 step1 w).2 ≤ w.length * (S + 1) + 1 := by
  intro w hw
  induction w with
  | nil => exact ⟨by simpa [evalWordRecSteps] using hbase, by simp [evalWordRecSteps]⟩
  | cons b ws ih =>
      have hws_lt : ws.length < D := by simp only [List.length_cons] at hw; omega
      obtain ⟨ihL, ihS⟩ := ih (Nat.le_of_lt hws_lt)
      have hmax : max (evalWordRecSteps base step0 step1 ws).1.length M ≤ ws.length * qLen + B + M :=
        Nat.max_le.mpr ⟨ihL, Nat.le_add_left _ _⟩
      have hprev_le : (evalWordRecSteps base step0 step1 ws).1.length ≤ D * qLen + B + M :=
        Nat.le_trans ihL (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_right qLen (Nat.le_of_lt hws_lt)) B) M)
      cases b
      · have hsL := hstep0_len (evalWordRecSteps base step0 step1 ws).1 ws hws_lt
        have hsS := hstep0_st (evalWordRecSteps base step0 step1 ws).1 ws hws_lt hprev_le
        simp only [evalWordRecSteps, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · have hsL := hstep1_len (evalWordRecSteps base step0 step1 ws).1 ws hws_lt
        have hsS := hstep1_st (evalWordRecSteps base step0 step1 ws).1 ws hws_lt hprev_le
        simp only [evalWordRecSteps, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- **Arbitrary `k`-Tier Polynomial Output-Length & Evaluation-Step Bound (`tieredWordProg_poly_bound`):**
Every `TieredWordProg Γ r` evaluates in at most `(stepEnvTiered e).eval (sumTierAll ρ)` steps
and produces a word of length at most `(polyEnvTiered e).eval (sumTierGt r ρ) + maxTierEq r ρ`
(and hence `≤ ((polyEnvTiered e).add PolyBound.id).eval (sumTierAll ρ)`). -/
theorem tieredWordProg_poly_steps_bound :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (ρ : TierEnv Γ),
      evalTieredSteps e ρ ≤ (stepEnvTiered e).eval (sumTierAll ρ)
  | _, _, .nil _ _, _ => by simp [evalTieredSteps, evalTieredWithSteps, stepEnvTiered]
  | _, _, .var _ _ _, _ => by simp [evalTieredSteps, evalTieredWithSteps, stepEnvTiered]
  | _, _, .cons0 e, ρ => by
      have ih := tieredWordProg_poly_steps_bound e ρ
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered] at ih ⊢
      have hadd := PolyBound.le_eval_add (stepEnvTiered e) (PolyBound.const 1) (sumTierAll ρ)
      simp only [PolyBound.eval_const] at hadd
      omega
  | _, _, .cons1 e, ρ => by
      have ih := tieredWordProg_poly_steps_bound e ρ
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered] at ih ⊢
      have hadd := PolyBound.le_eval_add (stepEnvTiered e) (PolyBound.const 1) (sumTierAll ρ)
      simp only [PolyBound.eval_const] at hadd
      omega
  | _, _, .tail e, ρ => by
      have ih := tieredWordProg_poly_steps_bound e ρ
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered] at ih ⊢
      have hadd := PolyBound.le_eval_add (stepEnvTiered e) (PolyBound.const 1) (sumTierAll ρ)
      simp only [PolyBound.eval_const] at hadd
      omega
  | _, _, .cases s bN b0 b1, ρ => by
      have ihs := tieredWordProg_poly_steps_bound s ρ
      have ihN := tieredWordProg_poly_steps_bound bN ρ
      have ih0 := tieredWordProg_poly_steps_bound b0 ρ
      have ih1 := tieredWordProg_poly_steps_bound b1 ρ
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered] at ihs ihN ih0 ih1 ⊢
      set L := sumTierAll ρ
      set pB := (stepEnvTiered bN).max ((stepEnvTiered b0).max (stepEnvTiered b1))
      have hN : (stepEnvTiered bN).eval L ≤ pB.eval L := PolyBound.le_eval_max_left _ _ _
      have h0 : (stepEnvTiered b0).eval L ≤ pB.eval L :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (PolyBound.le_eval_max_right _ _ _)
      have h1 : (stepEnvTiered b1).eval L ≤ pB.eval L :=
        Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (PolyBound.le_eval_max_right _ _ _)
      have ha1 := PolyBound.le_eval_add (stepEnvTiered s) pB L
      have ha2 := PolyBound.le_eval_add ((stepEnvTiered s).add pB) (PolyBound.const 1) L
      simp only [PolyBound.eval_const] at ha2
      cases (evalTieredWithSteps s ρ).1 with
      | nil => dsimp only; omega
      | cons b _ => cases b <;> dsimp only <;> omega
  | _, _, .comp (Δ := Δ) h args, ρ => by
      have ihargs := fun i => tieredWordProg_poly_steps_bound (args i) ρ
      let ρ' : TierEnv Δ := fun i => (evalTieredWithSteps (args i) ρ).1
      have ihh := tieredWordProg_poly_steps_bound h ρ'
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered] at ihargs ihh ⊢
      set L := sumTierAll ρ
      set argLen := (List.finRange Δ.length).foldl
        (fun acc i => acc.add ((polyEnvTiered (args i)).add PolyBound.id)) (PolyBound.const 0)
      set argSteps := (List.finRange Δ.length).foldl
        (fun acc i => acc.add (stepEnvTiered (args i))) (PolyBound.const 0)
      have hsumLen : sumTierAll ρ' ≤ argLen.eval L := by
        unfold sumTierAll
        apply tiered_foldl_sum_le_polyFin _ _ (fun i => (polyEnvTiered (args i)).add PolyBound.id) L
        intro i _
        have hlen := tieredWordProg_poly_len_bound (args i) ρ
        have hm1 := (polyEnvTiered (args i)).eval_mono (sumTierGt_le_sumTierAll Δ[i] ρ)
        have hm2 := maxTierEq_le_sumTierAll Δ[i] ρ
        have had := PolyBound.le_eval_add (polyEnvTiered (args i)) PolyBound.id L
        simp only [PolyBound.eval_id] at had
        exact Nat.le_trans hlen (Nat.le_trans (Nat.add_le_add hm1 (Nat.le_trans hm2 (Nat.le_succ L))) had)
      have hsumSt : (List.finRange Δ.length).foldl (fun acc i => acc + (evalTieredWithSteps (args i) ρ).2) 0 ≤
          argSteps.eval L :=
        tiered_foldl_sum_le_polyFin _ _ (fun i => stepEnvTiered (args i)) L fun i _ => ihargs i
      have hcomp : (evalTieredWithSteps h ρ').2 ≤ ((stepEnvTiered h).comp argLen).eval L :=
        Nat.le_trans ihh (Nat.le_trans ((stepEnvTiered h).eval_mono hsumLen) (PolyBound.le_eval_comp _ _ L))
      have ha1 := PolyBound.le_eval_add argSteps ((stepEnvTiered h).comp argLen) L
      have ha2 := PolyBound.le_eval_add (argSteps.add ((stepEnvTiered h).comp argLen)) (PolyBound.const 1) L
      simp only [PolyBound.eval_const] at ha2
      exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add hsumSt hcomp))
        (Nat.le_trans (Nat.add_le_add ha1 (by decide : 1 ≤ 1 + 1)) ha2)
  | Γ, r, .wordRec j _ hr drv base s0 s1, ρ => by
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered]
      set L := sumTierAll ρ
      set Lg := sumTierGt r ρ
      set M := maxTierEq r ρ
      let dB := (polyEnvTiered drv).add PolyBound.id
      let qS := (polyEnvTiered s0).max (polyEnvTiered s1)
      let stepArg := qS.comp (dB.add PolyBound.id)
      let recOutB := ((dB.mul stepArg).add (polyEnvTiered base)).add PolyBound.id
      let totalRecArg := (recOutB.add dB).add PolyBound.id
      let stepCall := ((stepEnvTiered s0).max (stepEnvTiered s1)).comp totalRecArg
      have hLg : Lg ≤ L := sumTierGt_le_sumTierAll r ρ
      have hM : M ≤ L := maxTierEq_le_sumTierAll r ρ
      have hdrv_len : (evalTieredWithSteps drv ρ).1.length ≤ dB.eval L := by
        have h1 := tieredWordProg_poly_len_bound drv ρ
        have hm1 := (polyEnvTiered drv).eval_mono (sumTierGt_le_sumTierAll (j + 1) ρ)
        have hm2 := maxTierEq_le_sumTierAll (j + 1) ρ
        have had := PolyBound.le_eval_add (polyEnvTiered drv) PolyBound.id L
        simp only [PolyBound.eval_id] at had
        exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hm1 (Nat.le_trans hm2 (Nat.le_succ L))) had)
      have hbase_len : (evalTieredWithSteps base ρ).1.length ≤ (polyEnvTiered base).eval L + M := by
        have h1 := tieredWordProg_poly_len_bound base ρ
        have hm1 := (polyEnvTiered base).eval_mono hLg
        exact Nat.le_trans h1 (Nat.add_le_add_right hm1 M)
      have hrj : r < j + 1 := Nat.lt_succ_of_le hr
      have hne : j + 1 ≠ r := by omega
      have harg_le : ∀ tl : Word, tl.length < (evalTieredWithSteps drv ρ).1.length →
          tl.length + Lg ≤ (dB.add PolyBound.id).eval L := by
        intro tl htl
        have had := PolyBound.le_eval_add dB PolyBound.id L
        simp only [PolyBound.eval_id] at had
        have htl' : tl.length ≤ dB.eval L := Nat.le_trans (Nat.le_of_lt htl) hdrv_len
        exact Nat.le_trans (Nat.add_le_add htl' (Nat.le_trans hLg (Nat.le_succ L))) had
      have hs0_len : ∀ prev tl : Word, tl.length < (evalTieredWithSteps drv ρ).1.length →
          (evalTieredWithSteps s0 (consTierEnv prev (consTierEnv tl ρ))).1.length ≤
            stepArg.eval L + max prev.length M := by
        intro prev tl htl
        have ih0 := tieredWordProg_poly_len_bound s0
          (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
        rw [sumTierGt_cons_eq, sumTierGt_cons_gt hrj, maxTierEq_cons_eq, maxTierEq_cons_ne hne] at ih0
        have hm1 := qS.eval_mono (harg_le tl htl)
        have hq0 := PolyBound.le_eval_max_left (polyEnvTiered s0) (polyEnvTiered s1) (tl.length + Lg)
        have hc := PolyBound.le_eval_comp qS (dB.add PolyBound.id) L
        have h1 : (polyEnvTiered s0).eval (tl.length + sumTierGt r ρ) ≤ stepArg.eval L :=
          Nat.le_trans hq0 (Nat.le_trans hm1 hc)
        exact Nat.le_trans ih0 (Nat.add_le_add_right h1 _)
      have hs1_len : ∀ prev tl : Word, tl.length < (evalTieredWithSteps drv ρ).1.length →
          (evalTieredWithSteps s1 (consTierEnv prev (consTierEnv tl ρ))).1.length ≤
            stepArg.eval L + max prev.length M := by
        intro prev tl htl
        have ih1 := tieredWordProg_poly_len_bound s1
          (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
        rw [sumTierGt_cons_eq, sumTierGt_cons_gt hrj, maxTierEq_cons_eq, maxTierEq_cons_ne hne] at ih1
        have hm1 := qS.eval_mono (harg_le tl htl)
        have hq1 := PolyBound.le_eval_max_right (polyEnvTiered s0) (polyEnvTiered s1) (tl.length + Lg)
        have hc := PolyBound.le_eval_comp qS (dB.add PolyBound.id) L
        have h1 : (polyEnvTiered s1).eval (tl.length + sumTierGt r ρ) ≤ stepArg.eval L :=
          Nat.le_trans hq1 (Nat.le_trans hm1 hc)
        exact Nat.le_trans ih1 (Nat.add_le_add_right h1 _)
      have hprev_sum_le : ∀ prev tl : Word, tl.length < (evalTieredWithSteps drv ρ).1.length →
          prev.length ≤ (evalTieredWithSteps drv ρ).1.length * stepArg.eval L +
            (polyEnvTiered base).eval L + M →
          sumTierAll (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) ≤
            totalRecArg.eval L := by
        intro prev tl htl hprev
        rw [sumTierAll_cons, sumTierAll_cons]
        have hmul : (evalTieredWithSteps drv ρ).1.length * stepArg.eval L ≤ (dB.mul stepArg).eval L := by
          rw [PolyBound.eval_mul]
          exact Nat.mul_le_mul_right _ hdrv_len
        have ha_rec1 := PolyBound.le_eval_add (dB.mul stepArg) (polyEnvTiered base) L
        have ha_rec2 := PolyBound.le_eval_add ((dB.mul stepArg).add (polyEnvTiered base)) PolyBound.id L
        have ha_tot1 := PolyBound.le_eval_add recOutB dB L
        have ha_tot2 := PolyBound.le_eval_add (recOutB.add dB) PolyBound.id L
        simp only [PolyBound.eval_id] at ha_rec2 ha_tot2
        have hprev_rec : prev.length ≤ recOutB.eval L := by
          have h1 : prev.length ≤ ((dB.mul stepArg).add (polyEnvTiered base)).eval L + (L + 1) :=
            Nat.le_trans hprev
              (Nat.add_le_add (Nat.le_trans (Nat.add_le_add_right hmul _) ha_rec1) (Nat.le_trans hM (Nat.le_succ L)))
          exact Nat.le_trans h1 ha_rec2
        have htl_dB : tl.length ≤ dB.eval L := Nat.le_trans (Nat.le_of_lt htl) hdrv_len
        have hsum3 : prev.length + (tl.length + sumTierAll ρ) ≤ (recOutB.eval L + dB.eval L) + (L + 1) := by
          omega
        exact Nat.le_trans hsum3 (Nat.le_trans (Nat.add_le_add_right ha_tot1 (L + 1)) ha_tot2)
      have hs0_st : ∀ prev tl : Word, tl.length < (evalTieredWithSteps drv ρ).1.length →
          prev.length ≤ (evalTieredWithSteps drv ρ).1.length * stepArg.eval L +
            (polyEnvTiered base).eval L + M →
          (evalTieredWithSteps s0 (consTierEnv prev (consTierEnv tl ρ))).2 ≤ stepCall.eval L := by
        intro prev tl htl hprev
        have ih0 := tieredWordProg_poly_steps_bound s0
          (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
        have hm := (stepEnvTiered s0).eval_mono (hprev_sum_le prev tl htl hprev)
        have hmax := PolyBound.le_eval_max_left (stepEnvTiered s0) (stepEnvTiered s1) (totalRecArg.eval L)
        have hc := PolyBound.le_eval_comp ((stepEnvTiered s0).max (stepEnvTiered s1)) totalRecArg L
        exact Nat.le_trans ih0 (Nat.le_trans hm (Nat.le_trans hmax hc))
      have hs1_st : ∀ prev tl : Word, tl.length < (evalTieredWithSteps drv ρ).1.length →
          prev.length ≤ (evalTieredWithSteps drv ρ).1.length * stepArg.eval L +
            (polyEnvTiered base).eval L + M →
          (evalTieredWithSteps s1 (consTierEnv prev (consTierEnv tl ρ))).2 ≤ stepCall.eval L := by
        intro prev tl htl hprev
        have ih1 := tieredWordProg_poly_steps_bound s1
          (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
        have hm := (stepEnvTiered s1).eval_mono (hprev_sum_le prev tl htl hprev)
        have hmax := PolyBound.le_eval_max_right (stepEnvTiered s0) (stepEnvTiered s1) (totalRecArg.eval L)
        have hc := PolyBound.le_eval_comp ((stepEnvTiered s0).max (stepEnvTiered s1)) totalRecArg L
        exact Nat.le_trans ih1 (Nat.le_trans hm (Nat.le_trans hmax hc))
      have hrec := evalWordRecSteps_bound (evalTieredWithSteps base ρ).1
        (fun prev tl => evalTieredWithSteps s0 (consTierEnv prev (consTierEnv tl ρ)))
        (fun prev tl => evalTieredWithSteps s1 (consTierEnv prev (consTierEnv tl ρ)))
        (stepArg.eval L) ((polyEnvTiered base).eval L) M (evalTieredWithSteps drv ρ).1.length (stepCall.eval L)
        hbase_len hs0_len hs1_len hs0_st hs1_st (evalTieredWithSteps drv ρ).1 (Nat.le_refl _)
      have ihd := tieredWordProg_poly_steps_bound drv ρ
      have ihb := tieredWordProg_poly_steps_bound base ρ
      have hmul : (evalTieredWithSteps drv ρ).1.length * (stepCall.eval L + 1) ≤
          (dB.mul (stepCall.add (PolyBound.const 1))).eval L := by
        rw [PolyBound.eval_mul]
        have ha := PolyBound.le_eval_add stepCall (PolyBound.const 1) L
        simp only [PolyBound.eval_const] at ha
        exact Nat.mul_le_mul hdrv_len (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 1 + 1) _) ha)
      have ha1 := PolyBound.le_eval_add (stepEnvTiered drv) (stepEnvTiered base) L
      have ha2 := PolyBound.le_eval_add ((stepEnvTiered drv).add (stepEnvTiered base))
        (dB.mul (stepCall.add (PolyBound.const 1))) L
      have ha3 := PolyBound.le_eval_add (((stepEnvTiered drv).add (stepEnvTiered base)).add
        (dB.mul (stepCall.add (PolyBound.const 1)))) (PolyBound.const 2) L
      simp only [PolyBound.eval_const] at ha3
      have htot : (evalTieredWithSteps drv ρ).2 + (evalTieredWithSteps base ρ).2 +
          (evalWordRecSteps (evalTieredWithSteps base ρ).1
            (fun prev tl => evalTieredWithSteps s0 (consTierEnv prev (consTierEnv tl ρ)))
            (fun prev tl => evalTieredWithSteps s1 (consTierEnv prev (consTierEnv tl ρ)))
            (evalTieredWithSteps drv ρ).1).2 + 1 ≤
          ((stepEnvTiered drv).eval L + (stepEnvTiered base).eval L) +
            (evalTieredWithSteps drv ρ).1.length * (stepCall.eval L + 1) + 2 := by
        have hd : (evalTieredWithSteps drv ρ).2 ≤ (stepEnvTiered drv).eval L := ihd
        have hb : (evalTieredWithSteps base ρ).2 ≤ (stepEnvTiered base).eval L := ihb
        have hr2 := hrec.2
        omega
      exact Nat.le_trans htot
        (Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add ha1 hmul) ha2) (by decide : 2 ≤ 2 + 1)) ha3)
  | _, _, .lift t e, ρ => by
      have ih := tieredWordProg_poly_steps_bound e (fun i => ρ i.succ)
      simp only [evalTieredSteps, evalTieredWithSteps, stepEnvTiered] at ih ⊢
      have hm := (stepEnvTiered e).eval_mono (sumTierAll_tail_le t ρ)
      have ha := PolyBound.le_eval_add (stepEnvTiered e) (PolyBound.const 1) (sumTierAll ρ)
      simp only [PolyBound.eval_const] at ha
      exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans ih hm))
        (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 1 + 1) _) ha)

/-- **Explicit Tiered Polynomial Output-Length & Evaluation-Step Theorem (`tieredWordProg_poly_bound`):**
Every `TieredWordProg Γ r` has explicit polynomial constants `(c, d)` such that for every input
environment `ρ : TierEnv Γ`:
`(evalTiered e ρ).length ≤ c * (sumTierAll ρ + 1) ^ d` and
`evalTieredSteps e ρ ≤ c * (sumTierAll ρ + 1) ^ d`. -/
theorem tieredWordProg_poly_bound {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ ρ : TierEnv Γ,
      (evalTiered e ρ).length ≤ c * (sumTierAll ρ + 1) ^ d ∧
      evalTieredSteps e ρ ≤ c * (sumTierAll ρ + 1) ^ d := by
  let B := ((polyEnvTiered e).add PolyBound.id).add (stepEnvTiered e)
  refine ⟨B.coeff, B.deg, B.coeff_pos, fun ρ => ?_⟩
  have hL := tieredWordProg_poly_len_bound e ρ
  have hS := tieredWordProg_poly_steps_bound e ρ
  have hm1 := (polyEnvTiered e).eval_mono (sumTierGt_le_sumTierAll r ρ)
  have hm2 := maxTierEq_le_sumTierAll r ρ
  have ha1 := PolyBound.le_eval_add (polyEnvTiered e) PolyBound.id (sumTierAll ρ)
  have ha2 := PolyBound.le_eval_add ((polyEnvTiered e).add PolyBound.id) (stepEnvTiered e) (sumTierAll ρ)
  simp only [PolyBound.eval_id] at ha1
  have hL' : (evalTiered e ρ).length ≤ B.eval (sumTierAll ρ) :=
    Nat.le_trans hL
      (Nat.le_trans (Nat.add_le_add hm1 (Nat.le_trans hm2 (Nat.le_succ (sumTierAll ρ))))
        (Nat.le_trans ha1 (Nat.le_trans (Nat.le_add_right _ _) ha2)))
  have hS' : evalTieredSteps e ρ ≤ B.eval (sumTierAll ρ) :=
    Nat.le_trans hS (Nat.le_trans (Nat.le_add_left _ _) ha2)
  exact ⟨hL', hS'⟩

/-- Canonical squaring / degree-doubling step in `TieredWordProg [j + 1] j`:
built by nested word recurrence `appendWordTiered` inside `squareLenTiered`, each tier increment
doubles the achievable polynomial degree (`2^k` for `k` tiers). -/
def appendWordTiered {j r : Nat} (hr : r ≤ j) : TieredWordProg [j + 1, r] r :=
  .wordRec j r hr (.var ⟨0, by simp⟩ (j + 1) (Nat.le_refl _))
    (.var ⟨1, by simp⟩ r (Nat.le_refl _))
    (.cons0 (.var ⟨0, by simp⟩ r (Nat.le_refl _)))
    (.cons1 (.var ⟨0, by simp⟩ r (Nat.le_refl _)))

/-- `appendWordTiered` appends `w` onto `acc`: `evalTiered (appendWordTiered hr) [w, acc] = w ++ acc`. -/
@[simp] theorem evalTiered_appendWordTiered {j r : Nat} (hr : r ≤ j) (w acc : Word) :
    evalTiered (appendWordTiered hr) (Fin.cases w (fun _ => acc)) = w ++ acc := by
  have haux : ∀ u : Word,
      evalWordRec acc (fun _ prev => false :: prev) (fun _ prev => true :: prev) u = u ++ acc := by
    intro u
    induction u with
    | nil => rfl
    | cons b us ih => cases b <;> simp only [evalWordRec, ih, List.cons_append]
  have hev : evalTiered (appendWordTiered hr) (Fin.cases w (fun _ => acc)) =
      evalWordRec acc (fun _ prev => false :: prev) (fun _ prev => true :: prev) w := by
    dsimp only [appendWordTiered]
    rw [evalTiered_wordRec]
    rfl
  exact hev.trans (haux w)

private theorem maxTier_appendWordTiered {j r : Nat} (hr : r ≤ j) :
    (appendWordTiered hr).maxTier ≤ j + 1 := by
  simp only [appendWordTiered, TieredWordProg.maxTier, List.foldl_cons, List.foldl_nil]
  omega

private def squareLenArgs (j r : Nat) :
    (i : Fin [j + 1, r].length) → TieredWordProg (r :: (j + 1) :: [j + 1]) [j + 1, r][i]
  | ⟨0, _⟩ => .var ⟨2, by simp⟩ (j + 1) (Nat.le_refl _)
  | ⟨1, _⟩ => .var ⟨0, by simp⟩ r (Nat.le_refl _)

private def squareLenStep {j r : Nat} (hr : r ≤ j) : TieredWordProg (r :: (j + 1) :: [j + 1]) r :=
  .comp (appendWordTiered hr) (squareLenArgs j r)

/-- Unary word squarer from tier `j + 1` to tier `r ≤ j`: maps `w` to `w ++ w ++ ... ++ w`
(`|w|` copies of `w`), yielding exact output length `|w| ^ 2`. -/
def squareLenTiered {j r : Nat} (hr : r ≤ j) : TieredWordProg [j + 1] r :=
  .wordRec j r hr (.var ⟨0, by simp⟩ (j + 1) (Nat.le_refl _)) (.nil [j + 1] r)
    (squareLenStep hr) (squareLenStep hr)

private theorem maxTier_squareLenTiered {j r : Nat} (hr : r ≤ j) :
    (squareLenTiered hr).maxTier ≤ j + 1 := by
  have hstep : (squareLenStep hr).maxTier ≤ j + 1 := by
    dsimp only [squareLenStep, TieredWordProg.maxTier]
    have hf : (List.finRange [j + 1, r].length).foldl
        (fun acc i => max acc (squareLenArgs j r i).maxTier) 0 ≤ j + 1 := by
      apply tiered_foldl_max_le_const _ _ _ 0 (Nat.zero_le _)
      intro ⟨iv, hiv⟩ _
      rcases iv with _ | _ | _
      · simp [squareLenArgs, TieredWordProg.maxTier]; omega
      · simp [squareLenArgs, TieredWordProg.maxTier]; omega
      · simp at hiv
    exact Nat.max_le.mpr ⟨maxTier_appendWordTiered hr, hf⟩
  simp only [squareLenTiered, TieredWordProg.maxTier, List.foldl_cons, List.foldl_nil]
  omega

/-- Exact length of `squareLenTiered`: `|squareLenTiered w| = |w| * |w| = |w| ^ 2`. -/
@[simp] theorem len_evalTiered_squareLenTiered {j r : Nat} (hr : r ≤ j) (w : Word) :
    (evalTiered (squareLenTiered hr) (fun _ => w)).length = w.length * w.length := by
  have haux : ∀ u : Word,
      (evalWordRec ([] : Word)
        (fun _ prev => w ++ prev) (fun _ prev => w ++ prev) u).length =
        u.length * w.length := by
    intro u
    induction u with
    | nil => simp [evalWordRec]
    | cons b us ih =>
        cases b <;> simp only [evalWordRec, List.length_append, List.length_cons, ih,
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hstep : ∀ (tl prev : Word),
      evalTiered (squareLenStep hr)
        (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl (fun _ => w))) =
        w ++ prev := by
    intro tl prev
    dsimp only [squareLenStep]
    rw [evalTiered_comp]
    have hargs : (fun i => evalTiered (squareLenArgs j r i)
        (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl (fun _ => w)))) =
        Fin.cases w (fun _ => prev) := by
      funext ⟨iv, hiv⟩
      cases iv with
      | zero => rfl
      | succ iv' =>
          simp only [List.length_cons, List.length_nil] at hiv
          have h0 : iv' = 0 := by omega
          subst h0; rfl
    rw [hargs, evalTiered_appendWordTiered]
  have hev : evalTiered (squareLenTiered hr) (fun _ => w) =
      evalWordRec [] (fun _ prev => w ++ prev) (fun _ prev => w ++ prev) w := by
    dsimp only [squareLenTiered]
    rw [evalTiered_wordRec]
    simp only [evalTiered_var, evalTiered_nil]
    congr 1 <;> funext tl prev <;> exact hstep tl prev
  rw [hev]
  exact haux w

private def iterQuadArg (k : Nat) : (i : Fin [k].length) → TieredWordProg [k + 1] [k][i]
  | ⟨0, _⟩ => squareLenTiered (j := k) (r := k) (Nat.le_refl _)

/-- `k`-tier degree-`2^k` cascade (`iterQuadTier k : TieredWordProg [k] 0`):
at `k = 0`, identity `W_0 → W_0`; at `k + 1`, composes `iterQuadTier k : W_k → W_0` with
`squareLenTiered : W_{k+1} → W_k`, realizing exact output length `|w| ^ (2 ^ k)` using
only tiers `0, ..., k`. -/
def iterQuadTier : (k : Nat) → TieredWordProg [k] 0
  | 0 => .var ⟨0, by simp⟩ 0 (Nat.le_refl _)
  | k + 1 => .comp (iterQuadTier k) (iterQuadArg k)

/-- `iterQuadTier k` uses maximum tier `k` and produces output length `|w| ^ (2 ^ k)`. -/
theorem iterQuadTier_spec (k : Nat) (w : Word) :
    (iterQuadTier k).maxTier ≤ k ∧
    (evalTiered (iterQuadTier k) (fun _ => w)).length = w.length ^ (2 ^ k) := by
  induction k generalizing w with
  | zero =>
      refine ⟨by decide, ?_⟩
      simp [iterQuadTier]
  | succ k ih =>
      obtain ⟨hmt, hlen⟩ := ih (evalTiered (squareLenTiered (j := k) (r := k) (Nat.le_refl _)) (fun _ => w))
      refine ⟨?_, ?_⟩
      · have hsq := maxTier_squareLenTiered (j := k) (r := k) (Nat.le_refl _)
        dsimp only [iterQuadTier, TieredWordProg.maxTier]
        have hf : (List.finRange [k].length).foldl
            (fun acc i => max acc (iterQuadArg k i).maxTier) 0 ≤ k + 1 := by
          apply tiered_foldl_max_le_const _ _ _ 0 (Nat.zero_le _)
          intro ⟨iv, hiv⟩ _
          simp only [List.length_singleton] at hiv
          have h0 : iv = 0 := by omega
          subst h0
          exact hsq
        exact Nat.max_le.mpr ⟨Nat.le_trans hmt (Nat.le_succ k), hf⟩
      · dsimp only [iterQuadTier]
        rw [evalTiered_comp]
        have hcongr : evalTiered (iterQuadTier k) (fun i => evalTiered (iterQuadArg k i) (fun _ => w)) =
            evalTiered (iterQuadTier k)
              (fun _ => evalTiered (squareLenTiered (j := k) (r := k) (Nat.le_refl _)) (fun _ => w)) :=
          evalTiered_congr_ge (iterQuadTier k) fun ⟨iv, hiv⟩ _ => by
            simp only [List.length_singleton] at hiv
            have h0 : iv = 0 := by omega
            subst h0; rfl
        rw [hcongr, hlen, len_evalTiered_squareLenTiered, ← Nat.pow_two, ← Nat.pow_mul,
          Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]

/-! ## Section 3: Exact Bidirectional Equivalence (`TieredWordRec(k) = BC = FP`, `∀ k ≥ 1`) -/

section SoundnessToFP

private theorem core_reverse_tiered : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hhd : CorePolyTimeFn (fun p => match fstWord (fstWord (sndWord p)) with | [] => [] | b :: _ => [b]) :=
    core_comp core_headBit hrem
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite hhd (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

private def wordRecFoldStep (step0 step1 : Word → Word → Word → Word)
    (_b : Bool) (acc x : Word) : Word :=
  let rem := fstWord acc
  let tl := fstWord (sndWord acc)
  let prev := sndWord (sndWord acc)
  if rem.isEmpty then acc
  else
    let bit := rem.headD false
    pairWord rem.tail (pairWord (bit :: tl) (if bit then step1 tl prev x else step0 tl prev x))

private theorem wordRecFoldStep_eval (step0 step1 : Word → Word → Word → Word)
    (base x : Word) (w : Word) :
    ∀ (xs rem tl prev : Word),
      xs.length = rem.length →
      prev = evalWordRec base (fun t p => step0 t p x) (fun t p => step1 t p x) tl →
      rem.reverse ++ tl = w →
      xs.foldl (fun a b => wordRecFoldStep step0 step1 b a x) (pairWord rem (pairWord tl prev)) =
        pairWord [] (pairWord w (evalWordRec base (fun t p => step0 t p x) (fun t p => step1 t p x) w)) := by
  intro xs
  induction xs with
  | nil =>
      intro rem tl prev hlen hprev htot
      cases rem with
      | nil =>
          simp only [List.reverse_nil, List.nil_append] at htot
          subst htot hprev
          rfl
      | cons _ _ => simp at hlen
  | cons _ xs ih =>
      intro rem tl prev hlen hprev htot
      cases rem with
      | nil => simp at hlen
      | cons rbit rtail =>
          simp only [List.foldl_cons, wordRecFoldStep, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true]
          have hprev' : (if rbit then step1 tl prev x else step0 tl prev x) =
              evalWordRec base (fun t p => step0 t p x) (fun t p => step1 t p x) (rbit :: tl) := by
            cases rbit <;> simp only [evalWordRec, hprev] <;> rfl
          have htot' : rtail.reverse ++ (rbit :: tl) = w := by
            simpa [List.reverse_cons, List.append_assoc] using htot
          exact ih rtail (rbit :: tl) _ (by simp at hlen; exact hlen) hprev' htot'

private theorem core_args_poly_sum {Γ : List Nat} (args : Fin Γ.length → Word → Word)
    (hargs : ∀ i, CorePolyTimeFn (args i)) :
    ∃ C D : Nat, 1 ≤ C ∧ ∀ (i : Fin Γ.length) (x : Word),
      (args i x).length ≤ C * (x.length + 1) ^ D := by
  classical
  have hfn : ∀ i : Fin Γ.length, ∃ c d : Nat, 1 ≤ c ∧
      ∀ x : Word, (args i x).length ≤ c * (x.length + 1) ^ d := by
    intro i
    rcases hargs i with ⟨w⟩
    exact ⟨w.coeff + 1, w.deg, Nat.succ_pos _, fun x =>
      Nat.le_trans (w.len_le x) (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  let cOf (i : Fin Γ.length) : Nat := Classical.choose (hfn i)
  let dOf (i : Fin Γ.length) : Nat := Classical.choose (Classical.choose_spec (hfn i))
  let C := (List.finRange Γ.length).foldl (fun acc i => acc + cOf i) 1
  let D := (List.finRange Γ.length).foldl (fun acc i => max acc (dOf i)) 0
  refine ⟨C, D, tiered_foldl_sum_ge_init _ _ 1, fun i x => ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (hfn i))
  have hc_le : cOf i ≤ C := by
    have hm := tiered_foldl_sum_mem (List.finRange Γ.length) cOf 1 (List.mem_finRange i)
    exact hm
  have hd_le : dOf i ≤ D := tiered_foldl_max_mem (List.finRange Γ.length) dOf 0 (List.mem_finRange i)
  have hx := hspec.2 x
  have hpow : (x.length + 1) ^ dOf i ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hd_le
  exact Nat.le_trans hx (Nat.mul_le_mul hc_le hpow)

/-- **Uniform `TieredWordProg → CorePolyTimeFn` Soundness Theorem (`tieredWordProg_to_corePolyTimeFn`):**
Every `e : TieredWordProg Γ r` evaluates in `CorePolyTimeFn` under any tuple of `CorePolyTimeFn`
input functions. -/
theorem tieredWordProg_to_corePolyTimeFn :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (args : Fin Γ.length → Word → Word),
      (∀ i, CorePolyTimeFn (args i)) → CorePolyTimeFn (fun x => evalTiered e (fun i => args i x))
  | _, _, .nil _ _, _, _ => core_const []
  | _, _, .var i _ _, args, hargs => hargs i
  | _, _, .cons0 e, args, hargs => core_consBit_of (tieredWordProg_to_corePolyTimeFn e args hargs) false
  | _, _, .cons1 e, args, hargs => core_consBit_of (tieredWordProg_to_corePolyTimeFn e args hargs) true
  | _, _, .tail e, args, hargs => core_tailW_of (tieredWordProg_to_corePolyTimeFn e args hargs)
  | _, _, .cases s bN b0 b1, args, hargs => by
      have hs := tieredWordProg_to_corePolyTimeFn s args hargs
      have hN := tieredWordProg_to_corePolyTimeFn bN args hargs
      have h0 := tieredWordProg_to_corePolyTimeFn b0 args hargs
      have h1 := tieredWordProg_to_corePolyTimeFn b1 args hargs
      have hhd : CorePolyTimeFn (fun x => match evalTiered s (fun i => args i x) with | [] => [] | b :: _ => [b]) :=
        core_comp core_headBit hs
      refine (core_ite (core_isNil_of hs) hN (core_ite hhd h1 h0)).of_eq fun x => ?_
      simp only [evalTiered_cases]
      cases evalTiered s (fun i => args i x) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  | _, _, .comp h₀ cargs, args, hargs =>
      tieredWordProg_to_corePolyTimeFn h₀ (fun j x => evalTiered (cargs j) (fun i => args i x))
        (fun j => tieredWordProg_to_corePolyTimeFn (cargs j) args hargs)
  | _, _, .lift t e, args, hargs =>
      tieredWordProg_to_corePolyTimeFn e (fun i => args i.succ) (fun i => hargs i.succ)
  | Γ, r, .wordRec j _ hr drv base s0 s1, args, hargs => by
      have hdrv := tieredWordProg_to_corePolyTimeFn drv args hargs
      have hbase := tieredWordProg_to_corePolyTimeFn base args hargs
      let step0Fn : Word → Word → Word → Word := fun tl prev x =>
        evalTiered s0 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl (fun i => args i x)))
      let step1Fn : Word → Word → Word → Word := fun tl prev x =>
        evalTiered s1 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl (fun i => args i x)))
      have hs0_core : CorePolyTimeFn (fun p =>
          step0Fn (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) := by
        let sArgs : Fin (r :: (j + 1) :: Γ).length → Word → Word :=
          Fin.cases (fun p => sndWord (fstWord p))
            (Fin.cases (fun p => fstWord (fstWord p))
              (fun i p => args i (sndWord p)))
        refine (tieredWordProg_to_corePolyTimeFn s0 sArgs fun idx => ?_).of_eq fun p => ?_
        · cases idx using Fin.cases with
          | zero => exact (core_snd_of core_fst).of_eq fun _ => rfl
          | succ idx' =>
              cases idx' using Fin.cases with
              | zero => exact (core_fst_of core_fst).of_eq fun _ => rfl
              | succ i => exact (core_comp (hargs i) core_snd).of_eq fun _ => rfl
        · dsimp only [step0Fn]
          congr 1
          funext idx
          cases idx using Fin.cases with
          | zero => rfl
          | succ idx' =>
              cases idx' using Fin.cases <;> rfl
      have hs1_core : CorePolyTimeFn (fun p =>
          step1Fn (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) := by
        let sArgs : Fin (r :: (j + 1) :: Γ).length → Word → Word :=
          Fin.cases (fun p => sndWord (fstWord p))
            (Fin.cases (fun p => fstWord (fstWord p))
              (fun i p => args i (sndWord p)))
        refine (tieredWordProg_to_corePolyTimeFn s1 sArgs fun idx => ?_).of_eq fun p => ?_
        · cases idx using Fin.cases with
          | zero => exact (core_snd_of core_fst).of_eq fun _ => rfl
          | succ idx' =>
              cases idx' using Fin.cases with
              | zero => exact (core_fst_of core_fst).of_eq fun _ => rfl
              | succ i => exact (core_comp (hargs i) core_snd).of_eq fun _ => rfl
        · dsimp only [step1Fn]
          congr 1
          funext idx
          cases idx using Fin.cases with
          | zero => rfl
          | succ idx' =>
              cases idx' using Fin.cases <;> rfl
      have hfoldStep : CorePolyTimeFn (fun p =>
          wordRecFoldStep step0Fn step1Fn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
        have hacc := core_fst_of core_snd
        have hx := core_snd_of core_snd
        have hrem := core_fst_of hacc
        have htl := core_fst_of (core_snd_of hacc)
        have hprev := core_snd_of (core_snd_of hacc)
        have hbit : CorePolyTimeFn (fun p => match fstWord (fstWord (sndWord p)) with | [] => [] | b :: _ => [b]) :=
          core_comp core_headBit hrem
        have hpack := core_pair (core_pair htl hprev) hx
        have hs0' := core_comp hs0_core hpack
        have hs1' := core_comp hs1_core hpack
        have hconsTl := core_ite hbit (core_consBit_of htl true) (core_consBit_of htl false)
        have hnextPrev := core_ite hbit hs1' hs0'
        refine (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_tailW_of hrem) (core_pair hconsTl hnextPrev))).of_eq fun p => ?_
        dsimp only [wordRecFoldStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        generalize hrem_eq : fstWord (fstWord (sndWord p)) = rem0
        cases rem0 with
        | nil => simp
        | cons b _ =>
            cases b <;> simp
      obtain ⟨Ca, Da, hCa, harg_len⟩ := core_args_poly_sum args hargs
      let B_e := (polyEnvTiered (.wordRec j r hr drv base s0 s1)).add PolyBound.id
      let C_arg := Γ.length * Ca + 1
      let P_in := B_e.comp ⟨C_arg, Da, Nat.succ_pos _⟩
      let cB := 6 * P_in.coeff + 10
      let kB := P_in.deg
      let xsFn : Word → Word := fun x => evalTiered drv (fun i => args i x)
      let initFn : Word → Word := fun x =>
        pairWord (evalTiered drv (fun i => args i x)).reverse
          (pairWord [] (evalTiered base (fun i => args i x)))
      have hxs : CorePolyTimeFn xsFn := hdrv
      have hinit : CorePolyTimeFn initFn :=
        core_pair (core_comp core_reverse_tiered hdrv) (core_pair (core_const []) hbase)
      let P : Word → Word → Prop := fun x acc =>
        ∃ rem tl prev : Word,
          rem.length + tl.length ≤ (evalTiered drv (fun i => args i x)).length ∧
          acc = pairWord rem (pairWord tl prev) ∧
          prev = evalWordRec (evalTiered base (fun i => args i x))
            (fun t p => step0Fn t p x) (fun t p => step1Fn t p x) tl
      have hsum_le : ∀ x : Word, sumTierAll (fun i => args i x) ≤ C_arg * (x.length + 1) ^ Da := by
        intro x
        unfold sumTierAll
        change (List.finRange Γ.length).foldl (fun acc i => acc + (args i x).length) 0 ≤ C_arg * (x.length + 1) ^ Da
        have h1 : (List.finRange Γ.length).foldl (fun acc i => acc + (args i x).length) 0 ≤
            (List.finRange Γ.length).foldl (fun acc _ => acc + Ca * (x.length + 1) ^ Da) 0 :=
          tiered_foldl_sum_le_foldl _ _ _ (fun i _ => harg_len i x) 0 0 (Nat.le_refl _)
        have hconst : ∀ (xs : List (Fin Γ.length)) (init : Nat),
            xs.foldl (fun acc _ => acc + Ca * (x.length + 1) ^ Da) init =
            init + xs.length * (Ca * (x.length + 1) ^ Da) := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons _ xs ih =>
              intro init
              simp only [List.foldl_cons, List.length_cons, ih]
              rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hconst, List.length_finRange, Nat.zero_add] at h1
        have hpos : 1 ≤ (x.length + 1) ^ Da := Nat.pow_pos (Nat.succ_pos _)
        have hfin : Γ.length * (Ca * (x.length + 1) ^ Da) + (x.length + 1) ^ Da =
            C_arg * (x.length + 1) ^ Da := by
          dsimp only [C_arg]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      have hrec_len_bd : ∀ (x : Word) (w : Word),
          w.length ≤ (evalTiered drv (fun i => args i x)).length →
          (evalWordRec (evalTiered base (fun i => args i x))
            (fun tl prev => step0Fn tl prev x) (fun tl prev => step1Fn tl prev x) w).length ≤
            P_in.eval x.length := by
        intro x w hw
        set ρ : TierEnv Γ := fun i => args i x
        set L := sumTierGt r ρ
        set M := maxTierEq r ρ
        let dB := (polyEnvTiered drv).add PolyBound.id
        let qS := (polyEnvTiered s0).max (polyEnvTiered s1)
        let stepP := qS.comp (dB.add PolyBound.id)
        have hdrv_len : (evalTiered drv ρ).length ≤ dB.eval L := by
          have ihd := tieredWordProg_poly_len_bound drv ρ
          have hrj : r < j + 1 := Nat.lt_succ_of_le hr
          have hs1 := (polyEnvTiered drv).eval_mono (sumTierGt_mono (Nat.le_of_lt hrj) ρ)
          have hm1 := maxTierEq_le_sumTierGt_of_lt hrj ρ
          have had := PolyBound.le_eval_add (polyEnvTiered drv) PolyBound.id L
          simp only [PolyBound.eval_id] at had
          exact Nat.le_trans ihd (Nat.le_trans (Nat.add_le_add hs1 (Nat.le_trans hm1 (Nat.le_succ L))) had)
        have hbase_len : (evalTiered base ρ).length ≤ (polyEnvTiered base).eval L + M :=
          tieredWordProg_poly_len_bound base ρ
        have hrj : r < j + 1 := Nat.lt_succ_of_le hr
        have hne : j + 1 ≠ r := by omega
        have harg_le : ∀ tl : Word, tl.length < (evalTiered drv ρ).length →
            tl.length + L ≤ (dB.add PolyBound.id).eval L := by
          intro tl htl
          have had := PolyBound.le_eval_add dB PolyBound.id L
          simp only [PolyBound.eval_id] at had
          have htl' : tl.length ≤ dB.eval L := Nat.le_trans (Nat.le_of_lt htl) hdrv_len
          exact Nat.le_trans (Nat.add_le_add htl' (Nat.le_succ L)) had
        have hs0_bd : ∀ tl prev : Word, tl.length < (evalTiered drv ρ).length →
            (step0Fn tl prev x).length ≤ stepP.eval L + max prev.length M := by
          intro tl prev htl
          have ih0 := tieredWordProg_poly_len_bound s0 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
          rw [sumTierGt_cons_eq, sumTierGt_cons_gt hrj, maxTierEq_cons_eq, maxTierEq_cons_ne hne] at ih0
          have hm1 := qS.eval_mono (harg_le tl htl)
          have hq0 := PolyBound.le_eval_max_left (polyEnvTiered s0) (polyEnvTiered s1) (tl.length + L)
          have hc := PolyBound.le_eval_comp qS (dB.add PolyBound.id) L
          have h1 : (polyEnvTiered s0).eval (tl.length + sumTierGt r ρ) ≤ stepP.eval L :=
            Nat.le_trans hq0 (Nat.le_trans hm1 hc)
          exact Nat.le_trans ih0 (Nat.add_le_add_right h1 _)
        have hs1_bd : ∀ tl prev : Word, tl.length < (evalTiered drv ρ).length →
            (step1Fn tl prev x).length ≤ stepP.eval L + max prev.length M := by
          intro tl prev htl
          have ih1 := tieredWordProg_poly_len_bound s1 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
          rw [sumTierGt_cons_eq, sumTierGt_cons_gt hrj, maxTierEq_cons_eq, maxTierEq_cons_ne hne] at ih1
          have hm1 := qS.eval_mono (harg_le tl htl)
          have hq1 := PolyBound.le_eval_max_right (polyEnvTiered s0) (polyEnvTiered s1) (tl.length + L)
          have hc := PolyBound.le_eval_comp qS (dB.add PolyBound.id) L
          have h1 : (polyEnvTiered s1).eval (tl.length + sumTierGt r ρ) ≤ stepP.eval L :=
            Nat.le_trans hq1 (Nat.le_trans hm1 hc)
          exact Nat.le_trans ih1 (Nat.add_le_add_right h1 _)
        have hwl := wordRec_len_aux (evalTiered base ρ) (fun tl prev => step0Fn tl prev x)
          (fun tl prev => step1Fn tl prev x) (stepP.eval L) ((polyEnvTiered base).eval L) M
          (evalTiered drv ρ).length hbase_len hs0_bd hs1_bd w hw
        have hmul : w.length * stepP.eval L ≤ (dB.mul stepP).eval L := by
          rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right _ (Nat.le_trans hw hdrv_len)
        have hadd := PolyBound.le_eval_add (dB.mul stepP) (polyEnvTiered base) L
        have hbe : (evalWordRec (evalTiered base ρ) (fun tl prev => step0Fn tl prev x)
            (fun tl prev => step1Fn tl prev x) w).length ≤
            B_e.eval (sumTierAll ρ) := by
          have hpe : (dB.mul stepP).add (polyEnvTiered base) =
              polyEnvTiered (.wordRec j r hr drv base s0 s1) := rfl
          have hmL := (polyEnvTiered (.wordRec j r hr drv base s0 s1)).eval_mono (sumTierGt_le_sumTierAll r ρ)
          have hmM := maxTierEq_le_sumTierAll r ρ
          have haB := PolyBound.le_eval_add (polyEnvTiered (.wordRec j r hr drv base s0 s1))
            PolyBound.id (sumTierAll ρ)
          simp only [PolyBound.eval_id] at haB
          rw [hpe] at hadd
          have h1 : (evalWordRec (evalTiered base ρ) (fun tl prev => step0Fn tl prev x)
              (fun tl prev => step1Fn tl prev x) w).length ≤
              (polyEnvTiered (.wordRec j r hr drv base s0 s1)).eval L + M :=
            Nat.le_trans hwl (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hmul _) hadd) M)
          exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hmL (Nat.le_trans hmM (Nat.le_succ _))) haB)
        have hbm := B_e.eval_mono (hsum_le x)
        have hbc := PolyBound.le_eval_comp B_e ⟨C_arg, Da, Nat.succ_pos _⟩ x.length
        exact Nat.le_trans hbe (Nat.le_trans hbm hbc)
      have hdrv_len_in : ∀ x : Word, (evalTiered drv (fun i => args i x)).length ≤ P_in.eval x.length := by
        intro x
        set ρ : TierEnv Γ := fun i => args i x
        have h1 := tieredWordProg_poly_len_bound drv ρ
        have hrj : r < j + 1 := Nat.lt_succ_of_le hr
        have hs1 := (polyEnvTiered drv).eval_mono (sumTierGt_mono (Nat.le_of_lt hrj) ρ)
        have hm1 := maxTierEq_le_sumTierGt_of_lt hrj ρ
        have had := PolyBound.le_eval_add (polyEnvTiered drv) PolyBound.id (sumTierGt r ρ)
        simp only [PolyBound.eval_id] at had
        have hdrv_gt : (evalTiered drv ρ).length ≤ ((polyEnvTiered drv).add PolyBound.id).eval (sumTierGt r ρ) :=
          Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hs1 (Nat.le_trans hm1 (Nat.le_succ _))) had)
        have hle_tot : ((polyEnvTiered drv).add PolyBound.id).eval (sumTierGt r ρ) ≤ B_e.eval (sumTierAll ρ) := by
          have h0 : ((polyEnvTiered drv).add PolyBound.id).eval (sumTierGt r ρ) ≤
              (polyEnvTiered (.wordRec j r hr drv base s0 s1)).eval (sumTierGt r ρ) := by
            let dB0 := (polyEnvTiered drv).add PolyBound.id
            let stepP0 := ((polyEnvTiered s0).max (polyEnvTiered s1)).comp (dB0.add PolyBound.id)
            have hm := PolyBound.le_eval_add (dB0.mul stepP0) (polyEnvTiered base) (sumTierGt r ρ)
            have hp := PolyBound.eval_pos stepP0 (sumTierGt r ρ)
            rw [PolyBound.eval_mul] at hm
            have hmul : dB0.eval (sumTierGt r ρ) * 1 ≤ dB0.eval (sumTierGt r ρ) * stepP0.eval (sumTierGt r ρ) :=
              Nat.mul_le_mul_left _ hp
            rw [Nat.mul_one] at hmul
            have hpe : (dB0.mul stepP0).add (polyEnvTiered base) =
                polyEnvTiered (.wordRec j r hr drv base s0 s1) := rfl
            rw [← hpe]
            exact Nat.le_trans hmul (Nat.le_trans (Nat.le_add_right _ _) hm)
          have h2 := (polyEnvTiered (.wordRec j r hr drv base s0 s1)).eval_mono (sumTierGt_le_sumTierAll r ρ)
          have ha := PolyBound.le_eval_add (polyEnvTiered (.wordRec j r hr drv base s0 s1))
            PolyBound.id (sumTierAll ρ)
          have hbe : ((polyEnvTiered (.wordRec j r hr drv base s0 s1)).add PolyBound.id) = B_e := rfl
          rw [← hbe]
          exact Nat.le_trans h0 (Nat.le_trans h2 (Nat.le_trans (Nat.le_add_right _ _) ha))
        have hbm := B_e.eval_mono (hsum_le x)
        have hbc := PolyBound.le_eval_comp B_e ⟨C_arg, Da, Nat.succ_pos _⟩ x.length
        exact Nat.le_trans (Nat.le_trans hdrv_gt hle_tot) (Nat.le_trans hbm hbc)
      have hP0 : ∀ x : Word, P x (initFn x) := by
        intro x
        refine ⟨(evalTiered drv (fun i => args i x)).reverse, [],
          evalTiered base (fun i => args i x), by simp, rfl, rfl⟩
      have hPstep : ∀ x b acc, P x acc → acc.length ≤ cB * (x.length + 1) ^ kB ∧
          P x (wordRecFoldStep step0Fn step1Fn b acc x) := by
        intro x b acc ⟨rem, tl, prev, hlen, hacc, hprev⟩
        subst hacc
        have htl_le : tl.length ≤ (evalTiered drv (fun i => args i x)).length := by omega
        have hprev_le : prev.length ≤ P_in.eval x.length := by
          rw [hprev]; exact hrec_len_bd x tl htl_le
        have hdrv_x := hdrv_len_in x
        have hrem_le : rem.length ≤ P_in.eval x.length := by omega
        have htl_x : tl.length ≤ P_in.eval x.length := by omega
        have hacc_len : (pairWord rem (pairWord tl prev)).length ≤ cB * (x.length + 1) ^ kB := by
          rw [pairWord_length, pairWord_length]
          have hp_pos : 1 ≤ (x.length + 1) ^ P_in.deg := Nat.pow_pos (Nat.succ_pos _)
          have hlin : 2 * rem.length + (2 * tl.length + prev.length + 1) + 1 ≤
              6 * P_in.eval x.length + 10 := by
            clear hdrv_x; omega
          have hmul : 6 * P_in.eval x.length + 10 ≤ cB * (x.length + 1) ^ kB := by
            dsimp only [cB, kB]
            change 6 * (P_in.coeff * (x.length + 1) ^ P_in.deg) + 10 ≤
              (6 * P_in.coeff + 10) * (x.length + 1) ^ P_in.deg
            rw [Nat.add_mul, Nat.mul_assoc]
            have h10 : 10 * 1 ≤ 10 * (x.length + 1) ^ P_in.deg := Nat.mul_le_mul_left 10 hp_pos
            omega
          exact Nat.le_trans hlin hmul
        refine ⟨hacc_len, ?_⟩
        cases rem with
        | nil =>
            refine ⟨[], tl, prev, hlen, ?_, hprev⟩
            simp [wordRecFoldStep]
        | cons rbit rtail =>
            refine ⟨rtail, rbit :: tl, if rbit then step1Fn tl prev x else step0Fn tl prev x,
              by simp at hlen ⊢; omega, ?_, ?_⟩
            · simp [wordRecFoldStep]
            · cases rbit <;> simp only [evalWordRec, hprev] <;> rfl
      have hloop := core_loopBits_bounded hxs hinit hfoldStep P cB kB hP0 hPstep
      refine (core_snd_of (core_snd_of hloop)).of_eq fun x => ?_
      have hev := wordRecFoldStep_eval step0Fn step1Fn (evalTiered base (fun i => args i x)) x
        (evalTiered drv (fun i => args i x)) (evalTiered drv (fun i => args i x))
        (evalTiered drv (fun i => args i x)).reverse [] (evalTiered base (fun i => args i x))
        (by simp) rfl (by simp)
      dsimp only [xsFn, initFn] at hev ⊢
      rw [hev, sndWord_pairWord, sndWord_pairWord, evalTiered_wordRec]

/-- **Soundness (`inTieredWordComputable_to_bmPolyTimeFn`):**
Every `k`-tier Leivant computable word function (`InTieredWordComputable k F`, for any
`k : Nat`) is computable in polynomial time on a physical clocked `BinaryMachine`. -/
theorem inTieredWordComputable_to_bmPolyTimeFn {k : Nat} {F : Word → Word}
    (h : InTieredWordComputable k F) : BMPolyTimeFn F := by
  rcases h with ⟨p, _, hp⟩
  have hc := tieredWordProg_to_corePolyTimeFn p (fun _ x => x) (fun _ => core_id)
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp (hc.of_eq hp)

end SoundnessToFP

end PNP.LeivantTieredWordRecCore
