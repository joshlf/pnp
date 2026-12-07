/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FSDF93CPStoANFTranslationCore

/-!
# Bidirectional `Src ↔ ANF` Equivalence, Direct-Style Optimizations, & Impure-DCE Sharpness

This module proves the three flagship theorems of our formalization of Cormac Flanagan, Amr Sabry,
Bruce F. Duba, and Matthias Felleisen, *"The essence of compiling with continuations"* (PLDI '93,
pp. 237–247, June 1993, `doi:10.1145/155090.155113`):

1. **Flagship Theorem 1 — Exact Bidirectional Operational Equivalence (`fsdf93_src_iff_anf_eval`):**
   - For every closed source expression `e` (`SrcClosedAt 0 e`) and observable natural number `n`:
     `SrcEvalNat e n ↔ ANFEval (toANF e) n`.
   - Proved via renaming commutation of `norm` (`norm_rename`) and a lockstep simulation between
     closure-based source evaluation (`SrcEnvEval`) and the ANF `CEK` machine (`norm_sim_fwd` by
     induction on `SrcEnvEval`, and `norm_sim_bwd` by lexicographic induction on `(k, srcSize e)`).
2. **Flagship Theorem 2 — Direct-Style ANF Compiler Optimization Soundness
   (`fsdf93_direct_style_optimizations_sound`):**
   - **(a) Copy / Value Propagation:** `letC (.val v) e ↦ anfSubst0 v e` preserves `CEKReaches`
     and `ANFEval` whenever `v` is well-scoped (`anf_copy_propagation_sound`).
   - **(b) Dead `let`-Binding Elimination:** `letC c (anfShift 1 0 e) ↦ e` preserves `CEKReaches`
     and `ANFEval` whenever `c` is a pure value or total arithmetic computation
     (`anf_dead_let_elim_sound`).
   - **(c) Constant Folding:** `letC (.binOp op (.nat n₁) (.nat n₂)) e ↦ anfSubst0 (.nat (op.eval n₁ n₂)) e`
     preserves `CEKReaches` and `ANFEval` (`anf_const_fold_sound`).
   - **(d) Tail-Call Constant-Stack Invariance:** tail-only ANF programs (`IsTailOnly`) never push
     a single frame onto the `CEK` continuation stack across arbitrarily many execution steps
     (`tailOnly_cekMaxStack_zero`, `tailOnly_stack_invariant`).
3. **Flagship Theorem 3 — Impure Dead-Code Sharpness, Evaluation-Order Sensitivity, & Kernel-Checked
   Execution Traces (`fsdf93_sharpness_and_traces`):**
   - **(a) Impure Dead-Binding Unsoundness:** dropping purity in dead-binding elimination is
     provably unsound (`let x = Ω in 42` diverges in both `SrcEval` and `ANFEval`, whereas `42`
     evaluates to `42`: `impure_dce_unsound`).
   - **(b) Left-to-Right CBV Evaluation-Order Sensitivity:** `add Ω stuck` loops forever in both
     `SrcStep` and `CEK` on `toANF`, whereas `add stuck Ω` is immediately stuck at step `0`
     (`eval_order_sensitivity_sharpness`).
   - **(c) Kernel-Checked `rfl` Execution Traces:** concrete `toANF` + `cekEvalFuel` witnesses for
     `((1 + 2) + (3 + 4)) = 10`, `fact 4 = 24` (`cekMaxStack = 4`), and tail-recursive
     `countdown 10 = 0` / `countdown 30 = 0` with universal `O(1)` stack depth (`cekMaxStack ≤ 1`
     for every `n` and `fuel`, plus exact `cekMaxStack = 1` at `n = 4`).

## Prior Art

Bidirectional CBV-to-ANF operational equivalence, direct-style ANF optimizations, and the `CEK`
stack-invariance property of tail calls originate in Flanagan, Sabry, Duba, and Felleisen
(PLDI '93, `doi:10.1145/155090.155113`) and Sabry and Felleisen (1993). Subsequent analyses include
Kennedy (ICFP '07) and Maurer, Downen, Ariola, and Peyton Jones (PLDI '17), as well as prior Coq,
Isabelle/HOL, and Lean mechanizations of ANF compilation (including CertiCoq).
-/

set_option autoImplicit false

namespace PNP.FSDF93ANFSoundnessAndEquivTheorem

open PNP.FSDF93ANFSyntaxAndCEKCore
open PNP.FSDF93CPStoANFTranslationCore

/-! ## Section 1: Renaming Commutation for `norm` & `toANF` -/

/-- Applies a variable renaming `ρ` to a continuation target `ANFTarget`. -/
def renameTarget (ρ : Nat → Nat) : ANFTarget → ANFTarget
  | .tail => .tail
  | .bind body => .bind (anfRename (liftRen ρ) body)
  | .joinCall j => .joinCall (ρ j)

/-- Shifting `renameTarget ρ t` by `1` commutes with renaming under `liftRen ρ`. -/
theorem shift1_renameTarget (ρ : Nat → Nat) (t : ANFTarget) :
    (renameTarget ρ t).shift 1 = renameTarget (liftRen ρ) (t.shift 1) := by
  cases t with
  | tail => rfl
  | joinCall j => rfl
  | bind body =>
      simp only [renameTarget, ANFTarget.shift, anfShift, anfRename_comp]
      congr 1
      apply anfRename_congr
      intro i
      cases i with
      | zero => rfl
      | succ k => simp [Function.comp, shiftRen, liftRen]

/-- Shifting `renameTarget ρ t` by `2` commutes with renaming under `liftRen (liftRen ρ)`. -/
theorem shift2_renameTarget (ρ : Nat → Nat) (t : ANFTarget) :
    (renameTarget ρ t).shift 2 = renameTarget (liftRen (liftRen ρ)) (t.shift 2) := by
  cases t with
  | tail => rfl
  | joinCall j => rfl
  | bind body =>
      simp only [renameTarget, ANFTarget.shift, anfShift, anfRename_comp]
      congr 1
      apply anfRename_congr
      intro i
      cases i with
      | zero => rfl
      | succ k => simp [Function.comp, shiftRen, liftRen]

/-- `applyTargetVal` commutes with de Bruijn renaming. -/
theorem applyTargetVal_rename (ρ : Nat → Nat) (v : ANFVal) (t : ANFTarget) :
    applyTargetVal (anfValRename ρ v) (renameTarget ρ t) = anfRename ρ (applyTargetVal v t) := by
  cases t <;> rfl

/-- `applyTargetComp` commutes with de Bruijn renaming. -/
theorem applyTargetComp_rename (ρ : Nat → Nat) (c : ANFComp) (t : ANFTarget) :
    applyTargetComp (anfCompRename ρ c) (renameTarget ρ t) = anfRename ρ (applyTargetComp c t) := by
  cases t <;> cases c <;> rfl

/-- Shifting an `ANFExpr` by `1` at cutoff `1` commutes with `anfRename (liftRen ρ)`. -/
theorem anfShift11_rename (ρ : Nat → Nat) (e : ANFExpr) :
    anfShift 1 1 (anfRename (liftRen ρ) e) = anfRename (liftRen (liftRen ρ)) (anfShift 1 1 e) := by
  simp only [anfShift, anfRename_comp]
  apply anfRename_congr
  intro i
  cases i with
  | zero => rfl
  | succ k => simp [Function.comp, shiftRen, liftRen]

/-- Shifting a `SrcExpr` by `2` at cutoff `0` commutes with renaming under `liftRen (liftRen ρ)`. -/
theorem SrcExpr.rename_shift20 (ρ : Nat → Nat) (e : SrcExpr) :
    (e.rename ρ).shift 2 0 = (e.shift 2 0).rename (liftRen (liftRen ρ)) := by
  simp only [SrcExpr.shift, SrcExpr.rename_comp]
  apply e.rename_congr
  intro i; simp [Function.comp, shiftRen, liftRen]

/-- Converts a syntactic source value (`var`, `natLit`, `lam`) into its corresponding `ANFVal`. -/
def srcValToANF? : SrcExpr → Option ANFVal
  | .var i => some (.var i)
  | .natLit n => some (.nat n)
  | .lam b => some (.lam (norm b .tail))
  | _ => none

/-- Direct unfolding equation for `norm (.var i) t`. -/
theorem norm_var (i : Nat) (t : ANFTarget) :
    norm (.var i) t = applyTargetVal (.var i) t := by
  rw [norm]

/-- Direct unfolding equation for `norm (.natLit n) t`. -/
theorem norm_natLit (n : Nat) (t : ANFTarget) :
    norm (.natLit n) t = applyTargetVal (.nat n) t := by
  rw [norm]

/-- Direct unfolding equation for `norm (.lam b) t`. -/
theorem norm_lam (b : SrcExpr) (t : ANFTarget) :
    norm (.lam b) t = applyTargetVal (.lam (norm b .tail)) t := by
  rw [norm]

/-- Direct unfolding equation for `norm (.letE r b) t`. -/
theorem norm_letE (r b : SrcExpr) (t : ANFTarget) :
    norm (.letE r b) t = norm r (.bind (norm b (t.shift 1))) := by
  rw [norm]

/-- Shifting `.var i` by `1` at cutoff `0` gives `.var (i + 1)`. -/
@[simp] theorem anfValShift_var_10 (i : Nat) :
    anfValShift 1 0 (.var i) = .var (i + 1) := rfl

/-- Shifting `.nat n` by `1` at cutoff `0` gives `.nat n`. -/
@[simp] theorem anfValShift_nat_10 (n : Nat) :
    anfValShift 1 0 (.nat n) = .nat n := rfl

/-- Shifting `.lam b` by `1` at cutoff `0` gives `.lam (anfShift 1 1 b)`. -/
@[simp] theorem anfValShift_lam_10 (b : ANFExpr) :
    anfValShift 1 0 (.lam b) = .lam (anfShift 1 1 b) := by
  simp only [anfValShift, anfValRename, anfShift]
  congr 1
  apply anfRename_congr
  intro i
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Factored 4-case unfolding equation for `norm (.app e₁ e₂) t` via `srcValToANF?`. -/
theorem norm_app_eq (e₁ e₂ : SrcExpr) (t : ANFTarget) :
    norm (.app e₁ e₂) t =
      match srcValToANF? e₁, srcValToANF? e₂ with
      | some v₁, some v₂ => applyTargetComp (.app v₁ v₂) t
      | some v₁, none =>
          norm e₂ (.bind (applyTargetComp (.app (anfValShift 1 0 v₁) (.var 0)) (t.shift 1)))
      | none, some v₂ =>
          norm e₁ (.bind (applyTargetComp (.app (.var 0) (anfValShift 1 0 v₂)) (t.shift 1)))
      | none, none =>
          norm e₁ (.bind (norm (e₂.shift 1 0)
            (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2))))) := by
  cases e₁ <;> cases e₂ <;>
    (conv_lhs => rw [norm.eq_def]) <;>
    simp only [srcValToANF?, anfValShift_var_10, anfValShift_nat_10, anfValShift_lam_10]

/-- Factored 4-case unfolding equation for `norm (.binOp op e₁ e₂) t` via `srcValToANF?`. -/
theorem norm_binOp_eq (op : BinOp) (e₁ e₂ : SrcExpr) (t : ANFTarget) :
    norm (.binOp op e₁ e₂) t =
      match srcValToANF? e₁, srcValToANF? e₂ with
      | some v₁, some v₂ => applyTargetComp (.binOp op v₁ v₂) t
      | some v₁, none =>
          norm e₂ (.bind (applyTargetComp (.binOp op (anfValShift 1 0 v₁) (.var 0)) (t.shift 1)))
      | none, some v₂ =>
          norm e₁ (.bind (applyTargetComp (.binOp op (.var 0) (anfValShift 1 0 v₂)) (t.shift 1)))
      | none, none =>
          norm e₁ (.bind (norm (e₂.shift 1 0)
            (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2))))) := by
  cases e₁ <;> cases e₂ <;>
    (conv_lhs => rw [norm.eq_def]) <;>
    simp only [srcValToANF?, anfValShift_var_10, anfValShift_nat_10, anfValShift_lam_10]

/-- Factored unfolding equation for `norm (.if0 c e₁ e₂) t` via `srcValToANF?`. -/
theorem norm_if0_eq (c e₁ e₂ : SrcExpr) (t : ANFTarget) :
    norm (.if0 c e₁ e₂) t =
      match t, srcValToANF? c with
      | .tail, some v => .if0 v (norm e₁ .tail) (norm e₂ .tail)
      | .tail, none =>
          norm c (.bind (.if0 (.var 0) (norm (e₁.shift 1 0) .tail) (norm (e₂.shift 1 0) .tail)))
      | .joinCall j, some v => .if0 v (norm e₁ (.joinCall j)) (norm e₂ (.joinCall j))
      | .joinCall j, none =>
          norm c (.bind (.if0 (.var 0)
            (norm (e₁.shift 1 0) (.joinCall (j + 1)))
            (norm (e₂.shift 1 0) (.joinCall (j + 1)))))
      | .bind body, some v =>
          .letC (.val (.lam body))
            (.if0 (anfValShift 1 0 v)
              (norm (e₁.shift 1 0) (.joinCall 0))
              (norm (e₂.shift 1 0) (.joinCall 0)))
      | .bind body, none =>
          norm c (.bind (.letC (.val (.lam (anfShift 1 1 body)))
            (.if0 (.var 1)
              (norm (e₁.shift 2 0) (.joinCall 0))
              (norm (e₂.shift 2 0) (.joinCall 0))))) := by
  cases t <;> cases c <;>
    (conv_lhs => rw [norm.eq_def]) <;>
    simp only [srcValToANF?, anfValShift_var_10, anfValShift_nat_10, anfValShift_lam_10]

/-- Shifting an `ANFVal` by `1` at cutoff `0` commutes with `anfValRename`. -/
theorem anfValShift10_rename (ρ : Nat → Nat) (v : ANFVal) :
    anfValShift 1 0 (anfValRename ρ v) = anfValRename (liftRen ρ) (anfValShift 1 0 v) := by
  cases v with
  | var i => rfl
  | nat n => rfl
  | lam b =>
      simp only [anfValShift_lam_10, anfValRename]
      congr 1
      exact anfShift11_rename ρ b

/-- `srcValToANF?` commutes with de Bruijn renaming whenever `norm` commutes on smaller `.lam` bodies. -/
theorem srcValToANF?_rename (e : SrcExpr) (ρ : Nat → Nat)
    (hlam : ∀ b, srcSize b < srcSize e →
      norm (b.rename (liftRen ρ)) .tail = anfRename (liftRen ρ) (norm b .tail)) :
    srcValToANF? (e.rename ρ) = (srcValToANF? e).map (anfValRename ρ) := by
  cases e with
  | var i => rfl
  | natLit n => rfl
  | lam b =>
      simp only [SrcExpr.rename, srcValToANF?, Option.map_some, anfValRename]
      congr 2
      exact hlam b (by simp [srcSize])
  | app _ _ => rfl
  | binOp _ _ _ => rfl
  | if0 _ _ _ => rfl
  | letE _ _ => rfl

/-- One-pass A-normalization `norm` commutes strictly with arbitrary de Bruijn renamings. -/
theorem norm_rename : (e : SrcExpr) → (t : ANFTarget) → (ρ : Nat → Nat) →
    norm (e.rename ρ) (renameTarget ρ t) = anfRename ρ (norm e t)
  | .var i, t, ρ => by
      simp only [SrcExpr.rename, norm_var]
      exact applyTargetVal_rename ρ (.var i) t
  | .natLit n, t, ρ => by
      simp only [SrcExpr.rename, norm_natLit]
      exact applyTargetVal_rename ρ (.nat n) t
  | .lam b, t, ρ => by
      simp only [SrcExpr.rename, norm_lam]
      have ih := norm_rename b .tail (liftRen ρ)
      simp only [renameTarget] at ih
      rw [ih]
      exact applyTargetVal_rename ρ (.lam (norm b .tail)) t
  | .letE r b, t, ρ => by
      simp only [SrcExpr.rename, norm_letE]
      rw [shift1_renameTarget, norm_rename b (t.shift 1) (liftRen ρ)]
      exact norm_rename r (.bind (norm b (t.shift 1))) ρ
  | .app e₁ e₂, t, ρ => by
      have hv₁ : srcValToANF? (e₁.rename ρ) = (srcValToANF? e₁).map (anfValRename ρ) :=
        srcValToANF?_rename e₁ ρ (fun b _ => by
          simpa [renameTarget] using norm_rename b .tail (liftRen ρ))
      have hv₂ : srcValToANF? (e₂.rename ρ) = (srcValToANF? e₂).map (anfValRename ρ) :=
        srcValToANF?_rename e₂ ρ (fun b _ => by
          simpa [renameTarget] using norm_rename b .tail (liftRen ρ))
      simp only [SrcExpr.rename, norm_app_eq, hv₁, hv₂]
      cases h₁ : srcValToANF? e₁ with
      | some v₁ =>
          cases h₂ : srcValToANF? e₂ with
          | some v₂ =>
              simp only [Option.map_some]
              exact applyTargetComp_rename ρ (.app v₁ v₂) t
          | none =>
              simp only [Option.map_some, Option.map_none]
              rw [anfValShift10_rename, shift1_renameTarget]
              have hc := applyTargetComp_rename (liftRen ρ)
                (.app (anfValShift 1 0 v₁) (.var 0)) (t.shift 1)
              simp only [anfCompRename, anfValRename, liftRen] at hc
              rw [hc]
              exact norm_rename e₂
                (.bind (applyTargetComp (.app (anfValShift 1 0 v₁) (.var 0)) (t.shift 1))) ρ
      | none =>
          cases h₂ : srcValToANF? e₂ with
          | some v₂ =>
              simp only [Option.map_some, Option.map_none]
              rw [anfValShift10_rename, shift1_renameTarget]
              have hc := applyTargetComp_rename (liftRen ρ)
                (.app (.var 0) (anfValShift 1 0 v₂)) (t.shift 1)
              simp only [anfCompRename, anfValRename, liftRen] at hc
              rw [hc]
              exact norm_rename e₁
                (.bind (applyTargetComp (.app (.var 0) (anfValShift 1 0 v₂)) (t.shift 1))) ρ
          | none =>
              simp only [Option.map_none]
              rw [← SrcExpr.rename_shift10, shift2_renameTarget]
              have hc := applyTargetComp_rename (liftRen (liftRen ρ))
                (.app (.var 1) (.var 0)) (t.shift 2)
              simp only [anfCompRename, anfValRename, liftRen] at hc
              rw [hc]
              have h2s := norm_rename (e₂.shift 1 0)
                (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2))) (liftRen ρ)
              simp only [renameTarget] at h2s
              rw [h2s]
              exact norm_rename e₁ (.bind (norm (e₂.shift 1 0)
                (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2))))) ρ
  | .binOp op e₁ e₂, t, ρ => by
      have hv₁ : srcValToANF? (e₁.rename ρ) = (srcValToANF? e₁).map (anfValRename ρ) :=
        srcValToANF?_rename e₁ ρ (fun b _ => by
          simpa [renameTarget] using norm_rename b .tail (liftRen ρ))
      have hv₂ : srcValToANF? (e₂.rename ρ) = (srcValToANF? e₂).map (anfValRename ρ) :=
        srcValToANF?_rename e₂ ρ (fun b _ => by
          simpa [renameTarget] using norm_rename b .tail (liftRen ρ))
      simp only [SrcExpr.rename, norm_binOp_eq, hv₁, hv₂]
      cases h₁ : srcValToANF? e₁ with
      | some v₁ =>
          cases h₂ : srcValToANF? e₂ with
          | some v₂ =>
              simp only [Option.map_some]
              exact applyTargetComp_rename ρ (.binOp op v₁ v₂) t
          | none =>
              simp only [Option.map_some, Option.map_none]
              rw [anfValShift10_rename, shift1_renameTarget]
              have hc := applyTargetComp_rename (liftRen ρ)
                (.binOp op (anfValShift 1 0 v₁) (.var 0)) (t.shift 1)
              simp only [anfCompRename, anfValRename, liftRen] at hc
              rw [hc]
              exact norm_rename e₂
                (.bind (applyTargetComp (.binOp op (anfValShift 1 0 v₁) (.var 0)) (t.shift 1))) ρ
      | none =>
          cases h₂ : srcValToANF? e₂ with
          | some v₂ =>
              simp only [Option.map_some, Option.map_none]
              rw [anfValShift10_rename, shift1_renameTarget]
              have hc := applyTargetComp_rename (liftRen ρ)
                (.binOp op (.var 0) (anfValShift 1 0 v₂)) (t.shift 1)
              simp only [anfCompRename, anfValRename, liftRen] at hc
              rw [hc]
              exact norm_rename e₁
                (.bind (applyTargetComp (.binOp op (.var 0) (anfValShift 1 0 v₂)) (t.shift 1))) ρ
          | none =>
              simp only [Option.map_none]
              rw [← SrcExpr.rename_shift10, shift2_renameTarget]
              have hc := applyTargetComp_rename (liftRen (liftRen ρ))
                (.binOp op (.var 1) (.var 0)) (t.shift 2)
              simp only [anfCompRename, anfValRename, liftRen] at hc
              rw [hc]
              have h2s := norm_rename (e₂.shift 1 0)
                (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2))) (liftRen ρ)
              simp only [renameTarget] at h2s
              rw [h2s]
              exact norm_rename e₁ (.bind (norm (e₂.shift 1 0)
                (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2))))) ρ
  | .if0 c e₁ e₂, t, ρ => by
      have hvc : srcValToANF? (c.rename ρ) = (srcValToANF? c).map (anfValRename ρ) :=
        srcValToANF?_rename c ρ (fun b _ => by
          simpa [renameTarget] using norm_rename b .tail (liftRen ρ))
      simp only [SrcExpr.rename, norm_if0_eq, hvc]
      cases t with
      | tail =>
          cases hc : srcValToANF? c with
          | some v =>
              simp only [renameTarget, Option.map_some, anfRename]
              have h1 := norm_rename e₁ .tail ρ
              have h2 := norm_rename e₂ .tail ρ
              simp only [renameTarget] at h1 h2
              rw [h1, h2]
          | none =>
              simp only [renameTarget, Option.map_none]
              rw [← SrcExpr.rename_shift10, ← SrcExpr.rename_shift10]
              have h1 := norm_rename (e₁.shift 1 0) .tail (liftRen ρ)
              have h2 := norm_rename (e₂.shift 1 0) .tail (liftRen ρ)
              simp only [renameTarget] at h1 h2
              rw [h1, h2]
              exact norm_rename c (.bind (.if0 (.var 0) (norm (e₁.shift 1 0) .tail)
                (norm (e₂.shift 1 0) .tail))) ρ
      | joinCall j =>
          cases hc : srcValToANF? c with
          | some v =>
              simp only [renameTarget, Option.map_some, anfRename]
              have h1 := norm_rename e₁ (.joinCall j) ρ
              have h2 := norm_rename e₂ (.joinCall j) ρ
              simp only [renameTarget] at h1 h2
              rw [h1, h2]
          | none =>
              simp only [renameTarget, Option.map_none]
              rw [← SrcExpr.rename_shift10, ← SrcExpr.rename_shift10]
              have h1 := norm_rename (e₁.shift 1 0) (.joinCall (j + 1)) (liftRen ρ)
              have h2 := norm_rename (e₂.shift 1 0) (.joinCall (j + 1)) (liftRen ρ)
              simp only [renameTarget, liftRen] at h1 h2
              rw [h1, h2]
              exact norm_rename c (.bind (.if0 (.var 0)
                (norm (e₁.shift 1 0) (.joinCall (j + 1)))
                (norm (e₂.shift 1 0) (.joinCall (j + 1))))) ρ
      | bind body =>
          cases hc : srcValToANF? c with
          | some v =>
              simp only [renameTarget, Option.map_some]
              rw [anfValShift10_rename, ← SrcExpr.rename_shift10, ← SrcExpr.rename_shift10]
              have h1 := norm_rename (e₁.shift 1 0) (.joinCall 0) (liftRen ρ)
              have h2 := norm_rename (e₂.shift 1 0) (.joinCall 0) (liftRen ρ)
              simp only [renameTarget, liftRen] at h1 h2
              simp only [anfRename, anfCompRename, anfValRename, h1, h2]
          | none =>
              simp only [renameTarget, Option.map_none]
              rw [SrcExpr.rename_shift20, SrcExpr.rename_shift20]
              have h1 := norm_rename (e₁.shift 2 0) (.joinCall 0) (liftRen (liftRen ρ))
              have h2 := norm_rename (e₂.shift 2 0) (.joinCall 0) (liftRen (liftRen ρ))
              simp only [renameTarget, liftRen] at h1 h2
              rw [h1, h2, anfShift11_rename]
              exact norm_rename c (.bind (.letC (.val (.lam (anfShift 1 1 body)))
                (.if0 (.var 1) (norm (e₁.shift 2 0) (.joinCall 0))
                  (norm (e₂.shift 2 0) (.joinCall 0))))) ρ
termination_by e _ _ => srcSize e
decreasing_by all_goals (try simp only [srcSize_shift]); simp only [srcSize]; omega

/-- `toANF` commutes strictly with arbitrary de Bruijn renamings. -/
theorem toANF_rename (ρ : Nat → Nat) (e : SrcExpr) :
    toANF (e.rename ρ) = anfRename ρ (toANF e) :=
  norm_rename e .tail ρ

/-! ## Section 2: Flagship Theorem 1 — Exact Bidirectional `Src ↔ ANF` Equivalence -/

/-- Translates a source runtime closure `SrcClos` into its canonical ANF `CEKVal`. -/
def trVal : SrcClos → CEKVal
  | .nat n => .nat n
  | .clo body env => .clo (toANF body) (env.attach.map fun ⟨w, _⟩ => trVal w)
termination_by w => srcClosSize w
decreasing_by
  rename_i hw
  have hmem : ∀ (l : List SrcClos), w ∈ l →
      srcClosSize w ≤ l.foldr (fun x acc => srcClosSize x + acc) 0 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
        intro h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | hxs
        · omega
        · have := ih hxs; omega
  have := hmem env hw
  simp only [srcClosSize]; omega

/-- Unfolding equation for `trVal (.nat n)`. -/
@[simp] theorem trVal_nat (n : Nat) : trVal (.nat n) = .nat n := by
  rw [trVal]

/-- Unfolding equation for `trVal (.clo body env)` using `List.map`. -/
theorem trVal_clo (body : SrcExpr) (env : List SrcClos) :
    trVal (.clo body env) = .clo (toANF body) (env.map trVal) := by
  rw [trVal]
  have h : (env.attach.map fun ⟨w, _⟩ => trVal w) = env.map trVal := by
    induction env with
    | nil => rfl
    | cons x xs _ => simp [List.attach_cons]
  rw [h]

/-- Simulation relation between a source closure environment `env₁` and a `CEK` environment `env₂`
along a de Bruijn renaming `ρ : Nat → Nat`. -/
def SrcEnvSim (ρ : Nat → Nat) (env₁ : List SrcClos) (env₂ : List CEKVal) : Prop :=
  (∀ i v, env₁[i]? = some v → ∃ u, env₂[ρ i]? = some u ∧ CEKValSim (trVal v) u) ∧
  (∀ i, env₁[i]? = none → env₂[ρ i]? = none)

/-- Canonical `SrcEnvSim` on `env.map trVal` under `id`. -/
theorem srcEnvSim_map_id (env : List SrcClos) : SrcEnvSim id env (env.map trVal) := by
  refine ⟨?_, ?_⟩
  · intro i v hi
    exact ⟨trVal v, by simp [hi], CEKValSim.refl _⟩
  · intro i hi
    simp [hi]

/-- Extending both environments with `CEKValSim`-related values lifts `SrcEnvSim ρ` to
`SrcEnvSim (liftRen ρ)`. -/
theorem SrcEnvSim.cons {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    {w : SrcClos} {u : CEKVal} (hEnv : SrcEnvSim ρ env₁ env₂) (hw : CEKValSim (trVal w) u) :
    SrcEnvSim (liftRen ρ) (w :: env₁) (u :: env₂) := by
  refine ⟨?_, ?_⟩
  · intro i v hi
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; exact ⟨u, rfl, hw⟩
    | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        exact hEnv.1 k v hi
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        exact hEnv.2 k hi

/-- Prepending any value `u` onto `env₂` shifts `SrcEnvSim ρ` to `SrcEnvSim (shiftRen 1 0 ∘ ρ)`. -/
theorem SrcEnvSim.weaken1 {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    (u : CEKVal) (hEnv : SrcEnvSim ρ env₁ env₂) :
    SrcEnvSim (shiftRen 1 0 ∘ ρ) env₁ (u :: env₂) := by
  refine ⟨?_, ?_⟩
  · intro i v hi
    simpa [Function.comp, shiftRen] using hEnv.1 i v hi
  · intro i hi
    simpa [Function.comp, shiftRen] using hEnv.2 i hi

/-- Prepending two values onto `env₂` shifts `SrcEnvSim ρ` to `SrcEnvSim (shiftRen 2 0 ∘ ρ)`. -/
theorem SrcEnvSim.weaken2 {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    (u₁ u₂ : CEKVal) (hEnv : SrcEnvSim ρ env₁ env₂) :
    SrcEnvSim (shiftRen 2 0 ∘ ρ) env₁ (u₁ :: u₂ :: env₂) := by
  refine ⟨?_, ?_⟩
  · intro i v hi
    simpa [Function.comp, shiftRen] using hEnv.1 i v hi
  · intro i hi
    simpa [Function.comp, shiftRen] using hEnv.2 i hi

/-- Continuation-return reachability in exact `k` steps: delivering value `u` to stack `K`
reaches observable natural number `n` in `k` steps. -/
def CEKRetReachesIn (k : Nat) (u : CEKVal) (K : List CEKFrame) (n : Nat) : Prop :=
  match K with
  | [] => k = 0 ∧ u = .nat n
  | fr :: rest =>
      ∃ k', k = k' + 1 ∧ CEKReachesIn k' ⟨fr.body, u :: fr.env, rest⟩ n

/-- Returning an evaluated atomic value `v` to stack `K` reaches `n` in `k` steps iff
`CEKRetReachesIn k u K n`. -/
theorem cekReachesIn_ret_iff {k : Nat} {v : ANFVal} {env : List CEKVal} {u : CEKVal}
    {K : List CEKFrame} {n : Nat} (hv : evalVal env v = some u) :
    CEKReachesIn k ⟨.ret v, env, K⟩ n ↔ CEKRetReachesIn k u K n := by
  cases K with
  | nil =>
      simp only [CEKRetReachesIn]
      constructor
      · rintro ⟨s', hs', ho⟩
        cases hs' with
        | zero _ =>
            simp only [cekObservable, hv] at ho
            cases u with
            | clo _ _ => simp at ho
            | nat m =>
                simp only [Option.some.injEq] at ho
                exact ⟨rfl, congrArg CEKVal.nat ho⟩
        | succ hstep _ => simp [CEKStep, cekStep] at hstep
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨.ret v, env, []⟩, .zero _, by simp [cekObservable, hv]⟩
  | cons fr rest =>
      simp only [CEKRetReachesIn]
      constructor
      · rintro ⟨s', hs', ho⟩
        cases hs' with
        | zero _ => simp [cekObservable] at ho
        | succ hstep hs'' =>
            simp only [CEKStep, cekStep, hv, Option.some.injEq] at hstep
            subst hstep
            exact ⟨_, rfl, s', hs'', ho⟩
      · rintro ⟨k', rfl, s', hs', ho⟩
        exact ⟨s', .succ (by simp [CEKStep, cekStep, hv]) hs', ho⟩

/-- Target denotation for exact `k`-step `CEK` reachability: delivering value `u` to target `t`
in environment `env` and stack `K` reaches observable `n` in `k` steps. -/
def TargetReachesIn (k : Nat) (t : ANFTarget) (env : List CEKVal) (K : List CEKFrame)
    (u : CEKVal) (n : Nat) : Prop :=
  match t with
  | .tail => CEKRetReachesIn k u K n
  | .bind body => CEKReachesIn k ⟨body, u :: env, K⟩ n
  | .joinCall j =>
      ∃ body envj, env[j]? = some (.clo body envj) ∧ CEKReachesIn k ⟨body, u :: envj, K⟩ n

/-- Weakening `TargetReachesIn` when shifting target `t` upward by `d` extra values in `env`. -/
theorem targetReachesIn_shift_iff {k d : Nat} {t : ANFTarget} {extra env : List CEKVal}
    {K : List CEKFrame} {u : CEKVal} {n : Nat} (hd : extra.length = d) :
    TargetReachesIn k t env K u n ↔ TargetReachesIn k (t.shift d) (extra ++ env) K u n := by
  cases t with
  | tail => rfl
  | joinCall j =>
      simp only [TargetReachesIn, ANFTarget.shift]
      have hget : (extra ++ env)[j + d]? = env[j]? := by
        rw [List.getElem?_append_right (by omega)]
        congr 1; omega
      rw [hget]
  | bind body =>
      simp only [TargetReachesIn, ANFTarget.shift]
      have h := @cek_shift_reachesIn_iff k d body [u] extra env K n hd
      simpa using h

/-- Delivering an evaluated atomic `ANFVal` into `applyTargetVal` reaches `n` iff
`TargetReachesIn` holds (with 1 step consumed for `.bind` and `.joinCall`). -/
theorem cekReachesIn_applyTargetVal {v : ANFVal} {t : ANFTarget} {env : List CEKVal}
    {K : List CEKFrame} {u : CEKVal} {n : Nat} (hv : evalVal env v = some u) :
    (∀ k, TargetReachesIn k t env K u n →
      ∃ k', CEKReachesIn k' ⟨applyTargetVal v t, env, K⟩ n) ∧
    (∀ k, CEKReachesIn k ⟨applyTargetVal v t, env, K⟩ n →
      ∃ k', k' ≤ k ∧ TargetReachesIn k' t env K u n) := by
  cases t with
  | tail =>
      constructor
      · intro k h; exact ⟨k, (cekReachesIn_ret_iff hv).mpr h⟩
      · intro k h; exact ⟨k, Nat.le_refl k, (cekReachesIn_ret_iff hv).mp h⟩
  | bind body =>
      constructor
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, applyTargetVal, hv]) hs, ho⟩
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        cases hs with
        | zero _ => simp [applyTargetVal, cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, applyTargetVal, hv, Option.some.injEq] at hstep
            subst hstep
            exact ⟨_, Nat.le_succ _, sf, hs', ho⟩
  | joinCall j =>
      constructor
      · rintro k ⟨body, envj, hj, sf, hs, ho⟩
        refine ⟨k + 1, sf, .succ ?_ hs, ho⟩
        simp only [CEKStep, cekStep, applyTargetVal, hv]
        simp [evalVal, hj]
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        cases hs with
        | zero _ => simp [applyTargetVal, cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, applyTargetVal, hv] at hstep
            simp only [evalVal] at hstep
            cases hj : env[j]? with
            | none => simp [hj] at hstep
            | some wj =>
                cases wj with
                | nat _ => simp [hj] at hstep
                | clo body envj =>
                    simp only [hj, Option.some.injEq] at hstep
                    subst hstep
                    exact ⟨_, Nat.le_succ _, body, envj, hj, sf, hs', ho⟩

/-- Evaluating a `CEKValSim`-equivalent closure application in `applyTargetComp (.app v₁ v₂) t`. -/
theorem cekReachesIn_applyTargetComp_app {v₁ v₂ : ANFVal} {t : ANFTarget}
    {env fnEnv' : List CEKVal} {K : List CEKFrame} {fnBody : ANFExpr} {u₁ u₂ : CEKVal} {n : Nat}
    (hv₁ : evalVal env v₁ = some u₁) (hv₂ : evalVal env v₂ = some u₂)
    (hclo : CEKValSim (.clo fnBody fnEnv') u₁) :
    (∀ k w₂, CEKValSim w₂ u₂ →
      CEKReachesIn k ⟨fnBody, w₂ :: fnEnv',
        match t with
        | .tail => K
        | .bind body => ⟨body, env⟩ :: K
        | .joinCall j => ⟨.tailApp (.var (j + 1)) (.var 0), env⟩ :: K⟩ n →
      CEKReachesIn (k + 1) ⟨applyTargetComp (.app v₁ v₂) t, env, K⟩ n) ∧
    (∀ k w₂, CEKValSim w₂ u₂ →
      CEKReachesIn k ⟨applyTargetComp (.app v₁ v₂) t, env, K⟩ n →
      ∃ k', k = k' + 1 ∧ CEKReachesIn k' ⟨fnBody, w₂ :: fnEnv',
        match t with
        | .tail => K
        | .bind body => ⟨body, env⟩ :: K
        | .joinCall j => ⟨.tailApp (.var (j + 1)) (.var 0), env⟩ :: K⟩ n) := by
  cases u₁ with
  | nat _ => simp at hclo
  | clo fb' fe' =>
      rw [cekValSim_clo] at hclo
      rcases hclo with ⟨σf, rfl, hEnvf⟩
      have hsim : ∀ w₂ (hw₂ : CEKValSim w₂ u₂) (K' : List CEKFrame),
          CEKStateSim ⟨fnBody, w₂ :: fnEnv', K'⟩
            ⟨anfSubst (liftANFSubst σf) fnBody, u₂ :: fe', K'⟩ :=
        fun w₂ hw₂ K' => .mk (liftANFSubst σf) fnBody (w₂ :: fnEnv') (u₂ :: fe') K' K'
          (hEnvf.cons hw₂) (stackSim_refl K')
      constructor
      · intro k w₂ hw₂ hreach
        have hreach' := (cekStateSim_reachesIn_iff (hsim w₂ hw₂ _)).mp hreach
        rcases hreach' with ⟨sf, hs, ho⟩
        cases t <;>
          exact ⟨sf, .succ (by simp [CEKStep, cekStep, applyTargetComp, hv₁, hv₂]) hs, ho⟩
      · intro k w₂ hw₂ hreach
        rcases hreach with ⟨sf, hs, ho⟩
        cases t with
        | tail =>
            cases hs with
            | zero _ => simp [applyTargetComp, cekObservable] at ho
            | succ hstep hs' =>
                simp only [CEKStep, cekStep, applyTargetComp, hv₁, hv₂, Option.some.injEq] at hstep
                subst hstep
                exact ⟨_, rfl, (cekStateSim_reachesIn_iff (hsim w₂ hw₂ K)).mpr ⟨sf, hs', ho⟩⟩
        | bind body =>
            cases hs with
            | zero _ => simp [applyTargetComp, cekObservable] at ho
            | succ hstep hs' =>
                simp only [CEKStep, cekStep, applyTargetComp, hv₁, hv₂, Option.some.injEq] at hstep
                subst hstep
                exact ⟨_, rfl, (cekStateSim_reachesIn_iff
                  (hsim w₂ hw₂ (⟨body, env⟩ :: K))).mpr ⟨sf, hs', ho⟩⟩
        | joinCall j =>
            cases hs with
            | zero _ => simp [applyTargetComp, cekObservable] at ho
            | succ hstep hs' =>
                simp only [CEKStep, cekStep, applyTargetComp, hv₁, hv₂, Option.some.injEq] at hstep
                subst hstep
                exact ⟨_, rfl, (cekStateSim_reachesIn_iff
                  (hsim w₂ hw₂ (⟨.tailApp (.var (j + 1)) (.var 0), env⟩ :: K))).mpr ⟨sf, hs', ho⟩⟩

/-- Helper: delivering value `u` to the return frame of `applyTargetComp` matches
`TargetReachesIn`. -/
theorem targetReachesIn_of_app_frame {t : ANFTarget} {env : List CEKVal} {K : List CEKFrame}
    {u : CEKVal} {n : Nat} :
    (∀ k, TargetReachesIn k t env K u n →
      ∃ k', CEKRetReachesIn k' u
        (match t with
         | .tail => K
         | .bind body => ⟨body, env⟩ :: K
         | .joinCall j => ⟨.tailApp (.var (j + 1)) (.var 0), env⟩ :: K) n) ∧
    (∀ k, CEKRetReachesIn k u
        (match t with
         | .tail => K
         | .bind body => ⟨body, env⟩ :: K
         | .joinCall j => ⟨.tailApp (.var (j + 1)) (.var 0), env⟩ :: K) n →
      ∃ k', k' ≤ k ∧ TargetReachesIn k' t env K u n) := by
  cases t with
  | tail =>
      exact ⟨fun k h => ⟨k, h⟩, fun k h => ⟨k, Nat.le_refl k, h⟩⟩
  | bind body =>
      constructor
      · intro k h; exact ⟨k + 1, k, rfl, h⟩
      · rintro k ⟨k', rfl, h⟩; exact ⟨k', Nat.le_succ k', h⟩
  | joinCall j =>
      constructor
      · rintro k ⟨body, envj, hj, sf, hs, ho⟩
        refine ⟨k + 2, k + 1, rfl, sf, .succ ?_ hs, ho⟩
        simp [CEKStep, cekStep, evalVal, hj]
      · rintro k ⟨k', rfl, sf, hs, ho⟩
        cases hs with
        | zero _ => simp [cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, evalVal, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hstep
            cases hj : env[j]? with
            | none => simp [hj] at hstep
            | some wj =>
                cases wj with
                | nat _ => simp [hj] at hstep
                | clo body envj =>
                    simp only [hj, Option.some.injEq] at hstep
                    subst hstep
                    exact ⟨_, by omega, body, envj, hj, sf, hs', ho⟩

/-- Evaluating an atomic binary operation in `applyTargetComp (.binOp op v₁ v₂) t`. -/
theorem cekReachesIn_applyTargetComp_binOp {op : BinOp} {v₁ v₂ : ANFVal} {t : ANFTarget}
    {env : List CEKVal} {K : List CEKFrame} {n₁ n₂ n : Nat}
    (hv₁ : evalVal env v₁ = some (.nat n₁)) (hv₂ : evalVal env v₂ = some (.nat n₂)) :
    (∀ k, TargetReachesIn k t env K (.nat (op.eval n₁ n₂)) n →
      ∃ k', CEKReachesIn k' ⟨applyTargetComp (.binOp op v₁ v₂) t, env, K⟩ n) ∧
    (∀ k, CEKReachesIn k ⟨applyTargetComp (.binOp op v₁ v₂) t, env, K⟩ n →
      ∃ k', k' ≤ k ∧ TargetReachesIn k' t env K (.nat (op.eval n₁ n₂)) n) := by
  cases t with
  | tail =>
      constructor
      · intro k h
        have hret := (cekReachesIn_ret_iff (v := .var 0) (env := .nat (op.eval n₁ n₂) :: env) rfl).mpr h
        rcases hret with ⟨sf, hs, ho⟩
        exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, applyTargetComp, hv₁, hv₂]) hs, ho⟩
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        cases hs with
        | zero _ => simp [applyTargetComp, cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, applyTargetComp, hv₁, hv₂, Option.some.injEq] at hstep
            subst hstep
            exact ⟨_, Nat.le_succ _,
              (cekReachesIn_ret_iff (v := .var 0) (env := .nat (op.eval n₁ n₂) :: env) rfl).mp
                ⟨sf, hs', ho⟩⟩
  | bind body =>
      constructor
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, applyTargetComp, hv₁, hv₂]) hs, ho⟩
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        cases hs with
        | zero _ => simp [applyTargetComp, cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, applyTargetComp, hv₁, hv₂, Option.some.injEq] at hstep
            subst hstep
            exact ⟨_, Nat.le_succ _, sf, hs', ho⟩
  | joinCall j =>
      constructor
      · rintro k ⟨body, envj, hj, sf, hs, ho⟩
        refine ⟨k + 2, sf,
          .succ (s₂ := ⟨.tailApp (.var (j + 1)) (.var 0), .nat (op.eval n₁ n₂) :: env, K⟩)
            (by simp [CEKStep, cekStep, applyTargetComp, hv₁, hv₂])
            (.succ (by simp [CEKStep, cekStep, evalVal, hj]) hs), ho⟩
      · intro k h
        rcases h with ⟨sf, hs, ho⟩
        cases hs with
        | zero _ => simp [applyTargetComp, cekObservable] at ho
        | succ hstep₁ hs₁ =>
            simp only [CEKStep, cekStep, applyTargetComp, hv₁, hv₂, Option.some.injEq] at hstep₁
            subst hstep₁
            cases hs₁ with
            | zero _ => simp [cekObservable] at ho
            | succ hstep₂ hs₂ =>
                simp only [CEKStep, cekStep, evalVal, List.getElem?_cons_succ,
                  List.getElem?_cons_zero] at hstep₂
                cases hj : env[j]? with
                | none => simp [hj] at hstep₂
                | some wj =>
                    cases wj with
                    | nat _ => simp [hj] at hstep₂
                    | clo body envj =>
                        simp only [hj, Option.some.injEq] at hstep₂
                        subst hstep₂
                        exact ⟨_, by omega, body, envj, hj, sf, hs₂, ho⟩

/-- Helper lemma: for any syntactic source value `v` evaluating under `SrcEnvEval env₁ v w`,
evaluating its atomic ANF form in `env₂` under `SrcEnvSim ρ env₁ env₂` produces a value `u` with
`CEKValSim (trVal w) u`. -/
theorem evalVal_srcVal_sim {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    (hEnv : SrcEnvSim ρ env₁ env₂) :
    (∀ i w, SrcEnvEval env₁ (.var i) w →
      ∃ u, evalVal env₂ (.var (ρ i)) = some u ∧ CEKValSim (trVal w) u) ∧
    (∀ m w, SrcEnvEval env₁ (.natLit m) w →
      ∃ u, evalVal env₂ (.nat m) = some u ∧ CEKValSim (trVal w) u) ∧
    (∀ b w, SrcEnvEval env₁ (.lam b) w →
      ∃ u, evalVal env₂ (.lam (toANF (b.rename (liftRen ρ)))) = some u ∧
        CEKValSim (trVal w) u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i w h
    cases h with
    | var hi => exact hEnv.1 i w hi
  · intro m w h
    cases h
    exact ⟨.nat m, rfl, by simp⟩
  · intro b w h
    cases h
    refine ⟨.clo (toANF (b.rename (liftRen ρ))) env₂, rfl, ?_⟩
    rw [trVal_clo, cekValSim_clo]
    refine ⟨fun i => .var (ρ i), ?_, ?_, ?_⟩
    · rw [toANF_rename, anfRename_eq_subst]
      apply anfSubst_congr
      intro i
      cases i with
      | zero => rfl
      | succ k => simp [liftRen, liftANFSubst, anfValShift, anfValRename, shiftRen]
    · intro i v hi
      simp only [List.getElem?_map] at hi
      cases hget : env₁[i]? with
      | none => simp [hget] at hi
      | some w₀ =>
          simp only [hget, Option.map_some, Option.some.injEq] at hi
          subst hi
          exact hEnv.1 i w₀ hget
    · intro i hi
      simp only [List.getElem?_map] at hi
      cases hget : env₁[i]? with
      | some _ => simp [hget] at hi
      | none => exact hEnv.2 i hget

/-- Helper: extracting `SrcEnvEval` for atomic `var`/`natLit`/`lam` from `evalVal` under
`SrcEnvSim ρ env₁ env₂`. -/
theorem evalVal_srcVal_bwd {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    (hEnv : SrcEnvSim ρ env₁ env₂) :
    (∀ i u, evalVal env₂ (.var (ρ i)) = some u →
      ∃ w, SrcEnvEval env₁ (.var i) w ∧ CEKValSim (trVal w) u) ∧
    (∀ m u, evalVal env₂ (.nat m) = some u →
      ∃ w, SrcEnvEval env₁ (.natLit m) w ∧ CEKValSim (trVal w) u) ∧
    (∀ b u, evalVal env₂ (.lam (toANF (b.rename (liftRen ρ)))) = some u →
      ∃ w, SrcEnvEval env₁ (.lam b) w ∧ CEKValSim (trVal w) u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i u hu
    cases hget : env₁[i]? with
    | none =>
        have hnone := hEnv.2 i hget
        simp [evalVal, hnone] at hu
    | some w =>
        obtain ⟨u', hu', hsim⟩ := hEnv.1 i w hget
        simp only [evalVal] at hu
        rw [hu] at hu'
        injection hu' with hEq; subst hEq
        exact ⟨w, .var hget, hsim⟩
  · intro m u hu
    simp only [evalVal, Option.some.injEq] at hu
    subst hu
    exact ⟨.nat m, .natLit env₁ m, by simp⟩
  · intro b u hu
    simp only [evalVal, Option.some.injEq] at hu
    subst hu
    obtain ⟨u', hu', hsim⟩ := (evalVal_srcVal_sim hEnv).2.2 b (.clo b env₁) (.lam env₁ b)
    simp only [evalVal, Option.some.injEq] at hu'
    subst hu'
    exact ⟨.clo b env₁, .lam env₁ b, hsim⟩

/-- Helper: `CEKValSim (trVal w) u` is preserved when `u` is shifted up by 1 into `u' :: env₂`
(specialized for `var`/`nat`/`lam` in `norm`'s single-non-val cases). -/
theorem evalVal_shift1_srcVal_sim {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    (hEnv : SrcEnvSim ρ env₁ env₂) (x : CEKVal) :
    (∀ i w, SrcEnvEval env₁ (.var i) w →
      ∃ u, evalVal (x :: env₂) (.var (ρ i + 1)) = some u ∧ CEKValSim (trVal w) u) ∧
    (∀ m w, SrcEnvEval env₁ (.natLit m) w →
      ∃ u, evalVal (x :: env₂) (.nat m) = some u ∧ CEKValSim (trVal w) u) ∧
    (∀ b w, SrcEnvEval env₁ (.lam b) w →
      ∃ u, evalVal (x :: env₂) (.lam (anfShift 1 1 (toANF (b.rename (liftRen ρ))))) = some u ∧
        CEKValSim (trVal w) u) := by
  have hEnv' : SrcEnvSim (shiftRen 1 0 ∘ ρ) env₁ (x :: env₂) := hEnv.weaken1 x
  refine ⟨?_, ?_, ?_⟩
  · intro i w h
    simpa [Function.comp, shiftRen] using (evalVal_srcVal_sim hEnv').1 i w h
  · intro m w h
    exact (evalVal_srcVal_sim hEnv').2.1 m w h
  · intro b w h
    have hlam := (evalVal_srcVal_sim hEnv').2.2 b w h
    have heq : anfShift 1 1 (toANF (b.rename (liftRen ρ))) =
        toANF (b.rename (liftRen (shiftRen 1 0 ∘ ρ))) := by
      rw [toANF_rename, toANF_rename, anfShift, anfRename_comp]
      apply anfRename_congr
      intro i
      cases i with
      | zero => rfl
      | succ k => simp [Function.comp, shiftRen, liftRen]
    rwa [heq]

/-- Helper (backward): extracting `SrcEnvEval` for shifted atomic values in `x :: env₂`. -/
theorem evalVal_shift1_srcVal_bwd {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    (hEnv : SrcEnvSim ρ env₁ env₂) (x : CEKVal) :
    (∀ i u, evalVal (x :: env₂) (.var (ρ i + 1)) = some u →
      ∃ w, SrcEnvEval env₁ (.var i) w ∧ CEKValSim (trVal w) u) ∧
    (∀ m u, evalVal (x :: env₂) (.nat m) = some u →
      ∃ w, SrcEnvEval env₁ (.natLit m) w ∧ CEKValSim (trVal w) u) ∧
    (∀ b u, evalVal (x :: env₂) (.lam (anfShift 1 1 (toANF (b.rename (liftRen ρ))))) = some u →
      ∃ w, SrcEnvEval env₁ (.lam b) w ∧ CEKValSim (trVal w) u) := by
  have hEnv' : SrcEnvSim (shiftRen 1 0 ∘ ρ) env₁ (x :: env₂) := hEnv.weaken1 x
  refine ⟨?_, ?_, ?_⟩
  · intro i u hu
    exact (evalVal_srcVal_bwd hEnv').1 i u (by simpa [Function.comp, shiftRen] using hu)
  · intro m u hu
    exact (evalVal_srcVal_bwd hEnv').2.1 m u hu
  · intro b u hu
    have heq : anfShift 1 1 (toANF (b.rename (liftRen ρ))) =
        toANF (b.rename (liftRen (shiftRen 1 0 ∘ ρ))) := by
      rw [toANF_rename, toANF_rename, anfShift, anfRename_comp]
      apply anfRename_congr
      intro i
      cases i with
      | zero => rfl
      | succ k => simp [Function.comp, shiftRen, liftRen]
    rw [heq] at hu
    exact (evalVal_srcVal_bwd hEnv').2.2 b u hu

/-- Forward evaluation of a syntactic value extracted via `srcValToANF?`. -/
theorem evalVal_srcValToANF?_sim {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    {e : SrcExpr} {v : ANFVal} {w : SrcClos}
    (hEnv : SrcEnvSim ρ env₁ env₂) (hv : srcValToANF? (e.rename ρ) = some v)
    (he : SrcEnvEval env₁ e w) :
    ∃ u, evalVal env₂ v = some u ∧ CEKValSim (trVal w) u := by
  cases e with
  | var i =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_srcVal_sim hEnv).1 i w he
  | natLit m =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_srcVal_sim hEnv).2.1 m w he
  | lam b =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_srcVal_sim hEnv).2.2 b w he
  | app _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | binOp _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | if0 _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | letE _ _ => simp [SrcExpr.rename, srcValToANF?] at hv

/-- Forward evaluation of a shifted syntactic value `anfValShift 1 0 v` in `x :: env₂`. -/
theorem evalVal_shift1_srcValToANF?_sim {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    {e : SrcExpr} {v : ANFVal} {w : SrcClos}
    (hEnv : SrcEnvSim ρ env₁ env₂) (x : CEKVal) (hv : srcValToANF? (e.rename ρ) = some v)
    (he : SrcEnvEval env₁ e w) :
    ∃ u, evalVal (x :: env₂) (anfValShift 1 0 v) = some u ∧ CEKValSim (trVal w) u := by
  cases e with
  | var i =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_shift1_srcVal_sim hEnv x).1 i w he
  | natLit m =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_shift1_srcVal_sim hEnv x).2.1 m w he
  | lam b =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; rw [anfValShift_lam_10]
      exact (evalVal_shift1_srcVal_sim hEnv x).2.2 b w he
  | app _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | binOp _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | if0 _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | letE _ _ => simp [SrcExpr.rename, srcValToANF?] at hv

/-- Backward extraction of `SrcEnvEval` from `evalVal env₂ v = some u` when `srcValToANF? (e.rename ρ) = some v`. -/
theorem evalVal_srcValToANF?_bwd {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    {e : SrcExpr} {v : ANFVal} {u : CEKVal}
    (hEnv : SrcEnvSim ρ env₁ env₂) (hv : srcValToANF? (e.rename ρ) = some v)
    (hu : evalVal env₂ v = some u) :
    ∃ w, SrcEnvEval env₁ e w ∧ CEKValSim (trVal w) u := by
  cases e with
  | var i =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_srcVal_bwd hEnv).1 i u hu
  | natLit m =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_srcVal_bwd hEnv).2.1 m u hu
  | lam b =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_srcVal_bwd hEnv).2.2 b u hu
  | app _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | binOp _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | if0 _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | letE _ _ => simp [SrcExpr.rename, srcValToANF?] at hv

/-- Backward extraction of `SrcEnvEval` from a shifted syntactic value `anfValShift 1 0 v` in `x :: env₂`. -/
theorem evalVal_shift1_srcValToANF?_bwd {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
    {e : SrcExpr} {v : ANFVal} {u : CEKVal}
    (hEnv : SrcEnvSim ρ env₁ env₂) (x : CEKVal) (hv : srcValToANF? (e.rename ρ) = some v)
    (hu : evalVal (x :: env₂) (anfValShift 1 0 v) = some u) :
    ∃ w, SrcEnvEval env₁ e w ∧ CEKValSim (trVal w) u := by
  cases e with
  | var i =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_shift1_srcVal_bwd hEnv x).1 i u hu
  | natLit m =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; exact (evalVal_shift1_srcVal_bwd hEnv x).2.1 m u hu
  | lam b =>
      simp only [SrcExpr.rename, srcValToANF?, Option.some.injEq] at hv
      subst hv; rw [anfValShift_lam_10] at hu
      exact (evalVal_shift1_srcVal_bwd hEnv x).2.2 b u hu
  | app _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | binOp _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | if0 _ _ _ => simp [SrcExpr.rename, srcValToANF?] at hv
  | letE _ _ => simp [SrcExpr.rename, srcValToANF?] at hv

/-- **Forward Simulation (`SrcEnvEval → CEK`):** whenever `SrcEnvEval env₁ e w` holds, running
`norm (e.rename ρ) t` in any simulated `CEK` environment `env₂` (`SrcEnvSim ρ env₁ env₂`) delivers
a `CEKValSim`-related value `u` to target `t`. -/
theorem norm_sim_fwd {env₁ : List SrcClos} {e : SrcExpr} {w : SrcClos}
    (heval : SrcEnvEval env₁ e w) :
    ∀ {ρ : Nat → Nat} {env₂ : List CEKVal} {t : ANFTarget} {K : List CEKFrame} {n : Nat},
      SrcEnvSim ρ env₁ env₂ →
      (∀ u, CEKValSim (trVal w) u → ∃ k, TargetReachesIn k t env₂ K u n) →
      CEKReaches ⟨norm (e.rename ρ) t, env₂, K⟩ n := by
  induction heval with
  | var hi =>
      intro ρ env₂ t K n hEnv hcont
      obtain ⟨u, hu, hsim⟩ := hEnv.1 _ _ hi
      obtain ⟨k, ht⟩ := hcont u hsim
      simp only [SrcExpr.rename, norm_var]
      exact (cekReachesIn_applyTargetVal (v := .var (ρ _)) hu).1 k ht
  | natLit _ m =>
      intro ρ env₂ t K n _ hcont
      obtain ⟨k, ht⟩ := hcont (.nat m) (by simp)
      simp only [SrcExpr.rename, norm_natLit]
      exact (cekReachesIn_applyTargetVal (v := .nat m) rfl).1 k ht
  | lam _ body =>
      intro ρ env₂ t K n hEnv hcont
      obtain ⟨u, hu, hsim⟩ := (evalVal_srcVal_sim hEnv).2.2 body _ (.lam _ body)
      obtain ⟨k, ht⟩ := hcont u hsim
      simp only [SrcExpr.rename, norm_lam]
      exact (cekReachesIn_applyTargetVal hu).1 k ht
  | @letE env₁ r b wr w hr hb ihr ihb =>
      intro ρ env₂ t K n hEnv hcont
      simp only [SrcExpr.rename, norm_letE]
      apply ihr hEnv
      intro ur hur
      exact ihb (hEnv.cons hur) (fun u hu => by
        obtain ⟨k, ht⟩ := hcont u hu
        exact ⟨k, (targetReachesIn_shift_iff (extra := [ur]) rfl).mp ht⟩)
  | @if0Zero env₁ c e₁ e₂ w hc h₁ ihc ih₁ =>
      intro ρ env₂ t K n hEnv hcont
      simp only [SrcExpr.rename, norm_if0_eq]
      cases t with
      | tail =>
          cases hvc : srcValToANF? (c.rename ρ) with
          | some vc =>
              obtain ⟨uc, huc, hsim⟩ := evalVal_srcValToANF?_sim hEnv hvc hc
              cases uc with | clo _ _ => simp at hsim | nat m =>
              simp at hsim; subst hsim
              rcases ih₁ hEnv hcont with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, huc]) hs, ho⟩
          | none =>
              apply ihc hEnv
              intro uc huc
              cases uc with | clo _ _ => simp at huc | nat m =>
              simp at huc; subst huc
              have hbr : CEKReaches ⟨norm ((e₁.rename ρ).shift 1 0) .tail, .nat 0 :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                exact ih₁ (hEnv.weaken1 (.nat 0)) hcont
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs, ho⟩
      | joinCall j =>
          cases hvc : srcValToANF? (c.rename ρ) with
          | some vc =>
              obtain ⟨uc, huc, hsim⟩ := evalVal_srcValToANF?_sim hEnv hvc hc
              cases uc with | clo _ _ => simp at hsim | nat m =>
              simp at hsim; subst hsim
              rcases ih₁ hEnv hcont with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, huc]) hs, ho⟩
          | none =>
              apply ihc hEnv
              intro uc huc
              cases uc with | clo _ _ => simp at huc | nat m =>
              simp at huc; subst huc
              have hbr : CEKReaches ⟨norm ((e₁.rename ρ).shift 1 0) (.joinCall (j + 1)),
                  .nat 0 :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                apply ih₁ (hEnv.weaken1 (.nat 0))
                intro u hu
                obtain ⟨k, ht⟩ := hcont u hu
                exact ⟨k, (targetReachesIn_shift_iff (t := .joinCall j)
                  (extra := [.nat 0]) rfl).mp ht⟩
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs, ho⟩
      | bind body =>
          cases hvc : srcValToANF? (c.rename ρ) with
          | some vc =>
              obtain ⟨uc, huc, hsim⟩ :=
                evalVal_shift1_srcValToANF?_sim hEnv (.clo body env₂) hvc hc
              cases uc with | clo _ _ => simp at hsim | nat m =>
              simp at hsim; subst hsim
              have hbr : CEKReaches ⟨norm ((e₁.rename ρ).shift 1 0) (.joinCall 0),
                  .clo body env₂ :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                apply ih₁ (hEnv.weaken1 (.clo body env₂))
                intro u hu
                obtain ⟨k, ht⟩ := hcont u hu
                exact ⟨k, body, env₂, rfl, ht⟩
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 2, sf,
                .succ (s₂ := ⟨.if0 (anfValShift 1 0 vc)
                    (norm ((e₁.rename ρ).shift 1 0) (.joinCall 0))
                    (norm ((e₂.rename ρ).shift 1 0) (.joinCall 0)),
                    .clo body env₂ :: env₂, K⟩)
                  (by simp [CEKStep, cekStep, evalVal])
                  (.succ (by simp [CEKStep, cekStep, huc]) hs), ho⟩
          | none =>
              apply ihc hEnv
              intro uc huc
              cases uc with | clo _ _ => simp at huc | nat m =>
              simp at huc; subst huc
              have hbr : CEKReaches ⟨norm ((e₁.rename ρ).shift 2 0) (.joinCall 0),
                  .clo (anfShift 1 1 body) (.nat 0 :: env₂) :: .nat 0 :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                apply ih₁ (hEnv.weaken2 _ _)
                intro u hu
                obtain ⟨k, ht⟩ := hcont u hu
                refine ⟨k, anfShift 1 1 body, .nat 0 :: env₂, rfl, ?_⟩
                exact (cek_shift_reachesIn_iff (pre := [u]) (extra := [.nat 0]) rfl).mp ht
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 2, sf,
                .succ (s₂ := ⟨.if0 (.var 1)
                    (norm ((e₁.rename ρ).shift 2 0) (.joinCall 0))
                    (norm ((e₂.rename ρ).shift 2 0) (.joinCall 0)),
                    .clo (anfShift 1 1 body) (.nat 0 :: env₂) :: .nat 0 :: env₂, K⟩)
                  (by simp [CEKStep, cekStep, evalVal])
                  (.succ (by simp [CEKStep, cekStep, evalVal]) hs), ho⟩
  | @if0Succ env₁ c e₁ e₂ m w hc h₂ ihc ih₂ =>
      intro ρ env₂ t K n hEnv hcont
      simp only [SrcExpr.rename, norm_if0_eq]
      cases t with
      | tail =>
          cases hvc : srcValToANF? (c.rename ρ) with
          | some vc =>
              obtain ⟨uc, huc, hsim⟩ := evalVal_srcValToANF?_sim hEnv hvc hc
              cases uc with | clo _ _ => simp at hsim | nat m' =>
              simp at hsim; subst hsim
              rcases ih₂ hEnv hcont with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, huc]) hs, ho⟩
          | none =>
              apply ihc hEnv
              intro uc huc
              cases uc with | clo _ _ => simp at huc | nat m' =>
              simp at huc; subst huc
              have hbr : CEKReaches ⟨norm ((e₂.rename ρ).shift 1 0) .tail,
                  .nat (m + 1) :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                exact ih₂ (hEnv.weaken1 (.nat (m + 1))) hcont
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs, ho⟩
      | joinCall j =>
          cases hvc : srcValToANF? (c.rename ρ) with
          | some vc =>
              obtain ⟨uc, huc, hsim⟩ := evalVal_srcValToANF?_sim hEnv hvc hc
              cases uc with | clo _ _ => simp at hsim | nat m' =>
              simp at hsim; subst hsim
              rcases ih₂ hEnv hcont with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, huc]) hs, ho⟩
          | none =>
              apply ihc hEnv
              intro uc huc
              cases uc with | clo _ _ => simp at huc | nat m' =>
              simp at huc; subst huc
              have hbr : CEKReaches ⟨norm ((e₂.rename ρ).shift 1 0) (.joinCall (j + 1)),
                  .nat (m + 1) :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                apply ih₂ (hEnv.weaken1 (.nat (m + 1)))
                intro u hu
                obtain ⟨k, ht⟩ := hcont u hu
                exact ⟨k, (targetReachesIn_shift_iff (t := .joinCall j)
                  (extra := [.nat (m + 1)]) rfl).mp ht⟩
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs, ho⟩
      | bind body =>
          cases hvc : srcValToANF? (c.rename ρ) with
          | some vc =>
              obtain ⟨uc, huc, hsim⟩ :=
                evalVal_shift1_srcValToANF?_sim hEnv (.clo body env₂) hvc hc
              cases uc with | clo _ _ => simp at hsim | nat m' =>
              simp at hsim; subst hsim
              have hbr : CEKReaches ⟨norm ((e₂.rename ρ).shift 1 0) (.joinCall 0),
                  .clo body env₂ :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                apply ih₂ (hEnv.weaken1 (.clo body env₂))
                intro u hu
                obtain ⟨k, ht⟩ := hcont u hu
                exact ⟨k, body, env₂, rfl, ht⟩
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 2, sf,
                .succ (s₂ := ⟨.if0 (anfValShift 1 0 vc)
                    (norm ((e₁.rename ρ).shift 1 0) (.joinCall 0))
                    (norm ((e₂.rename ρ).shift 1 0) (.joinCall 0)),
                    .clo body env₂ :: env₂, K⟩)
                  (by simp [CEKStep, cekStep, evalVal])
                  (.succ (by simp [CEKStep, cekStep, huc]) hs), ho⟩
          | none =>
              apply ihc hEnv
              intro uc huc
              cases uc with | clo _ _ => simp at huc | nat m' =>
              simp at huc; subst huc
              have hbr : CEKReaches ⟨norm ((e₂.rename ρ).shift 2 0) (.joinCall 0),
                  .clo (anfShift 1 1 body) (.nat (m + 1) :: env₂) :: .nat (m + 1) :: env₂, K⟩ n := by
                rw [SrcExpr.shift, SrcExpr.rename_comp]
                apply ih₂ (hEnv.weaken2 _ _)
                intro u hu
                obtain ⟨k, ht⟩ := hcont u hu
                refine ⟨k, anfShift 1 1 body, .nat (m + 1) :: env₂, rfl, ?_⟩
                exact (cek_shift_reachesIn_iff (pre := [u]) (extra := [.nat (m + 1)]) rfl).mp ht
              rcases hbr with ⟨k, sf, hs, ho⟩
              exact ⟨k + 2, sf,
                .succ (s₂ := ⟨.if0 (.var 1)
                    (norm ((e₁.rename ρ).shift 2 0) (.joinCall 0))
                    (norm ((e₂.rename ρ).shift 2 0) (.joinCall 0)),
                    .clo (anfShift 1 1 body) (.nat (m + 1) :: env₂) :: .nat (m + 1) :: env₂, K⟩)
                  (by simp [CEKStep, cekStep, evalVal])
                  (.succ (by simp [CEKStep, cekStep, evalVal]) hs), ho⟩
  | @binOp env₁ op e₁ e₂ n₁ n₂ h₁ h₂ ih₁ ih₂ =>
      intro ρ env₂ t K n hEnv hcont
      have hcont' : ∃ k, TargetReachesIn k t env₂ K (.nat (op.eval n₁ n₂)) n :=
        hcont (.nat (op.eval n₁ n₂)) (by simp)
      simp only [SrcExpr.rename, norm_binOp_eq]
      cases hv₁ : srcValToANF? (e₁.rename ρ) with
      | some v₁ =>
          cases hv₂ : srcValToANF? (e₂.rename ρ) with
          | some v₂ =>
              obtain ⟨u₁, hu₁, hs₁⟩ := evalVal_srcValToANF?_sim hEnv hv₁ h₁
              obtain ⟨u₂, hu₂, hs₂⟩ := evalVal_srcValToANF?_sim hEnv hv₂ h₂
              cases u₁ with | clo _ _ => simp at hs₁ | nat m₁ =>
              cases u₂ with | clo _ _ => simp at hs₂ | nat m₂ =>
              simp at hs₁ hs₂; subst hs₁; subst hs₂
              obtain ⟨k, ht⟩ := hcont'
              exact (cekReachesIn_applyTargetComp_binOp hu₁ hu₂).1 k ht
          | none =>
              apply ih₂ hEnv
              intro u₂ hu₂
              cases u₂ with | clo _ _ => simp at hu₂ | nat m₂ =>
              simp at hu₂; subst hu₂
              obtain ⟨u₁, hu₁, hs₁⟩ := evalVal_shift1_srcValToANF?_sim hEnv (.nat n₂) hv₁ h₁
              cases u₁ with | clo _ _ => simp at hs₁ | nat m₁ =>
              simp at hs₁; subst hs₁
              obtain ⟨k, ht⟩ := hcont'
              have ht' := (targetReachesIn_shift_iff (extra := [.nat n₂]) rfl).mp ht
              exact (cekReachesIn_applyTargetComp_binOp hu₁ (v₂ := .var 0) rfl).1 k ht'
      | none =>
          cases hv₂ : srcValToANF? (e₂.rename ρ) with
          | some v₂ =>
              apply ih₁ hEnv
              intro u₁ hu₁
              cases u₁ with | clo _ _ => simp at hu₁ | nat m₁ =>
              simp at hu₁; subst hu₁
              obtain ⟨u₂, hu₂, hs₂⟩ := evalVal_shift1_srcValToANF?_sim hEnv (.nat n₁) hv₂ h₂
              cases u₂ with | clo _ _ => simp at hs₂ | nat m₂ =>
              simp at hs₂; subst hs₂
              obtain ⟨k, ht⟩ := hcont'
              have ht' := (targetReachesIn_shift_iff (extra := [.nat n₁]) rfl).mp ht
              exact (cekReachesIn_applyTargetComp_binOp (v₁ := .var 0) rfl hu₂).1 k ht'
          | none =>
              apply ih₁ hEnv
              intro u₁ hu₁
              cases u₁ with | clo _ _ => simp at hu₁ | nat m₁ =>
              simp at hu₁; subst hu₁
              rw [SrcExpr.shift, SrcExpr.rename_comp]
              apply ih₂ (hEnv.weaken1 (.nat n₁))
              intro u₂ hu₂
              cases u₂ with | clo _ _ => simp at hu₂ | nat m₂ =>
              simp at hu₂; subst hu₂
              obtain ⟨k, ht⟩ := hcont'
              have ht' := (targetReachesIn_shift_iff (extra := [.nat n₂, .nat n₁]) rfl).mp ht
              exact (cekReachesIn_applyTargetComp_binOp (v₁ := .var 1) (v₂ := .var 0) rfl rfl).1 k ht'
  | @app env₁ fnEnv e₁ e₂ fnBody w₂ w h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      intro ρ env₂ t K n hEnv hcont
      have hCall : ∀ (envC : List CEKVal) (tC : ANFTarget) (v₁ v₂ : ANFVal) (u₁ u₂ : CEKVal),
          evalVal envC v₁ = some u₁ →
          evalVal envC v₂ = some u₂ →
          CEKValSim (trVal (.clo fnBody fnEnv)) u₁ →
          CEKValSim (trVal w₂) u₂ →
          (∀ u, CEKValSim (trVal w) u → ∃ k, TargetReachesIn k tC envC K u n) →
          CEKReaches ⟨applyTargetComp (.app v₁ v₂) tC, envC, K⟩ n := by
        intro envC tC v₁ v₂ u₁ u₂ hv₁ hv₂ hs₁ hs₂ hcontC
        rw [trVal_clo] at hs₁
        cases tC with
        | tail =>
            have h0 := ih₃ (ρ := id) (t := .tail) (K := K) (env₂ := (w₂ :: fnEnv).map trVal)
              (srcEnvSim_map_id (w₂ :: fnEnv)) (fun u hu => by
                obtain ⟨k, ht⟩ := hcontC u hu
                exact (targetReachesIn_of_app_frame (t := .tail)).1 k ht)
            rw [SrcExpr.rename_id] at h0
            rcases h0 with ⟨k, hreach⟩
            exact ⟨k + 1, (cekReachesIn_applyTargetComp_app (t := .tail) hv₁ hv₂ hs₁).1
              k (trVal w₂) hs₂ hreach⟩
        | bind body =>
            have h0 := ih₃ (ρ := id) (t := .tail) (K := ⟨body, envC⟩ :: K)
              (env₂ := (w₂ :: fnEnv).map trVal)
              (srcEnvSim_map_id (w₂ :: fnEnv)) (fun u hu => by
                obtain ⟨k, ht⟩ := hcontC u hu
                exact (targetReachesIn_of_app_frame (t := .bind body)).1 k ht)
            rw [SrcExpr.rename_id] at h0
            rcases h0 with ⟨k, hreach⟩
            exact ⟨k + 1, (cekReachesIn_applyTargetComp_app (t := .bind body) hv₁ hv₂ hs₁).1
              k (trVal w₂) hs₂ hreach⟩
        | joinCall j =>
            have h0 := ih₃ (ρ := id) (t := .tail)
              (K := ⟨.tailApp (.var (j + 1)) (.var 0), envC⟩ :: K)
              (env₂ := (w₂ :: fnEnv).map trVal)
              (srcEnvSim_map_id (w₂ :: fnEnv)) (fun u hu => by
                obtain ⟨k, ht⟩ := hcontC u hu
                exact (targetReachesIn_of_app_frame (t := .joinCall j)).1 k ht)
            rw [SrcExpr.rename_id] at h0
            rcases h0 with ⟨k, hreach⟩
            exact ⟨k + 1, (cekReachesIn_applyTargetComp_app (t := .joinCall j) hv₁ hv₂ hs₁).1
              k (trVal w₂) hs₂ hreach⟩
      simp only [SrcExpr.rename, norm_app_eq]
      cases hv₁ : srcValToANF? (e₁.rename ρ) with
      | some v₁ =>
          cases hv₂ : srcValToANF? (e₂.rename ρ) with
          | some v₂ =>
              obtain ⟨u₁, hu₁, hs₁⟩ := evalVal_srcValToANF?_sim hEnv hv₁ h₁
              obtain ⟨u₂, hu₂, hs₂⟩ := evalVal_srcValToANF?_sim hEnv hv₂ h₂
              exact hCall env₂ t v₁ v₂ u₁ u₂ hu₁ hu₂ hs₁ hs₂ hcont
          | none =>
              apply ih₂ hEnv
              intro u₂ hu₂
              obtain ⟨u₁, hu₁, hs₁⟩ := evalVal_shift1_srcValToANF?_sim hEnv u₂ hv₁ h₁
              exact hCall (u₂ :: env₂) (t.shift 1) (anfValShift 1 0 v₁) (.var 0) u₁ u₂
                hu₁ rfl hs₁ hu₂ (fun u hu => by
                  obtain ⟨k, ht⟩ := hcont u hu
                  exact ⟨k, (targetReachesIn_shift_iff (extra := [u₂]) rfl).mp ht⟩)
      | none =>
          cases hv₂ : srcValToANF? (e₂.rename ρ) with
          | some v₂ =>
              apply ih₁ hEnv
              intro u₁ hu₁
              obtain ⟨u₂, hu₂, hs₂⟩ := evalVal_shift1_srcValToANF?_sim hEnv u₁ hv₂ h₂
              exact hCall (u₁ :: env₂) (t.shift 1) (.var 0) (anfValShift 1 0 v₂) u₁ u₂
                rfl hu₂ hu₁ hs₂ (fun u hu => by
                  obtain ⟨k, ht⟩ := hcont u hu
                  exact ⟨k, (targetReachesIn_shift_iff (extra := [u₁]) rfl).mp ht⟩)
          | none =>
              apply ih₁ hEnv
              intro u₁ hu₁
              rw [SrcExpr.shift, SrcExpr.rename_comp]
              apply ih₂ (hEnv.weaken1 u₁)
              intro u₂ hu₂
              exact hCall (u₂ :: u₁ :: env₂) (t.shift 2) (.var 1) (.var 0) u₁ u₂
                rfl rfl hu₁ hu₂ (fun u hu => by
                  obtain ⟨k, ht⟩ := hcont u hu
                  exact ⟨k, (targetReachesIn_shift_iff (extra := [u₂, u₁]) rfl).mp ht⟩)

/-- **Backward Simulation (`CEK → SrcEnvEval`):** proved by strong lexicographic induction on
`(k, srcSize e)`: if `(norm (e.rename ρ) t, env₂, K)` reaches observable `n` in `k` `CEK` steps
under `SrcEnvSim ρ env₁ env₂`, then `e` evaluates under `SrcEnvEval env₁ e w` to some closure `w`
whose `CEKValSim`-related image `u` drives target `t` to `n` in `≤ k` steps. -/
theorem norm_sim_bwd (k : Nat) :
    ∀ (s : Nat) (e : SrcExpr), srcSize e ≤ s →
    ∀ {ρ : Nat → Nat} {env₁ : List SrcClos} {env₂ : List CEKVal}
      {t : ANFTarget} {K : List CEKFrame} {n : Nat},
      SrcEnvSim ρ env₁ env₂ →
      CEKReachesIn k ⟨norm (e.rename ρ) t, env₂, K⟩ n →
      ∃ w u k', k' ≤ k ∧ SrcEnvEval env₁ e w ∧ CEKValSim (trVal w) u ∧
        TargetReachesIn k' t env₂ K u n := by
  induction k using Nat.strongRecOn with
  | ind k ihK =>
      intro s
      induction s with
      | zero =>
          intro e hs
          have := srcSize_pos e; omega
      | succ s ihS =>
          intro e hs ρ env₁ env₂ t K n hEnv hreach
          have hrunBwd : ∀ {k₀ : Nat} {e' : SrcExpr} {ρ' : Nat → Nat}
              {env₁' : List SrcClos} {env₂' : List CEKVal} {t' : ANFTarget},
              k₀ ≤ k → srcSize e' ≤ s → SrcEnvSim ρ' env₁' env₂' →
              CEKReachesIn k₀ ⟨norm (e'.rename ρ') t', env₂', K⟩ n →
              ∃ w u k', k' ≤ k₀ ∧ SrcEnvEval env₁' e' w ∧ CEKValSim (trVal w) u ∧
                TargetReachesIn k' t' env₂' K u n := by
            intro k₀ e' ρ' env₁' env₂' t' hk₀ hse' hE' hr'
            by_cases hlt : k₀ < k
            · exact ihK k₀ hlt (srcSize e') e' (Nat.le_refl _) hE' hr'
            · have heq : k₀ = k := by omega
              subst heq; exact ihS e' hse' hE' hr'
          cases e with
          | var i =>
              simp only [SrcExpr.rename, norm_var] at hreach
              cases hv : evalVal env₂ (.var (ρ i)) with
              | none =>
                  rcases hreach with ⟨sf, hst, ho⟩
                  cases hst with
                  | zero _ =>
                      cases t with
                      | tail => cases K <;> simp [applyTargetVal, cekObservable, hv] at ho
                      | bind _ => simp [applyTargetVal, cekObservable] at ho
                      | joinCall _ => simp [applyTargetVal, cekObservable] at ho
                  | succ hstep _ =>
                      cases t with
                      | tail => cases K <;> simp [CEKStep, cekStep, applyTargetVal, hv] at hstep
                      | bind _ => simp [CEKStep, cekStep, applyTargetVal, hv] at hstep
                      | joinCall j =>
                          simp only [CEKStep, cekStep, applyTargetVal, hv] at hstep
                          cases hj : env₂[j]? with
                          | none => simp [evalVal, hj] at hstep
                          | some wj => cases wj <;> simp [evalVal, hj] at hstep
              | some u =>
                  obtain ⟨w, hw, hsim⟩ := (evalVal_srcVal_bwd hEnv).1 i u hv
                  obtain ⟨k', hle, ht⟩ := (cekReachesIn_applyTargetVal hv).2 k hreach
                  exact ⟨w, u, k', hle, hw, hsim, ht⟩
          | natLit m =>
              simp only [SrcExpr.rename, norm_natLit] at hreach
              obtain ⟨k', hle, ht⟩ := (cekReachesIn_applyTargetVal (v := .nat m) rfl).2 k hreach
              exact ⟨.nat m, .nat m, k', hle, .natLit env₁ m, by simp, ht⟩
          | lam b =>
              simp only [SrcExpr.rename, norm_lam] at hreach
              obtain ⟨w, hw, hsim⟩ := (evalVal_srcVal_bwd hEnv).2.2 b _ rfl
              obtain ⟨k', hle, ht⟩ := (cekReachesIn_applyTargetVal rfl).2 k hreach
              exact ⟨w, _, k', hle, hw, hsim, ht⟩
          | letE r b =>
              simp only [SrcExpr.rename, norm_letE] at hreach
              have hszr : srcSize r ≤ s := by simp [srcSize] at hs; omega
              have hszb : srcSize b ≤ s := by simp [srcSize] at hs; omega
              obtain ⟨wr, ur, kr, hler, hwr, hsur, htr⟩ :=
                hrunBwd (Nat.le_refl k) hszr hEnv hreach
              obtain ⟨w, u, kb, hleb, hwb, hsu, htb⟩ :=
                hrunBwd hler hszb (hEnv.cons hsur) htr
              exact ⟨w, u, kb, by omega, .letE hwr hwb, hsu,
                (targetReachesIn_shift_iff (extra := [ur]) rfl).mpr htb⟩
          | if0 c e₁ e₂ =>
              have hszC : srcSize c ≤ s := by simp [srcSize] at hs; omega
              have hsz1 : srcSize e₁ ≤ s := by simp [srcSize] at hs; omega
              have hsz2 : srcSize e₂ ≤ s := by simp [srcSize] at hs; omega
              simp only [SrcExpr.rename, norm_if0_eq] at hreach
              cases t with
              | tail =>
                  cases hvc : srcValToANF? (c.rename ρ) with
                  | some vc =>
                      simp only [hvc] at hreach
                      rcases hreach with ⟨sf, hst, ho⟩
                      cases hst with
                      | zero _ => simp [cekObservable] at ho
                      | succ hstep hs' =>
                          simp only [CEKStep, cekStep] at hstep
                          cases hv : evalVal env₂ vc with
                          | none => simp [hv] at hstep
                          | some uc =>
                              cases uc with
                              | clo _ _ => simp [hv] at hstep
                              | nat m =>
                                  obtain ⟨wc, hwcEval, hwcSim⟩ :=
                                    evalVal_srcValToANF?_bwd hEnv hvc hv
                                  cases wc with
                                  | clo _ _ => rw [trVal_clo] at hwcSim; simp at hwcSim
                                  | nat m₀ =>
                                      simp at hwcSim; subst hwcSim
                                      cases m₀ with
                                      | zero =>
                                          simp only [hv, Option.some.injEq] at hstep; subst hstep
                                          obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                            hrunBwd (Nat.le_of_lt (Nat.lt_succ_self _)) hsz1 hEnv
                                              ⟨sf, hs', ho⟩
                                          exact ⟨w, u, k', by omega, .if0Zero hwcEval hw, hsu, ht⟩
                                      | succ m' =>
                                          simp only [hv, Option.some.injEq] at hstep; subst hstep
                                          obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                            hrunBwd (Nat.le_of_lt (Nat.lt_succ_self _)) hsz2 hEnv
                                              ⟨sf, hs', ho⟩
                                          exact ⟨w, u, k', by omega, .if0Succ hwcEval hw, hsu, ht⟩
                  | none =>
                      simp only [hvc] at hreach
                      obtain ⟨wc, uc, kc, hlec, hwcEval, hwcSim, htc⟩ :=
                        hrunBwd (Nat.le_refl k) hszC hEnv hreach
                      rcases htc with ⟨sf, hst, ho⟩
                      cases hst with
                      | zero _ => simp [cekObservable] at ho
                      | @succ k'' _ _ _ hstep hs' =>
                          simp only [CEKStep, cekStep, evalVal, List.getElem?_cons_zero] at hstep
                          cases uc with
                          | clo _ _ => simp at hstep
                          | nat m =>
                              cases wc with
                              | clo _ _ => rw [trVal_clo] at hwcSim; simp at hwcSim
                              | nat m₀ =>
                                  simp at hwcSim; subst hwcSim
                                  cases m₀ with
                                  | zero =>
                                      simp only [Option.some.injEq] at hstep; subst hstep
                                      have hr1 : CEKReachesIn k''
                                          ⟨norm (e₁.rename (shiftRen 1 0 ∘ ρ)) .tail,
                                            .nat 0 :: env₂, K⟩ n :=
                                        ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs', ho⟩
                                      obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                        hrunBwd (by omega) hsz1 (hEnv.weaken1 (.nat 0)) hr1
                                      exact ⟨w, u, k', by omega, .if0Zero hwcEval hw, hsu, ht⟩
                                  | succ m' =>
                                      simp only [Option.some.injEq] at hstep; subst hstep
                                      have hr2 : CEKReachesIn k''
                                          ⟨norm (e₂.rename (shiftRen 1 0 ∘ ρ)) .tail,
                                            .nat (m' + 1) :: env₂, K⟩ n :=
                                        ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs', ho⟩
                                      obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                        hrunBwd (by omega) hsz2 (hEnv.weaken1 (.nat (m' + 1))) hr2
                                      exact ⟨w, u, k', by omega, .if0Succ hwcEval hw, hsu, ht⟩
              | joinCall j =>
                  cases hvc : srcValToANF? (c.rename ρ) with
                  | some vc =>
                      simp only [hvc] at hreach
                      rcases hreach with ⟨sf, hst, ho⟩
                      cases hst with
                      | zero _ => simp [cekObservable] at ho
                      | succ hstep hs' =>
                          simp only [CEKStep, cekStep] at hstep
                          cases hv : evalVal env₂ vc with
                          | none => simp [hv] at hstep
                          | some uc =>
                              cases uc with
                              | clo _ _ => simp [hv] at hstep
                              | nat m =>
                                  obtain ⟨wc, hwcEval, hwcSim⟩ :=
                                    evalVal_srcValToANF?_bwd hEnv hvc hv
                                  cases wc with
                                  | clo _ _ => rw [trVal_clo] at hwcSim; simp at hwcSim
                                  | nat m₀ =>
                                      simp at hwcSim; subst hwcSim
                                      cases m₀ with
                                      | zero =>
                                          simp only [hv, Option.some.injEq] at hstep; subst hstep
                                          obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                            hrunBwd (Nat.le_of_lt (Nat.lt_succ_self _)) hsz1 hEnv
                                              ⟨sf, hs', ho⟩
                                          exact ⟨w, u, k', by omega, .if0Zero hwcEval hw, hsu, ht⟩
                                      | succ m' =>
                                          simp only [hv, Option.some.injEq] at hstep; subst hstep
                                          obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                            hrunBwd (Nat.le_of_lt (Nat.lt_succ_self _)) hsz2 hEnv
                                              ⟨sf, hs', ho⟩
                                          exact ⟨w, u, k', by omega, .if0Succ hwcEval hw, hsu, ht⟩
                  | none =>
                      simp only [hvc] at hreach
                      obtain ⟨wc, uc, kc, hlec, hwcEval, hwcSim, htc⟩ :=
                        hrunBwd (Nat.le_refl k) hszC hEnv hreach
                      rcases htc with ⟨sf, hst, ho⟩
                      cases hst with
                      | zero _ => simp [cekObservable] at ho
                      | @succ k'' _ _ _ hstep hs' =>
                          simp only [CEKStep, cekStep, evalVal, List.getElem?_cons_zero] at hstep
                          cases uc with
                          | clo _ _ => simp at hstep
                          | nat m =>
                              cases wc with
                              | clo _ _ => rw [trVal_clo] at hwcSim; simp at hwcSim
                              | nat m₀ =>
                                  simp at hwcSim; subst hwcSim
                                  cases m₀ with
                                  | zero =>
                                      simp only [Option.some.injEq] at hstep; subst hstep
                                      have hr1 : CEKReachesIn k''
                                          ⟨norm (e₁.rename (shiftRen 1 0 ∘ ρ)) (.joinCall (j + 1)),
                                            .nat 0 :: env₂, K⟩ n :=
                                        ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs', ho⟩
                                      obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                        hrunBwd (by omega) hsz1 (hEnv.weaken1 (.nat 0)) hr1
                                      exact ⟨w, u, k', by omega, .if0Zero hwcEval hw, hsu,
                                        (targetReachesIn_shift_iff (t := .joinCall j)
                                          (extra := [.nat 0]) rfl).mpr ht⟩
                                  | succ m' =>
                                      simp only [Option.some.injEq] at hstep; subst hstep
                                      have hr2 : CEKReachesIn k''
                                          ⟨norm (e₂.rename (shiftRen 1 0 ∘ ρ)) (.joinCall (j + 1)),
                                            .nat (m' + 1) :: env₂, K⟩ n :=
                                        ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs', ho⟩
                                      obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                        hrunBwd (by omega) hsz2 (hEnv.weaken1 (.nat (m' + 1))) hr2
                                      exact ⟨w, u, k', by omega, .if0Succ hwcEval hw, hsu,
                                        (targetReachesIn_shift_iff (t := .joinCall j)
                                          (extra := [.nat (m' + 1)]) rfl).mpr ht⟩
              | bind body =>
                  cases hvc : srcValToANF? (c.rename ρ) with
                  | some vc =>
                      simp only [hvc] at hreach
                      rcases hreach with ⟨sf, hst, ho⟩
                      cases hst with
                      | zero _ => simp [cekObservable] at ho
                      | succ hstep₁ hs₁ =>
                          simp only [CEKStep, cekStep, evalVal, Option.some.injEq] at hstep₁
                          subst hstep₁
                          cases hs₁ with
                          | zero _ => simp [cekObservable] at ho
                          | @succ k'' _ _ _ hstep₂ hs₂ =>
                              simp only [CEKStep, cekStep] at hstep₂
                              cases hv : evalVal (.clo body env₂ :: env₂) (anfValShift 1 0 vc) with
                              | none => simp [hv] at hstep₂
                              | some uc =>
                                  cases uc with
                                  | clo _ _ => simp [hv] at hstep₂
                                  | nat m =>
                                      obtain ⟨wc, hwcEval, hwcSim⟩ :=
                                        evalVal_shift1_srcValToANF?_bwd hEnv (.clo body env₂) hvc hv
                                      cases wc with
                                      | clo _ _ => rw [trVal_clo] at hwcSim; simp at hwcSim
                                      | nat m₀ =>
                                          simp at hwcSim; subst hwcSim
                                          cases m₀ with
                                          | zero =>
                                              simp only [hv, Option.some.injEq] at hstep₂
                                              subst hstep₂
                                              have hr1 : CEKReachesIn k''
                                                  ⟨norm (e₁.rename (shiftRen 1 0 ∘ ρ))
                                                    (.joinCall 0),
                                                    .clo body env₂ :: env₂, K⟩ n :=
                                                ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs₂, ho⟩
                                              obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                                hrunBwd (by omega) hsz1
                                                  (hEnv.weaken1 (.clo body env₂)) hr1
                                              rcases ht with ⟨bj, ej, hj, hrb⟩
                                              simp only [List.getElem?_cons_zero, Option.some.injEq,
                                                CEKVal.clo.injEq] at hj
                                              rcases hj with ⟨rfl, rfl⟩
                                              exact ⟨w, u, k', by omega, .if0Zero hwcEval hw,
                                                hsu, hrb⟩
                                          | succ m' =>
                                              simp only [hv, Option.some.injEq] at hstep₂
                                              subst hstep₂
                                              have hr2 : CEKReachesIn k''
                                                  ⟨norm (e₂.rename (shiftRen 1 0 ∘ ρ))
                                                    (.joinCall 0),
                                                    .clo body env₂ :: env₂, K⟩ n :=
                                                ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs₂, ho⟩
                                              obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                                hrunBwd (by omega) hsz2
                                                  (hEnv.weaken1 (.clo body env₂)) hr2
                                              rcases ht with ⟨bj, ej, hj, hrb⟩
                                              simp only [List.getElem?_cons_zero, Option.some.injEq,
                                                CEKVal.clo.injEq] at hj
                                              rcases hj with ⟨rfl, rfl⟩
                                              exact ⟨w, u, k', by omega, .if0Succ hwcEval hw,
                                                hsu, hrb⟩
                  | none =>
                      simp only [hvc] at hreach
                      obtain ⟨wc, uc, kc, hlec, hwcEval, hwcSim, htc⟩ :=
                        hrunBwd (Nat.le_refl k) hszC hEnv hreach
                      rcases htc with ⟨sf, hst, ho⟩
                      cases hst with
                      | zero _ => simp [cekObservable] at ho
                      | succ hstep₁ hs₁ =>
                          simp only [CEKStep, cekStep, evalVal, Option.some.injEq] at hstep₁
                          subst hstep₁
                          cases hs₁ with
                          | zero _ => simp [cekObservable] at ho
                          | @succ k'' _ _ _ hstep₂ hs₂ =>
                              simp only [CEKStep, cekStep, evalVal, List.getElem?_cons_succ,
                                List.getElem?_cons_zero] at hstep₂
                              cases uc with
                              | clo _ _ => simp at hstep₂
                              | nat m =>
                                  cases wc with
                                  | clo _ _ => rw [trVal_clo] at hwcSim; simp at hwcSim
                                  | nat m₀ =>
                                      simp at hwcSim; subst hwcSim
                                      cases m₀ with
                                      | zero =>
                                          simp only [Option.some.injEq] at hstep₂; subst hstep₂
                                          have hr1 : CEKReachesIn k''
                                              ⟨norm (e₁.rename (shiftRen 2 0 ∘ ρ)) (.joinCall 0),
                                                .clo (anfShift 1 1 body) (.nat 0 :: env₂) ::
                                                  .nat 0 :: env₂, K⟩ n :=
                                            ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs₂, ho⟩
                                          obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                            hrunBwd (by omega) hsz1 (hEnv.weaken2 _ _) hr1
                                          rcases ht with ⟨bj, ej, hj, hrb⟩
                                          simp only [List.getElem?_cons_zero, Option.some.injEq,
                                            CEKVal.clo.injEq] at hj
                                          rcases hj with ⟨rfl, rfl⟩
                                          exact ⟨w, u, k', by omega, .if0Zero hwcEval hw, hsu,
                                            (cek_shift_reachesIn_iff (pre := [u])
                                              (extra := [.nat 0]) rfl).mpr hrb⟩
                                      | succ m' =>
                                          simp only [Option.some.injEq] at hstep₂; subst hstep₂
                                          have hr2 : CEKReachesIn k''
                                              ⟨norm (e₂.rename (shiftRen 2 0 ∘ ρ)) (.joinCall 0),
                                                .clo (anfShift 1 1 body) (.nat (m' + 1) :: env₂) ::
                                                  .nat (m' + 1) :: env₂, K⟩ n :=
                                            ⟨sf, by simpa [SrcExpr.shift, SrcExpr.rename_comp] using hs₂, ho⟩
                                          obtain ⟨w, u, k', hle, hw, hsu, ht⟩ :=
                                            hrunBwd (by omega) hsz2 (hEnv.weaken2 _ _) hr2
                                          rcases ht with ⟨bj, ej, hj, hrb⟩
                                          simp only [List.getElem?_cons_zero, Option.some.injEq,
                                            CEKVal.clo.injEq] at hj
                                          rcases hj with ⟨rfl, rfl⟩
                                          exact ⟨w, u, k', by omega, .if0Succ hwcEval hw, hsu,
                                            (cek_shift_reachesIn_iff (pre := [u])
                                              (extra := [.nat (m' + 1)]) rfl).mpr hrb⟩
          | binOp op e₁ e₂ =>
              have hsz1 : srcSize e₁ ≤ s := by simp [srcSize] at hs; omega
              have hsz2 : srcSize e₂ ≤ s := by simp [srcSize] at hs; omega
              have hBinStep : ∀ {k₀ : Nat} {v₁ v₂ : ANFVal} {envC : List CEKVal} {tC : ANFTarget},
                  CEKReachesIn k₀ ⟨applyTargetComp (.binOp op v₁ v₂) tC, envC, K⟩ n →
                  ∃ n₁ n₂ k', k' ≤ k₀ ∧
                    evalVal envC v₁ = some (.nat n₁) ∧ evalVal envC v₂ = some (.nat n₂) ∧
                    TargetReachesIn k' tC envC K (.nat (op.eval n₁ n₂)) n := by
                intro k₀ v₁ v₂ envC tC hr
                have hvals : ∃ n₁ n₂, evalVal envC v₁ = some (.nat n₁) ∧
                    evalVal envC v₂ = some (.nat n₂) := by
                  rcases hr with ⟨sf, hst, ho⟩
                  cases hst with
                  | zero _ => cases tC <;> simp [applyTargetComp, cekObservable] at ho
                  | succ hstep _ =>
                      cases tC <;> simp only [CEKStep, cekStep, applyTargetComp] at hstep
                      all_goals
                        cases h1 : evalVal envC v₁ with
                        | none => simp [h1] at hstep
                        | some w1 =>
                            cases w1 with
                            | clo _ _ => simp [h1] at hstep
                            | nat n₁ =>
                                cases h2 : evalVal envC v₂ with
                                | none => simp [h1, h2] at hstep
                                | some w2 =>
                                    cases w2 with
                                    | clo _ _ => simp [h1, h2] at hstep
                                    | nat n₂ => exact ⟨n₁, n₂, rfl, rfl⟩
                rcases hvals with ⟨n₁, n₂, hv₁, hv₂⟩
                obtain ⟨k', hle, ht⟩ := (cekReachesIn_applyTargetComp_binOp hv₁ hv₂).2 k₀ hr
                exact ⟨n₁, n₂, k', hle, hv₁, hv₂, ht⟩
              simp only [SrcExpr.rename, norm_binOp_eq] at hreach
              cases hv₁ : srcValToANF? (e₁.rename ρ) with
              | some v₁ =>
                  cases hv₂ : srcValToANF? (e₂.rename ρ) with
                  | some v₂ =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨n₁, n₂, k', hle, he₁, he₂, ht⟩ := hBinStep hreach
                      obtain ⟨w₁, hw₁, hs₁⟩ := evalVal_srcValToANF?_bwd hEnv hv₁ he₁
                      obtain ⟨w₂, hw₂, hs₂⟩ := evalVal_srcValToANF?_bwd hEnv hv₂ he₂
                      cases w₁ with | clo _ _ => rw [trVal_clo] at hs₁; simp at hs₁ | nat m₁ =>
                      cases w₂ with | clo _ _ => rw [trVal_clo] at hs₂; simp at hs₂ | nat m₂ =>
                      simp at hs₁ hs₂; subst hs₁; subst hs₂
                      exact ⟨.nat (op.eval m₁ m₂), .nat (op.eval m₁ m₂), k', hle,
                        .binOp hw₁ hw₂, by simp, ht⟩
                  | none =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨w₂, u₂, k₂, hle₂, hw₂, hs₂, ht₂⟩ :=
                        hrunBwd (Nat.le_refl k) hsz2 hEnv hreach
                      obtain ⟨n₁, n₂, k', hle', he₁, he₂, ht⟩ := hBinStep ht₂
                      simp only [evalVal, List.getElem?_cons_zero, Option.some.injEq] at he₂
                      subst he₂
                      cases w₂ with | clo _ _ => rw [trVal_clo] at hs₂; simp at hs₂ | nat m₂ =>
                      simp at hs₂; subst hs₂
                      obtain ⟨w₁, hw₁, hs₁⟩ := evalVal_shift1_srcValToANF?_bwd hEnv (.nat m₂) hv₁ he₁
                      cases w₁ with | clo _ _ => rw [trVal_clo] at hs₁; simp at hs₁ | nat m₁ =>
                      simp at hs₁; subst hs₁
                      exact ⟨.nat (op.eval m₁ m₂), .nat (op.eval m₁ m₂), k', by omega,
                        .binOp hw₁ hw₂, by simp,
                        (targetReachesIn_shift_iff (extra := [.nat m₂]) rfl).mpr ht⟩
              | none =>
                  cases hv₂ : srcValToANF? (e₂.rename ρ) with
                  | some v₂ =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨w₁, u₁, k₁, hle₁, hw₁, hs₁, ht₁⟩ :=
                        hrunBwd (Nat.le_refl k) hsz1 hEnv hreach
                      obtain ⟨n₁, n₂, k', hle', he₁, he₂, ht⟩ := hBinStep ht₁
                      simp only [evalVal, List.getElem?_cons_zero, Option.some.injEq] at he₁
                      subst he₁
                      cases w₁ with | clo _ _ => rw [trVal_clo] at hs₁; simp at hs₁ | nat m₁ =>
                      simp at hs₁; subst hs₁
                      obtain ⟨w₂, hw₂, hs₂⟩ := evalVal_shift1_srcValToANF?_bwd hEnv (.nat m₁) hv₂ he₂
                      cases w₂ with | clo _ _ => rw [trVal_clo] at hs₂; simp at hs₂ | nat m₂ =>
                      simp at hs₂; subst hs₂
                      exact ⟨.nat (op.eval m₁ m₂), .nat (op.eval m₁ m₂), k', by omega,
                        .binOp hw₁ hw₂, by simp,
                        (targetReachesIn_shift_iff (extra := [.nat m₁]) rfl).mpr ht⟩
                  | none =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨w₁, u₁, k₁, hle₁, hw₁, hs₁, ht₁⟩ :=
                        hrunBwd (Nat.le_refl k) hsz1 hEnv hreach
                      have hr2 : CEKReachesIn k₁
                          ⟨norm (e₂.rename (shiftRen 1 0 ∘ ρ))
                            (.bind (applyTargetComp (.binOp op (.var 1) (.var 0)) (t.shift 2))),
                            u₁ :: env₂, K⟩ n := by
                        simpa [TargetReachesIn, SrcExpr.shift, SrcExpr.rename_comp] using ht₁
                      obtain ⟨w₂, u₂, k₂, hle₂, hw₂, hs₂, ht₂⟩ :=
                        hrunBwd hle₁ hsz2 (hEnv.weaken1 u₁) hr2
                      obtain ⟨n₁, n₂, k', hle', he₁, he₂, ht⟩ := hBinStep ht₂
                      simp only [evalVal, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.some.injEq] at he₁ he₂
                      subst he₁; subst he₂
                      cases w₁ with | clo _ _ => rw [trVal_clo] at hs₁; simp at hs₁ | nat m₁ =>
                      cases w₂ with | clo _ _ => rw [trVal_clo] at hs₂; simp at hs₂ | nat m₂ =>
                      simp at hs₁ hs₂; subst hs₁; subst hs₂
                      exact ⟨.nat (op.eval m₁ m₂), .nat (op.eval m₁ m₂), k', by omega,
                        .binOp hw₁ hw₂, by simp,
                        (targetReachesIn_shift_iff (extra := [.nat m₂, .nat m₁]) rfl).mpr ht⟩
          | app e₁ e₂ =>
              have hsz1 : srcSize e₁ ≤ s := by simp [srcSize] at hs; omega
              have hsz2 : srcSize e₂ ≤ s := by simp [srcSize] at hs; omega
              have hAppStep : ∀ {k₀ : Nat} {v₁ v₂ : ANFVal} {envC : List CEKVal} {tC : ANFTarget},
                  k₀ ≤ k →
                  CEKReachesIn k₀ ⟨applyTargetComp (.app v₁ v₂) tC, envC, K⟩ n →
                  ∀ {w₁ w₂ : SrcClos} {u₁ u₂ : CEKVal},
                    evalVal envC v₁ = some u₁ → evalVal envC v₂ = some u₂ →
                    CEKValSim (trVal w₁) u₁ → CEKValSim (trVal w₂) u₂ →
                    ∃ fnBody fnEnv w u k',
                      w₁ = .clo fnBody fnEnv ∧ k' ≤ k₀ ∧
                      SrcEnvEval (w₂ :: fnEnv) fnBody w ∧ CEKValSim (trVal w) u ∧
                      TargetReachesIn k' tC envC K u n := by
                intro k₀ v₁ v₂ envC tC hk₀ hr w₁ w₂ u₁ u₂ hv₁ hv₂ hs₁ hs₂
                cases w₁ with
                | nat _ =>
                    cases u₁ with
                    | clo _ _ => simp at hs₁
                    | nat _ =>
                        rcases hr with ⟨sf, hst, ho⟩
                        cases hst with
                        | zero _ => cases tC <;> simp [applyTargetComp, cekObservable] at ho
                        | succ hstep _ =>
                            cases tC <;> simp [CEKStep, cekStep, applyTargetComp, hv₁] at hstep
                | clo fnBody fnEnv =>
                    rw [trVal_clo] at hs₁
                    cases tC with
                    | tail =>
                        obtain ⟨k₁, hkEq, hbody⟩ :=
                          (cekReachesIn_applyTargetComp_app (t := .tail) hv₁ hv₂ hs₁).2 k₀
                            (trVal w₂) hs₂ hr
                        have hlt : k₁ < k := by omega
                        have hbody' : CEKReachesIn k₁
                            ⟨norm (fnBody.rename id) .tail, (w₂ :: fnEnv).map trVal, K⟩ n := by
                          simpa [toANF] using hbody
                        obtain ⟨w, u, k₂, hle₂, hw, hsu, hret⟩ :=
                          ihK k₁ hlt (srcSize fnBody) fnBody (Nat.le_refl _)
                            (srcEnvSim_map_id (w₂ :: fnEnv)) hbody'
                        exact ⟨fnBody, fnEnv, w, u, k₂, rfl, by omega, hw, hsu, hret⟩
                    | bind body =>
                        obtain ⟨k₁, hkEq, hbody⟩ :=
                          (cekReachesIn_applyTargetComp_app (t := .bind body) hv₁ hv₂ hs₁).2 k₀
                            (trVal w₂) hs₂ hr
                        have hlt : k₁ < k := by omega
                        have hbody' : CEKReachesIn k₁
                            ⟨norm (fnBody.rename id) .tail, (w₂ :: fnEnv).map trVal,
                              ⟨body, envC⟩ :: K⟩ n := by
                          simpa [toANF] using hbody
                        obtain ⟨w, u, k₂, hle₂, hw, hsu, hret⟩ :=
                          ihK k₁ hlt (srcSize fnBody) fnBody (Nat.le_refl _)
                            (srcEnvSim_map_id (w₂ :: fnEnv)) hbody'
                        obtain ⟨k', hle', ht'⟩ :=
                          (targetReachesIn_of_app_frame (t := .bind body)).2 k₂ hret
                        exact ⟨fnBody, fnEnv, w, u, k', rfl, by omega, hw, hsu, ht'⟩
                    | joinCall j =>
                        obtain ⟨k₁, hkEq, hbody⟩ :=
                          (cekReachesIn_applyTargetComp_app (t := .joinCall j) hv₁ hv₂ hs₁).2 k₀
                            (trVal w₂) hs₂ hr
                        have hlt : k₁ < k := by omega
                        have hbody' : CEKReachesIn k₁
                            ⟨norm (fnBody.rename id) .tail, (w₂ :: fnEnv).map trVal,
                              ⟨.tailApp (.var (j + 1)) (.var 0), envC⟩ :: K⟩ n := by
                          simpa [toANF] using hbody
                        obtain ⟨w, u, k₂, hle₂, hw, hsu, hret⟩ :=
                          ihK k₁ hlt (srcSize fnBody) fnBody (Nat.le_refl _)
                            (srcEnvSim_map_id (w₂ :: fnEnv)) hbody'
                        obtain ⟨k', hle', ht'⟩ :=
                          (targetReachesIn_of_app_frame (t := .joinCall j)).2 k₂ hret
                        exact ⟨fnBody, fnEnv, w, u, k', rfl, by omega, hw, hsu, ht'⟩
              have hAppVals : ∀ {k₀ : Nat} {v₁ v₂ : ANFVal} {envC : List CEKVal} {tC : ANFTarget},
                  CEKReachesIn k₀ ⟨applyTargetComp (.app v₁ v₂) tC, envC, K⟩ n →
                  ∃ u₁ u₂, evalVal envC v₁ = some u₁ ∧ evalVal envC v₂ = some u₂ := by
                intro k₀ v₁ v₂ envC tC hr
                rcases hr with ⟨sf, hst, ho⟩
                cases hst with
                | zero _ => cases tC <;> simp [applyTargetComp, cekObservable] at ho
                | succ hstep _ =>
                    cases tC <;> simp only [CEKStep, cekStep, applyTargetComp] at hstep
                    all_goals
                      cases h1 : evalVal envC v₁ with
                      | none => simp [h1] at hstep
                      | some u₁ =>
                          cases u₁ with
                          | nat _ => simp [h1] at hstep
                          | clo _ _ =>
                              cases h2 : evalVal envC v₂ with
                              | none => simp [h1, h2] at hstep
                              | some u₂ => exact ⟨_, u₂, rfl, rfl⟩
              simp only [SrcExpr.rename, norm_app_eq] at hreach
              cases hv₁ : srcValToANF? (e₁.rename ρ) with
              | some v₁ =>
                  cases hv₂ : srcValToANF? (e₂.rename ρ) with
                  | some v₂ =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨u₁, u₂, he₁, he₂⟩ := hAppVals hreach
                      obtain ⟨w₁, hw₁, hs₁⟩ := evalVal_srcValToANF?_bwd hEnv hv₁ he₁
                      obtain ⟨w₂, hw₂, hs₂⟩ := evalVal_srcValToANF?_bwd hEnv hv₂ he₂
                      obtain ⟨fb, fe, w, u, k', rfl, hle', hwb, hsu, ht⟩ :=
                        hAppStep (Nat.le_refl k) hreach he₁ he₂ hs₁ hs₂
                      exact ⟨w, u, k', hle', .app hw₁ hw₂ hwb, hsu, ht⟩
                  | none =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨w₂, u₂, k₂, hle₂, hw₂, hs₂, ht₂⟩ :=
                        hrunBwd (Nat.le_refl k) hsz2 hEnv hreach
                      obtain ⟨u₁, u₂', he₁, he₂⟩ := hAppVals ht₂
                      simp only [evalVal, List.getElem?_cons_zero, Option.some.injEq] at he₂
                      subst he₂
                      obtain ⟨w₁, hw₁, hs₁⟩ := evalVal_shift1_srcValToANF?_bwd hEnv u₂ hv₁ he₁
                      obtain ⟨fb, fe, w, u, k', rfl, hle', hwb, hsu, ht⟩ :=
                        hAppStep hle₂ ht₂ he₁ rfl hs₁ hs₂
                      exact ⟨w, u, k', by omega, .app hw₁ hw₂ hwb, hsu,
                        (targetReachesIn_shift_iff (extra := [u₂]) rfl).mpr ht⟩
              | none =>
                  cases hv₂ : srcValToANF? (e₂.rename ρ) with
                  | some v₂ =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨w₁, u₁, k₁, hle₁, hw₁, hs₁, ht₁⟩ :=
                        hrunBwd (Nat.le_refl k) hsz1 hEnv hreach
                      obtain ⟨u₁', u₂, he₁, he₂⟩ := hAppVals ht₁
                      simp only [evalVal, List.getElem?_cons_zero, Option.some.injEq] at he₁
                      subst he₁
                      obtain ⟨w₂, hw₂, hs₂⟩ := evalVal_shift1_srcValToANF?_bwd hEnv u₁ hv₂ he₂
                      obtain ⟨fb, fe, w, u, k', rfl, hle', hwb, hsu, ht⟩ :=
                        hAppStep hle₁ ht₁ rfl he₂ hs₁ hs₂
                      exact ⟨w, u, k', by omega, .app hw₁ hw₂ hwb, hsu,
                        (targetReachesIn_shift_iff (extra := [u₁]) rfl).mpr ht⟩
                  | none =>
                      simp only [hv₁, hv₂] at hreach
                      obtain ⟨w₁, u₁, k₁, hle₁, hw₁, hs₁, ht₁⟩ :=
                        hrunBwd (Nat.le_refl k) hsz1 hEnv hreach
                      have hr2 : CEKReachesIn k₁
                          ⟨norm (e₂.rename (shiftRen 1 0 ∘ ρ))
                            (.bind (applyTargetComp (.app (.var 1) (.var 0)) (t.shift 2))),
                            u₁ :: env₂, K⟩ n := by
                        simpa [TargetReachesIn, SrcExpr.shift, SrcExpr.rename_comp] using ht₁
                      obtain ⟨w₂, u₂, k₂, hle₂, hw₂, hs₂, ht₂⟩ :=
                        hrunBwd hle₁ hsz2 (hEnv.weaken1 u₁) hr2
                      obtain ⟨fb, fe, w, u, k', rfl, hle', hwb, hsu, ht⟩ :=
                        hAppStep (by omega) ht₂ (v₁ := .var 1) (v₂ := .var 0) rfl rfl hs₁ hs₂
                      exact ⟨w, u, k', by omega, .app hw₁ hw₂ hwb, hsu,
                        (targetReachesIn_shift_iff (extra := [u₂, u₁]) rfl).mpr ht⟩

/-- **Environment-Level Bidirectional `Src ↔ ANF` Equivalence:** for any source expression `e`
and observable `n`, `SrcEnvEval [] e (.nat n) ↔ ANFEval (toANF e) n`. -/
theorem srcEnvEval_iff_anfEval (e : SrcExpr) (n : Nat) :
    SrcEnvEval [] e (.nat n) ↔ ANFEval (toANF e) n := by
  constructor
  · intro h
    have h0 := norm_sim_fwd h (ρ := id) (t := .tail) (K := []) (n := n) (srcEnvSim_map_id [])
      (fun u hu => by
        cases u with
        | clo _ _ => simp at hu
        | nat m => simp at hu; subst hu; exact ⟨0, rfl, rfl⟩)
    simpa [toANF, ANFEval, cekInit] using h0
  · rintro ⟨k, hreach⟩
    have hreach' : CEKReachesIn k ⟨norm (e.rename id) .tail, [], []⟩ n := by
      simpa [toANF, cekInit] using hreach
    obtain ⟨w, u, k', _, hw, hsim, ⟨_, huEq⟩⟩ :=
      norm_sim_bwd k (srcSize e) e (Nat.le_refl _) (srcEnvSim_map_id []) hreach'
    subst huEq
    cases w with
    | clo _ _ => rw [trVal_clo] at hsim; simp at hsim
    | nat m => simp at hsim; subst hsim; exact hw

/-- **Flagship Theorem 1 — Exact Bidirectional Operational Equivalence
(`SrcEvalNat e n ↔ ANFEval (toANF e) n`):** for every closed source program `e` (`SrcClosedAt 0 e`)
and observable natural number `n`, call-by-value source evaluation produces `n` if and only if
the one-pass A-normalized term `toANF e` evaluates to `n` on the ANF `CEK` abstract machine. -/
theorem fsdf93_src_iff_anf_eval {e : SrcExpr} (hc : SrcClosedAt 0 e) (n : Nat) :
    SrcEvalNat e n ↔ ANFEval (toANF e) n :=
  (srcEvalNat_iff_srcEnvEval hc n).trans (srcEnvEval_iff_anfEval e n)

/-! ## Section 3: Flagship Theorem 2 — Direct-Style ANF Compiler Optimization Soundness -/

/-- **Optimization (a) — Copy / Value Propagation (`let x = v in e ↦ e[x := v]`):**
whenever `evalVal env v = some w` (automatically true for closed values `nat` and `lam`),
eliminating the `let`-binding by substituting `v` into `e` preserves exact `CEK` reachability. -/
theorem anf_copy_propagation_cek {v : ANFVal} {e : ANFExpr} {env : List CEKVal}
    {K : List CEKFrame} {w : CEKVal} {n : Nat} (hv : evalVal env v = some w) :
    CEKReaches ⟨.letC (.val v) e, env, K⟩ n ↔ CEKReaches ⟨anfSubst0 v e, env, K⟩ n := by
  have hEnv : EnvSim (anfSubst0Env v) (w :: env) env := by
    refine ⟨?_, ?_⟩
    · intro i u hi
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; exact ⟨w, hv, CEKValSim.refl w⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hi
          exact ⟨u, hi, CEKValSim.refl u⟩
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
          simp only [List.getElem?_cons_succ] at hi
          exact hi
  have hsim : CEKStateSim ⟨e, w :: env, K⟩ ⟨anfSubst0 v e, env, K⟩ :=
    .mk (anfSubst0Env v) e (w :: env) env K K hEnv (stackSim_refl K)
  constructor
  · rintro ⟨k, sf, hs, ho⟩
    cases hs with
    | zero _ => simp [cekObservable] at ho
    | succ hstep hs' =>
        simp only [CEKStep, cekStep, hv, Option.some.injEq] at hstep
        subst hstep
        exact ⟨_, (cekStateSim_reachesIn_iff hsim).mp ⟨sf, hs', ho⟩⟩
  · rintro ⟨k, hreach⟩
    rcases (cekStateSim_reachesIn_iff hsim).mpr hreach with ⟨sf, hs, ho⟩
    exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, hv]) hs, ho⟩

/-- Top-level Copy / Value Propagation soundness on `ANFEval`. -/
theorem anf_copy_propagation_sound {v : ANFVal} {e : ANFExpr} {w : CEKVal} {n : Nat}
    (hv : evalVal [] v = some w) :
    ANFEval (.letC (.val v) e) n ↔ ANFEval (anfSubst0 v e) n :=
  anf_copy_propagation_cek hv

/-- Pure ANF computation predicate relative to an environment `env`: either a defined atomic value
or a total binary arithmetic computation on natural-number literals. -/
inductive IsPureANFComp (env : List CEKVal) : ANFComp → Prop where
  | val {v : ANFVal} {w : CEKVal} (hv : evalVal env v = some w) : IsPureANFComp env (.val v)
  | binOpNat (op : BinOp) (n₁ n₂ : Nat) : IsPureANFComp env (.binOp op (.nat n₁) (.nat n₂))

/-- **Optimization (b) — Dead `let`-Binding Elimination:** if the bound variable `var 0` does not
occur free in the body (expressed structurally as `anfShift 1 0 e`) and the RHS computation `c` is
pure (`IsPureANFComp env c`), eliminating the dead binding preserves `CEKReaches`. -/
theorem anf_dead_let_elim_cek {c : ANFComp} {e : ANFExpr} {env : List CEKVal}
    {K : List CEKFrame} {n : Nat} (hpure : IsPureANFComp env c) :
    CEKReaches ⟨.letC c (anfShift 1 0 e), env, K⟩ n ↔ CEKReaches ⟨e, env, K⟩ n := by
  cases hpure with
  | @val v w hv =>
      constructor
      · rintro ⟨k, sf, hs, ho⟩
        cases hs with
        | zero _ => simp [cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, hv, Option.some.injEq] at hstep
            subst hstep
            exact ⟨_, (cek_shift_reachesIn_iff (pre := []) (extra := [w]) rfl).mpr ⟨sf, hs', ho⟩⟩
      · rintro ⟨k, hreach⟩
        rcases (cek_shift_reachesIn_iff (pre := []) (extra := [w]) rfl).mp hreach with ⟨sf, hs, ho⟩
        exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, hv]) hs, ho⟩
  | binOpNat op n₁ n₂ =>
      constructor
      · rintro ⟨k, sf, hs, ho⟩
        cases hs with
        | zero _ => simp [cekObservable] at ho
        | succ hstep hs' =>
            simp only [CEKStep, cekStep, evalVal, Option.some.injEq] at hstep
            subst hstep
            exact ⟨_, (cek_shift_reachesIn_iff (pre := [])
              (extra := [.nat (op.eval n₁ n₂)]) rfl).mpr ⟨sf, hs', ho⟩⟩
      · rintro ⟨k, hreach⟩
        rcases (cek_shift_reachesIn_iff (pre := [])
          (extra := [.nat (op.eval n₁ n₂)]) rfl).mp hreach with ⟨sf, hs, ho⟩
        exact ⟨k + 1, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs, ho⟩

/-- Top-level Dead `let`-Binding Elimination soundness on `ANFEval`. -/
theorem anf_dead_let_elim_sound {c : ANFComp} {e : ANFExpr} {n : Nat}
    (hpure : IsPureANFComp [] c) :
    ANFEval (.letC c (anfShift 1 0 e)) n ↔ ANFEval e n :=
  anf_dead_let_elim_cek hpure

/-- **Optimization (c) — Constant Folding (`let x = n₁ op n₂ in e ↦ e[x := n₁ op n₂]`):**
evaluating a constant arithmetic `let`-binding at compile time preserves `CEKReaches`. -/
theorem anf_const_fold_cek (op : BinOp) (n₁ n₂ : Nat) (e : ANFExpr)
    (env : List CEKVal) (K : List CEKFrame) (n : Nat) :
    CEKReaches ⟨.letC (.binOp op (.nat n₁) (.nat n₂)) e, env, K⟩ n ↔
      CEKReaches ⟨anfSubst0 (.nat (op.eval n₁ n₂)) e, env, K⟩ n := by
  have hcopy := anf_copy_propagation_cek (v := .nat (op.eval n₁ n₂)) (e := e)
    (env := env) (K := K) (w := .nat (op.eval n₁ n₂)) (n := n) rfl
  rw [← hcopy]
  constructor
  · rintro ⟨k, sf, hs, ho⟩
    cases hs with
    | zero _ => simp [cekObservable] at ho
    | succ hstep hs' =>
        simp only [CEKStep, cekStep, evalVal, Option.some.injEq] at hstep
        subst hstep
        exact ⟨_, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs', ho⟩
  · rintro ⟨k, sf, hs, ho⟩
    cases hs with
    | zero _ => simp [cekObservable] at ho
    | succ hstep hs' =>
        simp only [CEKStep, cekStep, evalVal, Option.some.injEq] at hstep
        subst hstep
        exact ⟨_, sf, .succ (by simp [CEKStep, cekStep, evalVal]) hs', ho⟩

/-- Top-level Constant Folding soundness on `ANFEval`. -/
theorem anf_const_fold_sound (op : BinOp) (n₁ n₂ : Nat) (e : ANFExpr) (n : Nat) :
    ANFEval (.letC (.binOp op (.nat n₁) (.nat n₂)) e) n ↔
      ANFEval (anfSubst0 (.nat (op.eval n₁ n₂)) e) n :=
  anf_const_fold_cek op n₁ n₂ e [] [] n

/-! ### Optimization (d) — Tail-Call Constant-Stack Invariance -/

mutual
  /-- Predicate asserting that an `ANFVal` contains no non-tail `let`-bound function calls. -/
  def IsTailOnlyVal : ANFVal → Prop
    | .var _ => True
    | .nat _ => True
    | .lam b => IsTailOnly b

  /-- Predicate asserting that an `ANFExpr` contains zero non-tail `letC (.app _ _)` calls (every
  function call is in tail position `tailApp`). -/
  def IsTailOnly : ANFExpr → Prop
    | .ret v => IsTailOnlyVal v
    | .letC (.val v) b => IsTailOnlyVal v ∧ IsTailOnly b
    | .letC (.binOp _ v₁ v₂) b => IsTailOnlyVal v₁ ∧ IsTailOnlyVal v₂ ∧ IsTailOnly b
    | .letC (.app _ _) _ => False
    | .if0 v e₁ e₂ => IsTailOnlyVal v ∧ IsTailOnly e₁ ∧ IsTailOnly e₂
    | .tailApp v₁ v₂ => IsTailOnlyVal v₁ ∧ IsTailOnlyVal v₂
end

/-- Runtime predicate: every closure nested inside a `CEKVal` has a tail-only body. -/
def IsTailOnlyCEKVal : CEKVal → Prop
  | .nat _ => True
  | .clo body env => IsTailOnly body ∧ ∀ w ∈ env, IsTailOnlyCEKVal w
termination_by w => cekValSize w
decreasing_by
  rename_i hw
  have := cekValSize_le_foldr env hw
  simp only [cekValSize]; omega

/-- Runtime predicate: control expression, all environment values, and all stack frames are
tail-only. -/
def IsTailOnlyState (s : CEKState) : Prop :=
  IsTailOnly s.ctrl ∧
  (∀ w ∈ s.env, IsTailOnlyCEKVal w) ∧
  (∀ fr ∈ s.stack, IsTailOnly fr.body ∧ ∀ w ∈ fr.env, IsTailOnlyCEKVal w)

/-- Evaluating a tail-only `ANFVal` in a tail-only environment yields a tail-only `CEKVal`. -/
theorem evalVal_isTailOnly {env : List CEKVal} {v : ANFVal} {w : CEKVal}
    (henv : ∀ x ∈ env, IsTailOnlyCEKVal x) (hv : IsTailOnlyVal v)
    (heq : evalVal env v = some w) : IsTailOnlyCEKVal w := by
  cases v with
  | var i =>
      simp only [evalVal] at heq
      exact henv w (List.mem_of_getElem? heq)
  | nat n =>
      simp only [evalVal, Option.some.injEq] at heq
      subst heq; rw [IsTailOnlyCEKVal]; trivial
  | lam b =>
      simp only [evalVal, Option.some.injEq] at heq
      subst heq; rw [IsTailOnlyCEKVal]; exact ⟨hv, henv⟩

/-- Single-step invariant: every `CEKStep` from a tail-only state preserves `IsTailOnlyState` and
NEVER increases the continuation stack depth (`s'.stack.length ≤ s.stack.length`). -/
theorem tailOnly_step_invariant {s s' : CEKState}
    (ht : IsTailOnlyState s) (hs : CEKStep s s') :
    IsTailOnlyState s' ∧ s'.stack.length ≤ s.stack.length := by
  rcases s with ⟨ctrl, env, stack⟩
  rcases ht with ⟨hctrl, henv, hstack⟩
  simp only [CEKStep, cekStep] at hs
  cases ctrl with
  | ret v =>
      cases stack with
      | nil => simp at hs
      | cons fr rest =>
          cases hv : evalVal env v with
          | none => simp [hv] at hs
          | some w =>
              simp only [hv, Option.some.injEq] at hs
              subst hs
              have hfr := hstack fr (by simp)
              have hw := evalVal_isTailOnly henv hctrl hv
              refine ⟨⟨hfr.1, fun x hx => ?_, fun fr' hfr' => hstack fr' (by simp [hfr'])⟩,
                by simp⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hw
              · exact hfr.2 x hx'
  | letC c body =>
      cases c with
      | app _ _ => exact False.elim hctrl
      | val v =>
          cases hv : evalVal env v with
          | none => simp [hv] at hs
          | some w =>
              simp only [hv, Option.some.injEq] at hs
              subst hs
              have hw := evalVal_isTailOnly henv hctrl.1 hv
              refine ⟨⟨hctrl.2, fun x hx => ?_, hstack⟩, Nat.le_refl _⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hw
              · exact henv x hx'
      | binOp op v₁ v₂ =>
          cases hv₁ : evalVal env v₁ with
          | none => simp [hv₁] at hs
          | some w₁ =>
              cases w₁ with
              | clo _ _ => simp [hv₁] at hs
              | nat n₁ =>
                  cases hv₂ : evalVal env v₂ with
                  | none => simp [hv₁, hv₂] at hs
                  | some w₂ =>
                      cases w₂ with
                      | clo _ _ => simp [hv₁, hv₂] at hs
                      | nat n₂ =>
                          simp only [hv₁, hv₂, Option.some.injEq] at hs
                          subst hs
                          refine ⟨⟨hctrl.2.2, fun x hx => ?_, hstack⟩, Nat.le_refl _⟩
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · rw [IsTailOnlyCEKVal]; trivial
                          · exact henv x hx'
  | if0 v e₁ e₂ =>
      cases hv : evalVal env v with
      | none => simp [hv] at hs
      | some w =>
          cases w with
          | clo _ _ => simp [hv] at hs
          | nat m =>
              cases m with
              | zero =>
                  simp only [hv, Option.some.injEq] at hs; subst hs
                  exact ⟨⟨hctrl.2.1, henv, hstack⟩, Nat.le_refl _⟩
              | succ _ =>
                  simp only [hv, Option.some.injEq] at hs; subst hs
                  exact ⟨⟨hctrl.2.2, henv, hstack⟩, Nat.le_refl _⟩
  | tailApp v₁ v₂ =>
      cases hv₁ : evalVal env v₁ with
      | none => simp [hv₁] at hs
      | some w₁ =>
          cases w₁ with
          | nat _ => simp [hv₁] at hs
          | clo fb fe =>
              cases hv₂ : evalVal env v₂ with
              | none => simp [hv₁, hv₂] at hs
              | some w₂ =>
                  simp only [hv₁, hv₂, Option.some.injEq] at hs
                  subst hs
                  have hw₁ := evalVal_isTailOnly henv hctrl.1 hv₁
                  rw [IsTailOnlyCEKVal] at hw₁
                  have hw₂ := evalVal_isTailOnly henv hctrl.2 hv₂
                  refine ⟨⟨hw₁.1, fun x hx => ?_, hstack⟩, Nat.le_refl _⟩
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hw₂
                  · exact hw₁.2 x hx'

/-- **Multi-Step Tail-Call Constant-Stack Invariance:** across any `k`-step `CEK` trace from a
tail-only state `s`, stack depth never exceeds `s.stack.length`. -/
theorem tailOnly_stack_invariant {k : Nat} {s s' : CEKState}
    (ht : IsTailOnlyState s) (hs : CEKStepN k s s') :
    IsTailOnlyState s' ∧ s'.stack.length ≤ s.stack.length := by
  induction hs with
  | zero _ => exact ⟨ht, Nat.le_refl _⟩
  | succ hstep _ ih =>
      obtain ⟨ht₁, hle₁⟩ := tailOnly_step_invariant ht hstep
      obtain ⟨ht₂, hle₂⟩ := ih ht₁
      exact ⟨ht₂, Nat.le_trans hle₂ hle₁⟩

/-- **Zero-Stack Execution Bound (`cekMaxStack = 0`):** any tail-only ANF program starting with an
empty stack runs with `cekMaxStack fuel (cekInit e) = 0` for every `fuel : Nat`. -/
theorem tailOnly_cekMaxStack_zero (fuel : Nat) {s : CEKState}
    (ht : IsTailOnlyState s) (hzero : s.stack.length = 0) :
    cekMaxStack fuel s = 0 := by
  induction fuel generalizing s with
  | zero => simp [cekMaxStack, hzero]
  | succ fuel ih =>
      simp only [cekMaxStack, hzero]
      cases hs : cekStep s with
      | none => rfl
      | some s' =>
          obtain ⟨ht', hle⟩ := tailOnly_step_invariant ht hs
          have hz' : s'.stack.length = 0 := by omega
          dsimp only
          rw [ih ht' hz']; rfl

/-- **Flagship Theorem 2 — Direct-Style ANF Compiler Optimization Soundness Bundle:**
packages (a) copy propagation, (b) pure dead `let`-binding elimination, (c) constant folding, and
(d) tail-call constant-stack invariance into one unified theorem. -/
theorem fsdf93_direct_style_optimizations_sound :
    (∀ (v : ANFVal) (e : ANFExpr) (w : CEKVal) (n : Nat),
      evalVal [] v = some w →
      (ANFEval (.letC (.val v) e) n ↔ ANFEval (anfSubst0 v e) n)) ∧
    (∀ (c : ANFComp) (e : ANFExpr) (n : Nat),
      IsPureANFComp [] c →
      (ANFEval (.letC c (anfShift 1 0 e)) n ↔ ANFEval e n)) ∧
    (∀ (op : BinOp) (n₁ n₂ : Nat) (e : ANFExpr) (n : Nat),
      ANFEval (.letC (.binOp op (.nat n₁) (.nat n₂)) e) n ↔
        ANFEval (anfSubst0 (.nat (op.eval n₁ n₂)) e) n) ∧
    (∀ (e : ANFExpr) (fuel : Nat),
      IsTailOnly e → cekMaxStack fuel (cekInit e) = 0) :=
  ⟨fun _ _ _ _ hv => anf_copy_propagation_sound hv,
   fun _ _ _ hp => anf_dead_let_elim_sound hp,
   fun op n₁ n₂ e n => anf_const_fold_sound op n₁ n₂ e n,
   fun e fuel ht =>
     tailOnly_cekMaxStack_zero fuel ⟨ht, (fun _ h => by cases h), (fun _ h => by cases h)⟩ rfl⟩

/-! ## Section 4: Flagship Theorem 3 — Impure-DCE Sharpness, Evaluation Order, & Traces -/

/-- Self-application combinator `ω = λx. x x` in `SrcExpr`. -/
def omegaLamSrc : SrcExpr :=
  .lam (.app (.var 0) (.var 0))

/-- Diverging CBV term `Ω = (λx. x x) (λx. x x)` in `SrcExpr`. -/
def omegaSrc : SrcExpr :=
  .app omegaLamSrc omegaLamSrc

/-- `omegaSrc` is closed (`SrcClosedAt 0 omegaSrc`). -/
theorem omegaSrc_closed : SrcClosedAt 0 omegaSrc := by
  simp [omegaSrc, omegaLamSrc, SrcClosedAt]

/-- `omegaSrc` steps strictly to itself in one CBV small step. -/
theorem omegaSrc_step_self : SrcStep omegaSrc omegaSrc := by
  have hsub : (SrcExpr.app (.var 0) (.var 0)).subst0 omegaLamSrc = omegaSrc := rfl
  change SrcStep (EvalCtx.hole.plug (.app (.lam (.app (.var 0) (.var 0))) omegaLamSrc)) omegaSrc
  rw [← hsub]
  exact .ctx .hole (.betaV (.app (.var 0) (.var 0)) omegaLamSrc (.lam _))

/-- `omegaSrc` never evaluates to any value under `SrcEval` (pure divergence). -/
theorem omegaSrc_diverges : ∀ v, ¬ SrcEval omegaSrc v := by
  intro v heval
  have ⟨hs, hv⟩ := (srcEval_iff_srcStepStar omegaSrc v).mp heval
  have hloop : ∀ {e v' : SrcExpr}, SrcStepStar e v' → e = omegaSrc → IsSrcVal v' → False := by
    intro e v' hs'
    induction hs' with
    | refl _ =>
        intro heq hv'; subst heq; cases hv'
    | step hstep _ ih =>
        intro heq hv'; subst heq
        exact ih (srcStep_det hstep omegaSrc_step_self) hv'
  exact hloop hs rfl hv

/-- Impure dead-binding counterexample: `let x = Ω in 42`. -/
def impureDeadLetSrc : SrcExpr :=
  .letE omegaSrc (.natLit 42)

/-- `impureDeadLetSrc` is closed. -/
theorem impureDeadLetSrc_closed : SrcClosedAt 0 impureDeadLetSrc := by
  exact ⟨omegaSrc_closed, trivial⟩

/-- **Sharpness Theorem (a) — Impure Dead-Code Elimination is UNSOUND:**
in CBV, `let x = Ω in 42` diverges in BOTH `SrcEvalNat` and `ANFEval (toANF ...)`, whereas
eliminating the unused binding yields `42`, which evaluates to `42` in both! -/
theorem impure_dce_unsound :
    (¬ SrcEvalNat impureDeadLetSrc 42) ∧
    (¬ ANFEval (toANF impureDeadLetSrc) 42) ∧
    SrcEvalNat (.natLit 42) 42 ∧
    ANFEval (toANF (.natLit 42)) 42 := by
  have hsrc : ¬ SrcEvalNat impureDeadLetSrc 42 := by
    intro h
    cases h with
    | letE hr _ => exact omegaSrc_diverges _ hr
  have hanf : ¬ ANFEval (toANF impureDeadLetSrc) 42 := fun h =>
    hsrc ((fsdf93_src_iff_anf_eval impureDeadLetSrc_closed 42).mpr h)
  have h42s : SrcEvalNat (.natLit 42) 42 := .val (.natLit 42)
  have h42a : ANFEval (toANF (.natLit 42)) 42 :=
    (fsdf93_src_iff_anf_eval (e := .natLit 42) trivial 42).mp h42s
  exact ⟨hsrc, hanf, h42s, h42a⟩

/-- Immediately stuck (type-error) source expression `0 0`. -/
def stuckSrc : SrcExpr :=
  .app (.natLit 0) (.natLit 0)

/-- `stuckSrc` is not a value and takes zero CBV small steps. -/
theorem stuckSrc_no_step : ∀ e', ¬ SrcStep stuckSrc e' := by
  intro e' hs
  generalize hEq : stuckSrc = e₀ at hs
  cases hs with
  | ctx E hr =>
      cases E with
      | hole =>
          simp only [EvalCtx.plug, stuckSrc] at hEq
          rw [← hEq] at hr; cases hr
      | appL E' _ =>
          simp only [EvalCtx.plug, stuckSrc, SrcExpr.app.injEq] at hEq
          have hv : IsSrcVal (E'.plug _) := hEq.1 ▸ IsSrcVal.natLit 0
          exact srcHeadStep_not_val hr (evalCtx_plug_val hv).2
      | appR _ _ E' =>
          simp only [EvalCtx.plug, stuckSrc, SrcExpr.app.injEq] at hEq
          have hv : IsSrcVal (E'.plug _) := hEq.2 ▸ IsSrcVal.natLit 0
          exact srcHeadStep_not_val hr (evalCtx_plug_val hv).2
      | binOpL _ _ _ => cases hEq
      | binOpR _ _ _ _ => cases hEq
      | if0C _ _ _ => cases hEq
      | letC _ _ => cases hEq

/-- **Sharpness Theorem (b) — Left-to-Right Evaluation-Order Sensitivity:**
- `add Ω stuck` steps indefinitely in both `SrcStep` and `CEK` on `toANF` (left operand `Ω` is
  evaluated first);
- `add stuck Ω` is immediately stuck at step `0` in BOTH `SrcStep` and `CEK` on `toANF` (left
  operand `stuck` fails before `Ω` is ever touched)! -/
theorem eval_order_sensitivity_sharpness :
    (SrcStep (.add omegaSrc stuckSrc) (.add omegaSrc stuckSrc)) ∧
    (∀ e', ¬ SrcStep (.add stuckSrc omegaSrc) e') ∧
    ((cekStep (cekInit (toANF (.add omegaSrc stuckSrc)))).isSome = true) ∧
    (cekStep (cekInit (toANF (.add stuckSrc omegaSrc))) = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact omegaSrc_step_self.inCtx (.binOpL .add .hole stuckSrc)
  · intro e' hs
    generalize hEq : SrcExpr.add stuckSrc omegaSrc = e₀ at hs
    cases hs with
    | ctx E hr =>
        cases E with
        | hole =>
            simp only [EvalCtx.plug, SrcExpr.add] at hEq
            rw [← hEq] at hr; cases hr
        | binOpL _ E' _ =>
            simp only [EvalCtx.plug, SrcExpr.add, SrcExpr.binOp.injEq] at hEq
            exact stuckSrc_no_step (E'.plug _) (hEq.2.1 ▸ SrcStep.ctx E' hr)
        | binOpR _ _ hv _ =>
            simp only [EvalCtx.plug, SrcExpr.add, SrcExpr.binOp.injEq] at hEq
            rw [← hEq.2.1] at hv; cases hv
        | appL _ _ => cases hEq
        | appR _ _ _ => cases hEq
        | if0C _ _ _ => cases hEq
        | letC _ _ => cases hEq
  · simp only [toANF, omegaSrc, omegaLamSrc, stuckSrc, SrcExpr.add,
      norm_app_eq, norm_binOp_eq, srcValToANF?, applyTargetComp, ANFTarget.shift,
      SrcExpr.shift, SrcExpr.rename]
    decide
  · simp only [toANF, omegaSrc, omegaLamSrc, stuckSrc, SrcExpr.add,
      norm_app_eq, norm_binOp_eq, srcValToANF?, applyTargetComp, ANFTarget.shift,
      SrcExpr.shift, SrcExpr.rename]
    rfl

/-! ### Concrete Kernel-Checked `rfl` / `decide` Traces -/

/-- Nested arithmetic expression `((1 + 2) + (3 + 4))`. -/
def arithTreeSrc : SrcExpr :=
  .add (.add (.natLit 1) (.natLit 2)) (.add (.natLit 3) (.natLit 4))

/-- `arithTreeSrc` is closed. -/
theorem arithTreeSrc_closed : SrcClosedAt 0 arithTreeSrc := by
  simp [arithTreeSrc, SrcExpr.add, SrcClosedAt]

/-- Exact compiled A-Normal Form of `arithTreeSrc`. -/
theorem toANF_arithTreeSrc :
    toANF arithTreeSrc =
      .letC (.binOp .add (.nat 1) (.nat 2))
        (.letC (.binOp .add (.nat 3) (.nat 4))
          (.letC (.binOp .add (.var 1) (.var 0)) (.ret (.var 0)))) := by
  simp only [toANF, arithTreeSrc, SrcExpr.add,
    norm_binOp_eq, srcValToANF?, applyTargetComp, ANFTarget.shift,
    SrcExpr.shift, SrcExpr.rename]

/-- Kernel-checked `rfl` execution trace for `toANF ((1 + 2) + (3 + 4)) = 10`. -/
theorem trace_arithTree_cek : cekEvalFuel 20 (toANF arithTreeSrc) = some 10 := by
  rw [toANF_arithTreeSrc]; rfl

/-- Self-passing CBV factorial body: `λself. λn. if0 n 1 (n * ((self self) (n - 1)))`. -/
def factStepSrc : SrcExpr :=
  .lam (.lam (.if0 (.var 0) (.natLit 1)
    (.mul (.var 0) (.app (.app (.var 1) (.var 1)) (.sub (.var 0) (.natLit 1))))))

/-- Closed source application `fact n = (factStepSrc factStepSrc) n`. -/
def factAppSrc (n : Nat) : SrcExpr :=
  .app (.app factStepSrc factStepSrc) (.natLit n)

/-- `factAppSrc n` is closed for every `n : Nat`. -/
theorem factAppSrc_closed (n : Nat) : SrcClosedAt 0 (factAppSrc n) := by
  simp [factAppSrc, factStepSrc, SrcExpr.mul, SrcExpr.sub, SrcClosedAt]

/-- Exact compiled A-Normal Form of `factAppSrc n` for arbitrary `n : Nat`. -/
theorem toANF_factAppSrc (n : Nat) :
    toANF (factAppSrc n) =
      .letC (.app
          (.lam (.ret (.lam (.if0 (.var 0) (.ret (.nat 1))
            (.letC (.app (.var 1) (.var 1))
              (.letC (.binOp .sub (.var 1) (.nat 1))
                (.letC (.app (.var 1) (.var 0))
                  (.letC (.binOp .mul (.var 3) (.var 0)) (.ret (.var 0))))))))))
          (.lam (.ret (.lam (.if0 (.var 0) (.ret (.nat 1))
            (.letC (.app (.var 1) (.var 1))
              (.letC (.binOp .sub (.var 1) (.nat 1))
                (.letC (.app (.var 1) (.var 0))
                  (.letC (.binOp .mul (.var 3) (.var 0)) (.ret (.var 0)))))))))))
        (.tailApp (.var 0) (.nat n)) := by
  simp only [toANF, factAppSrc, factStepSrc, SrcExpr.mul, SrcExpr.sub,
    norm_natLit, norm_lam, norm_app_eq, norm_binOp_eq, norm_if0_eq,
    srcValToANF?, applyTargetVal, applyTargetComp, ANFTarget.shift, SrcExpr.shift,
    SrcExpr.rename, shiftRen, anfValShift_var_10, anfValShift_nat_10]
  rfl

/-- Kernel-checked `rfl` execution trace for `toANF (fact 4) = 24`. -/
theorem trace_fact4_cek : cekEvalFuel 200 (toANF (factAppSrc 4)) = some 24 := by
  rw [toANF_factAppSrc]; rfl

/-- Non-tail `fact 4` pushes continuation frames proportional to recursion depth (`cekMaxStack = 4`). -/
theorem trace_fact4_stack : cekMaxStack 200 (cekInit (toANF (factAppSrc 4))) = 4 := by
  rw [toANF_factAppSrc]; rfl

/-- Self-passing tail-recursive countdown: `λself. λn. if0 n 0 ((self self) (n - 1))`. -/
def countdownStepSrc : SrcExpr :=
  .lam (.lam (.if0 (.var 0) (.natLit 0)
    (.app (.app (.var 1) (.var 1)) (.sub (.var 0) (.natLit 1)))))

/-- Closed tail-recursive countdown `countdown n = (countdownStepSrc countdownStepSrc) n`. -/
def countdownAppSrc (n : Nat) : SrcExpr :=
  .app (.app countdownStepSrc countdownStepSrc) (.natLit n)

/-- `countdownAppSrc n` is closed for every `n : Nat`. -/
theorem countdownAppSrc_closed (n : Nat) : SrcClosedAt 0 (countdownAppSrc n) := by
  simp [countdownAppSrc, countdownStepSrc, SrcExpr.sub, SrcClosedAt]

/-- Exact compiled A-Normal Form of `countdownAppSrc n` for arbitrary `n : Nat` (note the
tail-position recursive call compiles directly to `.tailApp (.var 1) (.var 0)`!). -/
theorem toANF_countdownAppSrc (n : Nat) :
    toANF (countdownAppSrc n) =
      .letC (.app
          (.lam (.ret (.lam (.if0 (.var 0) (.ret (.nat 0))
            (.letC (.app (.var 1) (.var 1))
              (.letC (.binOp .sub (.var 1) (.nat 1))
                (.tailApp (.var 1) (.var 0))))))))
          (.lam (.ret (.lam (.if0 (.var 0) (.ret (.nat 0))
            (.letC (.app (.var 1) (.var 1))
              (.letC (.binOp .sub (.var 1) (.nat 1))
                (.tailApp (.var 1) (.var 0)))))))))
        (.tailApp (.var 0) (.nat n)) := by
  simp only [toANF, countdownAppSrc, countdownStepSrc, SrcExpr.sub,
    norm_natLit, norm_lam, norm_app_eq, norm_binOp_eq, norm_if0_eq,
    srcValToANF?, applyTargetVal, applyTargetComp, ANFTarget.shift, SrcExpr.shift,
    SrcExpr.rename, shiftRen, anfValShift_nat_10]
  rfl

/-- Kernel-checked `rfl` execution trace for `toANF (countdown 10) = 0`. -/
theorem trace_countdown10_cek : cekEvalFuel 100 (toANF (countdownAppSrc 10)) = some 0 := by
  rw [toANF_countdownAppSrc]; rfl

/-- Kernel-checked `rfl` execution trace for `toANF (countdown 30) = 0`. -/
theorem trace_countdown30_cek : cekEvalFuel 220 (toANF (countdownAppSrc 30)) = some 0 := by
  rw [toANF_countdownAppSrc]; rfl

/-- Compiled loop body of `countdownStepSrc` used for the universal `O(1)` stack bound. -/
private def cdBodyANF : ANFExpr :=
  .if0 (.var 0) (.ret (.nat 0))
    (.letC (.app (.var 1) (.var 1))
      (.letC (.binOp .sub (.var 1) (.nat 1)) (.tailApp (.var 1) (.var 0))))

/-- Self-closure value for `countdownStepSrc` on the `CEK` machine. -/
private def cdSelfClo : CEKVal :=
  .clo (.ret (.lam cdBodyANF)) []

private theorem countdown_loop_stack_le_one (fuel : Nat) :
    ∀ m : Nat, cekMaxStack fuel ⟨cdBodyANF, [.nat m, cdSelfClo], []⟩ ≤ 1 := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro m
      cases fuel with
      | zero => simp [cekMaxStack]
      | succ f₁ =>
          cases m with
          | zero =>
              simp only [cekMaxStack, cdBodyANF, cekStep, evalVal, List.getElem?_cons_zero,
                List.length_nil]
              cases f₁ <;> simp [cekMaxStack, cekStep]
          | succ m' =>
              simp only [cekMaxStack, cdBodyANF, cekStep, evalVal, List.getElem?_cons_zero,
                List.length_nil]
              cases f₁ with
              | zero => simp [cekMaxStack]
              | succ f₂ =>
                  simp only [cekMaxStack, cekStep, evalVal, cdSelfClo, List.getElem?_cons_succ,
                    List.getElem?_cons_zero, List.length_nil]
                  cases f₂ with
                  | zero => simp [cekMaxStack]
                  | succ f₃ =>
                      simp only [cekMaxStack, cekStep, evalVal, List.length_cons, List.length_nil]
                      cases f₃ with
                      | zero => simp [cekMaxStack]
                      | succ f₄ =>
                          simp only [cekMaxStack, cekStep, evalVal, BinOp.eval,
                            List.getElem?_cons_succ, List.getElem?_cons_zero, List.length_nil]
                          cases f₄ with
                          | zero => simp [cekMaxStack]
                          | succ f₅ =>
                              simp only [cekMaxStack, cekStep, evalVal, List.getElem?_cons_succ,
                                List.getElem?_cons_zero, List.length_nil]
                              have hrec := ih f₅ (by omega) m'
                              change max 0 (max 0 (max 1 (max 0 (max 0
                                (cekMaxStack f₅ ⟨cdBodyANF, [.nat m', cdSelfClo], []⟩))))) ≤ 1
                              omega

/-- **Universal `O(1)` Stack Depth for Tail-Recursive `countdown`:** for EVERY `n : Nat` and EVERY
`fuel : Nat`, `toANF (countdownAppSrc n)` never exceeds stack depth `1` (contrasting with non-tail
`fact 4`, which reaches stack depth `4`). -/
theorem countdown_const_stack_all (n fuel : Nat) :
    cekMaxStack fuel (cekInit (toANF (countdownAppSrc n))) ≤ 1 := by
  rw [toANF_countdownAppSrc]
  change cekMaxStack fuel
    ⟨.letC (.app (.lam (.ret (.lam cdBodyANF))) (.lam (.ret (.lam cdBodyANF))))
      (.tailApp (.var 0) (.nat n)), [], []⟩ ≤ 1
  cases fuel with
  | zero => simp [cekMaxStack]
  | succ f₁ =>
      simp only [cekMaxStack, cekStep, evalVal, List.length_nil]
      cases f₁ with
      | zero => simp [cekMaxStack]
      | succ f₂ =>
          simp only [cekMaxStack, cekStep, evalVal, List.length_cons, List.length_nil]
          cases f₂ with
          | zero => simp [cekMaxStack]
          | succ f₃ =>
              simp only [cekMaxStack, cekStep, evalVal, List.getElem?_cons_zero, List.length_nil]
              have hloop := countdown_loop_stack_le_one f₃ n
              change max 0 (max 1 (max 0 (cekMaxStack f₃ ⟨cdBodyANF, [.nat n, cdSelfClo], []⟩))) ≤ 1
              omega

/-- Exact kernel-checked `rfl` stack-depth contrast at `n = 4`: `toANF (countdownAppSrc 4)` uses
stack depth `1` (vs. `4` for non-tail `toANF (factAppSrc 4)`). -/
theorem trace_countdown4_stack :
    cekMaxStack 40 (cekInit (toANF (countdownAppSrc 4))) = 1 := by
  rw [toANF_countdownAppSrc]; rfl

/-- Constant `O(1)` stack depth witness bundle: exact `cekMaxStack = 1` at `n = 4` by `rfl` AND
universal `cekMaxStack ≤ 1` for every `n` and `fuel` (including `n = 10` and `n = 30`). -/
theorem trace_countdown_const_stack :
    cekMaxStack 40 (cekInit (toANF (countdownAppSrc 4))) = 1 ∧
    (∀ n fuel, cekMaxStack fuel (cekInit (toANF (countdownAppSrc n))) ≤ 1) :=
  ⟨trace_countdown4_stack, countdown_const_stack_all⟩

/-- **Flagship Theorem 3 — Sharpness & Kernel-Checked Traces Bundle:**
combines impure-DCE unsoundness, left-to-right CBV evaluation-order sensitivity, and verified
`SrcEvalNat` / `ANFEval` witnesses for `((1 + 2) + (3 + 4)) = 10`, `fact 4 = 24` (`cekMaxStack = 4`),
and constant-stack tail-recursive `countdown 10 = 0` / `countdown 30 = 0` (`cekMaxStack ≤ 1`
universally, `= 1` at `n = 4`). -/
theorem fsdf93_sharpness_and_traces :
    (¬ SrcEvalNat impureDeadLetSrc 42 ∧ ¬ ANFEval (toANF impureDeadLetSrc) 42 ∧
      SrcEvalNat (.natLit 42) 42 ∧ ANFEval (toANF (.natLit 42)) 42) ∧
    (SrcStep (.add omegaSrc stuckSrc) (.add omegaSrc stuckSrc) ∧
      (∀ e', ¬ SrcStep (.add stuckSrc omegaSrc) e') ∧
      (cekStep (cekInit (toANF (.add omegaSrc stuckSrc)))).isSome = true ∧
      cekStep (cekInit (toANF (.add stuckSrc omegaSrc))) = none) ∧
    (SrcEvalNat arithTreeSrc 10 ∧ ANFEval (toANF arithTreeSrc) 10) ∧
    (SrcEvalNat (factAppSrc 4) 24 ∧ ANFEval (toANF (factAppSrc 4)) 24 ∧
      cekMaxStack 200 (cekInit (toANF (factAppSrc 4))) = 4) ∧
    (SrcEvalNat (countdownAppSrc 10) 0 ∧ ANFEval (toANF (countdownAppSrc 10)) 0 ∧
      SrcEvalNat (countdownAppSrc 30) 0 ∧ ANFEval (toANF (countdownAppSrc 30)) 0 ∧
      cekMaxStack 40 (cekInit (toANF (countdownAppSrc 4))) = 1 ∧
      (∀ n fuel, cekMaxStack fuel (cekInit (toANF (countdownAppSrc n))) ≤ 1)) := by
  have ha10 : ANFEval (toANF arithTreeSrc) 10 := cekEvalFuel_sound trace_arithTree_cek
  have hs10 : SrcEvalNat arithTreeSrc 10 :=
    (fsdf93_src_iff_anf_eval arithTreeSrc_closed 10).mpr ha10
  have ha24 : ANFEval (toANF (factAppSrc 4)) 24 := cekEvalFuel_sound trace_fact4_cek
  have hs24 : SrcEvalNat (factAppSrc 4) 24 :=
    (fsdf93_src_iff_anf_eval (factAppSrc_closed 4) 24).mpr ha24
  have ha0_10 : ANFEval (toANF (countdownAppSrc 10)) 0 := cekEvalFuel_sound trace_countdown10_cek
  have hs0_10 : SrcEvalNat (countdownAppSrc 10) 0 :=
    (fsdf93_src_iff_anf_eval (countdownAppSrc_closed 10) 0).mpr ha0_10
  have ha0_30 : ANFEval (toANF (countdownAppSrc 30)) 0 := cekEvalFuel_sound trace_countdown30_cek
  have hs0_30 : SrcEvalNat (countdownAppSrc 30) 0 :=
    (fsdf93_src_iff_anf_eval (countdownAppSrc_closed 30) 0).mpr ha0_30
  exact ⟨impure_dce_unsound, eval_order_sensitivity_sharpness,
    ⟨hs10, ha10⟩, ⟨hs24, ha24, trace_fact4_stack⟩,
    ⟨hs0_10, ha0_10, hs0_30, ha0_30,
      trace_countdown4_stack, countdown_const_stack_all⟩⟩

end PNP.FSDF93ANFSoundnessAndEquivTheorem
