/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLMultiJobExtractors
import PNP.SecondOrderBoundedArithInclusions

/-!
# `VNC¹ ⊆ VL` Phase 1a: Least-Element Principle, `IsPow2`, & Flat-Cell `BFV` Tap Lookup

This module builds the arithmetic and tap-lookup foundation for compiling `VNC¹`'s Balanced Boolean
Formula Value (`BFV`) axiom into `VL` (`VLProof = CookNguyenProof .vl`) without `pow2`:

1. **Bounded Least-Element Principle (`v0_least_or_none`, `v0_least_unique`):**
   For any `Σ^B_0` predicate `φ(xVar)` and bound `bTerm`, `V⁰` proves either `∀ x < bTerm, ¬φ(x)`
   or the existence of a unique least `x < bTerm` satisfying `φ(x)`.
2. **Divisor-Based Power-of-2 Predicate (`isPow2Form`):**
   Purely `Σ^B_0` arithmetic predicate `1 ≤ s ∧ ∀ d ≤ s, ∀ q ≤ s, (1 < d ∧ s = d * q) → 2 ∣ d`,
   closed under `s = 1`, `s ↦ 8 * s`, and `s ↦ s / 8` (for `7 < s`).
3. **Flat-Cell `BFV` Tap Transition (`bfvTapDestForm`):**
   Maps any flat node-bit `mj = m * W + j < 2 * a * W` and tap `r < 7` to its child flat index
   `(2 * m) * W + d` (or dummy `0`), with `V⁰` totality (`v0_bfvTapDest_tot`), functionality
   (`v0_bfvTapDest_fun`), and internal-node characterization (`v0_bfvTapDest_internal_cases`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

private theorem v0MemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h
private theorem v0MemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'
private theorem v0InHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

local macro "v0step" : tactic => `(tactic| (first
  | rfl
  | exact v0InHead
  | assumption
  | refine v0InTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0MemNil | refine v0MemCons ?_ ?_)
local macro "v0lhs6" : tactic => `(tactic| (
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))
local macro "v0m" : tactic => `(tactic| (
  v0lhs6; v0lhs6; v0lhs6; v0lhs6
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6))

/-! ## Section 1: Bounded `Σ^B_0` Least-Element Principle (`v0_least_or_none`) -/

private theorem substVar_overwrite_shape {x d' : Nat} (hne : x ≠ d') (s sd' : NumTerm)
    (φ : SigmaB0Form) :
    SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var x s) d' sd')
      (updateEnv NumTerm.var d' sd')
      (φ.substNum x (.var d')) (φ.substNum x (.var d')) := by
  let eL := updateEnv (updateEnv NumTerm.var x s) d' sd'
  let eR := updateEnv NumTerm.var d' sd'
  have h1 := sameArithShapeEnv_substVar (A := []) x d' φ eL
  have h2 := sameArithShapeEnv_substVar (A := []) x d' φ eR
  have hdL : eL d' = sd' := updateEnv_same _ _ _
  have hdR : eR d' = sd' := updateEnv_same _ _ _
  rw [hdL] at h1; rw [hdR] at h2
  have heq : updateEnv eL x sd' = updateEnv eR x sd' := by
    funext y; dsimp only [eL, eR]
    by_cases hyx : y = x
    · subst hyx; simp [updateEnv]
    · by_cases hyd : y = d' <;> simp [updateEnv, hyx, hyd]
  rw [heq] at h1
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2

/-- Formula stating that either no `d < bTerm` satisfies `φ(xVar := d)` or there is a least such
`d < bTerm` (using `d'Var` as the inner minimality variable). -/
def leastOrNoneForm (xVar d'Var : Nat) (bTerm : NumTerm) (φ : SigmaB0Form) : SigmaB0Form :=
  .or (.bAll xVar bTerm (.neg φ))
    (.bEx xVar bTerm
      (.and φ (.bAll d'Var (.var xVar) (.neg (φ.substNum xVar (.var d'Var))))))

/-- `V⁰` Bounded Least-Element Principle: for any `Σ^B_0` formula `φ` in variable `xVar` and any
bound `bTerm`, either `∀ d < bTerm, ¬φ(d)` or there exists a least `d < bTerm` satisfying `φ(d)`. -/
def v0_least_or_none (xVar d'Var : Nat) (bTerm : NumTerm) (φ : SigmaB0Form)
    (hxd' : xVar ≠ d'Var) (hd'Fresh : φ.maxVar < d'Var) :
    V0ExtProof [] [leastOrNoneForm xVar d'Var bTerm φ] := by
  let φd' := φ.substNum xVar (.var d'Var)
  let xInd := max (max xVar d'Var) (max φ.maxVar φd'.maxVar) + 1
  have hxI : xVar < xInd := by dsimp only [xInd]; omega
  have hd'I : d'Var < xInd := by dsimp only [xInd]; omega
  have hφI : φ.maxVar < xInd := by dsimp only [xInd]; omega
  have hφd'I : φd'.maxVar < xInd := by dsimp only [xInd]; omega
  refine v0IndClean xInd (fun τ => leastOrNoneForm xVar d'Var τ φ) bTerm
    (fun s => ⟨⟨fun _ _ _ => by simp [evalSub, updateEnv],
        fun sx => sameArithShapeEnv_self [] φ _ _ fun y hy _ _ _ => by
          by_cases hyx : y = xVar
          · subst hyx; simp [updateEnv]
          · rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ (by omega : y ≠ xInd),
                updateEnv_ne _ _ hyx]⟩,
      ⟨fun _ _ _ => by simp [evalSub, updateEnv],
        fun sx => ⟨sameArithShapeEnv_self [] φ _ _ fun y hy _ _ _ => by
            by_cases hyx : y = xVar
            · subst hyx; simp [updateEnv]
            · rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ (by omega : y ≠ xInd),
                  updateEnv_ne _ _ hyx],
          ⟨fun _ _ _ => by simp [evalSub, updateEnv],
           fun sd' => sameArithShapeEnv_self [] φd' _ _ fun y hy _ _ _ => by
            by_cases hyd : y = d'Var
            · subst hyd; simp [updateEnv]
            · by_cases hyx : y = xVar
              · subst hyx; simp [updateEnv, hyd]
              · rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyx,
                    updateEnv_ne _ _ (by omega : y ≠ xInd),
                    updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyx]⟩⟩⟩⟩)
    ?_ (fun z hz => ?_)
  · refine .orR₁ _ _ ?_
    exact v0BAllIntroBnd xVar .zero (.neg φ) xInd (fun d => .neg (φ.substNum xVar (.var d)))
      (fun d _ => sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var)
      fun d _ => v0WR (v0WL (v0ArithFalse (.lt (.var d) .zero) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0m)) (fun _ h => nomatch h)
  · have hzX : xInd ≤ (leastOrNoneForm xVar d'Var (.var xInd) φ).maxVar := by
      dsimp only [leastOrNoneForm, SigmaB0Form.maxVar, NumTerm.maxVar]
      exact Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hzI : xInd < z := Nat.lt_of_le_of_lt (Nat.le_trans hzX (Nat.le_max_left _ _)) hz
    clear hz hzX
    dsimp only [leastOrNoneForm]
    refine .orL _ _ ?_ ?_
    · -- Case 1: `∀ xVar < z, ¬φ(xVar)`. Split on `φ[xVar := z]`.
      refine v0CaseSplit (φ.substNum xVar (.var z)) ?_ ?_
      · -- Subcase 1a: `φ[xVar := z]` holds -> witness `xVar := z`.
        refine .orR₂ _ _ ?_
        refine v0BExWit xVar (.add (.var z) .one) (.var z)
          (.and φ (.bAll d'Var (.var xVar) (.neg φd')))
          (.and (φ.substNum xVar (.var z)) (.bAll d'Var (.var z) (.neg φd')))
          ⟨sameArithShapeEnv_substVar (A := []) xVar z φ NumTerm.var,
           ⟨fun _ _ _ => by simp [evalSub, updateEnv],
            fun sd' => substVar_overwrite_shape hxd' (.var z) sd' φ⟩⟩
          (v0WL (v0ArithTrue (.lt (.var z) (.add (.var z) .one)) rfl fun _ _ => by
            simp [satArithAtom, NumTerm.evalLen]) (by v0m))
          (.andR _ _ (v0W (.ax (φ.substNum xVar (.var z))) (by v0m) (by v0m)) ?_)
        refine v0BAllIntroBnd d'Var (.var z) (.neg φd') (z + 1)
          (fun d => .neg (φ.substNum xVar (.var d)))
          (fun d hd => by
            show SameArithShapeEnv [] _ _ φd' (φ.substNum xVar (.var d))
            have h1 := sameArithShapeEnv_substVar (A := []) xVar d'Var φ
              (updateEnv NumTerm.var d'Var (.var d))
            rw [updateEnv_same] at h1
            have h2 := sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var
            have hmid : SameArithShapeEnv []
                (updateEnv (updateEnv NumTerm.var d'Var (.var d)) xVar (.var d))
                (updateEnv NumTerm.var xVar (.var d)) φ φ :=
              sameArithShapeEnv_self [] φ _ _ fun y hy _ _ _ => by
                by_cases hyx : y = xVar
                · subst hyx; simp [updateEnv]
                · rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ (by omega : y ≠ d'Var),
                      updateEnv_ne _ _ hyx]
            exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
              (sameArithShapeEnv_trans hmid h2))
          fun d hd => ?_
        refine v0WL (Γ := [.bAll xVar (.var z) (.neg φ), .lt (.var d) (.var z)]) ?_ (by v0m)
        exact v0BAllUse xVar (.var z) (.var d) (.neg φ) (.neg (φ.substNum xVar (.var d)))
          (sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var)
          (v0W (.ax (.lt (.var d) (.var z))) (by v0m) (by v0m))
          (v0W (.ax (.neg (φ.substNum xVar (.var d)))) (by v0m) (by v0m))
      · -- Subcase 1b: `¬φ[xVar := z]` -> `∀ xVar < z + 1, ¬φ`.
        refine .orR₁ _ _ ?_
        refine v0BAllIntroBnd xVar (.add (.var z) .one) (.neg φ) (z + 1)
          (fun d => .neg (φ.substNum xVar (.var d)))
          (fun d _ => sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var)
          fun d hd => ?_
        refine v0ArithOr (.lt (.var d) (.var z)) (.le (.var z) (.var d)) rfl rfl
          (fun ρ L => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.lt_or_ge (ρ d) (ρ z)).imp decide_eq_true decide_eq_true) ?_ ?_
        · refine v0WL (Γ := [.bAll xVar (.var z) (.neg φ), .lt (.var d) (.var z)]) ?_ (by v0m)
          exact v0BAllUse xVar (.var z) (.var d) (.neg φ) (.neg (φ.substNum xVar (.var d)))
            (sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var)
            (v0W (.ax (.lt (.var d) (.var z))) (by v0m) (by v0m))
            (v0W (.ax (.neg (φ.substNum xVar (.var d)))) (by v0m) (by v0m))
        · refine v0Cut1 (.eq (.var z) (.var d))
            (v0Arith2 (.le (.var z) (.var d)) (.lt (.var d) (.add (.var z) .one))
              (.eq (.var z) (.var d)) rfl rfl rfl fun _ _ h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
          exact v0WL (v0SubstEq xVar (.var z) (.var d) (.neg φ)) (by v0m)
    · -- Case 2: `∃ d < z, φ(d) ∧ ∀ d' < d, ¬φ(d')` -> lift `< z` to `< z + 1`.
      refine .orR₂ _ _ ?_
      refine v0BExElimBnd xVar (.var z) _ (z + 1)
        (fun d => .and (φ.substNum xVar (.var d)) (.bAll d'Var (.var d) (.neg φd')))
        (fun d _ => ⟨sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var,
          ⟨fun _ _ _ => by simp [evalSub, updateEnv],
           fun sd' => substVar_overwrite_shape hxd' (.var d) sd' φ⟩⟩)
        fun d hd => ?_
      refine v0Cut1 (.lt (.var d) (.add (.var z) .one))
        (v0Arith1 (.lt (.var d) (.var z)) (.lt (.var d) (.add (.var z) .one))
          rfl rfl fun _ _ h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) ?_
      exact v0BExWit xVar (.add (.var z) .one) (.var d)
        (.and φ (.bAll d'Var (.var xVar) (.neg φd')))
        (.and (φ.substNum xVar (.var d)) (.bAll d'Var (.var d) (.neg φd')))
        ⟨sameArithShapeEnv_substVar (A := []) xVar d φ NumTerm.var,
         ⟨fun _ _ _ => by simp [evalSub, updateEnv],
          fun sd' => substVar_overwrite_shape hxd' (.var d) sd' φ⟩⟩
        (v0W (.ax (.lt (.var d) (.add (.var z) .one))) (by v0m) (by v0m))
        (v0W (.ax (.and (φ.substNum xVar (.var d)) (.bAll d'Var (.var d) (.neg φd'))))
          (by v0m) (by v0m))

/-- Uniqueness of the least witness: if `φ(d₁)` with `∀ d' < d₁, ¬φ(d')` and `φ(d₂)` with
`∀ d' < d₂, ¬φ(d')`, then `d₁ = d₂`. -/
def v0_least_unique (xVar d'Var d₁ d₂ : Nat) (φ : SigmaB0Form)
    (hxd' : xVar ≠ d'Var) (hd'Fresh : φ.maxVar < d'Var) :
    let φd' := φ.substNum xVar (.var d'Var)
    V0ExtProof [φ.substNum xVar (.var d₁), .bAll d'Var (.var d₁) (.neg φd'),
      φ.substNum xVar (.var d₂), .bAll d'Var (.var d₂) (.neg φd')]
      [.eq (.var d₁) (.var d₂)] := by
  let φd' := φ.substNum xVar (.var d'Var)
  let _ := hxd'
  have hRefute : ∀ a b : Nat,
      V0ExtProof [.lt (.var a) (.var b), φ.substNum xVar (.var a),
        .bAll d'Var (.var b) (.neg φd')] [] := fun a b => by
    have hsh : SameArithShapeEnv [] (updateEnv NumTerm.var d'Var (.var a)) NumTerm.var
        (.neg φd') (.neg (φ.substNum xVar (.var a))) := by
      show SameArithShapeEnv [] _ _ φd' (φ.substNum xVar (.var a))
      have h1 := sameArithShapeEnv_substVar (A := []) xVar d'Var φ
        (updateEnv NumTerm.var d'Var (.var a))
      rw [updateEnv_same] at h1
      have h2 := sameArithShapeEnv_substVar (A := []) xVar a φ NumTerm.var
      have hmid : SameArithShapeEnv []
          (updateEnv (updateEnv NumTerm.var d'Var (.var a)) xVar (.var a))
          (updateEnv NumTerm.var xVar (.var a)) φ φ :=
        sameArithShapeEnv_self [] φ _ _ fun y hy _ _ _ => by
          by_cases hyx : y = xVar
          · subst hyx; simp [updateEnv]
          · rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ (by omega : y ≠ d'Var),
                updateEnv_ne _ _ hyx]
      exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
        (sameArithShapeEnv_trans hmid h2)
    refine v0WL (Γ := [.bAll d'Var (.var b) (.neg φd'),
        .lt (.var a) (.var b), φ.substNum xVar (.var a)]) ?_ (by v0m)
    exact v0BAllUse d'Var (.var b) (.var a) (.neg φd') (.neg (φ.substNum xVar (.var a)))
      hsh (v0W (.ax (.lt (.var a) (.var b))) (by v0m) (by v0m))
      (.negL _ (v0W (.ax (φ.substNum xVar (.var a))) (by v0m) (by v0m)))
  refine v0ArithOr (.lt (.var d₁) (.var d₂)) (.le (.var d₂) (.var d₁)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.lt_or_ge (ρ d₁) (ρ d₂)).imp decide_eq_true decide_eq_true)
    (v0WR (v0WL (hRefute d₁ d₂) (by v0m)) (fun _ h => nomatch h)) ?_
  refine v0ArithOr (.lt (.var d₂) (.var d₁)) (.le (.var d₁) (.var d₂)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.lt_or_ge (ρ d₂) (ρ d₁)).imp decide_eq_true decide_eq_true)
    (v0WR (v0WL (hRefute d₂ d₁) (by v0m)) (fun _ h => nomatch h)) ?_
  exact v0Arith2 (.le (.var d₂) (.var d₁)) (.le (.var d₁) (.var d₂)) (.eq (.var d₁) (.var d₂))
    rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega

/-! ## Section 2: Divisor-Based Power-of-2 Predicate (`isPow2Form`) -/

/-- Purely `Σ^B_0` divisor-based characterization of powers of `2` without `pow2`:
`1 ≤ s ∧ ∀ d < s + 1, ∀ q < s + 1, (1 < d ∧ s = d * q) → ∃ k < d, d = 2 * k`. -/
def isPow2Form (sTerm : NumTerm) : SigmaB0Form :=
  let dVar := sTerm.maxVar + 1
  let qVar := dVar + 1
  let kVar := qVar + 1
  .and (.le .one sTerm)
    (.bAll dVar (.add sTerm .one)
      (.bAll qVar (.add sTerm .one)
        (.imp (.and (.lt .one (.var dVar)) (.eq sTerm (.mul (.var dVar) (.var qVar))))
          (.bEx kVar (.var dVar) (.eq (.var dVar) (.add (.var kVar) (.var kVar)))))))

/-- `SameArithShapeEnv` congruence for `isPow2Form` across environments. -/
theorem sameArithShapeEnv_isPow2 {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t₁ t₂ : NumTerm}
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) :
    SameArithShapeEnv C s₁ s₂ (isPow2Form t₁) (isPow2Form t₂) := by
  let d1 := t₁.maxVar + 1; let q1 := d1 + 1; let k1 := q1 + 1
  let d2 := t₂.maxVar + 1; let q2 := d2 + 1; let k2 := q2 + 1
  refine ⟨fun ρ L hC => by
      show 1 ≤ evalSub s₁ ρ L t₁ ↔ 1 ≤ evalSub s₂ ρ L t₂
      rw [ht ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub s₁ ρ L t₁ + 1 = evalSub s₂ ρ L t₂ + 1
      rw [ht ρ L hC],
     fun sd => ⟨fun ρ L hC => by
      have h1 := evalSub_congr_maxVar (updateEnv s₁ d1 sd) s₁ ρ L t₁ fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]
      have h2 := evalSub_congr_maxVar (updateEnv s₂ d2 sd) s₂ ρ L t₂ fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)]
      show evalSub (updateEnv s₁ d1 sd) ρ L t₁ + 1 = evalSub (updateEnv s₂ d2 sd) ρ L t₂ + 1
      rw [h1, h2, ht ρ L hC],
      fun sq => ⟨⟨fun _ _ _ => by
          show 1 < (updateEnv (updateEnv s₁ d1 sd) q1 sq d1).evalLen _ _ ↔
            1 < (updateEnv (updateEnv s₂ d2 sd) q2 sq d2).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [q1]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [q2]; omega), updateEnv_same],
        fun ρ L hC => by
          have h1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ d1 sd) q1 sq) s₁ ρ L t₁
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [q1, d1]; omega),
                  updateEnv_ne _ _ (by dsimp only [d1]; omega)]
          have h2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ d2 sd) q2 sq) s₂ ρ L t₂
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [q2, d2]; omega),
                  updateEnv_ne _ _ (by dsimp only [d2]; omega)]
          show evalSub (updateEnv (updateEnv s₁ d1 sd) q1 sq) ρ L t₁ =
              (updateEnv (updateEnv s₁ d1 sd) q1 sq d1).evalLen ρ L *
                (updateEnv (updateEnv s₁ d1 sd) q1 sq q1).evalLen ρ L ↔
            evalSub (updateEnv (updateEnv s₂ d2 sd) q2 sq) ρ L t₂ =
              (updateEnv (updateEnv s₂ d2 sd) q2 sq d2).evalLen ρ L *
                (updateEnv (updateEnv s₂ d2 sd) q2 sq q2).evalLen ρ L
          rw [h1, h2, ht ρ L hC,
              updateEnv_ne _ _ (by dsimp only [q1]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [q2]; omega), updateEnv_same, updateEnv_same]⟩,
       ⟨fun _ _ _ => by
          show (updateEnv (updateEnv s₁ d1 sd) q1 sq d1).evalLen _ _ =
            (updateEnv (updateEnv s₂ d2 sd) q2 sq d2).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [q1]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [q2]; omega), updateEnv_same],
        fun sk _ _ _ => by
          show (updateEnv (updateEnv (updateEnv s₁ d1 sd) q1 sq) k1 sk d1).evalLen _ _ =
              (updateEnv (updateEnv (updateEnv s₁ d1 sd) q1 sq) k1 sk k1).evalLen _ _ +
                (updateEnv (updateEnv (updateEnv s₁ d1 sd) q1 sq) k1 sk k1).evalLen _ _ ↔
            (updateEnv (updateEnv (updateEnv s₂ d2 sd) q2 sq) k2 sk d2).evalLen _ _ =
              (updateEnv (updateEnv (updateEnv s₂ d2 sd) q2 sq) k2 sk k2).evalLen _ _ +
                (updateEnv (updateEnv (updateEnv s₂ d2 sd) q2 sq) k2 sk k2).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [k1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [k2, q2]; omega),
              updateEnv_ne _ _ (by dsimp only [q2]; omega), updateEnv_same, updateEnv_same]⟩⟩⟩⟩⟩

private def v0_isPow2_use (sTerm : NumTerm) (d q : Nat)
    (hd : sTerm.maxVar + 3 < d) (_hq : sTerm.maxVar + 3 < q) :
    let k0 := sTerm.maxVar + 3
    V0ExtProof [isPow2Form sTerm, .lt (.var d) (.add sTerm .one), .lt (.var q) (.add sTerm .one),
      .lt .one (.var d), .eq sTerm (.mul (.var d) (.var q))]
      [.bEx k0 (.var d) (.eq (.var d) (.add (.var k0) (.var k0)))] := by
  let d0 := sTerm.maxVar + 1; let q0 := d0 + 1; let k0 := q0 + 1
  dsimp only [isPow2Form]
  refine v0AndL _ _ (v0SwapL _ _ ?_)
  let midQ := SigmaB0Form.bAll q0 (.add sTerm .one)
    (.imp (.and (.lt .one (.var d)) (.eq sTerm (.mul (.var d) (.var q0))))
      (.bEx k0 (.var d) (.eq (.var d) (.add (.var k0) (.var k0)))))
  refine v0BAllUse d0 (.add sTerm .one) (.var d) _ midQ
    ⟨fun ρ L _ => evalSub_upd_fresh d0 (t := .add sTerm .one)
        (by dsimp only [d0, NumTerm.maxVar]; omega) (.var d) ρ L,
     fun sq => ⟨⟨fun _ _ _ => by
        show 1 < (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq d0).evalLen _ _ ↔
          1 < (updateEnv NumTerm.var q0 sq d).evalLen _ _
        rw [updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)],
       fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq
        let eR := updateEnv NumTerm.var q0 sq
        have hS1 := evalSub_congr_maxVar eL NumTerm.var ρ L sTerm fun y hy => by
          dsimp only [eL]
          rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega),
              updateEnv_ne _ _ (by dsimp only [d0]; omega)]
        have hS2 := evalSub_congr_maxVar eR NumTerm.var ρ L sTerm fun y hy => by
          dsimp only [eR]; rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)]
        show evalSub eL ρ L sTerm = (eL d0).evalLen ρ L * (eL q0).evalLen ρ L ↔
          evalSub eR ρ L sTerm = (eR d).evalLen ρ L * (eR q0).evalLen ρ L
        dsimp only [eL, eR] at hS1 hS2 ⊢
        rw [hS1, hS2, updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same,
            updateEnv_same, updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same]⟩,
      ⟨fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq d0).evalLen _ _ =
          (updateEnv NumTerm.var q0 sq d).evalLen _ _
        rw [updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)],
       fun sk _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq) k0 sk d0).evalLen _ _ =
            (updateEnv (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq) k0 sk k0).evalLen _ _ +
              (updateEnv (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq) k0 sk k0).evalLen _ _ ↔
          (updateEnv (updateEnv NumTerm.var q0 sq) k0 sk d).evalLen _ _ =
            (updateEnv (updateEnv NumTerm.var q0 sq) k0 sk k0).evalLen _ _ +
              (updateEnv (updateEnv NumTerm.var q0 sq) k0 sk k0).evalLen _ _
        rw [updateEnv_ne _ _ (by dsimp only [k0, q0]; omega),
            updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [k0, q0, d0]; omega),
            updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same]⟩⟩⟩
    (v0W (.ax (.lt (.var d) (.add sTerm .one))) (by v0m) (by v0m)) ?_
  exact v0BAllUse q0 (.add sTerm .one) (.var q) _
    (.imp (.and (.lt .one (.var d)) (.eq sTerm (.mul (.var d) (.var q))))
      (.bEx k0 (.var d) (.eq (.var d) (.add (.var k0) (.var k0)))))
    ⟨⟨fun _ _ _ => by
        show 1 < (updateEnv NumTerm.var q0 (.var q) d).evalLen _ _ ↔ 1 < _
        rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)]; rfl,
      fun ρ L _ => by
        have hS := evalSub_upd_fresh q0 (t := sTerm) (by dsimp only [q0, d0]; omega) (.var q) ρ L
        show evalSub (updateEnv NumTerm.var q0 (.var q)) ρ L sTerm =
            (updateEnv NumTerm.var q0 (.var q) d).evalLen ρ L *
              (updateEnv NumTerm.var q0 (.var q) q0).evalLen ρ L ↔
          sTerm.evalLen ρ L = ρ d * ρ q
        rw [hS, updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same]; rfl⟩,
     ⟨fun _ _ _ => by
        show (updateEnv NumTerm.var q0 (.var q) d).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)]; rfl,
      fun sk _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var q0 (.var q)) k0 sk d).evalLen _ _ =
            (updateEnv (updateEnv NumTerm.var q0 (.var q)) k0 sk k0).evalLen _ _ +
              (updateEnv (updateEnv NumTerm.var q0 (.var q)) k0 sk k0).evalLen _ _ ↔
          (updateEnv NumTerm.var k0 sk d).evalLen _ _ =
            (updateEnv NumTerm.var k0 sk k0).evalLen _ _ +
              (updateEnv NumTerm.var k0 sk k0).evalLen _ _
        rw [updateEnv_ne _ _ (by dsimp only [k0, q0, d0]; omega),
            updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [k0, q0, d0]; omega), updateEnv_same]⟩⟩
    (v0W (.ax (.lt (.var q) (.add sTerm .one))) (by v0m) (by v0m))
    (v0ImpL _ _
      (.andR _ _
        (v0W (.ax (.lt .one (.var d))) (by v0m) (by v0m))
        (v0W (.ax (.eq sTerm (.mul (.var d) (.var q)))) (by v0m) (by v0m)))
      (v0W (.ax (.bEx k0 (.var d) (.eq (.var d) (.add (.var k0) (.var k0))))) (by v0m) (by v0m)))

private def v0_isPow2_intro (sTerm : NumTerm) {Γ : List SigmaB0Form}
    (hle1 : V0ExtProof Γ [.le .one sTerm])
    (hdiv : ∀ d q : Nat, sTerm.maxVar + 4 < d → d < q →
      V0ExtProof (.lt (.var d) (.add sTerm .one) :: .lt (.var q) (.add sTerm .one) ::
        .lt .one (.var d) :: .eq sTerm (.mul (.var d) (.var q)) :: Γ)
        [.bEx (sTerm.maxVar + 3) (.var d)
          (.eq (.var d) (.add (.var (sTerm.maxVar + 3)) (.var (sTerm.maxVar + 3))))]) :
    V0ExtProof Γ [isPow2Form sTerm] := by
  let d0 := sTerm.maxVar + 1; let q0 := d0 + 1; let k0 := q0 + 1
  dsimp only [isPow2Form]
  refine .andR _ _ hle1 ?_
  refine v0BAllIntroBnd d0 (.add sTerm .one) _ (sTerm.maxVar + 4)
    (fun d => .bAll q0 (.add sTerm .one)
      (.imp (.and (.lt .one (.var d)) (.eq sTerm (.mul (.var d) (.var q0))))
        (.bEx k0 (.var d) (.eq (.var d) (.add (.var k0) (.var k0))))))
    (fun d hd => ⟨fun ρ L _ => evalSub_upd_fresh d0 (t := .add sTerm .one)
        (by dsimp only [d0, NumTerm.maxVar]; omega) (.var d) ρ L,
      fun sq => ⟨⟨fun _ _ _ => by
          show 1 < (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq d0).evalLen _ _ ↔
            1 < (updateEnv NumTerm.var q0 sq d).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)],
        fun ρ L _ => by
          let eL := updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq
          let eR := updateEnv NumTerm.var q0 sq
          have hS1 := evalSub_congr_maxVar eL NumTerm.var ρ L sTerm fun y hy => by
            dsimp only [eL]
            rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega),
                updateEnv_ne _ _ (by dsimp only [d0]; omega)]
          have hS2 := evalSub_congr_maxVar eR NumTerm.var ρ L sTerm fun y hy => by
            dsimp only [eR]; rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)]
          show evalSub eL ρ L sTerm = (eL d0).evalLen ρ L * (eL q0).evalLen ρ L ↔
            evalSub eR ρ L sTerm = (eR d).evalLen ρ L * (eR q0).evalLen ρ L
          dsimp only [eL, eR] at hS1 hS2 ⊢
          rw [hS1, hS2, updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same,
              updateEnv_same, updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same]⟩,
       ⟨fun _ _ _ => by
          show (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq d0).evalLen _ _ =
            (updateEnv NumTerm.var q0 sq d).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)],
        fun sk _ _ _ => by
          show (updateEnv (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq) k0 sk d0).evalLen _ _ =
              (updateEnv (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq) k0 sk k0).evalLen _ _ +
                (updateEnv (updateEnv (updateEnv NumTerm.var d0 (.var d)) q0 sq) k0 sk k0).evalLen _ _ ↔
            (updateEnv (updateEnv NumTerm.var q0 sq) k0 sk d).evalLen _ _ =
              (updateEnv (updateEnv NumTerm.var q0 sq) k0 sk k0).evalLen _ _ +
                (updateEnv (updateEnv NumTerm.var q0 sq) k0 sk k0).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [k0, q0]; omega),
              updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [k0, q0, d0]; omega),
              updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same]⟩⟩⟩)
    fun d hd => ?_
  exact v0BAllIntroBnd q0 (.add sTerm .one) _ d
    (fun q => .imp (.and (.lt .one (.var d)) (.eq sTerm (.mul (.var d) (.var q))))
      (.bEx k0 (.var d) (.eq (.var d) (.add (.var k0) (.var k0)))))
    (fun q hq => ⟨⟨fun _ _ _ => by
        show 1 < (updateEnv NumTerm.var q0 (.var q) d).evalLen _ _ ↔ 1 < _
        rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)]; rfl,
      fun ρ L _ => by
        have hS := evalSub_upd_fresh q0 (t := sTerm) (by dsimp only [q0, d0]; omega) (.var q) ρ L
        show evalSub (updateEnv NumTerm.var q0 (.var q)) ρ L sTerm =
            (updateEnv NumTerm.var q0 (.var q) d).evalLen ρ L *
              (updateEnv NumTerm.var q0 (.var q) q0).evalLen ρ L ↔
          sTerm.evalLen ρ L = ρ d * ρ q
        rw [hS, updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same]; rfl⟩,
     ⟨fun _ _ _ => by
        show (updateEnv NumTerm.var q0 (.var q) d).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by dsimp only [q0, d0]; omega)]; rfl,
      fun sk _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var q0 (.var q)) k0 sk d).evalLen _ _ =
            (updateEnv (updateEnv NumTerm.var q0 (.var q)) k0 sk k0).evalLen _ _ +
              (updateEnv (updateEnv NumTerm.var q0 (.var q)) k0 sk k0).evalLen _ _ ↔
          (updateEnv NumTerm.var k0 sk d).evalLen _ _ =
            (updateEnv NumTerm.var k0 sk k0).evalLen _ _ +
              (updateEnv NumTerm.var k0 sk k0).evalLen _ _
        rw [updateEnv_ne _ _ (by dsimp only [k0, q0, d0]; omega),
            updateEnv_ne _ _ (by dsimp only [q0, d0]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [k0, q0, d0]; omega), updateEnv_same]⟩⟩)
    fun q hq => v0ImpR _ _ (v0AndL _ _ (v0WL (hdiv d q hd hq) (by v0m)))

/-- `1` is a power of `2` in `V⁰`. -/
def v0_isPow2_one : V0ExtProof [] [isPow2Form .one] :=
  v0_isPow2_intro .one
    (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
    fun d _ _ _ => v0ArithBot2 (.lt (.var d) (.add .one .one)) (.lt .one (.var d))
      rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega

/-- Doubling preserves `isPow2Form` in `V⁰`. -/
def v0_isPow2_mul2 (sTerm : NumTerm) :
    V0ExtProof [isPow2Form sTerm] [isPow2Form (.add sTerm sTerm)] := by
  let twoS := NumTerm.add sTerm sTerm
  have hMaxEq : twoS.maxVar = sTerm.maxVar := by dsimp only [twoS, NumTerm.maxVar]; omega
  let k0 := twoS.maxVar + 3
  have h1leS : V0ExtProof [isPow2Form sTerm] [.le .one sTerm] := by
    dsimp only [isPow2Form]
    exact v0AndL _ _ (v0W (.ax (.le .one sTerm)) (by v0m) (by v0m))
  refine v0Cut1 (.le .one sTerm) h1leS ?_
  refine v0_isPow2_intro twoS
    (v0Arith1 (.le .one sTerm) (.le .one twoS) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, twoS, NumTerm.evalLen] at h ⊢; omega)
    fun d q hd hq => ?_
  let twoT := NumTerm.add .one .one
  -- Decode `d = qd * 2 + rd` (`qd < d, rd < 2`).
  refine v0Cut1 (.lt (.var d) (.mul (.var d) twoT))
    (v0Arith1 (.lt .one (.var d)) (.lt (.var d) (.mul (.var d) twoT)) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, twoT, NumTerm.evalLen] at h ⊢; omega) ?_
  let qd0 := max (NumTerm.var d).maxVar (max (NumTerm.var d).maxVar twoT.maxVar) + 1
  let rd0 := qd0 + 1
  refine v0CutW (.bEx qd0 (.var d) (.bEx rd0 twoT
      (.eq (.var d) (.add (.mul (.var qd0) twoT) (.var rd0)))))
    (v0_pair_decode (.var d) (.var d) twoT) (by v0m) ?_
  refine v0BExElimBnd qd0 (.var d) _ (max q rd0 + 1)
    (fun qd => .bEx rd0 twoT (.eq (.var d) (.add (.mul (.var qd) twoT) (.var rd0))))
    (fun qd _ => ⟨fun _ _ _ => by simp [twoT, evalSub, NumTerm.evalLen],
      fun sr _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var qd0 (.var qd)) rd0 sr d).evalLen _ _ =
            (updateEnv (updateEnv NumTerm.var qd0 (.var qd)) rd0 sr qd0).evalLen _ _ * 2 +
              (updateEnv (updateEnv NumTerm.var qd0 (.var qd)) rd0 sr rd0).evalLen _ _ ↔
          (updateEnv NumTerm.var rd0 sr d).evalLen _ _ =
            (updateEnv NumTerm.var rd0 sr qd).evalLen _ _ * 2 +
              (updateEnv NumTerm.var rd0 sr rd0).evalLen _ _
        rw [updateEnv_ne _ _ (by dsimp only [rd0, qd0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [qd0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [rd0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [rd0, qd0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    (fun qd hqd => v0SwapL _ _ ?_)
  refine v0BExElimBnd rd0 twoT _ (qd + 1)
    (fun rd => .eq (.var d) (.add (.mul (.var qd) twoT) (.var rd)))
    (fun rd _ _ _ _ => by
      show (updateEnv NumTerm.var rd0 (.var rd) d).evalLen _ _ =
          (updateEnv NumTerm.var rd0 (.var rd) qd).evalLen _ _ * 2 +
            (updateEnv NumTerm.var rd0 (.var rd) rd0).evalLen _ _ ↔ _
      rw [updateEnv_ne _ _ (by dsimp only [rd0, qd0, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun rd hrd => ?_
  refine v0ArithOr (.eq (.var rd) .zero) (.lt .zero (.var rd)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.eq_zero_or_pos (ρ rd)).imp decide_eq_true decide_eq_true) ?_ ?_
  · -- `rd = 0` -> `d = qd + qd`, witness `k0 := qd`.
    refine v0Cut1 (.eq (.var d) (.add (.var qd) (.var qd)))
      (v0Arith2 (.eq (.var d) (.add (.mul (.var qd) twoT) (.var rd))) (.eq (.var rd) .zero)
        (.eq (.var d) (.add (.var qd) (.var qd))) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, twoT, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    exact v0BExWit k0 (.var d) (.var qd)
      (.eq (.var d) (.add (.var k0) (.var k0)))
      (.eq (.var d) (.add (.var qd) (.var qd)))
      (fun _ _ _ => by
        show (updateEnv NumTerm.var k0 (.var qd) d).evalLen _ _ =
          (updateEnv NumTerm.var k0 (.var qd) k0).evalLen _ _ +
            (updateEnv NumTerm.var k0 (.var qd) k0).evalLen _ _ ↔ _
        rw [updateEnv_ne _ _ (by dsimp only [k0]; omega), updateEnv_same]; rfl)
      (v0W (.ax (.lt (.var qd) (.var d))) (by v0m) (by v0m))
      (v0W (.ax (.eq (.var d) (.add (.var qd) (.var qd)))) (by v0m) (by v0m))
  · -- `0 < rd` -> `rd = 1` (`d` is odd); decode `q = qq * 2 + rq`.
    refine v0Cut1 (.lt (.var q) (.mul (.var q) twoT))
      (v0Arith2 (.le .one sTerm) (.eq twoS (.mul (.var d) (.var q)))
        (.lt (.var q) (.mul (.var q) twoT)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, twoS, twoT, NumTerm.evalLen] at h1 h2 ⊢
          rcases Nat.eq_zero_or_pos (ρ q) with hq0 | hqp
          · rw [hq0, Nat.mul_zero] at h2; omega
          · omega) ?_
    let qq0 := max (NumTerm.var q).maxVar (max (NumTerm.var q).maxVar twoT.maxVar) + 1
    let rq0 := qq0 + 1
    refine v0CutW (.bEx qq0 (.var q) (.bEx rq0 twoT
        (.eq (.var q) (.add (.mul (.var qq0) twoT) (.var rq0)))))
      (v0_pair_decode (.var q) (.var q) twoT) (by v0m) ?_
    refine v0BExElimBnd qq0 (.var q) _ (max rd rq0 + 1)
      (fun qq => .bEx rq0 twoT (.eq (.var q) (.add (.mul (.var qq) twoT) (.var rq0))))
      (fun qq _ => ⟨fun _ _ _ => by simp [twoT, evalSub, NumTerm.evalLen],
        fun sr _ _ _ => by
          show (updateEnv (updateEnv NumTerm.var qq0 (.var qq)) rq0 sr q).evalLen _ _ =
              (updateEnv (updateEnv NumTerm.var qq0 (.var qq)) rq0 sr qq0).evalLen _ _ * 2 +
                (updateEnv (updateEnv NumTerm.var qq0 (.var qq)) rq0 sr rq0).evalLen _ _ ↔
            (updateEnv NumTerm.var rq0 sr q).evalLen _ _ =
              (updateEnv NumTerm.var rq0 sr qq).evalLen _ _ * 2 +
                (updateEnv NumTerm.var rq0 sr rq0).evalLen _ _
          rw [updateEnv_ne _ _ (by dsimp only [rq0, qq0, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [qq0, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [rq0]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [rq0, qq0, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
      (fun qq hqq => v0SwapL _ _ ?_)
    refine v0BExElimBnd rq0 twoT _ (qq + 1)
      (fun rq => .eq (.var q) (.add (.mul (.var qq) twoT) (.var rq)))
      (fun rq _ _ _ _ => by
        show (updateEnv NumTerm.var rq0 (.var rq) q).evalLen _ _ =
            (updateEnv NumTerm.var rq0 (.var rq) qq).evalLen _ _ * 2 +
              (updateEnv NumTerm.var rq0 (.var rq) rq0).evalLen _ _ ↔ _
        rw [updateEnv_ne _ _ (by dsimp only [rq0, qq0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
      fun rq hrq => ?_
    refine v0ArithOr (.eq (.var rq) .zero) (.lt .zero (.var rq)) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom, NumTerm.evalLen]
        exact (Nat.eq_zero_or_pos (ρ rq)).imp decide_eq_true decide_eq_true) ?_ ?_
    · -- `rq = 0` -> `sTerm = d * qq`, `d < s + 1`, `qq < s + 1`; invoke `v0_isPow2_use`!
      refine v0Cut1 (.eq sTerm (.mul (.var d) (.var qq)))
        (v0Arith3 (.eq twoS (.mul (.var d) (.var q)))
          (.eq (.var q) (.add (.mul (.var qq) twoT) (.var rq))) (.eq (.var rq) .zero)
          (.eq sTerm (.mul (.var d) (.var qq))) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, twoS, twoT, NumTerm.evalLen] at h1 h2 h3 ⊢
            have hmul : ρ d * (ρ qq * 2 + 0) = ρ d * ρ qq * 2 := by rw [Nat.add_zero, Nat.mul_assoc]
            rw [h2, h3, hmul] at h1; omega) ?_
      refine v0Cut1 (.lt (.var d) (.add sTerm .one))
        (v0Arith2 (.le .one sTerm) (.eq sTerm (.mul (.var d) (.var qq)))
          (.lt (.var d) (.add sTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
            rcases Nat.eq_zero_or_pos (ρ qq) with h0 | hp
            · rw [h0, Nat.mul_zero] at h2; omega
            · have := Nat.mul_le_mul_left (ρ d) hp; omega) ?_
      refine v0Cut1 (.lt (.var qq) (.add sTerm .one))
        (v0Arith2 (.lt .one (.var d)) (.eq sTerm (.mul (.var d) (.var qq)))
          (.lt (.var qq) (.add sTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
            have hp : 1 ≤ ρ d := by omega
            have := Nat.mul_le_mul_right (ρ qq) hp; omega) ?_
      have hUse := v0_isPow2_use sTerm d qq (by omega) (by omega)
      have hkEq : sTerm.maxVar + 3 = k0 := by dsimp only [k0]; rw [hMaxEq]
      rw [hkEq] at hUse
      exact v0WL hUse (by v0m)
    · -- `0 < rd` and `0 < rq` with `rd < 2, rq < 2` -> `d * q` is odd, contradicting `2 * s = d * q`!
      refine v0Cut1 (.eq (.var rd) .one)
        (v0Arith2 (.lt .zero (.var rd)) (.lt (.var rd) twoT) (.eq (.var rd) .one)
          rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, twoT, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (.eq (.var rq) .one)
        (v0Arith2 (.lt .zero (.var rq)) (.lt (.var rq) twoT) (.eq (.var rq) .one)
          rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, twoT, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (.eq (.var d) (.add (.mul (.var qd) twoT) .one))
        (v0Arith2 (.eq (.var d) (.add (.mul (.var qd) twoT) (.var rd))) (.eq (.var rd) .one)
          (.eq (.var d) (.add (.mul (.var qd) twoT) .one)) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (.eq (.var q) (.add (.mul (.var qq) twoT) .one))
        (v0Arith2 (.eq (.var q) (.add (.mul (.var qq) twoT) (.var rq))) (.eq (.var rq) .one)
          (.eq (.var q) (.add (.mul (.var qq) twoT) .one)) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      exact v0ArithBot3 (.eq twoS (.mul (.var d) (.var q)))
        (.eq (.var d) (.add (.mul (.var qd) twoT) .one))
        (.eq (.var q) (.add (.mul (.var qq) twoT) .one)) rfl rfl rfl fun ρ L h1 h2 h3 => by
          dsimp only [satArithAtomP, twoS, twoT, NumTerm.evalLen] at h1 h2 h3
          have h2d : ρ qd * (1 + 1) = 2 * ρ qd := by omega
          have h2q : ρ qq * (1 + 1) = 2 * ρ qq := by omega
          have hmul4 : 2 * ρ qd * (2 * ρ qq) = 4 * (ρ qd * ρ qq) := by
            calc 2 * ρ qd * (2 * ρ qq)
                = 2 * (ρ qd * 2) * ρ qq := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
              _ = 2 * (2 * ρ qd) * ρ qq := by rw [Nat.mul_comm (ρ qd) 2]
              _ = 4 * (ρ qd * ρ qq) := by rw [← Nat.mul_assoc 2 2, Nat.mul_assoc 4]
          have hprod : (2 * ρ qd + 1) * (2 * ρ qq + 1) =
              4 * (ρ qd * ρ qq) + 2 * ρ qd + 2 * ρ qq + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, hmul4]
            omega
          rw [h2, h3, h2d, h2q, hprod] at h1
          omega

/-- Multiplying by `8` preserves `isPow2Form` in `V⁰`. -/
def v0_isPow2_mul8 (sTerm : NumTerm) :
    V0ExtProof [isPow2Form sTerm] [isPow2Form (.mul (numConst 8) sTerm)] := by
  let s2 := NumTerm.add sTerm sTerm
  let s4 := NumTerm.add s2 s2
  let s8 := NumTerm.add s4 s4
  refine v0Cut1 (isPow2Form s2) (v0_isPow2_mul2 sTerm) ?_
  refine v0Cut1 (isPow2Form s4) (v0WL (v0_isPow2_mul2 s2) (by v0m)) ?_
  refine v0Cut1 (isPow2Form s8) (v0WL (v0_isPow2_mul2 s4) (by v0m)) ?_
  have hConv : V0ExtProof [isPow2Form s8] [isPow2Form (.mul (numConst 8) sTerm)] :=
    (v0ShapeEq (isPow2Form s8) (isPow2Form (.mul (numConst 8) sTerm))
      (sameArithShapeEnv_isPow2 fun ρ L _ => by
        dsimp only [s8, s4, s2, numConst, evalSub, NumTerm.evalLen]; omega)).1
  exact v0WL hConv (by v0m)

/-- Halving a power of `2` strictly above `1` yields a power of `2` in `V⁰`. -/
def v0_isPow2_div2 (sTerm : NumTerm) :
    let k0 := sTerm.maxVar + 1
    V0ExtProof [isPow2Form sTerm, .lt .one sTerm]
      [.bEx k0 sTerm (.and (.eq sTerm (.add (.var k0) (.var k0))) (isPow2Form (.var k0)))] := by
  let kOut := sTerm.maxVar + 1
  let kUse := sTerm.maxVar + 3
  refine v0LetTerm sTerm (sTerm.maxVar + 4) fun d hd => ?_
  refine v0LetTerm .one d fun q hq => ?_
  refine v0Cut1 (.lt (.var d) (.add sTerm .one))
    (v0Arith1 (.eq (.var d) sTerm) (.lt (.var d) (.add sTerm .one)) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) ?_
  refine v0Cut1 (.lt (.var q) (.add sTerm .one))
    (v0Arith2 (.eq (.var q) .one) (.lt .one sTerm) (.lt (.var q) (.add sTerm .one))
      rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.lt .one (.var d))
    (v0Arith2 (.eq (.var d) sTerm) (.lt .one sTerm) (.lt .one (.var d))
      rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.eq sTerm (.mul (.var d) (.var q)))
    (v0Arith2 (.eq (.var d) sTerm) (.eq (.var q) .one) (.eq sTerm (.mul (.var d) (.var q)))
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2, Nat.mul_one]) ?_
  refine v0CutW (.bEx kUse (.var d) (.eq (.var d) (.add (.var kUse) (.var kUse))))
    (v0_isPow2_use sTerm d q (by omega) (by omega)) (by v0m) ?_
  refine v0BExElimBnd kUse (.var d) _ (q + 1)
    (fun k => .eq (.var d) (.add (.var k) (.var k)))
    (fun k _ _ _ _ => by
      show (updateEnv NumTerm.var kUse (.var k) d).evalLen _ _ =
          (updateEnv NumTerm.var kUse (.var k) kUse).evalLen _ _ +
            (updateEnv NumTerm.var kUse (.var k) kUse).evalLen _ _ ↔ _
      rw [updateEnv_ne _ _ (by dsimp only [kUse]; omega), updateEnv_same]; rfl)
    fun k hk => ?_
  refine v0Cut1 (.lt (.var k) sTerm)
    (v0Arith2 (.lt (.var k) (.var d)) (.eq (.var d) sTerm) (.lt (.var k) sTerm)
      rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.eq sTerm (.add (.var k) (.var k)))
    (v0Arith2 (.eq (.var d) sTerm) (.eq (.var d) (.add (.var k) (.var k)))
      (.eq sTerm (.add (.var k) (.var k))) rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  have hkPow2 : V0ExtProof [isPow2Form sTerm, .lt .one sTerm, .eq sTerm (.add (.var k) (.var k))]
      [isPow2Form (.var k)] := by
    refine v0_isPow2_intro (.var k)
      (v0Arith2 (.lt .one sTerm) (.eq sTerm (.add (.var k) (.var k))) (.le .one (.var k))
        rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      fun d1 q1 hd1 hq1 => ?_
    dsimp only [NumTerm.maxVar] at hd1 ⊢
    refine v0LetTerm (.add (.var q1) (.var q1)) q1 fun q2 hq2 => ?_
    refine v0Cut1 (.lt (.var d1) (.add sTerm .one))
      (v0Arith2 (.lt (.var d1) (.add (.var k) .one)) (.eq sTerm (.add (.var k) (.var k)))
        (.lt (.var d1) (.add sTerm .one)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    refine v0Cut1 (.lt (.var q2) (.add sTerm .one))
      (v0Arith3 (.lt (.var q1) (.add (.var k) .one)) (.eq (.var q2) (.add (.var q1) (.var q1)))
        (.eq sTerm (.add (.var k) (.var k))) (.lt (.var q2) (.add sTerm .one))
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
    refine v0Cut1 (.eq sTerm (.mul (.var d1) (.var q2)))
      (v0Arith3 (.eq sTerm (.add (.var k) (.var k))) (.eq (.var k) (.mul (.var d1) (.var q1)))
        (.eq (.var q2) (.add (.var q1) (.var q1))) (.eq sTerm (.mul (.var d1) (.var q2)))
        rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
          rw [h1, h2, h3, Nat.mul_add]) ?_
    refine v0CutW (.bEx kUse (.var d1) (.eq (.var d1) (.add (.var kUse) (.var kUse))))
      (v0_isPow2_use sTerm d1 q2 (by omega) (by omega)) (by v0m) ?_
    refine v0BExElimBnd kUse (.var d1) _ (q2 + 1)
      (fun k' => .eq (.var d1) (.add (.var k') (.var k')))
      (fun k' _ _ _ _ => by
        show (updateEnv NumTerm.var kUse (.var k') d1).evalLen _ _ =
            (updateEnv NumTerm.var kUse (.var k') kUse).evalLen _ _ +
              (updateEnv NumTerm.var kUse (.var k') kUse).evalLen _ _ ↔ _
        rw [updateEnv_ne _ _ (by dsimp only [kUse]; omega), updateEnv_same]; rfl)
      fun k' hk' => ?_
    exact v0BExWit (k + 3) (.var d1) (.var k')
      (.eq (.var d1) (.add (.var (k + 3)) (.var (k + 3))))
      (.eq (.var d1) (.add (.var k') (.var k')))
      (fun _ _ _ => by
        show (updateEnv NumTerm.var (k + 3) (.var k') d1).evalLen _ _ =
            (updateEnv NumTerm.var (k + 3) (.var k') (k + 3)).evalLen _ _ +
              (updateEnv NumTerm.var (k + 3) (.var k') (k + 3)).evalLen _ _ ↔ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
      (v0W (.ax (.lt (.var k') (.var d1))) (by v0m) (by v0m))
      (v0W (.ax (.eq (.var d1) (.add (.var k') (.var k')))) (by v0m) (by v0m))
  refine v0CutW (isPow2Form (.var k)) hkPow2 (by v0m) ?_
  exact v0BExWit kOut sTerm (.var k)
    (.and (.eq sTerm (.add (.var kOut) (.var kOut))) (isPow2Form (.var kOut)))
    (.and (.eq sTerm (.add (.var k) (.var k))) (isPow2Form (.var k)))
    ⟨fun ρ L _ => by
      have hS := evalSub_upd_fresh kOut (t := sTerm) (by dsimp only [kOut]; omega) (.var k) ρ L
      show evalSub (updateEnv NumTerm.var kOut (.var k)) ρ L sTerm =
          (updateEnv NumTerm.var kOut (.var k) kOut).evalLen ρ L +
            (updateEnv NumTerm.var kOut (.var k) kOut).evalLen ρ L ↔ _
      rw [hS, updateEnv_same]; rfl,
     sameArithShapeEnv_isPow2 fun _ _ _ => by simp [evalSub, updateEnv]⟩
    (v0W (.ax (.lt (.var k) sTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.eq sTerm (.add (.var k) (.var k)))) (by v0m) (by v0m))
      (v0W (.ax (isPow2Form (.var k))) (by v0m) (by v0m)))

/-- Dividing a power of `2` strictly above `7` by `8` yields a power of `2` in `V⁰`. -/
def v0_isPow2_div8 (sTerm : NumTerm) :
    let k0 := sTerm.maxVar + 1
    V0ExtProof [isPow2Form sTerm, .lt (numConst 7) sTerm]
      [.bEx k0 sTerm (.and (.eq sTerm (.mul (numConst 8) (.var k0))) (isPow2Form (.var k0)))] := by
  let kOut := sTerm.maxVar + 1
  refine v0Cut1 (.lt .one sTerm)
    (v0Arith1 (.lt (numConst 7) sTerm) (.lt .one sTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, numConst, NumTerm.evalLen] at h ⊢; omega) ?_
  refine v0CutW (.bEx kOut sTerm (.and (.eq sTerm (.add (.var kOut) (.var kOut))) (isPow2Form (.var kOut))))
    (v0_isPow2_div2 sTerm) (by v0m) ?_
  refine v0BExElimBnd kOut sTerm _ (kOut + 4)
    (fun k1 => .and (.eq sTerm (.add (.var k1) (.var k1))) (isPow2Form (.var k1)))
    (fun k1 _ => ⟨fun ρ L _ => by
      have hS := evalSub_upd_fresh kOut (t := sTerm) (by dsimp only [kOut]; omega) (.var k1) ρ L
      show evalSub (updateEnv NumTerm.var kOut (.var k1)) ρ L sTerm =
          (updateEnv NumTerm.var kOut (.var k1) kOut).evalLen ρ L +
            (updateEnv NumTerm.var kOut (.var k1) kOut).evalLen ρ L ↔ _
      rw [hS, updateEnv_same]; rfl,
     sameArithShapeEnv_isPow2 fun _ _ _ => by simp [evalSub, updateEnv]⟩)
    fun k1 hk1 => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0Cut1 (.lt .one (.var k1))
    (v0Arith2 (.lt (numConst 7) sTerm) (.eq sTerm (.add (.var k1) (.var k1))) (.lt .one (.var k1))
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, numConst, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  let k1Out := (NumTerm.var k1).maxVar + 1
  refine v0CutW (.bEx k1Out (.var k1)
      (.and (.eq (.var k1) (.add (.var k1Out) (.var k1Out))) (isPow2Form (.var k1Out))))
    (v0_isPow2_div2 (.var k1)) (by v0m) ?_
  refine v0BExElimBnd k1Out (.var k1) _ (k1 + 5)
    (fun k2 => .and (.eq (.var k1) (.add (.var k2) (.var k2))) (isPow2Form (.var k2)))
    (fun k2 _ => ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var k1Out (.var k2) k1).evalLen _ _ =
          (updateEnv NumTerm.var k1Out (.var k2) k1Out).evalLen _ _ +
            (updateEnv NumTerm.var k1Out (.var k2) k1Out).evalLen _ _ ↔ _
      rw [updateEnv_ne _ _ (by dsimp only [k1Out, NumTerm.maxVar]; omega), updateEnv_same]; rfl,
     sameArithShapeEnv_isPow2 fun _ _ _ => by simp [evalSub, updateEnv]⟩)
    fun k2 hk2 => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0Cut1 (.lt .one (.var k2))
    (v0Arith3 (.lt (numConst 7) sTerm) (.eq sTerm (.add (.var k1) (.var k1)))
      (.eq (.var k1) (.add (.var k2) (.var k2))) (.lt .one (.var k2))
      rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, numConst, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
  let k2Out := (NumTerm.var k2).maxVar + 1
  refine v0CutW (.bEx k2Out (.var k2)
      (.and (.eq (.var k2) (.add (.var k2Out) (.var k2Out))) (isPow2Form (.var k2Out))))
    (v0_isPow2_div2 (.var k2)) (by v0m) ?_
  refine v0BExElimBnd k2Out (.var k2) _ (k2 + 5)
    (fun k3 => .and (.eq (.var k2) (.add (.var k3) (.var k3))) (isPow2Form (.var k3)))
    (fun k3 _ => ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var k2Out (.var k3) k2).evalLen _ _ =
          (updateEnv NumTerm.var k2Out (.var k3) k2Out).evalLen _ _ +
            (updateEnv NumTerm.var k2Out (.var k3) k2Out).evalLen _ _ ↔ _
      rw [updateEnv_ne _ _ (by dsimp only [k2Out, NumTerm.maxVar]; omega), updateEnv_same]; rfl,
     sameArithShapeEnv_isPow2 fun _ _ _ => by simp [evalSub, updateEnv]⟩)
    fun k3 hk3 => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0Cut1 (.lt (.var k3) sTerm)
    (v0Arith3 (.lt (.var k3) (.var k2)) (.lt (.var k2) (.var k1)) (.lt (.var k1) sTerm)
      (.lt (.var k3) sTerm) rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
  refine v0Cut1 (.eq sTerm (.mul (numConst 8) (.var k3)))
    (v0Arith3 (.eq sTerm (.add (.var k1) (.var k1)))
      (.eq (.var k1) (.add (.var k2) (.var k2)))
      (.eq (.var k2) (.add (.var k3) (.var k3)))
      (.eq sTerm (.mul (numConst 8) (.var k3)))
      rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, numConst, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
  exact v0BExWit kOut sTerm (.var k3)
    (.and (.eq sTerm (.mul (numConst 8) (.var kOut))) (isPow2Form (.var kOut)))
    (.and (.eq sTerm (.mul (numConst 8) (.var k3))) (isPow2Form (.var k3)))
    ⟨fun ρ L _ => by
      have hS := evalSub_upd_fresh kOut (t := sTerm) (by dsimp only [kOut]; omega) (.var k3) ρ L
      show evalSub (updateEnv NumTerm.var kOut (.var k3)) ρ L sTerm =
          8 * (updateEnv NumTerm.var kOut (.var k3) kOut).evalLen ρ L ↔ _
      rw [hS, updateEnv_same]; rfl,
     sameArithShapeEnv_isPow2 fun _ _ _ => by simp [evalSub, updateEnv]⟩
    (v0W (.ax (.lt (.var k3) sTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.eq sTerm (.mul (numConst 8) (.var k3)))) (by v0m) (by v0m))
      (v0W (.ax (isPow2Form (.var k3))) (by v0m) (by v0m)))

/-! ## Section 3: Flat-Cell `BFV` Tap Transition (`bfvBindMJ`, `bfvTapDestForm`) -/

private theorem bfvTapMax_le_of_fin7 (spec : BFVSpec) (r : Fin 7) :
    (bfvTapForm spec 0 r).maxVar ≤ bfvTapMax spec := by
  have hfold : ∀ l : List (Fin 7), r ∈ l →
      (bfvTapForm spec 0 r).maxVar ≤ l.foldr (fun q acc => max (bfvTapForm spec 0 q).maxVar acc) 0 := by
    intro l hl; induction l with
    | nil => cases hl
    | cons a l ih =>
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hl') (Nat.le_max_right _ _)
  exact hfold _ (List.mem_finRange r)

/-- `bfvTapForm spec 0 r` has `maxVar ≤ bfvBMax spec`. -/
theorem bfvTapForm_maxVar_le_bMax (spec : BFVSpec) (r : Fin 7) :
    (bfvTapForm spec 0 r).maxVar ≤ bfvBMax spec :=
  Nat.le_trans (bfvTapMax_le_of_fin7 spec r) (Nat.le_max_left _ _)

/-- `bfvDTap spec r ≤ bfvBMax spec` for every `r : Fin 7`. -/
theorem bfvDTap_le_bMax (spec : BFVSpec) (r : Fin 7) : bfvDTap spec r ≤ bfvBMax spec := by
  have htap : bfvDTap spec r ≤ (bfvTapForm spec 0 r).maxVar := by
    dsimp only [bfvTapForm, bfvDTap, SigmaB0Form.maxVar]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  exact Nat.le_trans htap (bfvTapForm_maxVar_le_bMax spec r)

/-- `(spec.sel r).maxVar < bfvDTap spec r` for every `r : Fin 7`. -/
theorem bfvSel_maxVar_lt_dTap (spec : BFVSpec) (r : Fin 7) :
    (spec.sel r).maxVar < bfvDTap spec r := by
  dsimp only [bfvDTap]; omega

/-- `(spec.sel r).maxVar ≤ bfvBMax spec` for every `r : Fin 7`. -/
theorem bfvSel_maxVar_le_bMax (spec : BFVSpec) (r : Fin 7) :
    (spec.sel r).maxVar ≤ bfvBMax spec :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (bfvSel_maxVar_lt_dTap spec r) (bfvDTap_le_bMax spec r))

/-- Least-match predicate on `spec.dVar` for tap `r : Fin 7` at `(spec.mVar, spec.jVar)`. -/
def bfvTapLeastR (spec : BFVSpec) (r : Fin 7) : SigmaB0Form :=
  let d' := bfvDTap spec r
  .and (spec.sel r) (.bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d'))))

/-- `(bfvTapLeastR spec r).maxVar ≤ bfvBMax spec` for every `r : Fin 7`. -/
theorem bfvTapLeastR_maxVar_le_bMax (spec : BFVSpec) (r : Fin 7) :
    (bfvTapLeastR spec r).maxVar ≤ bfvBMax spec := by
  have htap := bfvTapForm_maxVar_le_bMax spec r
  dsimp only [bfvTapForm, bfvTapLeastR, bfvDTap, SigmaB0Form.maxVar] at htap ⊢
  have h1 := (Nat.max_le.mp htap).2
  have h2 := (Nat.max_le.mp h1).2
  have h3 := (Nat.max_le.mp h2).2
  exact Nat.max_le.mpr ⟨(Nat.max_le.mp h2).1, (Nat.max_le.mp h3).1⟩

/-- Evaluates `body` (whose free node/bit variables are `spec.mVar` and `spec.jVar`) at terms
`mTerm, jTerm` without syntactic `substNum` blowup, by existentially binding `spec.mVar = mTerm`
and `spec.jVar = jTerm`. -/
def bfvBindMJ (spec : BFVSpec) (mTerm jTerm : NumTerm) (body : SigmaB0Form) : SigmaB0Form :=
  .bEx spec.mVar (.add mTerm .one)
    (.and (.eq (.var spec.mVar) mTerm)
      (.bEx spec.jVar (.add jTerm .one)
        (.and (.eq (.var spec.jVar) jTerm) body)))

/-- `bfvBindMJ` preserves absence of string variable `Z`. -/
theorem bfvBindMJ_hasStrVar (spec : BFVSpec) (mTerm jTerm : NumTerm) (body : SigmaB0Form)
    (Z : Nat) (hm : mTerm.hasStrVar Z = false) (hj : jTerm.hasStrVar Z = false)
    (hb : body.hasStrVar Z = false) :
    (bfvBindMJ spec mTerm jTerm body).hasStrVar Z = false := by
  dsimp only [bfvBindMJ, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hm, hj, hb]

/-- `SameArithShapeEnv` congruence for `bfvBindMJ` at fresh bound variables `m₁, j₁` vs `m₂, j₂`. -/
theorem sameArithShapeEnv_bfvBindMJ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) {m₁ j₁ m₂ j₂ : Nat} {body₁ body₂ : SigmaB0Form}
    (hm1 : bfvBMax spec < m₁) (hj1 : bfvBMax spec < j₁)
    (hm2 : bfvBMax spec < m₂) (hj2 : bfvBMax spec < j₂)
    (hmEq : ∀ ρ L, satArithList C ρ L → (s₁ m₁).evalLen ρ L = (s₂ m₂).evalLen ρ L)
    (hjEq : ∀ ρ L, satArithList C ρ L → (s₁ j₁).evalLen ρ L = (s₂ j₂).evalLen ρ L)
    (hBody : ∀ sm sj,
      SameArithShapeEnv C
        (updateEnv (updateEnv s₁ spec.mVar sm) spec.jVar sj)
        (updateEnv (updateEnv s₂ spec.mVar sm) spec.jVar sj)
        body₁ body₂) :
    SameArithShapeEnv C s₁ s₂
      (bfvBindMJ spec (.var m₁) (.var j₁) body₁)
      (bfvBindMJ spec (.var m₂) (.var j₂) body₂) := by
  have hp := bfvBMax_props spec
  refine ⟨fun ρ L hC => by
      show (s₁ m₁).evalLen ρ L + 1 = (s₂ m₂).evalLen ρ L + 1
      rw [hmEq ρ L hC],
    fun sm => ⟨fun ρ L hC => by
      show (updateEnv s₁ spec.mVar sm spec.mVar).evalLen ρ L =
          (updateEnv s₁ spec.mVar sm m₁).evalLen ρ L ↔
        (updateEnv s₂ spec.mVar sm spec.mVar).evalLen ρ L =
          (updateEnv s₂ spec.mVar sm m₂).evalLen ρ L
      rw [updateEnv_same, updateEnv_ne _ _ (by omega),
          updateEnv_same, updateEnv_ne _ _ (by omega), hmEq ρ L hC],
     ⟨fun ρ L hC => by
      show (updateEnv s₁ spec.mVar sm j₁).evalLen ρ L + 1 =
        (updateEnv s₂ spec.mVar sm j₂).evalLen ρ L + 1
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), hjEq ρ L hC],
      fun sj => ⟨fun ρ L hC => by
        show (updateEnv (updateEnv s₁ spec.mVar sm) spec.jVar sj spec.jVar).evalLen ρ L =
            (updateEnv (updateEnv s₁ spec.mVar sm) spec.jVar sj j₁).evalLen ρ L ↔
          (updateEnv (updateEnv s₂ spec.mVar sm) spec.jVar sj spec.jVar).evalLen ρ L =
            (updateEnv (updateEnv s₂ spec.mVar sm) spec.jVar sj j₂).evalLen ρ L
        rw [updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
            updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
            hjEq ρ L hC],
       hBody sm sj⟩⟩⟩⟩

/-- Introduces `bfvBindMJ spec (.var m) (.var j) body` from `bfvSubMJ spec m j body` in `V⁰`. -/
def v0_bfvBindMJ_intro (spec : BFVSpec) (m j : Nat) (body : SigmaB0Form)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof [bfvSubMJ spec m j body] [bfvBindMJ spec (.var m) (.var j) body] := by
  have hp := bfvBMax_props spec
  let midJ := SigmaB0Form.bEx spec.jVar (.add (.var j) .one)
    (.and (.eq (.var spec.jVar) (.var j)) (body.substNum spec.mVar (.var m)))
  refine v0BExWit spec.mVar (.add (.var m) .one) (.var m)
    (.and (.eq (.var spec.mVar) (.var m))
      (.bEx spec.jVar (.add (.var j) .one) (.and (.eq (.var spec.jVar) (.var j)) body)))
    (.and (.eq (.var m) (.var m)) midJ)
    ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var spec.mVar (.var m) spec.mVar).evalLen _ _ =
          (updateEnv NumTerm.var spec.mVar (.var m) m).evalLen _ _ ↔ _
      rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; rfl,
     ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var spec.mVar (.var m) j).evalLen _ _ + 1 = _
      rw [updateEnv_ne _ _ (by omega)]; rfl,
      fun sj => ⟨fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar sj spec.jVar).evalLen _ _ =
            (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar sj j).evalLen _ _ ↔
          (updateEnv NumTerm.var spec.jVar sj spec.jVar).evalLen _ _ =
            (updateEnv NumTerm.var spec.jVar sj j).evalLen _ _
        rw [updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
            updateEnv_same, updateEnv_ne _ _ (by omega)],
       by
        rw [updateEnv_swap_term spec.vars_distinct.1]
        exact sameArithShapeEnv_substNum_env spec.mVar m body (updateEnv NumTerm.var spec.jVar sj)
          (updateEnv_ne _ _ (by omega))⟩⟩⟩
    (v0WL (v0ArithTrue (.lt (.var m) (.add (.var m) .one)) rfl fun _ _ => by
      simp [satArithAtom, NumTerm.evalLen]) (by v0m))
    (.andR _ _
      (v0WL (v0ArithTrue (.eq (.var m) (.var m)) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0m)) ?_)
  exact v0BExWit spec.jVar (.add (.var j) .one) (.var j)
    (.and (.eq (.var spec.jVar) (.var j)) (body.substNum spec.mVar (.var m)))
    (.and (.eq (.var j) (.var j)) (bfvSubMJ spec m j body))
    ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var spec.jVar (.var j) spec.jVar).evalLen _ _ =
          (updateEnv NumTerm.var spec.jVar (.var j) j).evalLen _ _ ↔ _
      rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; rfl,
     sameArithShapeEnv_substVar (A := []) spec.jVar j (body.substNum spec.mVar (.var m)) NumTerm.var⟩
    (v0WL (v0ArithTrue (.lt (.var j) (.add (.var j) .one)) rfl fun _ _ => by
      simp [satArithAtom, NumTerm.evalLen]) (by v0m))
    (.andR _ _
      (v0WL (v0ArithTrue (.eq (.var j) (.var j)) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0m))
      (v0W (.ax (bfvSubMJ spec m j body)) (by v0m) (by v0m)))

/-- Eliminates `bfvBindMJ spec (.var m) (.var j) body` into `bfvSubMJ spec m j body` in `V⁰`. -/
def v0_bfvBindMJ_elim (spec : BFVSpec) (m j : Nat) (body : SigmaB0Form)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof [bfvBindMJ spec (.var m) (.var j) body] [bfvSubMJ spec m j body] := by
  have hp := bfvBMax_props spec
  let bnd := max (max (bfvBMax spec) body.maxVar) (max m j) + 1
  dsimp only [bfvBindMJ]
  refine v0BExElimBnd spec.mVar (.add (.var m) .one) _ bnd
    (fun m' => .and (.eq (.var m') (.var m))
      (.bEx spec.jVar (.add (.var j) .one)
        (.and (.eq (.var spec.jVar) (.var j)) (body.substNum spec.mVar (.var m')))))
    (fun m' hm' => ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var spec.mVar (.var m') spec.mVar).evalLen _ _ =
          (updateEnv NumTerm.var spec.mVar (.var m') m).evalLen _ _ ↔ _
      rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; rfl,
     ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var spec.mVar (.var m') j).evalLen _ _ + 1 = _
      rw [updateEnv_ne _ _ (by omega)]; rfl,
      fun sj => ⟨fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var spec.mVar (.var m')) spec.jVar sj spec.jVar).evalLen _ _ =
            (updateEnv (updateEnv NumTerm.var spec.mVar (.var m')) spec.jVar sj j).evalLen _ _ ↔
          (updateEnv NumTerm.var spec.jVar sj spec.jVar).evalLen _ _ =
            (updateEnv NumTerm.var spec.jVar sj j).evalLen _ _
        rw [updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
            updateEnv_same, updateEnv_ne _ _ (by omega)],
       by
        rw [updateEnv_swap_term spec.vars_distinct.1]
        exact sameArithShapeEnv_substNum_env spec.mVar m' body (updateEnv NumTerm.var spec.jVar sj)
          (updateEnv_ne _ _ (by dsimp only [bnd] at hm'; omega))⟩⟩⟩)
    fun m' hm' => ?_
  refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
  refine v0BExElimBnd spec.jVar (.add (.var j) .one) _ (m' + 1)
    (fun j' => .and (.eq (.var j') (.var j)) (bfvSubMJ spec m' j' body))
    (fun j' _ => ⟨fun _ _ _ => by
      show (updateEnv NumTerm.var spec.jVar (.var j') spec.jVar).evalLen _ _ =
          (updateEnv NumTerm.var spec.jVar (.var j') j).evalLen _ _ ↔ _
      rw [updateEnv_same, updateEnv_ne _ _ (by omega)]; rfl,
     sameArithShapeEnv_substVar (A := []) spec.jVar j' (body.substNum spec.mVar (.var m')) NumTerm.var⟩)
    fun j' hj' => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  let A : List SigmaB0Form := [.eq (.var m') (.var m), .eq (.var j') (.var j)]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hsh : SameArithShapeEnv A NumTerm.var NumTerm.var
      (bfvSubMJ spec m' j' body) (bfvSubMJ spec m j body) := by
    have hL := sameArithShapeEnv_substNum2_env (A := A) (v₁ := m') (v₂ := j') spec.vars_distinct.1
      (by dsimp only [bnd] at hm'; omega : m' ≠ spec.jVar) body NumTerm.var rfl rfl
    have hR := sameArithShapeEnv_substNum2_env (A := A) (v₁ := m) (v₂ := j) spec.vars_distinct.1
      (by omega : m ≠ spec.jVar) body NumTerm.var rfl rfl
    have hmid : SameArithShapeEnv A
        (updateEnv (updateEnv NumTerm.var spec.mVar (.var m')) spec.jVar (.var j'))
        (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j))
        body body :=
      sameArithShapeEnv_self A body _ _ fun y _ ρ L hsat => by
        have eqM : ρ m' = ρ m := of_decide_eq_true (hsat (.eq (.var m') (.var m)) (.head _))
        have eqJ : ρ j' = ρ j := of_decide_eq_true (hsat (.eq (.var j') (.var j)) (.tail _ (.head _)))
        rcases Decidable.em (y = spec.jVar) with rfl | hyj
        · simp [updateEnv, eqJ]
        · rcases Decidable.em (y = spec.mVar) with rfl | hym
          · simp [updateEnv, hyj, eqM]
          · simp [updateEnv, hyj, hym]
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hL)
      (sameArithShapeEnv_trans hmid hR)
  exact v0WL (v0ShapeEqCond A hA (bfvSubMJ spec m' j' body) (bfvSubMJ spec m j body) hsh).1 (by v0m)

/-- 7-way disjunction over `Fin 7` for tap-index case dispatch. -/
def tapOr7 (P : Fin 7 → SigmaB0Form) : SigmaB0Form :=
  .or (P 0) (.or (P 1) (.or (P 2) (.or (P 3) (.or (P 4) (.or (P 5) (P 6))))))

/-- `tapOr7` preserves absence of string variable `Z`. -/
theorem tapOr7_hasStrVar (P : Fin 7 → SigmaB0Form) (Z : Nat)
    (h : ∀ r : Fin 7, (P r).hasStrVar Z = false) :
    (tapOr7 P).hasStrVar Z = false := by
  dsimp only [tapOr7, SigmaB0Form.hasStrVar]
  simp [h 0, h 1, h 2, h 3, h 4, h 5, h 6]

/-- `SameArithShapeEnv` congruence for `tapOr7`. -/
theorem sameArithShapeEnv_tapOr7 {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {P₁ P₂ : Fin 7 → SigmaB0Form}
    (h : ∀ r : Fin 7, SameArithShapeEnv C s₁ s₂ (P₁ r) (P₂ r)) :
    SameArithShapeEnv C s₁ s₂ (tapOr7 P₁) (tapOr7 P₂) :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

/-- Right introduction into `tapOr7` at branch `r : Fin 7`. -/
def v0_tapOr7_intro {Γ Δ : List SigmaB0Form} (P : Fin 7 → SigmaB0Form) (r : Fin 7)
    (h : V0ExtProof Γ (P r :: Δ)) : V0ExtProof Γ (tapOr7 P :: Δ) := by
  match r with
  | ⟨0, _⟩ => exact .orR₁ _ _ h
  | ⟨1, _⟩ => exact .orR₂ _ _ (.orR₁ _ _ h)
  | ⟨2, _⟩ => exact .orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ h))
  | ⟨3, _⟩ => exact .orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ h)))
  | ⟨4, _⟩ => exact .orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ h))))
  | ⟨5, _⟩ => exact .orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ h)))))
  | ⟨6, _⟩ => exact .orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ h)))))
  | ⟨_ + 7, hr⟩ => omega

/-- Left elimination of `tapOr7` into 7 branches. -/
def v0_tapOr7_elim {Γ Δ : List SigmaB0Form} (P : Fin 7 → SigmaB0Form)
    (h : ∀ r : Fin 7, V0ExtProof (P r :: Γ) Δ) : V0ExtProof (tapOr7 P :: Γ) Δ :=
  .orL _ _ (h 0) (.orL _ _ (h 1) (.orL _ _ (h 2)
    (.orL _ _ (h 3) (.orL _ _ (h 4) (.orL _ _ (h 5) (h 6))))))

private theorem evalLen_numConst (k : Nat) (ρ L : Nat → Nat) :
    (numConst k).evalLen ρ L = k := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

/-- Exhaustive 7-way case split on `rTerm < 7` in `V⁰`. -/
def v0_lt7_cases {Γ Δ : List SigmaB0Form} (rTerm : NumTerm)
    (h : ∀ r : Fin 7, V0ExtProof (.eq rTerm (numConst r.val) :: Γ) Δ) :
    V0ExtProof (.lt rTerm (numConst 7) :: Γ) Δ := by
  have step (c : Nat) (hc : c < 7)
      (hGe : V0ExtProof (.le (numConst (c + 1)) rTerm :: .lt rTerm (numConst 7) :: Γ) Δ) :
      V0ExtProof (.le (numConst c) rTerm :: .lt rTerm (numConst 7) :: Γ) Δ :=
    v0ArithOr (.lt rTerm (numConst (c + 1))) (.le (numConst (c + 1)) rTerm) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom, evalLen_numConst]
        exact (Nat.lt_or_ge (rTerm.evalLen ρ L) (c + 1)).imp decide_eq_true decide_eq_true)
      (v0Cut1 (.eq rTerm (numConst c))
        (v0Arith2 (.le (numConst c) rTerm) (.lt rTerm (numConst (c + 1)))
          (.eq rTerm (numConst c)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP] at h1 h2 ⊢
            rw [evalLen_numConst] at h1 h2 ⊢; omega)
        (v0WL (h ⟨c, hc⟩) (by v0m)))
      (v0WL hGe (by v0m))
  refine v0Cut1 (.le (numConst 0) rTerm)
    (v0WL (v0ArithTrue (.le (numConst 0) rTerm) rfl fun _ _ => by
      simp [satArithAtom, numConst]) (by v0m)) ?_
  refine step 0 (by omega) (step 1 (by omega) (step 2 (by omega) (step 3 (by omega)
    (step 4 (by omega) (step 5 (by omega) ?_)))))
  refine v0Cut1 (.eq rTerm (numConst 6))
    (v0Arith2 (.le (numConst 6) rTerm) (.lt rTerm (numConst 7))
      (.eq rTerm (numConst 6)) rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢
        rw [evalLen_numConst] at h1 h2 ⊢; omega) ?_
  exact v0WL (h 6) (by v0m)

/-- Unsubstituted inner child-index formula for tap `r : Fin 7` at `(spec.mVar, spec.jVar)`
writing the child flat index into numeric variable `cV`. -/
def bfvTapInnerR (spec : BFVSpec) (r : Fin 7) (cV : Nat) : SigmaB0Form :=
  .or
    (.and (.bAll spec.dVar (bfvTwoW spec) (.neg (spec.sel r)))
          (.eq (.var cV) .zero))
    (.bEx spec.dVar (bfvTwoW spec)
      (.and (bfvTapLeastR spec r)
            (.eq (.var cV) (.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm)
                                 (.var spec.dVar)))))

/-- Instantiated child-index formula for tap `r : Fin 7` at fresh variables `(m, j)` and child
term `cTerm`. -/
def bfvTapInnerMJ (spec : BFVSpec) (r : Fin 7) (m j : Nat) (cTerm : NumTerm) : SigmaB0Form :=
  let d' := bfvDTap spec r
  .or
    (.and (.bAll spec.dVar (bfvTwoW spec) (.neg (bfvSubMJ spec m j (spec.sel r))))
          (.eq cTerm .zero))
    (.bEx spec.dVar (bfvTwoW spec)
      (.and (.and (bfvSubMJ spec m j (spec.sel r))
                  (.bAll d' (.var spec.dVar)
                    (.neg (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d'))))))
            (.eq cTerm (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var spec.dVar)))))

private theorem tapInner_subMJ_shape (spec : BFVSpec) (r : Fin 7) (m j c : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) (hc : bfvBMax spec < c) :
    SameArithShapeEnv [] NumTerm.var NumTerm.var
      (bfvSubMJ spec m j (bfvTapInnerR spec r c))
      (bfvTapInnerMJ spec r m j (.var c)) := by
  have hp := bfvBMax_props spec
  have hwF1 := (Nat.lt_min.mp spec.wTerm_fresh).1
  have hwF2 := (Nat.lt_min.mp (Nat.lt_min.mp spec.wTerm_fresh).2).1
  have hwF3 := (Nat.lt_min.mp (Nat.lt_min.mp spec.wTerm_fresh).2).2
  have hd'le := bfvDTap_le_bMax spec r
  let e0 := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  have hL := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
    (by omega : m ≠ spec.jVar) (bfvTapInnerR spec r c) NumTerm.var rfl rfl
  have hW_e0 : ∀ ρ L, evalSub e0 ρ L (bfvTwoW spec) = (bfvTwoW spec).evalLen ρ L := fun ρ L =>
    evalSub_congr_maxVar e0 NumTerm.var ρ L (bfvTwoW spec) fun y hy => by
      dsimp only [bfvTwoW, NumTerm.maxVar] at hy
      dsimp only [e0]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hc_e0 : e0 c = .var c := by
    dsimp only [e0]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hR : SameArithShapeEnv [] e0 NumTerm.var
      (bfvTapInnerR spec r c) (bfvTapInnerMJ spec r m j (.var c)) := by
    refine ⟨⟨⟨fun ρ L _ => hW_e0 ρ L, fun sd => ?_⟩, fun ρ L _ => by
        show (e0 c).evalLen ρ L = 0 ↔ ρ c = 0
        rw [hc_e0]; rfl⟩,
      ⟨fun ρ L _ => hW_e0 ρ L, fun sd => ⟨⟨?_, ⟨fun _ _ _ => by
          show (updateEnv e0 spec.dVar sd spec.dVar).evalLen _ _ =
            (updateEnv NumTerm.var spec.dVar sd spec.dVar).evalLen _ _
          rw [updateEnv_same, updateEnv_same],
        fun sd' => ?_⟩⟩, fun ρ L _ => ?_⟩⟩⟩
    · show SameArithShapeEnv [] _ _ (spec.sel r) (bfvSubMJ spec m j (spec.sel r))
      have hsw : updateEnv e0 spec.dVar sd =
          updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar sd) spec.mVar (.var m))
            spec.jVar (.var j) := by
        dsimp only [e0]
        rw [updateEnv_swap_term spec.vars_distinct.2.2,
            updateEnv_swap_term spec.vars_distinct.2.1]
      rw [hsw]
      exact sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
        (by omega : m ≠ spec.jVar) (spec.sel r) (updateEnv NumTerm.var spec.dVar sd)
        (updateEnv_ne _ _ (by omega)) (updateEnv_ne _ _ (by omega))
    · have hsw : updateEnv e0 spec.dVar sd =
          updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar sd) spec.mVar (.var m))
            spec.jVar (.var j) := by
        dsimp only [e0]
        rw [updateEnv_swap_term spec.vars_distinct.2.2,
            updateEnv_swap_term spec.vars_distinct.2.1]
      rw [hsw]
      exact sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
        (by omega : m ≠ spec.jVar) (spec.sel r) (updateEnv NumTerm.var spec.dVar sd)
        (updateEnv_ne _ _ (by omega)) (updateEnv_ne _ _ (by omega))
    · show SameArithShapeEnv [] _ _
        ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))
        (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))))
      let d' := bfvDTap spec r
      let baseEnv := updateEnv (updateEnv NumTerm.var spec.dVar sd) d' sd'
      have hm_ne_d' : spec.mVar ≠ d' := by dsimp only [d', bfvDTap]; omega
      have hj_ne_d' : spec.jVar ≠ d' := by dsimp only [d', bfvDTap]; omega
      have hsw : updateEnv (updateEnv e0 spec.dVar sd) d' sd' =
          updateEnv (updateEnv baseEnv spec.mVar (.var m)) spec.jVar (.var j) := by
        dsimp only [e0, baseEnv]
        rw [updateEnv_swap_term spec.vars_distinct.2.2,
            updateEnv_swap_term spec.vars_distinct.2.1,
            updateEnv_swap_term hj_ne_d',
            updateEnv_swap_term hm_ne_d']
      rw [hsw]
      exact sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
        (by omega : m ≠ spec.jVar) ((spec.sel r).substNum spec.dVar (.var d')) baseEnv
        (by dsimp only [baseEnv]; rw [updateEnv_ne _ _ (by dsimp only [d']; omega),
              updateEnv_ne _ _ (by omega)])
        (by dsimp only [baseEnv]; rw [updateEnv_ne _ _ (by dsimp only [d']; omega),
              updateEnv_ne _ _ (by omega)])
    · let eL := updateEnv e0 spec.dVar sd
      let eR := updateEnv NumTerm.var spec.dVar sd
      have hW : evalSub eL ρ L spec.wTerm = evalSub eR ρ L spec.wTerm :=
        evalSub_congr_maxVar eL eR ρ L spec.wTerm fun y hy => by
          dsimp only [eL, eR, e0]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      have heLc : eL c = .var c := by
        dsimp only [eL, e0]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      have heLm : eL spec.mVar = .var m := by
        dsimp only [eL, e0]
        rw [updateEnv_ne _ _ spec.vars_distinct.2.1, updateEnv_ne _ _ spec.vars_distinct.1,
            updateEnv_same]
      have heLd : eL spec.dVar = sd := updateEnv_same _ _ _
      have heRc : eR c = .var c := updateEnv_ne _ _ (by omega)
      have heRm : eR m = .var m := updateEnv_ne _ _ (by omega)
      have heRd : eR spec.dVar = sd := updateEnv_same _ _ _
      show (eL c).evalLen ρ L =
          ((eL spec.mVar).evalLen ρ L + (eL spec.mVar).evalLen ρ L) *
            evalSub eL ρ L spec.wTerm + (eL spec.dVar).evalLen ρ L ↔
        (eR c).evalLen ρ L =
          ((eR m).evalLen ρ L + (eR m).evalLen ρ L) *
            evalSub eR ρ L spec.wTerm + (eR spec.dVar).evalLen ρ L
      rw [hW, heLc, heLm, heLd, heRc, heRm, heRd]
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hL) hR

/-- Introduces `bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)` from
`bfvTapInnerMJ spec r m j (.var c)`. -/
def v0_tapBind_intro (spec : BFVSpec) (r : Fin 7) (m j c : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) (hc : bfvBMax spec < c) :
    V0ExtProof [bfvTapInnerMJ spec r m j (.var c)]
      [bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)] :=
  v0Cut1 (bfvSubMJ spec m j (bfvTapInnerR spec r c))
    (v0ShapeEq _ _ (tapInner_subMJ_shape spec r m j c hm hj hc)).2
    (v0WL (v0_bfvBindMJ_intro spec m j (bfvTapInnerR spec r c) hm hj) (by v0m))

/-- Eliminates `bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)` into
`bfvTapInnerMJ spec r m j (.var c)`. -/
def v0_tapBind_elim (spec : BFVSpec) (r : Fin 7) (m j c : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) (hc : bfvBMax spec < c) :
    V0ExtProof [bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)]
      [bfvTapInnerMJ spec r m j (.var c)] :=
  v0Cut1 (bfvSubMJ spec m j (bfvTapInnerR spec r c))
    (v0_bfvBindMJ_elim spec m j (bfvTapInnerR spec r c) hm hj)
    (v0WL (v0ShapeEq _ _ (tapInner_subMJ_shape spec r m j c hm hj hc)).1 (by v0m))

/-- Pure `Σ^B_0` flat-cell child-lookup relation `tapDest(mj, r) = mj'`:
decodes `mj = m * W + j` (`m < 2 * a, j < W`), maps `m = 0 ∨ a ≤ m ∨ 7 ≤ r` to dummy `0`, and for
`1 ≤ m < a` and `r ∈ {0..6}` maps `(m, j, r)` to `(2 * m) * W + d` at the least `d < 2 * W`
satisfying `spec.sel r` (or `0` if none matches). -/
def bfvTapDestForm (spec : BFVSpec) (mjTerm rTerm mj'Term : NumTerm) : SigmaB0Form :=
  let base := max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar))
  let mV := base + 1
  let jV := base + 2
  let cV := base + 3
  .bEx mV (bfvTwoA spec)
    (.bEx jV spec.wTerm
      (.bEx cV spec.lenTerm
        (.and (.eq mjTerm (.add (.mul (.var mV) spec.wTerm) (.var jV)))
          (.and (.eq mj'Term (.var cV))
            (.or
              (.and (.or (.eq (.var mV) .zero)
                      (.or (.le spec.aTerm (.var mV)) (.le (numConst 7) rTerm)))
                    (.eq (.var cV) .zero))
              (.and (.and (.lt .zero (.var mV)) (.lt (.var mV) spec.aTerm))
                (tapOr7 fun r =>
                  .and (.eq rTerm (numConst r.val))
                       (bfvBindMJ spec (.var mV) (.var jV) (bfvTapInnerR spec r cV)))))))))

/-- `bfvTapInnerR` preserves absence of string variable `Z`. -/
theorem bfvTapInnerR_hasStrVar (spec : BFVSpec) (r : Fin 7) (cV Z : Nat)
    (hZ : spec.hasStrVar Z = false) :
    (bfvTapInnerR spec r cV).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  have hsel : (spec.sel r).hasStrVar Z = false :=
    Bool.eq_false_iff.mpr (hZ'.2 r (List.mem_finRange r))
  have hsub : ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))).hasStrVar Z = false :=
    sigmaB0_hasStrVar_substNum Z spec.dVar (.var (bfvDTap spec r)) rfl (spec.sel r) hsel
  dsimp only [bfvTapInnerR, bfvTapLeastR, bfvTwoW, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hW, hsel, hsub]

/-- `bfvTapDestForm` preserves absence of string variable `Z`. -/
theorem bfvTapDestForm_hasStrVar (spec : BFVSpec) (mjTerm rTerm mj'Term : NumTerm) (Z : Nat)
    (hZ : spec.hasStrVar Z = false)
    (hmj : mjTerm.hasStrVar Z = false) (hr : rTerm.hasStrVar Z = false)
    (hmj' : mj'Term.hasStrVar Z = false) :
    (bfvTapDestForm spec mjTerm rTerm mj'Term).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  let base := max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar))
  let mV := base + 1; let jV := base + 2; let cV := base + 3
  have hTap : ∀ r : Fin 7,
      (SigmaB0Form.and (.eq rTerm (numConst r.val))
        (bfvBindMJ spec (.var mV) (.var jV) (bfvTapInnerR spec r cV))).hasStrVar Z = false :=
    fun r => by
      dsimp only [SigmaB0Form.hasStrVar]
      rw [hr, numConst_hasStrVar, Bool.or_false,
          bfvBindMJ_hasStrVar _ _ _ _ Z rfl rfl (bfvTapInnerR_hasStrVar spec r cV Z hZ),
          Bool.or_self]
  dsimp only [bfvTapDestForm, bfvTwoA, BFVSpec.lenTerm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [tapOr7_hasStrVar _ Z hTap]
  simp [hA, hW, hmj, hr, hmj', numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `bfvTapInnerR` at fresh child variables `c₁, c₂`. -/
theorem sameArithShapeEnv_bfvTapInnerR {C : List SigmaB0Form} {e₁ e₂ : Nat → NumTerm}
    (spec : BFVSpec) (r : Fin 7) {c₁ c₂ : Nat}
    (hc1 : bfvBMax spec < c₁) (hc2 : bfvBMax spec < c₂)
    (hAg : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (e₁ y).evalLen ρ L = (e₂ y).evalLen ρ L)
    (hcEq : ∀ ρ L, satArithList C ρ L → (e₁ c₁).evalLen ρ L = (e₂ c₂).evalLen ρ L) :
    SameArithShapeEnv C e₁ e₂ (bfvTapInnerR spec r c₁) (bfvTapInnerR spec r c₂) := by
  have hp := bfvBMax_props spec
  have hselMax := bfvSel_maxVar_le_bMax spec r
  have hlstMax := bfvTapLeastR_maxVar_le_bMax spec r
  have h2W : ∀ ρ L, satArithList C ρ L →
      evalSub e₁ ρ L (bfvTwoW spec) = evalSub e₂ ρ L (bfvTwoW spec) := fun ρ L hC =>
    evalSub_congr_maxVar e₁ e₂ ρ L (bfvTwoW spec) fun y hy => by
      dsimp only [bfvTwoW, NumTerm.maxVar] at hy
      exact hAg y (by omega) ρ L hC
  refine ⟨⟨⟨h2W, fun sd => ?_⟩, fun ρ L hC => by
      show (e₁ c₁).evalLen ρ L = 0 ↔ (e₂ c₂).evalLen ρ L = 0
      rw [hcEq ρ L hC]⟩,
    ⟨h2W, fun sd => ⟨?_, fun ρ L hC => ?_⟩⟩⟩
  · show SameArithShapeEnv C _ _ (spec.sel r) (spec.sel r)
    exact sameArithShapeEnv_self C (spec.sel r) _ _ fun y hy ρ L hC => by
      rcases Decidable.em (y = spec.dVar) with rfl | hyd
      · simp [updateEnv]
      · rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd]
        exact hAg y (Nat.le_trans hy hselMax) ρ L hC
  · exact sameArithShapeEnv_self C (bfvTapLeastR spec r) _ _ fun y hy ρ L hC => by
      rcases Decidable.em (y = spec.dVar) with rfl | hyd
      · simp [updateEnv]
      · rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd]
        exact hAg y (Nat.le_trans hy hlstMax) ρ L hC
  · have hW : evalSub (updateEnv e₁ spec.dVar sd) ρ L spec.wTerm =
        evalSub (updateEnv e₂ spec.dVar sd) ρ L spec.wTerm :=
      evalSub_congr_maxVar _ _ ρ L spec.wTerm fun y hy => by
        rcases Decidable.em (y = spec.dVar) with rfl | hyd
        · simp [updateEnv]
        · rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyd]
          exact hAg y (by omega) ρ L hC
    have he1c : updateEnv e₁ spec.dVar sd c₁ = e₁ c₁ := updateEnv_ne _ _ (by omega)
    have he2c : updateEnv e₂ spec.dVar sd c₂ = e₂ c₂ := updateEnv_ne _ _ (by omega)
    have he1m : updateEnv e₁ spec.dVar sd spec.mVar = e₁ spec.mVar :=
      updateEnv_ne _ _ spec.vars_distinct.2.1
    have he2m : updateEnv e₂ spec.dVar sd spec.mVar = e₂ spec.mVar :=
      updateEnv_ne _ _ spec.vars_distinct.2.1
    have he1d : updateEnv e₁ spec.dVar sd spec.dVar = sd := updateEnv_same _ _ _
    have he2d : updateEnv e₂ spec.dVar sd spec.dVar = sd := updateEnv_same _ _ _
    show (updateEnv e₁ spec.dVar sd c₁).evalLen ρ L =
        ((updateEnv e₁ spec.dVar sd spec.mVar).evalLen ρ L +
          (updateEnv e₁ spec.dVar sd spec.mVar).evalLen ρ L) *
          evalSub (updateEnv e₁ spec.dVar sd) ρ L spec.wTerm +
          (updateEnv e₁ spec.dVar sd spec.dVar).evalLen ρ L ↔
      (updateEnv e₂ spec.dVar sd c₂).evalLen ρ L =
        ((updateEnv e₂ spec.dVar sd spec.mVar).evalLen ρ L +
          (updateEnv e₂ spec.dVar sd spec.mVar).evalLen ρ L) *
          evalSub (updateEnv e₂ spec.dVar sd) ρ L spec.wTerm +
          (updateEnv e₂ spec.dVar sd spec.dVar).evalLen ρ L
    rw [hW, he1c, he2c, he1m, he2m, he1d, he2d, hcEq ρ L hC, hAg spec.mVar hp.1 ρ L hC]

/-- `SameArithShapeEnv` congruence for `bfvTapDestForm` across any environments agreeing on
variables `≤ bfvBMax spec` and evaluating the three argument terms identically. -/
theorem sameArithShapeEnv_bfvTapDest {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) {mj₁ r₁ mj'₁ mj₂ r₂ mj'₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hmj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mj₁ = evalSub s₂ ρ L mj₂)
    (hr : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂)
    (hmj' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mj'₁ = evalSub s₂ ρ L mj'₂) :
    SameArithShapeEnv C s₁ s₂
      (bfvTapDestForm spec mj₁ r₁ mj'₁)
      (bfvTapDestForm spec mj₂ r₂ mj'₂) := by
  have hp := bfvBMax_props spec
  let base1 := max (bfvBMax spec) (max mj₁.maxVar (max r₁.maxVar mj'₁.maxVar))
  let m1 := base1 + 1; let j1 := base1 + 2; let c1 := base1 + 3
  let base2 := max (bfvBMax spec) (max mj₂.maxVar (max r₂.maxVar mj'₂.maxVar))
  let m2 := base2 + 1; let j2 := base2 + 2; let c2 := base2 + 3
  have hb1 : bfvBMax spec ≤ base1 ∧ mj₁.maxVar ≤ base1 ∧ r₁.maxVar ≤ base1 ∧ mj'₁.maxVar ≤ base1 := by
    dsimp only [base1]
    exact ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
  have hb2 : bfvBMax spec ≤ base2 ∧ mj₂.maxVar ≤ base2 ∧ r₂.maxVar ≤ base2 ∧ mj'₂.maxVar ≤ base2 := by
    dsimp only [base2]
    exact ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
  have hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L spec.aTerm = evalSub s₂ ρ L spec.aTerm :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L spec.aTerm fun y hy => hSpec y (by omega) ρ L hC
  have hW : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L spec.wTerm = evalSub s₂ ρ L spec.wTerm :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L spec.wTerm fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨fun ρ L hC => by
      show evalSub s₁ ρ L spec.aTerm + evalSub s₁ ρ L spec.aTerm =
        evalSub s₂ ρ L spec.aTerm + evalSub s₂ ρ L spec.aTerm
      rw [hA ρ L hC],
    fun sm => ⟨fun ρ L hC => by
      have h1 := evalSub_congr_maxVar (updateEnv s₁ m1 sm) s₁ ρ L spec.wTerm fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [m1]; omega)]
      have h2 := evalSub_congr_maxVar (updateEnv s₂ m2 sm) s₂ ρ L spec.wTerm fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [m2]; omega)]
      rw [h1, h2, hW ρ L hC],
    fun sj => ⟨fun ρ L hC => by
      let e1 := updateEnv (updateEnv s₁ m1 sm) j1 sj
      let e2 := updateEnv (updateEnv s₂ m2 sm) j2 sj
      have h1A := evalSub_congr_maxVar e1 s₁ ρ L spec.aTerm fun y hy => by
        dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [j1]; omega),
          updateEnv_ne _ _ (by dsimp only [m1]; omega)]
      have h2A := evalSub_congr_maxVar e2 s₂ ρ L spec.aTerm fun y hy => by
        dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [j2]; omega),
          updateEnv_ne _ _ (by dsimp only [m2]; omega)]
      have h1W := evalSub_congr_maxVar e1 s₁ ρ L spec.wTerm fun y hy => by
        dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [j1]; omega),
          updateEnv_ne _ _ (by dsimp only [m1]; omega)]
      have h2W := evalSub_congr_maxVar e2 s₂ ρ L spec.wTerm fun y hy => by
        dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [j2]; omega),
          updateEnv_ne _ _ (by dsimp only [m2]; omega)]
      show (evalSub e1 ρ L spec.aTerm + evalSub e1 ρ L spec.aTerm) * evalSub e1 ρ L spec.wTerm =
        (evalSub e2 ρ L spec.aTerm + evalSub e2 ρ L spec.aTerm) * evalSub e2 ρ L spec.wTerm
      rw [h1A, h2A, h1W, h2W, hA ρ L hC, hW ρ L hC],
    fun sc => ?_⟩⟩⟩
  let f1 := updateEnv (updateEnv (updateEnv s₁ m1 sm) j1 sj) c1 sc
  let f2 := updateEnv (updateEnv (updateEnv s₂ m2 sm) j2 sj) c2 sc
  have hf1_unch : ∀ {t : NumTerm}, t.maxVar ≤ base1 → ∀ ρ L, evalSub f1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar f1 s₁ ρ L _ fun y hy => by
      dsimp only [f1]
      rw [updateEnv_ne _ _ (by dsimp only [c1]; omega),
          updateEnv_ne _ _ (by dsimp only [j1]; omega),
          updateEnv_ne _ _ (by dsimp only [m1]; omega)]
  have hf2_unch : ∀ {t : NumTerm}, t.maxVar ≤ base2 → ∀ ρ L, evalSub f2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar f2 s₂ ρ L _ fun y hy => by
      dsimp only [f2]
      rw [updateEnv_ne _ _ (by dsimp only [c2]; omega),
          updateEnv_ne _ _ (by dsimp only [j2]; omega),
          updateEnv_ne _ _ (by dsimp only [m2]; omega)]
  have hf1m : f1 m1 = sm := by
    dsimp only [f1]; rw [updateEnv_ne _ _ (by dsimp only [c1, m1]; omega),
      updateEnv_ne _ _ (by dsimp only [j1, m1]; omega), updateEnv_same]
  have hf2m : f2 m2 = sm := by
    dsimp only [f2]; rw [updateEnv_ne _ _ (by dsimp only [c2, m2]; omega),
      updateEnv_ne _ _ (by dsimp only [j2, m2]; omega), updateEnv_same]
  have hf1j : f1 j1 = sj := by
    dsimp only [f1]; rw [updateEnv_ne _ _ (by dsimp only [c1, j1]; omega), updateEnv_same]
  have hf2j : f2 j2 = sj := by
    dsimp only [f2]; rw [updateEnv_ne _ _ (by dsimp only [c2, j2]; omega), updateEnv_same]
  have hf1c : f1 c1 = sc := updateEnv_same _ _ _
  have hf2c : f2 c2 = sc := updateEnv_same _ _ _
  refine ⟨fun ρ L hC => by
      show evalSub f1 ρ L mj₁ = (f1 m1).evalLen ρ L * evalSub f1 ρ L spec.wTerm + (f1 j1).evalLen ρ L ↔
        evalSub f2 ρ L mj₂ = (f2 m2).evalLen ρ L * evalSub f2 ρ L spec.wTerm + (f2 j2).evalLen ρ L
      rw [hf1_unch hb1.2.1, hf2_unch hb2.2.1,
          hf1_unch (Nat.le_trans hp.2.2.2.2 hb1.1),
          hf2_unch (Nat.le_trans hp.2.2.2.2 hb2.1),
          hf1m, hf2m, hf1j, hf2j, hmj ρ L hC, hW ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub f1 ρ L mj'₁ = (f1 c1).evalLen ρ L ↔ evalSub f2 ρ L mj'₂ = (f2 c2).evalLen ρ L
      rw [hf1_unch hb1.2.2.2, hf2_unch hb2.2.2.2, hf1c, hf2c, hmj' ρ L hC],
     ⟨⟨⟨fun _ _ _ => by show (f1 m1).evalLen _ _ = 0 ↔ (f2 m2).evalLen _ _ = 0; rw [hf1m, hf2m],
        ⟨fun ρ L hC => by
          show evalSub f1 ρ L spec.aTerm ≤ (f1 m1).evalLen ρ L ↔
            evalSub f2 ρ L spec.aTerm ≤ (f2 m2).evalLen ρ L
          rw [hf1_unch (Nat.le_trans hp.2.2.2.1 hb1.1),
              hf2_unch (Nat.le_trans hp.2.2.2.1 hb2.1), hf1m, hf2m, hA ρ L hC],
         fun ρ L hC => by
          show evalSub f1 ρ L (numConst 7) ≤ evalSub f1 ρ L r₁ ↔
            evalSub f2 ρ L (numConst 7) ≤ evalSub f2 ρ L r₂
          have h7_1 : evalSub f1 ρ L (numConst 7) = 7 := evalLen_numConst 7 _ L
          have h7_2 : evalSub f2 ρ L (numConst 7) = 7 := evalLen_numConst 7 _ L
          rw [h7_1, h7_2, hf1_unch hb1.2.2.1, hf2_unch hb2.2.2.1, hr ρ L hC]⟩⟩,
       fun _ _ _ => by show (f1 c1).evalLen _ _ = 0 ↔ (f2 c2).evalLen _ _ = 0; rw [hf1c, hf2c]⟩,
      ⟨⟨fun _ _ _ => by show 0 < (f1 m1).evalLen _ _ ↔ 0 < (f2 m2).evalLen _ _; rw [hf1m, hf2m],
        fun ρ L hC => by
          show (f1 m1).evalLen _ _ < evalSub f1 ρ L spec.aTerm ↔
            (f2 m2).evalLen _ _ < evalSub f2 ρ L spec.aTerm
          rw [hf1_unch (Nat.le_trans hp.2.2.2.1 hb1.1),
              hf2_unch (Nat.le_trans hp.2.2.2.1 hb2.1), hf1m, hf2m, hA ρ L hC]⟩,
       sameArithShapeEnv_tapOr7 fun r => ⟨fun ρ L hC => by
          show evalSub f1 ρ L r₁ = evalSub f1 ρ L (numConst r.val) ↔
            evalSub f2 ρ L r₂ = evalSub f2 ρ L (numConst r.val)
          have hr_1 : evalSub f1 ρ L (numConst r.val) = r.val := evalLen_numConst r.val _ L
          have hr_2 : evalSub f2 ρ L (numConst r.val) = r.val := evalLen_numConst r.val _ L
          rw [hr_1, hr_2, hf1_unch hb1.2.2.1, hf2_unch hb2.2.2.1, hr ρ L hC],
        sameArithShapeEnv_bfvBindMJ (s₁ := f1) (s₂ := f2) (m₁ := m1) (j₁ := j1) (m₂ := m2) (j₂ := j2)
          spec
          (by dsimp only [m1]; omega) (by dsimp only [j1]; omega)
          (by dsimp only [m2]; omega) (by dsimp only [j2]; omega)
          (fun _ _ _ => by rw [hf1m, hf2m])
          (fun _ _ _ => by rw [hf1j, hf2j])
          fun sm' sj' => sameArithShapeEnv_bfvTapInnerR
            (e₁ := updateEnv (updateEnv f1 spec.mVar sm') spec.jVar sj')
            (e₂ := updateEnv (updateEnv f2 spec.mVar sm') spec.jVar sj')
            (c₁ := c1) (c₂ := c2) spec r
            (by dsimp only [c1]; omega) (by dsimp only [c2]; omega)
            (fun y hy ρ L hC => by
              rcases Decidable.em (y = spec.jVar) with rfl | hyj
              · simp [updateEnv]
              · rcases Decidable.em (y = spec.mVar) with rfl | hym
                · simp [updateEnv, hyj]
                · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                      updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym]
                  dsimp only [f1, f2]
                  rw [updateEnv_ne _ _ (by dsimp only [c1]; omega),
                      updateEnv_ne _ _ (by dsimp only [j1]; omega),
                      updateEnv_ne _ _ (by dsimp only [m1]; omega),
                      updateEnv_ne _ _ (by dsimp only [c2]; omega),
                      updateEnv_ne _ _ (by dsimp only [j2]; omega),
                      updateEnv_ne _ _ (by dsimp only [m2]; omega)]
                  exact hSpec y hy ρ L hC)
            fun ρ L _ => by
              rw [updateEnv_ne _ _ (by dsimp only [c1]; omega),
                  updateEnv_ne _ _ (by dsimp only [c1]; omega),
                  updateEnv_ne _ _ (by dsimp only [c2]; omega),
                  updateEnv_ne _ _ (by dsimp only [c2]; omega), hf1c, hf2c]⟩⟩⟩⟩⟩

/-- Unquantified body of `bfvTapDestForm` at explicit node, bit, and child variables `(m, j, c)`. -/
def bfvTapDestBodyAt (spec : BFVSpec) (mjTerm rTerm mj'Term : NumTerm) (m j c : Nat) : SigmaB0Form :=
  .and (.eq mjTerm (.add (.mul (.var m) spec.wTerm) (.var j)))
    (.and (.eq mj'Term (.var c))
      (.or
        (.and (.or (.eq (.var m) .zero)
                (.or (.le spec.aTerm (.var m)) (.le (numConst 7) rTerm)))
              (.eq (.var c) .zero))
        (.and (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))
          (tapOr7 fun r =>
            .and (.eq rTerm (numConst r.val))
                 (bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c))))))

private theorem bfvTapDestBodyAt_shape {C : List SigmaB0Form} {f₁ f₂ : Nat → NumTerm}
    (spec : BFVSpec) {mjTerm rTerm mj'Term : NumTerm} {m₁ j₁ c₁ m₂ j₂ c₂ : Nat}
    (hm1 : bfvBMax spec < m₁) (hj1 : bfvBMax spec < j₁) (hc1 : bfvBMax spec < c₁)
    (hm2 : bfvBMax spec < m₂) (hj2 : bfvBMax spec < j₂) (hc2 : bfvBMax spec < c₂)
    (hSpec : ∀ y ≤ bfvBMax spec, f₁ y = f₂ y)
    (hmj : ∀ ρ L, evalSub f₁ ρ L mjTerm = evalSub f₂ ρ L mjTerm)
    (hr : ∀ ρ L, evalSub f₁ ρ L rTerm = evalSub f₂ ρ L rTerm)
    (hmj' : ∀ ρ L, evalSub f₁ ρ L mj'Term = evalSub f₂ ρ L mj'Term)
    (hmEq : f₁ m₁ = f₂ m₂) (hjEq : f₁ j₁ = f₂ j₂) (hcEq : f₁ c₁ = f₂ c₂) :
    SameArithShapeEnv C f₁ f₂
      (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m₁ j₁ c₁)
      (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m₂ j₂ c₂) := by
  have hp := bfvBMax_props spec
  have hA : ∀ ρ L, evalSub f₁ ρ L spec.aTerm = evalSub f₂ ρ L spec.aTerm := fun ρ L =>
    evalSub_congr_maxVar f₁ f₂ ρ L spec.aTerm fun y hy => by rw [hSpec y (by omega)]
  have hW : ∀ ρ L, evalSub f₁ ρ L spec.wTerm = evalSub f₂ ρ L spec.wTerm := fun ρ L =>
    evalSub_congr_maxVar f₁ f₂ ρ L spec.wTerm fun y hy => by rw [hSpec y (by omega)]
  refine ⟨fun ρ L _ => by
      show evalSub f₁ ρ L mjTerm = (f₁ m₁).evalLen ρ L * evalSub f₁ ρ L spec.wTerm + (f₁ j₁).evalLen ρ L ↔
        evalSub f₂ ρ L mjTerm = (f₂ m₂).evalLen ρ L * evalSub f₂ ρ L spec.wTerm + (f₂ j₂).evalLen ρ L
      rw [hmj ρ L, hW ρ L, hmEq, hjEq],
    ⟨fun ρ L _ => by
      show evalSub f₁ ρ L mj'Term = (f₁ c₁).evalLen ρ L ↔ evalSub f₂ ρ L mj'Term = (f₂ c₂).evalLen ρ L
      rw [hmj' ρ L, hcEq],
     ⟨⟨⟨fun _ _ _ => by show (f₁ m₁).evalLen _ _ = 0 ↔ (f₂ m₂).evalLen _ _ = 0; rw [hmEq],
        ⟨fun ρ L _ => by
          show evalSub f₁ ρ L spec.aTerm ≤ (f₁ m₁).evalLen ρ L ↔
            evalSub f₂ ρ L spec.aTerm ≤ (f₂ m₂).evalLen ρ L
          rw [hA ρ L, hmEq],
         fun ρ L _ => by
          show evalSub f₁ ρ L (numConst 7) ≤ evalSub f₁ ρ L rTerm ↔
            evalSub f₂ ρ L (numConst 7) ≤ evalSub f₂ ρ L rTerm
          have h1 : evalSub f₁ ρ L (numConst 7) = 7 := evalLen_numConst 7 _ L
          have h2 : evalSub f₂ ρ L (numConst 7) = 7 := evalLen_numConst 7 _ L
          rw [h1, h2, hr ρ L]⟩⟩,
       fun _ _ _ => by show (f₁ c₁).evalLen _ _ = 0 ↔ (f₂ c₂).evalLen _ _ = 0; rw [hcEq]⟩,
      ⟨⟨fun _ _ _ => by show 0 < (f₁ m₁).evalLen _ _ ↔ 0 < (f₂ m₂).evalLen _ _; rw [hmEq],
        fun ρ L _ => by
          show (f₁ m₁).evalLen _ _ < evalSub f₁ ρ L spec.aTerm ↔
            (f₂ m₂).evalLen _ _ < evalSub f₂ ρ L spec.aTerm
          rw [hA ρ L, hmEq]⟩,
       sameArithShapeEnv_tapOr7 fun r => ⟨fun ρ L _ => by
          show evalSub f₁ ρ L rTerm = evalSub f₁ ρ L (numConst r.val) ↔
            evalSub f₂ ρ L rTerm = evalSub f₂ ρ L (numConst r.val)
          have h1 : evalSub f₁ ρ L (numConst r.val) = r.val := evalLen_numConst r.val _ L
          have h2 : evalSub f₂ ρ L (numConst r.val) = r.val := evalLen_numConst r.val _ L
          rw [h1, h2, hr ρ L],
        sameArithShapeEnv_bfvBindMJ (s₁ := f₁) (s₂ := f₂) (m₁ := m₁) (j₁ := j₁) (m₂ := m₂) (j₂ := j₂)
          spec hm1 hj1 hm2 hj2
          (fun _ _ _ => by rw [hmEq])
          (fun _ _ _ => by rw [hjEq])
          fun sm' sj' => sameArithShapeEnv_bfvTapInnerR
            (e₁ := updateEnv (updateEnv f₁ spec.mVar sm') spec.jVar sj')
            (e₂ := updateEnv (updateEnv f₂ spec.mVar sm') spec.jVar sj')
            (c₁ := c₁) (c₂ := c₂) spec r hc1 hc2
            (fun y hy _ _ _ => by
              rcases Decidable.em (y = spec.jVar) with rfl | hyj
              · simp [updateEnv]
              · rcases Decidable.em (y = spec.mVar) with rfl | hym
                · simp [updateEnv, hyj]
                · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                      updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym, hSpec y hy])
            fun _ _ _ => by
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), hcEq]⟩⟩⟩⟩⟩

private def v0_bfvTapDest_intro_vars {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (mjTerm rTerm mj'Term : NumTerm) (m j c : Nat)
    (hm : max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar)) + 3 < m)
    (hj : max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar)) + 3 < j)
    (hc : max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar)) + 3 < c)
    (hmLt : V0ExtProof Γ (.lt (.var m) (bfvTwoA spec) :: Δ))
    (hjLt : V0ExtProof Γ (.lt (.var j) spec.wTerm :: Δ))
    (hcLt : V0ExtProof Γ (.lt (.var c) spec.lenTerm :: Δ))
    (hBody : V0ExtProof Γ (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j c :: Δ)) :
    V0ExtProof Γ (bfvTapDestForm spec mjTerm rTerm mj'Term :: Δ) := by
  have hp := bfvBMax_props spec
  let base := max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar))
  let mV := base + 1; let jV := base + 2; let cV := base + 3
  have hb : bfvBMax spec ≤ base ∧ mjTerm.maxVar ≤ base ∧ rTerm.maxVar ≤ base ∧ mj'Term.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
  dsimp only [bfvTapDestForm]
  refine v0BExWit mV (bfvTwoA spec) (.var m)
    (.bEx jV spec.wTerm (.bEx cV spec.lenTerm (bfvTapDestBodyAt spec mjTerm rTerm mj'Term mV jV cV)))
    (.bEx jV spec.wTerm (.bEx cV spec.lenTerm (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m jV cV)))
    ⟨fun ρ L _ => evalSub_upd_fresh mV (t := spec.wTerm) (by dsimp only [mV]; omega) (.var m) ρ L,
     fun sj => ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.lenTerm fun y hy => by
        dsimp only [BFVSpec.lenTerm, bfvTwoA, NumTerm.maxVar] at hy
        rw [updateEnv_ne _ _ (by dsimp only [jV]; omega),
            updateEnv_ne _ _ (by dsimp only [mV]; omega),
            updateEnv_ne _ _ (by dsimp only [jV]; omega)],
      fun sc => bfvTapDestBodyAt_shape spec
        (by dsimp only [mV]; omega) (by dsimp only [jV]; omega) (by dsimp only [cV]; omega)
        (by omega) (by dsimp only [jV]; omega) (by dsimp only [cV]; omega)
        (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [mV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L mjTerm fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [mV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L rTerm fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [mV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L mj'Term fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [mV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega)])
        (by rw [updateEnv_ne _ _ (by dsimp only [cV, mV]; omega),
                updateEnv_ne _ _ (by dsimp only [jV, mV]; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [cV]; omega),
                updateEnv_ne _ _ (by dsimp only [jV]; omega)])
        (by rw [updateEnv_ne _ _ (by dsimp only [cV, jV]; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [cV, jV]; omega), updateEnv_same])
        (by rw [updateEnv_same, updateEnv_same])⟩⟩
    hmLt ?_
  refine v0BExWit jV spec.wTerm (.var j)
    (.bEx cV spec.lenTerm (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m jV cV))
    (.bEx cV spec.lenTerm (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j cV))
    ⟨fun ρ L _ => evalSub_upd_fresh jV (t := spec.lenTerm)
        (by dsimp only [BFVSpec.lenTerm, bfvTwoA, NumTerm.maxVar, jV]; omega) (.var j) ρ L,
     fun sc => bfvTapDestBodyAt_shape spec
        (by omega) (by dsimp only [jV]; omega) (by dsimp only [cV]; omega)
        (by omega) (by omega) (by dsimp only [cV]; omega)
        (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L mjTerm fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L rTerm fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L mj'Term fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
              updateEnv_ne _ _ (by dsimp only [jV]; omega),
              updateEnv_ne _ _ (by dsimp only [cV]; omega)])
        (by rw [updateEnv_ne _ _ (by dsimp only [cV]; omega),
                updateEnv_ne _ _ (by dsimp only [jV]; omega),
                updateEnv_ne _ _ (by dsimp only [cV]; omega)])
        (by rw [updateEnv_ne _ _ (by dsimp only [cV, jV]; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [cV]; omega)])
        (by rw [updateEnv_same, updateEnv_same])⟩
    hjLt ?_
  exact v0BExWit cV spec.lenTerm (.var c)
    (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j cV)
    (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j c)
    (bfvTapDestBodyAt_shape spec
      (by omega) (by omega) (by dsimp only [cV]; omega)
      (by omega) (by omega) (by omega)
      (fun y hy => updateEnv_ne _ _ (by dsimp only [cV]; omega))
      (fun ρ L => evalSub_upd_fresh cV (t := mjTerm) (by dsimp only [cV]; omega) (.var c) ρ L)
      (fun ρ L => evalSub_upd_fresh cV (t := rTerm) (by dsimp only [cV]; omega) (.var c) ρ L)
      (fun ρ L => evalSub_upd_fresh cV (t := mj'Term) (by dsimp only [cV]; omega) (.var c) ρ L)
      (updateEnv_ne _ _ (by dsimp only [cV]; omega))
      (updateEnv_ne _ _ (by dsimp only [cV]; omega))
      (updateEnv_same _ _ _))
    hcLt hBody

private def v0_bfvTapDest_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (mjTerm rTerm mj'Term : NumTerm) (bound : Nat)
    (h : ∀ m j c : Nat,
      max bound (max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar)) + 4) < m →
      m < j → j < c →
      V0ExtProof (.lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm ::
        .lt (.var c) spec.lenTerm ::
        bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j c :: Γ) Δ) :
    V0ExtProof (bfvTapDestForm spec mjTerm rTerm mj'Term :: Γ) Δ := by
  have hp := bfvBMax_props spec
  let base := max (bfvBMax spec) (max mjTerm.maxVar (max rTerm.maxVar mj'Term.maxVar))
  let mV := base + 1; let jV := base + 2; let cV := base + 3
  let b0 := max bound (base + 4)
  have hb : bfvBMax spec ≤ base ∧ mjTerm.maxVar ≤ base ∧ rTerm.maxVar ≤ base ∧ mj'Term.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
  dsimp only [bfvTapDestForm]
  refine v0BExElimBnd mV (bfvTwoA spec) _ b0
    (fun m => .bEx jV spec.wTerm (.bEx cV spec.lenTerm (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m jV cV)))
    (fun m hm => ⟨fun ρ L _ => evalSub_upd_fresh mV (t := spec.wTerm)
        (by omega) (.var m) ρ L,
      fun sj => ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.lenTerm fun y hy => by
          dsimp only [BFVSpec.lenTerm, bfvTwoA, NumTerm.maxVar] at hy
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)],
        fun sc => bfvTapDestBodyAt_shape spec
          (by omega) (by omega) (by omega)
          (by dsimp only [b0] at hm; omega) (by omega) (by omega)
          (fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega)])
          (fun ρ L => evalSub_congr_maxVar _ _ ρ L mjTerm fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega)])
          (fun ρ L => evalSub_congr_maxVar _ _ ρ L rTerm fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega)])
          (fun ρ L => evalSub_congr_maxVar _ _ ρ L mj'Term fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega)])
          (by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp only [b0] at hm; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hm; omega)])
          (by rw [updateEnv_ne _ _ (by omega), updateEnv_same,
                  updateEnv_ne _ _ (by omega), updateEnv_same])
          (by rw [updateEnv_same, updateEnv_same])⟩⟩)
    fun m hm => v0SwapL _ _ ?_
  refine v0BExElimBnd jV spec.wTerm _ m
    (fun j => .bEx cV spec.lenTerm (bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j cV))
    (fun j _hj => ⟨fun ρ L _ => evalSub_upd_fresh jV (t := spec.lenTerm)
        (by dsimp only [BFVSpec.lenTerm, bfvTwoA, NumTerm.maxVar]; omega) (.var j) ρ L,
      fun sc => bfvTapDestBodyAt_shape spec
        (by dsimp only [b0] at hm; omega) (by omega) (by omega)
        (by dsimp only [b0] at hm; omega) (by dsimp only [b0] at hm; omega) (by omega)
        (fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L mjTerm fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L rTerm fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L mj'Term fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega)])
        (by rw [updateEnv_ne _ _ (by dsimp only [b0] at hm; omega),
                updateEnv_ne _ _ (by dsimp only [b0] at hm; omega),
                updateEnv_ne _ _ (by dsimp only [b0] at hm; omega)])
        (by rw [updateEnv_ne _ _ (by omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [b0] at hm; omega)])
        (by rw [updateEnv_same, updateEnv_same])⟩)
    fun j hj => v0SwapL _ _ ?_
  refine v0BExElimBnd cV spec.lenTerm _ j
    (fun c => bfvTapDestBodyAt spec mjTerm rTerm mj'Term m j c)
    (fun c _hc => bfvTapDestBodyAt_shape spec
      (by dsimp only [b0] at hm; omega) (by dsimp only [b0] at hm; omega) (by omega)
      (by dsimp only [b0] at hm; omega) (by dsimp only [b0] at hm; omega) (by dsimp only [b0] at hm; omega)
      (fun y hy => updateEnv_ne _ _ (by omega))
      (fun ρ L => evalSub_upd_fresh cV (t := mjTerm) (by omega) (.var c) ρ L)
      (fun ρ L => evalSub_upd_fresh cV (t := rTerm) (by omega) (.var c) ρ L)
      (fun ρ L => evalSub_upd_fresh cV (t := mj'Term) (by omega) (.var c) ρ L)
      (updateEnv_ne _ _ (by dsimp only [b0] at hm; omega))
      (updateEnv_ne _ _ (by dsimp only [b0] at hm; omega))
      (updateEnv_same _ _ _))
    fun c hc => v0WL (h m j c hm hj hc) (by v0m)

private theorem tapLeast_d'F_shape (spec : BFVSpec) (r : Fin 7) (m j d d'F : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j)
    (hd'F : max (bfvBMax spec) (max m j) < d'F) (sd' : NumTerm) :
    let d' := bfvDTap spec r
    let φ := bfvSubMJ spec m j (spec.sel r)
    SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var spec.dVar (.var d)) d' sd')
      (updateEnv NumTerm.var d'F sd')
      (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d')))
      (φ.substNum spec.dVar (.var d'F)) := by
  have hp := bfvBMax_props spec
  have hselLt := bfvSel_maxVar_lt_dTap spec r
  have hd'le := bfvDTap_le_bMax spec r
  let d' := bfvDTap spec r
  let φ := bfvSubMJ spec m j (spec.sel r)
  let eL := updateEnv (updateEnv NumTerm.var spec.dVar (.var d)) d' sd'
  let eR := updateEnv NumTerm.var d'F sd'
  have hL1 := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
    (by omega : m ≠ spec.jVar) ((spec.sel r).substNum spec.dVar (.var d')) eL
    (by dsimp only [eL]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
    (by dsimp only [eL]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
  let eL2 := updateEnv (updateEnv eL spec.mVar (.var m)) spec.jVar (.var j)
  have hL2 := sameArithShapeEnv_substVar (A := []) spec.dVar d' (spec.sel r) eL2
  have heL2_d' : eL2 d' = sd' := by
    dsimp only [eL2, eL]
    rw [updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega),
        updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega), updateEnv_same]
  rw [heL2_d'] at hL2
  have hR1 := sameArithShapeEnv_substVar (A := []) spec.dVar d'F φ eR
  rw [show eR d'F = sd' from updateEnv_same _ _ _] at hR1
  have hR2 := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
    (by omega : m ≠ spec.jVar) (spec.sel r) (updateEnv eR spec.dVar sd')
    (by dsimp only [eR]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
    (by dsimp only [eR]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
  have hmid : SameArithShapeEnv []
      (updateEnv eL2 spec.dVar sd')
      (updateEnv (updateEnv (updateEnv eR spec.dVar sd') spec.mVar (.var m)) spec.jVar (.var j))
      (spec.sel r) (spec.sel r) :=
    sameArithShapeEnv_self [] (spec.sel r) _ _ fun y hy _ _ _ => by
      rcases Decidable.em (y = spec.dVar) with rfl | hyd
      · dsimp only [eL2, eL, eR]
        rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm spec.vars_distinct.2.2),
            updateEnv_ne _ _ (Ne.symm spec.vars_distinct.2.1), updateEnv_same]
      · rcases Decidable.em (y = spec.jVar) with rfl | hyj
        · dsimp only [eL2]; rw [updateEnv_ne _ _ hyd, updateEnv_same, updateEnv_same]
        · rcases Decidable.em (y = spec.mVar) with rfl | hym
          · dsimp only [eL2]
            rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_same,
                updateEnv_ne _ _ hyj, updateEnv_same]
          · dsimp only [eL2, eL, eR]
            rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                updateEnv_ne _ _ (by dsimp only [d']; omega), updateEnv_ne _ _ hyd,
                updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym, updateEnv_ne _ _ hyd,
                updateEnv_ne _ _ (by omega)]
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hL1)
    (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hL2)
      (sameArithShapeEnv_trans hmid (sameArithShapeEnv_trans hR2 hR1)))

/-- Totality of `bfvTapDestForm` in `V⁰`: for every `mj < 2 * a * W` and any `rTerm`, there exists
`mj' < 2 * a * W` satisfying `bfvTapDestForm spec (.var mj) rTerm (.var mj')`. -/
def v0_bfvTapDest_tot (spec : BFVSpec) (mj : Nat) (rTerm : NumTerm)
    (hmj : bfvBMax spec < mj) :
    let mj'V := max (max (bfvBMax spec) mj) rTerm.maxVar + 1
    V0ExtProof [.lt (.var mj) spec.lenTerm]
      [.bEx mj'V spec.lenTerm (bfvTapDestForm spec (.var mj) rTerm (.var mj'V))] := by
  have hp := bfvBMax_props spec
  let mj'V := max (max (bfvBMax spec) mj) rTerm.maxVar + 1
  let goalF := SigmaB0Form.bEx mj'V spec.lenTerm (bfvTapDestForm spec (.var mj) rTerm (.var mj'V))
  have witC : ∀ {Γ : List SigmaB0Form} (m j c : Nat),
      mj'V + 4 < m → m < j → j < c →
      V0ExtProof Γ [.lt (.var m) (bfvTwoA spec)] →
      V0ExtProof Γ [.lt (.var j) spec.wTerm] →
      V0ExtProof Γ [.lt (.var c) spec.lenTerm] →
      V0ExtProof Γ [bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m j c] →
      V0ExtProof Γ [goalF] := fun m j c hm _hj _hc hmLt hjLt hcLt hBody => by
    have hmB0 : bfvBMax spec < m := by dsimp only [mj'V] at hm; omega
    have hjB0 : bfvBMax spec < j := by dsimp only [mj'V] at hm; omega
    have hcB0 : bfvBMax spec < c := by dsimp only [mj'V] at hm; omega
    refine v0Cut1 (.lt (.var m) (bfvTwoA spec)) hmLt ?_
    refine v0Cut1 (.lt (.var j) spec.wTerm) (v0WL hjLt (by v0m)) ?_
    refine v0Cut1 (.lt (.var c) spec.lenTerm) (v0WL hcLt (by v0m)) ?_
    refine v0Cut1 (bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m j c) (v0WL hBody (by v0m)) ?_
    refine v0LetTerm (.var m) (max mj'V c + 5) fun m' hm' => ?_
    refine v0LetTerm (.var j) m' fun j' hj' => ?_
    refine v0LetTerm (.var c) j' fun c' hc' => ?_
    let A : List SigmaB0Form := [.eq (.var m') (.var m), .eq (.var j') (.var j), .eq (.var c') (.var c)]
    have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h2
      · rfl
      · rcases List.mem_cons.mp h2 with rfl | h3
        · rfl
        · rcases List.mem_singleton.mp h3 with rfl; rfl
    have hBody' : V0ExtProof (A ++ [bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m j c])
        [bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m' j' c'] :=
      (v0ShapeEqCond A hA _ _ (by
        have h1 := bfvTapDestBodyAt_shape (C := A)
          (f₁ := NumTerm.var)
          (f₂ := updateEnv (updateEnv (updateEnv NumTerm.var m' (.var m)) j' (.var j)) c' (.var c))
          (mjTerm := .var mj) (rTerm := rTerm) (mj'Term := .var c)
          (m₁ := m) (j₁ := j) (c₁ := c) (m₂ := m') (j₂ := j') (c₂ := c')
          spec hmB0 hjB0 hcB0
          (by dsimp only [mj'V] at hm'; omega)
          (by dsimp only [mj'V] at hm'; omega)
          (by dsimp only [mj'V] at hm'; omega)
          (fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega)])
          (fun ρ L => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega)]; rfl)
          (fun ρ L => (evalSub_congr_maxVar _ NumTerm.var ρ L rTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V] at hm'; omega)]).symm)
          (fun ρ L => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by omega)]; rfl)
          (by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same])
          (by rw [updateEnv_ne _ _ (by omega), updateEnv_same])
          (by rw [updateEnv_same])
        have h2 : SameArithShapeEnv A
            (updateEnv (updateEnv (updateEnv NumTerm.var m' (.var m)) j' (.var j)) c' (.var c))
            NumTerm.var
            (bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m' j' c')
            (bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m' j' c') :=
          sameArithShapeEnv_self A _ _ _ fun y _ ρ L hsat => by
            have eqM : ρ m' = ρ m := of_decide_eq_true (hsat (.eq (.var m') (.var m)) (.head _))
            have eqJ : ρ j' = ρ j := of_decide_eq_true (hsat (.eq (.var j') (.var j)) (.tail _ (.head _)))
            have eqC : ρ c' = ρ c := of_decide_eq_true (hsat (.eq (.var c') (.var c)) (.tail _ (.tail _ (.head _))))
            rcases Decidable.em (y = c') with rfl | hyc
            · simp [updateEnv, eqC]
            · rcases Decidable.em (y = j') with rfl | hyj
              · simp [updateEnv, hyc, eqJ]
              · rcases Decidable.em (y = m') with rfl | hym
                · simp [updateEnv, hyc, hyj, eqM]
                · simp [updateEnv, hyc, hyj, hym]
        exact sameArithShapeEnv_trans h1 h2)).1
    refine v0CutW (bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m' j' c') hBody' (by v0m) ?_
    have hDest : V0ExtProof
        [.eq (.var m') (.var m), .lt (.var m) (bfvTwoA spec),
         .eq (.var j') (.var j), .lt (.var j) spec.wTerm,
         .eq (.var c') (.var c), .lt (.var c) spec.lenTerm,
         bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m' j' c']
        [bfvTapDestForm spec (.var mj) rTerm (.var c)] :=
      v0_bfvTapDest_intro_vars spec (.var mj) rTerm (.var c) m' j' c'
        (by dsimp only [NumTerm.maxVar, mj'V] at hm' ⊢; omega)
        (by dsimp only [NumTerm.maxVar, mj'V] at hm' ⊢; omega)
        (by dsimp only [NumTerm.maxVar, mj'V] at hm' ⊢; omega)
        (v0Arith2 (.eq (.var m') (.var m)) (.lt (.var m) (bfvTwoA spec))
          (.lt (.var m') (bfvTwoA spec)) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0Arith2 (.eq (.var j') (.var j)) (.lt (.var j) spec.wTerm)
          (.lt (.var j') spec.wTerm) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0Arith2 (.eq (.var c') (.var c)) (.lt (.var c) spec.lenTerm)
          (.lt (.var c') spec.lenTerm) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0W (.ax (bfvTapDestBodyAt spec (.var mj) rTerm (.var c) m' j' c')) (by v0m) (by v0m))
    refine v0CutW (bfvTapDestForm spec (.var mj) rTerm (.var c)) hDest (by v0m) ?_
    exact v0BExWit mj'V spec.lenTerm (.var c)
      (bfvTapDestForm spec (.var mj) rTerm (.var mj'V))
      (bfvTapDestForm spec (.var mj) rTerm (.var c))
      (sameArithShapeEnv_bfvTapDest spec
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
        (fun _ _ _ => by
          show (updateEnv NumTerm.var mj'V (.var c) mj).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega)]; rfl)
        (fun ρ L _ => evalSub_upd_fresh mj'V (t := rTerm) (by dsimp only [mj'V]; omega) (.var c) ρ L)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var mj'V (.var c) mj'V).evalLen _ _ = _
          rw [updateEnv_same]; rfl))
      (v0W (.ax (.lt (.var c) spec.lenTerm)) (by v0m) (by v0m))
      (v0W (.ax (bfvTapDestForm spec (.var mj) rTerm (.var c))) (by v0m) (by v0m))
  refine v0Cut1 (.lt .zero spec.lenTerm)
    (v0Arith1 (.lt (.var mj) spec.lenTerm) (.lt .zero spec.lenTerm) rfl rfl fun _ _ h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) ?_
  let m0 := max (NumTerm.var mj).maxVar (max (bfvTwoA spec).maxVar spec.wTerm.maxVar) + 1
  let j0 := m0 + 1
  refine v0CutW (.bEx m0 (bfvTwoA spec)
      (.bEx j0 spec.wTerm (.eq (.var mj) (.add (.mul (.var m0) spec.wTerm) (.var j0)))))
    (v0_pair_decode (.var mj) (bfvTwoA spec) spec.wTerm) (by v0m) ?_
  refine v0BExElimBnd m0 (bfvTwoA spec) _ (max (mj'V + 5) j0 + 1)
    (fun m => .bEx j0 spec.wTerm (.eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j0))))
    (fun m _ => ⟨fun ρ L _ => evalSub_upd_fresh m0 (t := spec.wTerm)
        (by dsimp only [m0, bfvTwoA, NumTerm.maxVar]; omega) (.var m) ρ L,
      fun sj ρ L _ => by
        have hW := evalSub_congr_maxVar
          (updateEnv (updateEnv NumTerm.var m0 (.var m)) j0 sj)
          (updateEnv NumTerm.var j0 sj) ρ L spec.wTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [j0, m0, bfvTwoA, NumTerm.maxVar]; omega),
                updateEnv_ne _ _ (by dsimp only [m0, bfvTwoA, NumTerm.maxVar]; omega),
                updateEnv_ne _ _ (by dsimp only [j0, m0, bfvTwoA, NumTerm.maxVar]; omega)]
        show (updateEnv (updateEnv NumTerm.var m0 (.var m)) j0 sj mj).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var m0 (.var m)) j0 sj m0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var m0 (.var m)) j0 sj) ρ L spec.wTerm +
              (updateEnv (updateEnv NumTerm.var m0 (.var m)) j0 sj j0).evalLen ρ L ↔
          (updateEnv NumTerm.var j0 sj mj).evalLen ρ L =
            (updateEnv NumTerm.var j0 sj m).evalLen ρ L *
              evalSub (updateEnv NumTerm.var j0 sj) ρ L spec.wTerm +
              (updateEnv NumTerm.var j0 sj j0).evalLen ρ L
        rw [hW, updateEnv_ne _ _ (by dsimp only [j0, m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [j0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [j0, m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun m hm => v0SwapL _ _ ?_
  refine v0BExElimBnd j0 spec.wTerm _ (m + 1)
    (fun j => .eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j)))
    (fun j _ ρ L _ => by
      have hW := evalSub_upd_fresh j0 (t := spec.wTerm)
        (by dsimp only [j0, m0, bfvTwoA, NumTerm.maxVar]; omega) (.var j) ρ L
      show (updateEnv NumTerm.var j0 (.var j) mj).evalLen ρ L =
          (updateEnv NumTerm.var j0 (.var j) m).evalLen ρ L *
            evalSub (updateEnv NumTerm.var j0 (.var j)) ρ L spec.wTerm +
            (updateEnv NumTerm.var j0 (.var j) j0).evalLen ρ L ↔ _
      rw [hW, updateEnv_ne _ _ (by dsimp only [j0, m0, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun j hj => ?_
  have hmB : mj'V + 4 < m := by omega
  have hjM : m < j := by omega
  have witFallback : ∀ {Γ : List SigmaB0Form},
      (.lt .zero spec.lenTerm ∈ Γ) →
      (.lt (.var m) (bfvTwoA spec) ∈ Γ) →
      (.lt (.var j) spec.wTerm ∈ Γ) →
      (.eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j)) ∈ Γ) →
      V0ExtProof Γ [.or (.eq (.var m) .zero)
        (.or (.le spec.aTerm (.var m)) (.le (numConst 7) rTerm))] →
      V0ExtProof Γ [goalF] := fun h0 hml hjl heq hDisj => by
    refine v0LetTerm .zero j fun c hc => ?_
    refine v0Cut1 (.lt (.var c) spec.lenTerm)
      (v0Arith2 (.eq (.var c) .zero) (.lt .zero spec.lenTerm) (.lt (.var c) spec.lenTerm)
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (List.mem_cons_of_mem _ h0)) ?_
    exact witC m j c hmB hjM hc
      (v0W (.ax (.lt (.var m) (bfvTwoA spec))) (fun _ h => by
        rcases List.mem_singleton.mp h with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hml)) (by v0m))
      (v0W (.ax (.lt (.var j) spec.wTerm)) (fun _ h => by
        rcases List.mem_singleton.mp h with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hjl)) (by v0m))
      (v0W (.ax (.lt (.var c) spec.lenTerm)) (by v0m) (by v0m))
      (.andR _ _
        (v0W (.ax (.eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j)))) (fun _ h => by
          rcases List.mem_singleton.mp h with rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ heq)) (by v0m))
        (.andR _ _
          (v0WL (v0ArithTrue (.eq (.var c) (.var c)) rfl fun _ _ => by
            simp [satArithAtom]) (fun _ h => nomatch h))
          (.orR₁ _ _ (.andR _ _
            (v0WL hDisj (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            (v0W (.ax (.eq (.var c) .zero)) (by v0m) (by v0m))))))
  -- Case 1: `m = 0` vs `0 < m`
  refine v0ArithOr (.eq (.var m) .zero) (.lt .zero (.var m)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.eq_zero_or_pos (ρ m)).imp decide_eq_true decide_eq_true)
    (witFallback (by v0m) (by v0m) (by v0m) (by v0m)
      (.orR₁ _ _ (v0W (.ax (.eq (.var m) .zero)) (by v0m) (by v0m)))) ?_
  -- Case 2: `a ≤ m` vs `m < a`
  refine v0ArithOr (.le spec.aTerm (.var m)) (.lt (.var m) spec.aTerm) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom]
      exact (Nat.lt_or_ge (ρ m) (spec.aTerm.evalLen ρ L)).symm.imp decide_eq_true decide_eq_true)
    (witFallback (by v0m) (by v0m) (by v0m) (by v0m)
      (.orR₂ _ _ (.orR₁ _ _ (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))))) ?_
  -- Case 3: `7 ≤ rTerm` vs `rTerm < 7`
  refine v0ArithOr (.le (numConst 7) rTerm) (.lt rTerm (numConst 7)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, evalLen_numConst]
      exact (Nat.lt_or_ge (rTerm.evalLen ρ L) 7).symm.imp decide_eq_true decide_eq_true)
    (witFallback (by v0m) (by v0m) (by v0m) (by v0m)
      (.orR₂ _ _ (.orR₂ _ _ (v0W (.ax (.le (numConst 7) rTerm)) (by v0m) (by v0m))))) ?_
  -- Internal node `0 < m < a` and `rTerm < 7`: 7-way tap dispatch
  refine v0_lt7_cases rTerm fun r => ?_
  let φ := bfvSubMJ spec m j (spec.sel r)
  let d'F := max (max φ.maxVar spec.dVar) (max (bfvBMax spec) j) + 1
  refine v0CutW (leastOrNoneForm spec.dVar d'F (bfvTwoW spec) φ)
    (v0_least_or_none spec.dVar d'F (bfvTwoW spec) φ (by dsimp only [d'F]; omega)
      (by dsimp only [d'F]; omega)) (by v0m) ?_
  dsimp only [leastOrNoneForm]
  refine .orL _ _ ?_ ?_
  · -- No tap match: witness `c = 0`
    refine v0LetTerm .zero (max j d'F + 1) fun c hc => ?_
    refine v0Cut1 (.lt (.var c) spec.lenTerm)
      (v0Arith2 (.eq (.var c) .zero) (.lt .zero spec.lenTerm) (.lt (.var c) spec.lenTerm)
        rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    have hInner : V0ExtProof [.bAll spec.dVar (bfvTwoW spec) (.neg φ), .eq (.var c) .zero]
        [bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)] :=
      v0Cut1 (bfvTapInnerMJ spec r m j (.var c))
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.bAll spec.dVar (bfvTwoW spec) (.neg φ))) (by v0m) (by v0m))
          (v0W (.ax (.eq (.var c) .zero)) (by v0m) (by v0m))))
        (v0WL (v0_tapBind_intro spec r m j c
          (by dsimp only [mj'V] at hmB; omega)
          (by dsimp only [mj'V] at hmB; omega)
          (by dsimp only [mj'V] at hmB; omega)) (by v0m))
    refine v0CutW (bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)) hInner (by v0m) ?_
    exact witC m j c hmB hjM (by omega)
      (v0W (.ax (.lt (.var m) (bfvTwoA spec))) (by v0m) (by v0m))
      (v0W (.ax (.lt (.var j) spec.wTerm)) (by v0m) (by v0m))
      (v0W (.ax (.lt (.var c) spec.lenTerm)) (by v0m) (by v0m))
      (.andR _ _
        (v0W (.ax (.eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j)))) (by v0m) (by v0m))
        (.andR _ _
          (v0WL (v0ArithTrue (.eq (.var c) (.var c)) rfl fun _ _ => by
            simp [satArithAtom]) (fun _ h => nomatch h))
          (.orR₂ _ _ (.andR _ _
            (.andR _ _
              (v0W (.ax (.lt .zero (.var m))) (by v0m) (by v0m))
              (v0W (.ax (.lt (.var m) spec.aTerm)) (by v0m) (by v0m)))
            (v0_tapOr7_intro _ r (.andR _ _
              (v0W (.ax (.eq rTerm (numConst r.val))) (by v0m) (by v0m))
              (v0W (.ax (bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)))
                (by v0m) (by v0m))))))))
  · -- Least match `d < 2 * W`: witness `c = (2 * m) * W + d`
    refine v0BExElimBnd spec.dVar (bfvTwoW spec) _ (max j d'F + 1)
      (fun d => .and (φ.substNum spec.dVar (.var d))
        (.bAll d'F (.var d) (.neg (φ.substNum spec.dVar (.var d'F)))))
      (fun d hd => ⟨sameArithShapeEnv_substVar (A := []) spec.dVar d φ NumTerm.var,
        ⟨fun _ _ _ => by simp [evalSub, updateEnv],
         fun sd' => substVar_overwrite_shape (by dsimp only [d'F]; omega) (.var d) sd' φ⟩⟩)
      fun d hd => ?_
    refine v0SwapL _ _ (v0AndL _ _ ?_)
    let cExpr := NumTerm.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d)
    refine v0LetTerm cExpr (d + 1) fun c hc => ?_
    refine v0Cut1 (.lt (.var c) spec.lenTerm)
      (v0Arith3 (.lt (.var m) spec.aTerm) (.lt (.var d) (bfvTwoW spec)) (.eq (.var c) cExpr)
        (.lt (.var c) spec.lenTerm) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
          dsimp only [satArithAtomP, cExpr, bfvTwoW, BFVSpec.lenTerm, bfvTwoA, NumTerm.evalLen] at h1 h2 h3 ⊢
          have hmle : (ρ m + ρ m) + 2 ≤ spec.aTerm.evalLen ρ L + spec.aTerm.evalLen ρ L := by omega
          have hmul := Nat.mul_le_mul_right (spec.wTerm.evalLen ρ L) hmle
          rw [Nat.add_mul] at hmul
          have h2w : 2 * spec.wTerm.evalLen ρ L = spec.wTerm.evalLen ρ L + spec.wTerm.evalLen ρ L := by omega
          omega) ?_
    have hInner : V0ExtProof [.lt (.var d) (bfvTwoW spec), φ.substNum spec.dVar (.var d),
        .bAll d'F (.var d) (.neg (φ.substNum spec.dVar (.var d'F))), .eq (.var c) cExpr]
        [bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)] := by
      refine v0Cut1 (bfvTapInnerMJ spec r m j (.var c)) ?_
        (v0WL (v0_tapBind_intro spec r m j c
          (by dsimp only [mj'V] at hmB; omega)
          (by dsimp only [mj'V] at hmB; omega)
          (by dsimp only [mj'V] at hmB; omega)) (by v0m))
      refine .orR₂ _ _ ?_
      exact v0BExWit spec.dVar (bfvTwoW spec) (.var d)
        (.and (.and φ (.bAll (bfvDTap spec r) (.var spec.dVar)
            (.neg (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))))))
          (.eq (.var c) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var spec.dVar))))
        (.and (.and (φ.substNum spec.dVar (.var d))
            (.bAll d'F (.var d) (.neg (φ.substNum spec.dVar (.var d'F)))))
          (.eq (.var c) cExpr))
        ⟨⟨sameArithShapeEnv_substVar (A := []) spec.dVar d φ NumTerm.var,
          ⟨fun _ _ _ => by simp [evalSub, updateEnv],
           fun sd' => by
            show SameArithShapeEnv [] _ _ _ _
            exact tapLeast_d'F_shape spec r m j d d'F
              (by dsimp only [mj'V] at hmB; omega)
              (by dsimp only [mj'V] at hmB; omega)
              (by dsimp only [d'F, mj'V] at hmB ⊢; omega) sd'⟩⟩,
         fun ρ L _ => by
          have hW := evalSub_upd_fresh spec.dVar (t := spec.wTerm)
            (Nat.lt_min.mp (Nat.lt_min.mp spec.wTerm_fresh).2).2 (.var d) ρ L
          show (updateEnv NumTerm.var spec.dVar (.var d) c).evalLen ρ L =
              ((updateEnv NumTerm.var spec.dVar (.var d) m).evalLen ρ L +
                (updateEnv NumTerm.var spec.dVar (.var d) m).evalLen ρ L) *
                evalSub (updateEnv NumTerm.var spec.dVar (.var d)) ρ L spec.wTerm +
                (updateEnv NumTerm.var spec.dVar (.var d) spec.dVar).evalLen ρ L ↔ _
          rw [hW, updateEnv_ne _ _ (by dsimp only [mj'V] at hmB; omega),
              updateEnv_ne _ _ (by dsimp only [mj'V] at hmB; omega), updateEnv_same]; rfl⟩
        (v0W (.ax (.lt (.var d) (bfvTwoW spec))) (by v0m) (by v0m))
        (.andR _ _
          (.andR _ _
            (v0W (.ax (φ.substNum spec.dVar (.var d))) (by v0m) (by v0m))
            (v0W (.ax (.bAll d'F (.var d) (.neg (φ.substNum spec.dVar (.var d'F))))) (by v0m) (by v0m)))
          (v0W (.ax (.eq (.var c) cExpr)) (by v0m) (by v0m)))
    refine v0CutW (bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)) hInner (by v0m) ?_
    exact witC m j c hmB hjM (by omega)
      (v0W (.ax (.lt (.var m) (bfvTwoA spec))) (by v0m) (by v0m))
      (v0W (.ax (.lt (.var j) spec.wTerm)) (by v0m) (by v0m))
      (v0W (.ax (.lt (.var c) spec.lenTerm)) (by v0m) (by v0m))
      (.andR _ _
        (v0W (.ax (.eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j))))
          (by v0m) (by v0m))
        (.andR _ _
          (v0WL (v0ArithTrue (.eq (.var c) (.var c)) rfl fun _ _ => by
            simp [satArithAtom]) (fun _ h => nomatch h))
          (.orR₂ _ _ (.andR _ _
            (.andR _ _
              (v0W (.ax (.lt .zero (.var m))) (by v0m) (by v0m))
              (v0W (.ax (.lt (.var m) spec.aTerm)) (by v0m) (by v0m)))
            (v0_tapOr7_intro _ r (.andR _ _
              (v0W (.ax (.eq rTerm (numConst r.val))) (by v0m) (by v0m))
              (v0W (.ax (bfvBindMJ spec (.var m) (.var j) (bfvTapInnerR spec r c)))
                (by v0m) (by v0m))))))))

private def v0_bfvTapInnerMJ_rewrite (spec : BFVSpec) (r : Fin 7) (m₁ j₁ c₁ m₂ j₂ c₂ : Nat)
    (hm1 : bfvBMax spec < m₁) (hj1 : bfvBMax spec < j₁) (hc1 : bfvBMax spec < c₁)
    (hm2 : bfvBMax spec < m₂) (hj2 : bfvBMax spec < j₂) (hc2 : bfvBMax spec < c₂) :
    V0ExtProof [.eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂), .eq (.var c₁) (.var c₂),
      bfvTapInnerMJ spec r m₁ j₁ (.var c₁)]
      [bfvTapInnerMJ spec r m₂ j₂ (.var c₂)] := by
  refine v0CutW (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁))
    (v0_tapBind_intro spec r m₁ j₁ c₁ hm1 hj1 hc1) (by v0m) ?_
  let A : List SigmaB0Form :=
    [.eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂), .eq (.var c₁) (.var c₂)]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · rcases List.mem_singleton.mp h3 with rfl; rfl
  have hRew : V0ExtProof
      (A ++ [bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁)])
      [bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_bfvBindMJ (C := A) (s₁ := NumTerm.var) (s₂ := NumTerm.var)
        (m₁ := m₁) (j₁ := j₁) (m₂ := m₂) (j₂ := j₂) spec hm1 hj1 hm2 hj2
        (fun _ _ hsat => of_decide_eq_true (hsat (.eq (.var m₁) (.var m₂)) (.head _)))
        (fun _ _ hsat => of_decide_eq_true (hsat (.eq (.var j₁) (.var j₂)) (.tail _ (.head _))))
        fun sm' sj' => sameArithShapeEnv_bfvTapInnerR
          (e₁ := updateEnv (updateEnv NumTerm.var spec.mVar sm') spec.jVar sj')
          (e₂ := updateEnv (updateEnv NumTerm.var spec.mVar sm') spec.jVar sj')
          (c₁ := c₁) (c₂ := c₂) spec r hc1 hc2
          (fun _ _ _ _ _ => rfl)
          fun ρ L hsat => by
            rw [updateEnv_ne _ _ (by have := bfvBMax_props spec; omega),
                updateEnv_ne _ _ (by have := bfvBMax_props spec; omega),
                updateEnv_ne _ _ (by have := bfvBMax_props spec; omega),
                updateEnv_ne _ _ (by have := bfvBMax_props spec; omega)]
            exact of_decide_eq_true
              (hsat (.eq (.var c₁) (.var c₂)) (.tail _ (.tail _ (.head _)))))).1
  refine v0CutW (bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)) hRew (by v0m) ?_
  exact v0WL (v0_tapBind_elim spec r m₂ j₂ c₂ hm2 hj2 hc2) (by v0m)

private theorem tapMin_use_shape (spec : BFVSpec) (r : Fin 7) (m j a : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) (_ha : bfvBMax spec < a) :
    let d' := bfvDTap spec r
    SameArithShapeEnv []
      (updateEnv NumTerm.var d' (.var a)) NumTerm.var
      (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d')))
      ((bfvSubMJ spec m j (spec.sel r)).substNum spec.dVar (.var a)) := by
  have hp := bfvBMax_props spec
  have hselLt := bfvSel_maxVar_lt_dTap spec r
  have hd'le := bfvDTap_le_bMax spec r
  let d' := bfvDTap spec r
  let φ := bfvSubMJ spec m j (spec.sel r)
  let eL := updateEnv NumTerm.var d' (.var a)
  have hL1 := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
    (by omega : m ≠ spec.jVar) ((spec.sel r).substNum spec.dVar (.var d')) eL
    (by dsimp only [eL]; rw [updateEnv_ne _ _ (by omega)])
    (by dsimp only [eL]; rw [updateEnv_ne _ _ (by omega)])
  let eL2 := updateEnv (updateEnv eL spec.mVar (.var m)) spec.jVar (.var j)
  have hL2 := sameArithShapeEnv_substVar (A := []) spec.dVar d' (spec.sel r) eL2
  have heL2_d' : eL2 d' = .var a := by
    dsimp only [eL2, eL]
    rw [updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega),
        updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega), updateEnv_same]
  rw [heL2_d'] at hL2
  have hR1 := sameArithShapeEnv_substVar (A := []) spec.dVar a φ NumTerm.var
  have hR2 := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
    (by omega : m ≠ spec.jVar) (spec.sel r) (updateEnv NumTerm.var spec.dVar (.var a))
    (updateEnv_ne _ _ (by omega)) (updateEnv_ne _ _ (by omega))
  have hmid : SameArithShapeEnv []
      (updateEnv eL2 spec.dVar (.var a))
      (updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar (.var a)) spec.mVar (.var m))
        spec.jVar (.var j))
      (spec.sel r) (spec.sel r) :=
    sameArithShapeEnv_self [] (spec.sel r) _ _ fun y hy _ _ _ => by
      rcases Decidable.em (y = spec.dVar) with rfl | hyd
      · dsimp only [eL2, eL]
        rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm spec.vars_distinct.2.2),
            updateEnv_ne _ _ (Ne.symm spec.vars_distinct.2.1), updateEnv_same]
      · rcases Decidable.em (y = spec.jVar) with rfl | hyj
        · dsimp only [eL2]; rw [updateEnv_ne _ _ hyd, updateEnv_same, updateEnv_same]
        · rcases Decidable.em (y = spec.mVar) with rfl | hym
          · dsimp only [eL2]
            rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_same,
                updateEnv_ne _ _ hyj, updateEnv_same]
          · dsimp only [eL2, eL]
            rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                updateEnv_ne _ _ (by dsimp only [d']; omega),
                updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym, updateEnv_ne _ _ hyd]
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hL1)
    (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hL2)
      (sameArithShapeEnv_trans hmid (sameArithShapeEnv_trans hR2 hR1)))

private def v0_bfvTapInnerMJ_fun (spec : BFVSpec) (r : Fin 7) (m j c₁ c₂ : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j)
    (hc1 : bfvBMax spec < c₁) (hc2 : bfvBMax spec < c₂) :
    V0ExtProof [bfvTapInnerMJ spec r m j (.var c₁), bfvTapInnerMJ spec r m j (.var c₂)]
      [.eq (.var c₁) (.var c₂)] := by
  have hp := bfvBMax_props spec
  let d' := bfvDTap spec r
  let φ := bfvSubMJ spec m j (spec.sel r)
  let ψ := bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d'))
  let bnd := max (max φ.maxVar ψ.maxVar) (max (max m j) (max c₁ c₂)) + 2
  have elimMatch : ∀ {Γ Δ : List SigmaB0Form} (c : Nat) (hcB : bfvBMax spec < c) (b : Nat),
      bnd ≤ b →
      (∀ d : Nat, b < d →
        V0ExtProof (.lt (.var d) (bfvTwoW spec) :: φ.substNum spec.dVar (.var d) ::
          .bAll d' (.var d) (.neg ψ) ::
          .eq (.var c) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d)) :: Γ) Δ) →
      V0ExtProof
        (.bEx spec.dVar (bfvTwoW spec)
          (.and (.and φ (.bAll d' (.var spec.dVar) (.neg ψ)))
            (.eq (.var c) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var spec.dVar)))) :: Γ)
        Δ := fun c hcB b hb hBody =>
    v0BExElimBnd spec.dVar (bfvTwoW spec) _ b
      (fun d => .and (.and (φ.substNum spec.dVar (.var d)) (.bAll d' (.var d) (.neg ψ)))
        (.eq (.var c) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d))))
      (fun d hd => ⟨⟨sameArithShapeEnv_substVar (A := []) spec.dVar d φ NumTerm.var,
        ⟨fun _ _ _ => by simp [evalSub, updateEnv],
         fun sd' => by
          show SameArithShapeEnv [] _ _ ψ ψ
          let eL := updateEnv (updateEnv NumTerm.var spec.dVar (.var d)) d' sd'
          let eR := updateEnv NumTerm.var d' sd'
          have h1 := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
            (by omega : m ≠ spec.jVar) ((spec.sel r).substNum spec.dVar (.var d')) eL
            (by dsimp only [eL]; rw [updateEnv_ne _ _ (by dsimp only [d']; have := bfvDTap_le_bMax spec r; omega),
                  updateEnv_ne _ _ (by omega)])
            (by dsimp only [eL]; rw [updateEnv_ne _ _ (by dsimp only [d']; have := bfvDTap_le_bMax spec r; omega),
                  updateEnv_ne _ _ (by omega)])
          have h2 := sameArithShapeEnv_substNum2_env (A := []) (v₁ := m) (v₂ := j) spec.vars_distinct.1
            (by omega : m ≠ spec.jVar) ((spec.sel r).substNum spec.dVar (.var d')) eR
            (by dsimp only [eR]; rw [updateEnv_ne _ _ (by dsimp only [d']; have := bfvDTap_le_bMax spec r; omega)])
            (by dsimp only [eR]; rw [updateEnv_ne _ _ (by dsimp only [d']; have := bfvDTap_le_bMax spec r; omega)])
          let eL2 := updateEnv (updateEnv eL spec.mVar (.var m)) spec.jVar (.var j)
          let eR2 := updateEnv (updateEnv eR spec.mVar (.var m)) spec.jVar (.var j)
          have h3 := sameArithShapeEnv_substVar (A := []) spec.dVar d' (spec.sel r) eL2
          have h4 := sameArithShapeEnv_substVar (A := []) spec.dVar d' (spec.sel r) eR2
          have hd'L : eL2 d' = sd' := by
            dsimp only [eL2, eL]
            rw [updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega),
                updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega), updateEnv_same]
          have hd'R : eR2 d' = sd' := by
            dsimp only [eR2, eR]
            rw [updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega),
                updateEnv_ne _ _ (by dsimp only [d', bfvDTap]; omega), updateEnv_same]
          rw [hd'L] at h3; rw [hd'R] at h4
          have hmid : SameArithShapeEnv [] (updateEnv eL2 spec.dVar sd') (updateEnv eR2 spec.dVar sd')
              (spec.sel r) (spec.sel r) :=
            sameArithShapeEnv_self [] (spec.sel r) _ _ fun y hy _ _ _ => by
              have hlt := bfvSel_maxVar_lt_dTap spec r
              rcases Decidable.em (y = spec.dVar) with rfl | hyd
              · simp [updateEnv]
              · rcases Decidable.em (y = spec.jVar) with rfl | hyj
                · dsimp only [eL2, eR2]; rw [updateEnv_ne _ _ hyd, updateEnv_same,
                    updateEnv_ne _ _ hyd, updateEnv_same]
                · rcases Decidable.em (y = spec.mVar) with rfl | hym
                  · dsimp only [eL2, eR2]; rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_same,
                      updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_same]
                  · dsimp only [eL2, eR2, eL, eR]
                    rw [updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                        updateEnv_ne _ _ (by dsimp only [d']; omega), updateEnv_ne _ _ hyd,
                        updateEnv_ne _ _ hyd, updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                        updateEnv_ne _ _ (by dsimp only [d']; omega)]
          exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
            (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h3)
              (sameArithShapeEnv_trans hmid (sameArithShapeEnv_trans h4 h2)))⟩⟩,
       fun ρ L _ => by
        have hW := evalSub_upd_fresh spec.dVar (t := spec.wTerm)
          (Nat.lt_min.mp (Nat.lt_min.mp spec.wTerm_fresh).2).2 (.var d) ρ L
        show (updateEnv NumTerm.var spec.dVar (.var d) c).evalLen ρ L =
            ((updateEnv NumTerm.var spec.dVar (.var d) m).evalLen ρ L +
              (updateEnv NumTerm.var spec.dVar (.var d) m).evalLen ρ L) *
              evalSub (updateEnv NumTerm.var spec.dVar (.var d)) ρ L spec.wTerm +
              (updateEnv NumTerm.var spec.dVar (.var d) spec.dVar).evalLen ρ L ↔ _
        rw [hW, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩)
      fun d hd => v0SwapL _ _ (v0AndL _ _ (v0AndL _ _ (v0WL (hBody d hd) (by v0m))))
  dsimp only [bfvTapInnerMJ]
  refine .orL _ _ (v0AndL _ _ ?_) ?_
  · -- Branch 1 (`none` on `c₁`): split on `c₂`
    refine v0WL (Γ := [bfvTapInnerMJ spec r m j (.var c₂),
        .bAll spec.dVar (bfvTwoW spec) (.neg φ), .eq (.var c₁) .zero]) ?_ (by v0m)
    dsimp only [bfvTapInnerMJ]
    refine .orL _ _ (v0AndL _ _ ?_) ?_
    · exact v0Arith2 (.eq (.var c₁) .zero) (.eq (.var c₂) .zero) (.eq (.var c₁) (.var c₂))
        rfl rfl rfl fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
    · refine elimMatch c₂ hc2 bnd (Nat.le_refl _) fun d₂ _ => ?_
      refine v0WL (Γ := [.bAll spec.dVar (bfvTwoW spec) (.neg φ),
          .lt (.var d₂) (bfvTwoW spec), φ.substNum spec.dVar (.var d₂)]) ?_ (by v0m)
      exact v0BAllUse spec.dVar (bfvTwoW spec) (.var d₂) (.neg φ)
        (.neg (φ.substNum spec.dVar (.var d₂)))
        (sameArithShapeEnv_substVar (A := []) spec.dVar d₂ φ NumTerm.var)
        (v0W (.ax (.lt (.var d₂) (bfvTwoW spec))) (by v0m) (by v0m))
        (.negL _ (v0W (.ax (φ.substNum spec.dVar (.var d₂))) (by v0m) (by v0m)))
  · -- Branch 2 (`match` on `c₁`): eliminate `d₁`, then split on `c₂`
    refine elimMatch c₁ hc1 bnd (Nat.le_refl _) fun d₁ hd₁ => ?_
    refine v0WL (Γ := [bfvTapInnerMJ spec r m j (.var c₂),
        .lt (.var d₁) (bfvTwoW spec), φ.substNum spec.dVar (.var d₁),
        .bAll d' (.var d₁) (.neg ψ),
        .eq (.var c₁) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d₁))]) ?_ (by v0m)
    dsimp only [bfvTapInnerMJ]
    refine .orL _ _ (v0AndL _ _ ?_) ?_
    · refine v0WL (Γ := [.bAll spec.dVar (bfvTwoW spec) (.neg φ),
          .lt (.var d₁) (bfvTwoW spec), φ.substNum spec.dVar (.var d₁)]) ?_ (by v0m)
      exact v0BAllUse spec.dVar (bfvTwoW spec) (.var d₁) (.neg φ)
        (.neg (φ.substNum spec.dVar (.var d₁)))
        (sameArithShapeEnv_substVar (A := []) spec.dVar d₁ φ NumTerm.var)
        (v0W (.ax (.lt (.var d₁) (bfvTwoW spec))) (by v0m) (by v0m))
        (.negL _ (v0W (.ax (φ.substNum spec.dVar (.var d₁))) (by v0m) (by v0m)))
    · refine elimMatch c₂ hc2 (d₁ + 1) (by omega) fun d₂ hd₂ => ?_
      have refuteLt : ∀ a b : Nat, bfvBMax spec < a →
          V0ExtProof [.bAll d' (.var b) (.neg ψ), .lt (.var a) (.var b),
            φ.substNum spec.dVar (.var a)] [] := fun a b haB =>
        v0BAllUse d' (.var b) (.var a) (.neg ψ) (.neg (φ.substNum spec.dVar (.var a)))
          (by show SameArithShapeEnv [] _ _ ψ _; exact tapMin_use_shape spec r m j a hm hj haB)
          (v0W (.ax (.lt (.var a) (.var b))) (by v0m) (by v0m))
          (.negL _ (v0W (.ax (φ.substNum spec.dVar (.var a))) (by v0m) (by v0m)))
      have hd1B : bfvBMax spec < d₁ := by dsimp only [bnd] at hd₁; omega
      have hd2B : bfvBMax spec < d₂ := by omega
      refine v0ArithOr (.lt (.var d₁) (.var d₂)) (.le (.var d₂) (.var d₁)) rfl rfl
        (fun ρ L => by
          simp only [satArithAtom, NumTerm.evalLen]
          exact (Nat.lt_or_ge (ρ d₁) (ρ d₂)).imp decide_eq_true decide_eq_true)
        (v0WR (v0WL (refuteLt d₁ d₂ hd1B) (by v0m)) (fun _ h => nomatch h)) ?_
      refine v0ArithOr (.lt (.var d₂) (.var d₁)) (.le (.var d₁) (.var d₂)) rfl rfl
        (fun ρ L => by
          simp only [satArithAtom, NumTerm.evalLen]
          exact (Nat.lt_or_ge (ρ d₂) (ρ d₁)).imp decide_eq_true decide_eq_true)
        (v0WR (v0WL (refuteLt d₂ d₁ hd2B) (by v0m)) (fun _ h => nomatch h)) ?_
      exact v0Arith4 (.le (.var d₂) (.var d₁)) (.le (.var d₁) (.var d₂))
        (.eq (.var c₁) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d₁)))
        (.eq (.var c₂) (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d₂)))
        (.eq (.var c₁) (.var c₂)) rfl rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 h4 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
          have hdEq : _ = _ := Nat.le_antisymm h2 h1
          rw [h3, h4, hdEq])
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)

/-- Functionality (uniqueness) of `bfvTapDestForm` in `V⁰`. -/
def v0_bfvTapDest_fun (spec : BFVSpec) (mjTerm rTerm : NumTerm) (v₁ v₂ : Nat) :
    V0ExtProof [bfvTapDestForm spec mjTerm rTerm (.var v₁),
      bfvTapDestForm spec mjTerm rTerm (.var v₂)]
      [.eq (.var v₁) (.var v₂)] := by
  refine v0_bfvTapDest_elim spec mjTerm rTerm (.var v₁) (max v₁ v₂ + 1)
    fun m₁ j₁ c₁ hm₁ hj₁ hc₁ => ?_
  dsimp only [bfvTapDestBodyAt]
  refine v0WL (Γ := [bfvTapDestForm spec mjTerm rTerm (.var v₂),
      .lt (.var m₁) (bfvTwoA spec), .lt (.var j₁) spec.wTerm, .lt (.var c₁) spec.lenTerm,
      .and (.eq mjTerm (.add (.mul (.var m₁) spec.wTerm) (.var j₁)))
        (.and (.eq (.var v₁) (.var c₁)) _)]) ?_ (by v0m)
  refine v0_bfvTapDest_elim spec mjTerm rTerm (.var v₂) (c₁ + 1)
    fun m₂ j₂ c₂ hm₂ hj₂ hc₂ => ?_
  dsimp only [bfvTapDestBodyAt]
  refine v0WL (Γ := [.and (.eq mjTerm (.add (.mul (.var m₁) spec.wTerm) (.var j₁))) _,
      .and (.eq mjTerm (.add (.mul (.var m₂) spec.wTerm) (.var j₂))) _,
      .lt (.var j₁) spec.wTerm, .lt (.var j₂) spec.wTerm]) ?_ (by v0m)
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  let fb1 := SigmaB0Form.and
    (.or (.eq (.var m₁) .zero) (.or (.le spec.aTerm (.var m₁)) (.le (numConst 7) rTerm)))
    (.eq (.var c₁) .zero)
  let in1 := SigmaB0Form.and (.and (.lt .zero (.var m₁)) (.lt (.var m₁) spec.aTerm))
    (tapOr7 fun r => .and (.eq rTerm (numConst r.val))
      (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁)))
  let fb2 := SigmaB0Form.and
    (.or (.eq (.var m₂) .zero) (.or (.le spec.aTerm (.var m₂)) (.le (numConst 7) rTerm)))
    (.eq (.var c₂) .zero)
  let in2 := SigmaB0Form.and (.and (.lt .zero (.var m₂)) (.lt (.var m₂) spec.aTerm))
    (tapOr7 fun r => .and (.eq rTerm (numConst r.val))
      (bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)))
  refine v0WL (Γ := [.and (.eq mjTerm (.add (.mul (.var m₂) spec.wTerm) (.var j₂)))
        (.and (.eq (.var v₂) (.var c₂)) (.or fb2 in2)),
      .eq mjTerm (.add (.mul (.var m₁) spec.wTerm) (.var j₁)),
      .eq (.var v₁) (.var c₁), .or fb1 in1,
      .lt (.var j₁) spec.wTerm, .lt (.var j₂) spec.wTerm]) ?_ (by v0m)
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  refine v0Cut1 (.eq (.add (.mul (.var m₁) spec.wTerm) (.var j₁))
      (.add (.mul (.var m₂) spec.wTerm) (.var j₂)))
    (v0Arith2 (.eq mjTerm (.add (.mul (.var m₁) spec.wTerm) (.var j₁)))
      (.eq mjTerm (.add (.mul (.var m₂) spec.wTerm) (.var j₂)))
      (.eq (.add (.mul (.var m₁) spec.wTerm) (.var j₁))
        (.add (.mul (.var m₂) spec.wTerm) (.var j₂))) rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0CutW (.and (.eq (.var m₁) (.var m₂)) (.eq (.var j₁) (.var j₂)))
    (v0_divMod_unique (.var m₁) (.var j₁) (.var m₂) (.var j₂) spec.wTerm) (by v0m) ?_
  refine v0AndL _ _ ?_
  -- Contradiction helper between fallback on `a` and internal on `b` when `a = b` and `rTerm = r`
  have contraFB : ∀ {Γ : List SigmaB0Form} (ma mb : Nat) (r : Fin 7),
      (.eq (.var ma) (.var mb) ∈ Γ) →
      (.lt .zero (.var mb) ∈ Γ) → (.lt (.var mb) spec.aTerm ∈ Γ) →
      (.eq rTerm (numConst r.val) ∈ Γ) →
      V0ExtProof (.or (.eq (.var ma) .zero)
        (.or (.le spec.aTerm (.var ma)) (.le (numConst 7) rTerm)) :: Γ) [.eq (.var v₁) (.var v₂)] :=
    fun ma mb r heq h0 hlt hrEq =>
      .orL _ _
        (v0ArithBot3 (.eq (.var ma) .zero) (.eq (.var ma) (.var mb)) (.lt .zero (.var mb))
          rfl rfl rfl (fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
          (.head _) (.tail _ heq) (.tail _ h0))
        (.orL _ _
          (v0ArithBot3 (.le spec.aTerm (.var ma)) (.eq (.var ma) (.var mb))
            (.lt (.var mb) spec.aTerm) rfl rfl rfl (fun _ _ h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
            (.head _) (.tail _ heq) (.tail _ hlt))
          (v0ArithBot2 (.le (numConst 7) rTerm) (.eq rTerm (numConst r.val))
            rfl rfl (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP] at h1 h2
              rw [evalLen_numConst] at h1; rw [evalLen_numConst] at h2
              have := r.isLt; omega)
            (.head _) (.tail _ hrEq)))
  -- Unpack both `.or` branches (at positions 3 and 5 in `Γ`, bring to front via `v0WL`)
  let fb1 := SigmaB0Form.and
    (.or (.eq (.var m₁) .zero) (.or (.le spec.aTerm (.var m₁)) (.le (numConst 7) rTerm)))
    (.eq (.var c₁) .zero)
  let in1 := SigmaB0Form.and (.and (.lt .zero (.var m₁)) (.lt (.var m₁) spec.aTerm))
    (tapOr7 fun r => .and (.eq rTerm (numConst r.val))
      (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁)))
  let fb2 := SigmaB0Form.and
    (.or (.eq (.var m₂) .zero) (.or (.le spec.aTerm (.var m₂)) (.le (numConst 7) rTerm)))
    (.eq (.var c₂) .zero)
  let in2 := SigmaB0Form.and (.and (.lt .zero (.var m₂)) (.lt (.var m₂) spec.aTerm))
    (tapOr7 fun r => .and (.eq rTerm (numConst r.val))
      (bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)))
  refine v0WL (Γ := [.or fb1 in1, .or fb2 in2,
      .eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂),
      .eq (.var v₁) (.var c₁), .eq (.var v₂) (.var c₂)]) ?_ (by v0m)
  dsimp only [fb1, in1, fb2, in2]
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_))
  · -- `fb1`: split `.or fb2 in2`
    refine v0WL (Γ := [.or fb2 in2,
        .or (.eq (.var m₁) .zero) (.or (.le spec.aTerm (.var m₁)) (.le (numConst 7) rTerm)),
        .eq (.var c₁) .zero, .eq (.var m₁) (.var m₂),
        .eq (.var v₁) (.var c₁), .eq (.var v₂) (.var c₂)]) ?_ (by v0m)
    dsimp only [fb2, in2]
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_))
    · exact v0Arith4 (.eq (.var v₁) (.var c₁)) (.eq (.var c₁) .zero)
        (.eq (.var v₂) (.var c₂)) (.eq (.var c₂) .zero) (.eq (.var v₁) (.var v₂))
        rfl rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 h4 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢; omega)
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
    · refine v0WL (Γ := [tapOr7 fun r => .and (.eq rTerm (numConst r.val))
            (bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)),
          .or (.eq (.var m₁) .zero) (.or (.le spec.aTerm (.var m₁)) (.le (numConst 7) rTerm)),
          .eq (.var m₁) (.var m₂), .lt .zero (.var m₂), .lt (.var m₂) spec.aTerm]) ?_ (by v0m)
      refine v0_tapOr7_elim _ fun r => v0AndL _ _ ?_
      exact v0WL (Γ := [.or (.eq (.var m₁) .zero)
            (.or (.le spec.aTerm (.var m₁)) (.le (numConst 7) rTerm)),
          .eq (.var m₁) (.var m₂), .lt .zero (.var m₂), .lt (.var m₂) spec.aTerm,
          .eq rTerm (numConst r.val)])
        (contraFB m₁ m₂ r (by v0m) (by v0m) (by v0m) (by v0m)) (by v0m)
  · -- `in1`: split `.or fb2 in2`
    refine v0WL (Γ := [.or fb2 in2,
        tapOr7 fun r => .and (.eq rTerm (numConst r.val))
          (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁)),
        .lt .zero (.var m₁), .lt (.var m₁) spec.aTerm,
        .eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂),
        .eq (.var v₁) (.var c₁), .eq (.var v₂) (.var c₂)]) ?_ (by v0m)
    dsimp only [fb2, in2]
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_))
    · refine v0Cut1 (.eq (.var m₂) (.var m₁))
        (v0Arith1 (.eq (.var m₁) (.var m₂)) (.eq (.var m₂) (.var m₁)) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
      refine v0WL (Γ := [tapOr7 fun r => .and (.eq rTerm (numConst r.val))
            (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁)),
          .or (.eq (.var m₂) .zero) (.or (.le spec.aTerm (.var m₂)) (.le (numConst 7) rTerm)),
          .eq (.var m₂) (.var m₁), .lt .zero (.var m₁), .lt (.var m₁) spec.aTerm]) ?_ (by v0m)
      refine v0_tapOr7_elim _ fun r => v0AndL _ _ ?_
      exact v0WL (Γ := [.or (.eq (.var m₂) .zero)
            (.or (.le spec.aTerm (.var m₂)) (.le (numConst 7) rTerm)),
          .eq (.var m₂) (.var m₁), .lt .zero (.var m₁), .lt (.var m₁) spec.aTerm,
          .eq rTerm (numConst r.val)])
        (contraFB m₂ m₁ r (by v0m) (by v0m) (by v0m) (by v0m)) (by v0m)
    · refine v0WL (Γ := [tapOr7 fun r => .and (.eq rTerm (numConst r.val))
            (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r c₁)),
          tapOr7 fun r => .and (.eq rTerm (numConst r.val))
            (bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)),
          .eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂),
          .eq (.var v₁) (.var c₁), .eq (.var v₂) (.var c₂)]) ?_ (by v0m)
      refine v0_tapOr7_elim _ fun r₁ => v0AndL _ _ ?_
      refine v0WL (Γ := [tapOr7 fun r => .and (.eq rTerm (numConst r.val))
            (bfvBindMJ spec (.var m₂) (.var j₂) (bfvTapInnerR spec r c₂)),
          .eq rTerm (numConst r₁.val),
          bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r₁ c₁),
          .eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂),
          .eq (.var v₁) (.var c₁), .eq (.var v₂) (.var c₂)]) ?_ (by v0m)
      refine v0_tapOr7_elim _ fun r₂ => v0AndL _ _ ?_
      by_cases hrEq : r₁ = r₂
      · subst hrEq
        have hm1B : bfvBMax spec < m₁ := by omega
        have hj1B : bfvBMax spec < j₁ := by omega
        have hc1B : bfvBMax spec < c₁ := by omega
        have hm2B : bfvBMax spec < m₂ := by omega
        have hj2B : bfvBMax spec < j₂ := by omega
        have hc2B : bfvBMax spec < c₂ := by omega
        refine v0CutW (bfvTapInnerMJ spec r₁ m₁ j₁ (.var c₁))
          (v0_tapBind_elim spec r₁ m₁ j₁ c₁ hm1B hj1B hc1B) (by v0m) ?_
        refine v0CutW (bfvTapInnerMJ spec r₁ m₂ j₂ (.var c₂))
          (v0_tapBind_elim spec r₁ m₂ j₂ c₂ hm2B hj2B hc2B) (by v0m) ?_
        refine v0Cut1 (.eq (.var m₂) (.var m₁))
          (v0Arith1 (.eq (.var m₁) (.var m₂)) (.eq (.var m₂) (.var m₁)) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
        refine v0Cut1 (.eq (.var j₂) (.var j₁))
          (v0Arith1 (.eq (.var j₁) (.var j₂)) (.eq (.var j₂) (.var j₁)) rfl rfl fun _ _ h => by
            dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
        refine v0Cut1 (.eq (.var c₂) (.var c₂))
          (v0WL (v0ArithTrue (.eq (.var c₂) (.var c₂)) rfl fun _ _ => by
            simp [satArithAtom]) (fun _ h => nomatch h)) ?_
        refine v0CutW (bfvTapInnerMJ spec r₁ m₁ j₁ (.var c₂))
          (v0_bfvTapInnerMJ_rewrite spec r₁ m₂ j₂ c₂ m₁ j₁ c₂ hm2B hj2B hc2B hm1B hj1B hc2B)
          (by v0m) ?_
        refine v0CutW (.eq (.var c₁) (.var c₂))
          (v0_bfvTapInnerMJ_fun spec r₁ m₁ j₁ c₁ c₂ hm1B hj1B hc1B hc2B) (by v0m) ?_
        exact v0Arith3 (.eq (.var v₁) (.var c₁)) (.eq (.var v₂) (.var c₂)) (.eq (.var c₁) (.var c₂))
          (.eq (.var v₁) (.var v₂)) rfl rfl rfl rfl
          fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP] at h1 h2 h3 ⊢; omega
      · exact v0ArithBot2 (.eq rTerm (numConst r₁.val)) (.eq rTerm (numConst r₂.val))
          rfl rfl (fun _ _ h1 h2 => by
            dsimp only [satArithAtomP] at h1 h2
            rw [evalLen_numConst] at h1; rw [evalLen_numConst] at h2
            exact hrEq (Fin.ext (h1.symm.trans h2))) (by v0m) (by v0m)

/-- Internal-node characterization of `bfvTapDestForm`: for `1 ≤ m < a`, `j < W`, and tap `r : Fin 7`,
`bfvTapDestForm spec (m * W + j) r mj'` implies `bfvTapInnerMJ spec r m j (.var mj')`. -/
def v0_bfvTapDest_internal_cases (spec : BFVSpec) (r : Fin 7) (m j mj' : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) (hmj' : bfvBMax spec < mj') :
    V0ExtProof [.lt .zero (.var m), .lt (.var m) spec.aTerm, .lt (.var j) spec.wTerm,
      bfvTapDestForm spec (bfvCellIdx spec m j) (numConst r.val) (.var mj')]
      [bfvTapInnerMJ spec r m j (.var mj')] := by
  refine v0WL (Γ := [bfvTapDestForm spec (bfvCellIdx spec m j) (numConst r.val) (.var mj'),
      .lt .zero (.var m), .lt (.var m) spec.aTerm, .lt (.var j) spec.wTerm]) ?_ (by v0m)
  refine v0_bfvTapDest_elim spec (bfvCellIdx spec m j) (numConst r.val) (.var mj')
    (max (max m j) mj' + 1) fun m₁ j₁ c₁ hm₁ hj₁ hc₁ => ?_
  dsimp only [bfvTapDestBodyAt]
  refine v0WL (Γ := [.and (.eq (bfvCellIdx spec m j) (.add (.mul (.var m₁) spec.wTerm) (.var j₁))) _,
      .lt (.var j) spec.wTerm, .lt (.var j₁) spec.wTerm,
      .lt .zero (.var m), .lt (.var m) spec.aTerm]) ?_ (by v0m)
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  refine v0CutW (.and (.eq (.var m) (.var m₁)) (.eq (.var j) (.var j₁)))
    (v0_divMod_unique (.var m) (.var j) (.var m₁) (.var j₁) spec.wTerm) (by v0m) ?_
  refine v0AndL _ _ ?_
  let fb1 := SigmaB0Form.and
    (.or (.eq (.var m₁) .zero) (.or (.le spec.aTerm (.var m₁)) (.le (numConst 7) (numConst r.val))))
    (.eq (.var c₁) .zero)
  let in1 := SigmaB0Form.and (.and (.lt .zero (.var m₁)) (.lt (.var m₁) spec.aTerm))
    (tapOr7 fun r' => .and (.eq (numConst r.val) (numConst r'.val))
      (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r' c₁)))
  refine v0WL (Γ := [.or fb1 in1,
      .eq (.var m) (.var m₁), .eq (.var j) (.var j₁), .eq (.var mj') (.var c₁),
      .lt .zero (.var m), .lt (.var m) spec.aTerm]) ?_ (by v0m)
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_))
  · -- Fallback contradicts `0 < m < a` and `r.val < 7`
    exact .orL _ _
      (v0ArithBot3 (.eq (.var m₁) .zero) (.eq (.var m) (.var m₁)) (.lt .zero (.var m))
        rfl rfl rfl (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
        (by v0m) (by v0m) (by v0m))
      (.orL _ _
        (v0ArithBot3 (.le spec.aTerm (.var m₁)) (.eq (.var m) (.var m₁))
          (.lt (.var m) spec.aTerm) rfl rfl rfl (fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
          (by v0m) (by v0m) (by v0m))
        (v0WR (v0WL (v0ArithFalse (.le (numConst 7) (numConst r.val)) rfl fun _ _ => by
          simp only [satArithAtom, evalLen_numConst]
          have := r.isLt; exact decide_eq_false (by omega)) (by v0m))
          (fun _ h => nomatch h)))
  · refine v0WL (Γ := [tapOr7 fun r' => .and (.eq (numConst r.val) (numConst r'.val))
          (bfvBindMJ spec (.var m₁) (.var j₁) (bfvTapInnerR spec r' c₁)),
        .eq (.var m) (.var m₁), .eq (.var j) (.var j₁), .eq (.var mj') (.var c₁)]) ?_ (by v0m)
    refine v0_tapOr7_elim _ fun r' => v0AndL _ _ ?_
    by_cases hrEq : r = r'
    · subst hrEq
      have hm1B : bfvBMax spec < m₁ := by omega
      have hj1B : bfvBMax spec < j₁ := by omega
      have hc1B : bfvBMax spec < c₁ := by omega
      refine v0CutW (bfvTapInnerMJ spec r m₁ j₁ (.var c₁))
        (v0_tapBind_elim spec r m₁ j₁ c₁ hm1B hj1B hc1B) (by v0m) ?_
      refine v0Cut1 (.eq (.var m₁) (.var m))
        (v0Arith1 (.eq (.var m) (.var m₁)) (.eq (.var m₁) (.var m)) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
      refine v0Cut1 (.eq (.var j₁) (.var j))
        (v0Arith1 (.eq (.var j) (.var j₁)) (.eq (.var j₁) (.var j)) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
      refine v0Cut1 (.eq (.var c₁) (.var mj'))
        (v0Arith1 (.eq (.var mj') (.var c₁)) (.eq (.var c₁) (.var mj')) rfl rfl fun _ _ h => by
          dsimp only [satArithAtomP] at h ⊢; exact h.symm) ?_
      exact v0WL (v0_bfvTapInnerMJ_rewrite spec r m₁ j₁ c₁ m j mj' hm1B hj1B hc1B hm hj hmj')
        (by v0m)
    · exact v0WR (v0WL (v0ArithFalse (.eq (numConst r.val) (numConst r'.val)) rfl fun _ _ => by
        simp only [satArithAtom, evalLen_numConst]
        exact decide_eq_false (fun h => hrEq (Fin.ext h))) (by v0m))
        (fun _ h => nomatch h)

end PNP.VLVNLSecondOrder
