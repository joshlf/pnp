/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLTreeWalkCore

/-!
# `VNC¹ ⊆ VL` Phase 2b: Multi-Job Iterative `BFV` Tree-Walk `DFS` Executor
This module completes the multi-job iterative tree-walk evaluation engine (`vl_bfv_dfs`) inside
Cook–Nguyen's `VL` (`VLProof = CookNguyenProof .vl`) atop `PNP.VNC1ToVLTreeWalkCore`:
1. **Upward Child-Return Decomposition & Step (`dfsCube`, `dfsUpDecompForm`, `dfsUpAt`):**
   Unpacks child scale `s = 8 * s₀`, child index `c < 8` (`p = c * s₀ + p₀`), and value stack
   `vs = oldMask * s₀^3 + anc`, advancing to sibling `c + 1` when `c < 6` and popping via
   `dfsPopGateAt` when `6 ≤ c` (with total self-loop fallbacks on root/invalid states).
2. **Multi-Job `DFS` Specification & `VL` Executor (`dfsJobSpec`, `vl_bfv_dfs`):**
   Proves unconditional `V⁰` totality and functionality of `dfsJobSpec`, executes all
   `M = 2 * a * W` root-node evaluations simultaneously over horizon `S_dfs = 72 * a^3`, and
   proves root halting persistence (`v0_dfs_halted_persist`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
private theorem v0MemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h
private theorem v0MemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  List.forall_mem_cons.mpr ⟨ha, hl⟩
private theorem v0MemSing {a : SigmaB0Form} {Γ : List SigmaB0Form} (h : a ∈ Γ) :
    ∀ φ ∈ [a], φ ∈ Γ :=
  fun _ hx => List.mem_singleton.mp hx ▸ h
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
  v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6))
local macro "v0in" : tactic => `(tactic| repeat first | exact .head _ | assumption | refine .tail _ ?_)
private theorem evalLen_numConst (k : Nat) (ρ L : Nat → Nat) :
    (numConst k).evalLen ρ L = k := by
  induction k with
  | zero => rfl
  | succ _ _ => simp
private theorem maxVar_numConst (k : Nat) : (numConst k).maxVar = 0 := by
  induction k with
  | zero => rfl
  | succ _ _ => simp
private theorem le_max2L {a b c : Nat} (h : a ≤ b) : a ≤ max b c := Nat.le_trans h (Nat.le_max_left _ _)
private theorem le_max2R {a b c : Nat} (h : a ≤ c) : a ≤ max b c := Nat.le_trans h (Nat.le_max_right _ _)
private theorem mL0 {a b : Nat} : a ≤ max a b := Nat.le_max_left _ _
private theorem mR0 {a b : Nat} : b ≤ max a b := Nat.le_max_right _ _
private theorem mR1L {a b c : Nat} : b ≤ max a (max b c) := le_max2R mL0
private theorem mR2L {a b c d : Nat} : c ≤ max a (max b (max c d)) := le_max2R mR1L
private theorem mR3L {a b c d e : Nat} : d ≤ max a (max b (max c (max d e))) := le_max2R mR2L
private theorem mR4L {a b c d e f : Nat} : e ≤ max a (max b (max c (max d (max e f)))) := le_max2R mR3L
private theorem mR5L {a b c d e f g : Nat} : f ≤ max a (max b (max c (max d (max e (max f g))))) := le_max2R mR4L
private theorem mR6L {a b c d e f g h : Nat} :
    g ≤ max a (max b (max c (max d (max e (max f (max g h)))))) := le_max2R mR5L
private theorem mR7L {a b c d e f g h i : Nat} :
    h ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) := le_max2R mR6L
private theorem mR7R {a b c d e f g h i : Nat} :
    i ≤ max a (max b (max c (max d (max e (max f (max g (max h i))))))) :=
  le_max2R (le_max2R (le_max2R (le_max2R (le_max2R (le_max2R (le_max2R mR0))))))
private theorem mh {α} {x : α} {l : List α} : x ∈ x :: l := .head _
private theorem mt1 {α} {x a : α} {l : List α} (h : x ∈ l) : x ∈ a :: l := .tail _ h
private theorem mt2 {α} {x a b : α} {l : List α} (h : x ∈ l) : x ∈ a :: b :: l := mt1 (mt1 h)
private theorem mt4 {α} {x a b c d : α} {l : List α} (h : x ∈ l) : x ∈ a :: b :: c :: d :: l := mt2 (mt2 h)
private theorem mt8 {α} {x a b c d e f g i : α} {l : List α} (h : x ∈ l) :
    x ∈ a :: b :: c :: d :: e :: f :: g :: i :: l := mt4 (mt4 h)
private theorem m1 {α} {a x : α} {l : List α} : x ∈ a :: x :: l := mt1 mh
private theorem m2 {α} {a b x : α} {l : List α} : x ∈ a :: b :: x :: l := mt2 mh
private theorem m3 {α} {a b c x : α} {l : List α} : x ∈ a :: b :: c :: x :: l := mt2 m1
private theorem m4 {α} {a b c d x : α} {l : List α} : x ∈ a :: b :: c :: d :: x :: l := mt4 mh
private theorem m5 {α} {a b c d e x : α} {l : List α} : x ∈ a :: b :: c :: d :: e :: x :: l := mt4 m1
private theorem m6 {α} {a b c d e f x : α} {l : List α} : x ∈ a :: b :: c :: d :: e :: f :: x :: l := mt4 m2
private theorem m7 {α} {a b c d e f g x : α} {l : List α} :
    x ∈ a :: b :: c :: d :: e :: f :: g :: x :: l := mt4 m3
private theorem m8 {α} {a b c d e f g i x : α} {l : List α} :
    x ∈ a :: b :: c :: d :: e :: f :: g :: i :: x :: l := mt8 mh
private theorem mc2 {a b : SigmaB0Form} {xs ys : List SigmaB0Form} (ha : a ∈ ys) (hb : b ∈ ys)
    (hr : ∀ x ∈ xs, x ∈ ys) : ∀ x ∈ a :: b :: xs, x ∈ ys := v0MemCons ha (v0MemCons hb hr)
private theorem mc3 {a b c : SigmaB0Form} {xs ys : List SigmaB0Form} (ha : a ∈ ys) (hb : b ∈ ys)
    (hc : c ∈ ys) (hr : ∀ x ∈ xs, x ∈ ys) : ∀ x ∈ a :: b :: c :: xs, x ∈ ys := v0MemCons ha (mc2 hb hc hr)
private theorem mc4 {a b c d : SigmaB0Form} {xs ys : List SigmaB0Form} (ha : a ∈ ys) (hb : b ∈ ys)
    (hc : c ∈ ys) (hd : d ∈ ys) (hr : ∀ x ∈ xs, x ∈ ys) : ∀ x ∈ a :: b :: c :: d :: xs, x ∈ ys :=
  v0MemCons ha (mc3 hb hc hd hr)
private theorem cgEnv {C : List SigmaB0Form} {s₁ s₂ sc₁ sc₂ : Nat → NumTerm} {t₁ t₂ : NumTerm}
    {b₁ b₂ : Nat} (r1 : ∀ t, t.maxVar ≤ b₁ → ∀ ρ L, evalSub sc₁ ρ L t = evalSub s₁ ρ L t)
    (r2 : ∀ t, t.maxVar ≤ b₂ → ∀ ρ L, evalSub sc₂ ρ L t = evalSub s₂ ρ L t)
    (h1 : t₁.maxVar ≤ b₁) (h2 : t₂.maxVar ≤ b₂)
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) :
    ∀ ρ L, satArithList C ρ L → evalSub sc₁ ρ L t₁ = evalSub sc₂ ρ L t₂ := fun ρ L hC =>
  (r1 t₁ h1 ρ L).trans ((ht ρ L hC).trans (r2 t₂ h2 ρ L).symm)
private theorem cgSpec {C : List SigmaB0Form} {s₁ s₂ sc₁ sc₂ : Nat → NumTerm} {B b₁ b₂ : Nat}
    (hs1 : ∀ z ≤ b₁, sc₁ z = s₁ z) (hs2 : ∀ z ≤ b₂, sc₂ z = s₂ z) (hB1 : B ≤ b₁) (hB2 : B ≤ b₂)
    (hSpec : ∀ y ≤ B, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) :
    ∀ y ≤ B, ∀ ρ L, satArithList C ρ L → (sc₁ y).evalLen ρ L = (sc₂ y).evalLen ρ L := fun y hy ρ L hC =>
  (congrArg (fun u => u.evalLen ρ L) (hs1 y (Nat.le_trans hy hB1))).trans
    ((hSpec y hy ρ L hC).trans (congrArg (fun u => u.evalLen ρ L) (hs2 y (Nat.le_trans hy hB2))).symm)
private theorem iffLt {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) : (a₁ < b₁) ↔ (a₂ < b₂) := ha ▸ hb ▸ .rfl
private theorem iffLe {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) : (a₁ ≤ b₁) ↔ (a₂ ≤ b₂) := ha ▸ hb ▸ .rfl
private theorem iffEq {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂) : (a₁ = b₁) ↔ (a₂ = b₂) := ha ▸ hb ▸ .rfl
private theorem cNum (k : Nat) (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    evalSub s₁ ρ L (numConst k) = evalSub s₂ ρ L (numConst k) :=
  (evalLen_numConst k _ L).trans (evalLen_numConst k _ L).symm
private theorem subEq {C : List SigmaB0Form} {s : Nat → NumTerm} {t : NumTerm} :
    ∀ ρ L, satArithList C ρ L → evalSub s ρ L t = evalSub s ρ L t := fun _ _ _ => rfl
private theorem specEq {C : List SigmaB0Form} {s : Nat → NumTerm} {B : Nat} :
    ∀ y ≤ B, ∀ ρ L, satArithList C ρ L → (s y).evalLen ρ L = (s y).evalLen ρ L := fun _ _ _ _ _ => rfl
private theorem ne_of_lt_succ_le {a b : Nat} (h : a ≤ b) : a ≠ b + 1 :=
  Nat.ne_of_lt (Nat.lt_succ_of_le h)
private theorem evalSub_upd_ne {sub : Nat → NumTerm} {v : Nat} {sv t : NumTerm}
    (h : t.maxVar < v) (ρ L : Nat → Nat) :
    evalSub (updateEnv sub v sv) ρ L t = evalSub sub ρ L t :=
  evalSub_congr_maxVar _ sub ρ L t fun _ hz => by
    rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz h))]
private theorem upd2Eq {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {v₁ v₂ : Nat}
    {sv₁ sv₂ t₁ t₂ : NumTerm} (h1 : t₁.maxVar < v₁) (h2 : t₂.maxVar < v₂)
    (h : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) :
    ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ v₁ sv₁) ρ L t₁ = evalSub (updateEnv s₂ v₂ sv₂) ρ L t₂ := fun ρ L hC => by
  rw [evalSub_upd_ne h1, evalSub_upd_ne h2]; exact h ρ L hC
private theorem evalSub_upd2_ne {sub : Nat → NumTerm} {v₁ v₂ : Nat} {s₁ s₂ t : NumTerm}
    (h1 : t.maxVar < v₁) (h2 : t.maxVar < v₂) (ρ L : Nat → Nat) :
    evalSub (updateEnv (updateEnv sub v₁ s₁) v₂ s₂) ρ L t = evalSub sub ρ L t :=
  evalSub_congr_maxVar _ sub ρ L t fun _ hz => by
    rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz h2)),
        updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz h1))]
private theorem evalSub_congr_env {s₁ s₂ : Nat → NumTerm} {b : Nat}
    (h : ∀ z ≤ b, s₁ z = s₂ z) (t : NumTerm) (ht : t.maxVar ≤ b) (ρ L : Nat → Nat) :
    evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
  evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => congrArg (fun u => u.evalLen ρ L) (h z (Nat.le_trans hz ht))
private theorem sat_eq_refl (t : NumTerm) (ρ L : Nat → Nat) :
    satArithAtom ρ L (.eq t t) = true := by
  simp [satArithAtom]
private theorem sat_lt_or_ge (a b : NumTerm) (ρ L : Nat → Nat) :
    satArithAtom ρ L (.lt a b) = true ∨ satArithAtom ρ L (.le b a) = true := by
  simp only [satArithAtom]
  exact (Nat.lt_or_ge (a.evalLen ρ L) (b.evalLen ρ L)).imp decide_eq_true decide_eq_true
private theorem sat_le_or_gt (a b : NumTerm) (ρ L : Nat → Nat) :
    satArithAtom ρ L (.le a b) = true ∨ satArithAtom ρ L (.lt b a) = true := by
  simp only [satArithAtom]
  exact (Nat.lt_or_ge (b.evalLen ρ L) (a.evalLen ρ L)).symm.imp decide_eq_true decide_eq_true
private theorem sat_eq_zero_or_pos (a : NumTerm) (ρ L : Nat → Nat) :
    satArithAtom ρ L (.eq a .zero) = true ∨ satArithAtom ρ L (.lt .zero a) = true := by
  simp only [satArithAtom, NumTerm.evalLen]
  exact (Nat.eq_zero_or_pos (a.evalLen ρ L)).imp decide_eq_true decide_eq_true
private theorem sat_lt_not_le (a b : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt a b)) (h2 : satArithAtomP ρ L (.le b a)) : False :=
  Nat.not_le_of_lt h1 h2
private theorem sat_eq_zero_not_pos (a : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq a .zero)) (h2 : satArithAtomP ρ L (.lt .zero a)) : False := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega
private theorem sat_eq_symm (a b : NumTerm) (ρ L : Nat → Nat)
    (h : satArithAtomP ρ L (.eq a b)) : satArithAtomP ρ L (.eq b a) := h.symm
private theorem sat_eq_trans_r (a b c : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq a c)) (h2 : satArithAtomP ρ L (.eq b c)) :
    satArithAtomP ρ L (.eq a b) := h1.trans h2.symm
private theorem sat_eq_lt (a b c : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq a b)) (h2 : satArithAtomP ρ L (.lt b c)) :
    satArithAtomP ρ L (.lt a c) := by
  dsimp only [satArithAtomP] at h1 h2 ⊢
  rw [h1]
  exact h2
private theorem sat_lt_trans (a b c : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt a b)) (h2 : satArithAtomP ρ L (.lt b c)) :
    satArithAtomP ρ L (.lt a c) := Nat.lt_trans h1 h2
private def v0Ax {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : φ ∈ Γ) (h2 : φ ∈ Δ) :
    V0ExtProof Γ Δ :=
  v0W (.ax φ) (v0MemSing h1) (v0MemSing h2)
private def v0EqRefl {Γ : List SigmaB0Form} (t : NumTerm) : V0ExtProof Γ [.eq t t] :=
  v0WL (v0ArithTrue (.eq t t) rfl (sat_eq_refl t)) v0MemNil
private def v0OrLtLe {Γ Δ : List SigmaB0Form} (a b : NumTerm)
    (h1 : V0ExtProof (.lt a b :: Γ) Δ) (h2 : V0ExtProof (.le b a :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0ArithOr (.lt a b) (.le b a) rfl rfl (sat_lt_or_ge a b) h1 h2
private def v0OrLeLt {Γ Δ : List SigmaB0Form} (a b : NumTerm)
    (h1 : V0ExtProof (.le a b :: Γ) Δ) (h2 : V0ExtProof (.lt b a :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0ArithOr (.le a b) (.lt b a) rfl rfl (sat_le_or_gt a b) h1 h2
private def v0OrEqZeroPos {Γ Δ : List SigmaB0Form} (a : NumTerm)
    (h1 : V0ExtProof (.eq a .zero :: Γ) Δ) (h2 : V0ExtProof (.lt .zero a :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  v0ArithOr (.eq a .zero) (.lt .zero a) rfl rfl (sat_eq_zero_or_pos a) h1 h2
private def v0BotLtLe {Γ Δ : List SigmaB0Form} (a b : NumTerm) (h1 : .lt a b ∈ Γ) (h2 : .le b a ∈ Γ) :
    V0ExtProof Γ Δ :=
  v0ArithBot2 (.lt a b) (.le b a) rfl rfl (sat_lt_not_le a b) h1 h2
private def v0BotEqZeroPos {Γ Δ : List SigmaB0Form} (a : NumTerm)
    (h1 : .eq a .zero ∈ Γ) (h2 : .lt .zero a ∈ Γ) : V0ExtProof Γ Δ :=
  v0ArithBot2 (.eq a .zero) (.lt .zero a) rfl rfl (sat_eq_zero_not_pos a) h1 h2
private def v0EqTransR {Γ Δ : List SigmaB0Form} (a b c : NumTerm)
    (h1 : .eq a c ∈ Γ) (h2 : .eq b c ∈ Γ) (h3 : .eq a b ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith2 (.eq a c) (.eq b c) (.eq a b) rfl rfl rfl (sat_eq_trans_r a b c) h1 h2 h3
private def v0EqLt {Γ Δ : List SigmaB0Form} (a b c : NumTerm)
    (h1 : .eq a b ∈ Γ) (h2 : .lt b c ∈ Γ) (h3 : .lt a c ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith2 (.eq a b) (.lt b c) (.lt a c) rfl rfl rfl (sat_eq_lt a b c) h1 h2 h3
private def v0EqSymmCut {Γ Δ : List SigmaB0Form} (a b : NumTerm) (h : .eq a b ∈ Γ)
    (hk : V0ExtProof (.eq b a :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.eq b a) (v0Arith1 (.eq a b) (.eq b a) rfl rfl (sat_eq_symm a b) h mh) hk
private def v0EqLtCut {Γ Δ : List SigmaB0Form} (a b c : NumTerm)
    (h1 : .eq a b ∈ Γ) (h2 : .lt b c ∈ Γ) (hk : V0ExtProof (.lt a c :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.lt a c) (v0EqLt a b c h1 h2 mh) hk
private def v0LEM {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hPos : V0ExtProof (φ :: Γ) Δ) (hNeg : V0ExtProof (.neg φ :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  .cut (.neg φ) (.negR φ hPos) hNeg
private def v0Pull2 {a b c : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (h : V0ExtProof (c :: a :: b :: Γ) Δ) : V0ExtProof (a :: b :: c :: Γ) Δ :=
  v0WL h (mc3 m2 mh m1 fun _ hx => .tail _ (mt2 hx))

/-! ## Section 1: Upward Child-Return Decomposition (`dfsCube`, `dfsUpDecompForm`, `dfsUpAt`) -/

/-- Cube `t * (t * t)` of a numeric term. -/
def dfsCube (t : NumTerm) : NumTerm := .mul t (.mul t t)

/-- Upward child-return decomposition `dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT`:
asserts `sT = s0T * 8`, `p0T < s0T`, `pT = cT * s0T + p0T`, `ancT < s0T^3`, and there exists
`oldMask < 512` with `vsT = oldMask * s0T^3 + ancT` and `maskAddModeForm modeT cT oldMask nmT`. -/
def dfsUpDecompForm (sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) : SigmaB0Form :=
  let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
    (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
  .and (.eq sT (.mul s0T (numConst 8)))
    (.and (.lt p0T s0T)
      (.and (.eq pT (.add (.mul cT s0T) p0T))
        (.and (.lt ancT (dfsCube s0T))
          (.bEx omV (numConst 512)
            (.and (.eq vsT (.add (.mul (.var omV) (dfsCube s0T)) ancT))
                  (maskAddModeForm modeT cT (.var omV) nmT))))))

/-- `dfsUpDecompForm` preserves absence of string variable `Z`. -/
theorem dfsUpDecompForm_hasStrVar (sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) (Z : Nat)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false)
    (hvs : vsT.hasStrVar Z = false) (hm : modeT.hasStrVar Z = false)
    (hs0 : s0T.hasStrVar Z = false) (hc : cT.hasStrVar Z = false)
    (hp0 : p0T.hasStrVar Z = false) (hnm : nmT.hasStrVar Z = false)
    (hanc : ancT.hasStrVar Z = false) :
    (dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT).hasStrVar Z = false := by
  dsimp only [dfsUpDecompForm, dfsCube, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [maskAddModeForm_hasStrVar modeT cT _ nmT Z hm hc rfl hnm]
  simp [hs, hp, hvs, hs0, hc, hp0, hanc, numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `dfsUpDecompForm`. -/
theorem sameArithShapeEnv_dfsUpDecomp {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    {st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁ st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂ : NumTerm}
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L s0₁ = evalSub sub₂ ρ L s0₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ct₁ = evalSub sub₂ ρ L ct₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L p0₁ = evalSub sub₂ ρ L p0₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L nm₁ = evalSub sub₂ ρ L nm₂)
    (han : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L an₁ = evalSub sub₂ ρ L an₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpDecompForm st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁)
      (dfsUpDecompForm st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂) := by
  let o1 := max st₁.maxVar (max pt₁.maxVar (max vst₁.maxVar (max md₁.maxVar
    (max s0₁.maxVar (max ct₁.maxVar (max p0₁.maxVar (max nm₁.maxVar an₁.maxVar))))))) + 1
  let o2 := max st₂.maxVar (max pt₂.maxVar (max vst₂.maxVar (max md₂.maxVar
    (max s0₂.maxVar (max ct₂.maxVar (max p0₂.maxVar (max nm₂.maxVar an₂.maxVar))))))) + 1
  refine ⟨fun ρ L hC => iffEq (hs ρ L hC) (congrArg₂ (· * ·) (hs0 ρ L hC) (cNum 8 sub₁ sub₂ ρ L)),
    ⟨fun ρ L hC => iffLt (hp0 ρ L hC) (hs0 ρ L hC),
    ⟨fun ρ L hC => iffEq (hp ρ L hC) (congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (hc ρ L hC) (hs0 ρ L hC)) (hp0 ρ L hC)),
    ⟨fun ρ L hC => iffLt (han ρ L hC)
      (congrArg (fun x => x * (x * x)) (hs0 ρ L hC)),
    ⟨fun _ L _ => (evalLen_numConst 512 _ L).trans (evalLen_numConst 512 _ L).symm,
     fun som => ?_⟩⟩⟩⟩⟩
  let e1 := updateEnv sub₁ o1 som
  let e2 := updateEnv sub₂ o2 som
  have uOm : ∀ ρ L, satArithList C ρ L → (e1 o1).evalLen ρ L = (e2 o2).evalLen ρ L := fun _ _ _ => by
    dsimp only [e1, e2]; rw [updateEnv_same, updateEnv_same]
  refine ⟨fun ρ L hC => iffEq (upd2Eq (Nat.lt_succ_of_le mR2L) (Nat.lt_succ_of_le mR2L) hvs ρ L hC)
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) (uOm ρ L hC)
        (congrArg (fun x => x * (x * x))
          (upd2Eq (Nat.lt_succ_of_le mR4L) (Nat.lt_succ_of_le mR4L) hs0 ρ L hC)))
        (upd2Eq (Nat.lt_succ_of_le mR7R) (Nat.lt_succ_of_le mR7R) han ρ L hC)),
    sameArithShapeEnv_maskAddMode
      (upd2Eq (Nat.lt_succ_of_le mR3L) (Nat.lt_succ_of_le mR3L) hmd)
      (upd2Eq (Nat.lt_succ_of_le mR5L) (Nat.lt_succ_of_le mR5L) hc) uOm
      (upd2Eq (Nat.lt_succ_of_le mR7L) (Nat.lt_succ_of_le mR7L) hnm)⟩
private theorem dfsUpDecomp_bex_shape
    (sT pT vsT modeT s0T cT p0T nmT ancT tx : NumTerm) :
    let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
      (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var omV tx) NumTerm.var
      (.and (.eq vsT (.add (.mul (.var omV) (dfsCube s0T)) ancT))
            (maskAddModeForm modeT cT (.var omV) nmT))
      (.and (.eq vsT (.add (.mul tx (dfsCube s0T)) ancT))
            (maskAddModeForm modeT cT tx nmT)) := by
  intro omV
  have ho : vsT.maxVar < omV ∧ modeT.maxVar < omV ∧ s0T.maxVar < omV ∧
      cT.maxVar < omV ∧ nmT.maxVar < omV ∧ ancT.maxVar < omV := by
    dsimp only [omV]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨fun ρ L _ => by
      show evalSub (updateEnv NumTerm.var omV tx) ρ L vsT =
          (updateEnv NumTerm.var omV tx omV).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var omV tx) ρ L s0T *
              (evalSub (updateEnv NumTerm.var omV tx) ρ L s0T *
                evalSub (updateEnv NumTerm.var omV tx) ρ L s0T)) +
            evalSub (updateEnv NumTerm.var omV tx) ρ L ancT ↔
        evalSub NumTerm.var ρ L vsT =
          evalSub NumTerm.var ρ L tx *
            (evalSub NumTerm.var ρ L s0T *
              (evalSub NumTerm.var ρ L s0T * evalSub NumTerm.var ρ L s0T)) +
            evalSub NumTerm.var ρ L ancT
      rw [evalSub_upd_ne ho.1, evalSub_upd_ne ho.2.2.1, evalSub_upd_ne ho.2.2.2.2.2, updateEnv_same]
      rfl,
    sameArithShapeEnv_maskAddMode
      (fun ρ L _ => evalSub_upd_ne ho.2.1 ρ L)
      (fun ρ L _ => evalSub_upd_ne ho.2.2.2.1 ρ L)
      (fun _ _ _ => by show (updateEnv NumTerm.var omV tx omV).evalLen _ _ = _; rw [updateEnv_same]; rfl)
      (fun ρ L _ => evalSub_upd_ne ho.2.2.2.2.1 ρ L)⟩

/-- Introduces `dfsUpDecompForm` from an explicit witness `omT < 512`. -/
def v0_dfsUpDecomp_intro (sT pT vsT modeT s0T cT p0T nmT ancT omT : NumTerm) :
    V0ExtProof [.eq sT (.mul s0T (numConst 8)), .lt p0T s0T,
      .eq pT (.add (.mul cT s0T) p0T), .lt ancT (dfsCube s0T),
      .lt omT (numConst 512),
      .eq vsT (.add (.mul omT (dfsCube s0T)) ancT),
      maskAddModeForm modeT cT omT nmT]
      [dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT] := by
  let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
    (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
  dsimp only [dfsUpDecompForm]
  refine .andR _ _ (v0Ax (.eq sT (.mul s0T (numConst 8))) (by v0in) mh)
    (.andR _ _ (v0Ax (.lt p0T s0T) (by v0in) mh)
      (.andR _ _ (v0Ax (.eq pT (.add (.mul cT s0T) p0T)) (by v0in) mh)
        (.andR _ _ (v0Ax (.lt ancT (dfsCube s0T)) (by v0in) mh) ?_)))
  exact v0BExWit omV (numConst 512) omT
    (.and (.eq vsT (.add (.mul (.var omV) (dfsCube s0T)) ancT))
          (maskAddModeForm modeT cT (.var omV) nmT))
    (.and (.eq vsT (.add (.mul omT (dfsCube s0T)) ancT))
          (maskAddModeForm modeT cT omT nmT))
    (dfsUpDecomp_bex_shape sT pT vsT modeT s0T cT p0T nmT ancT omT)
    (v0Ax (.lt omT (numConst 512)) (by v0in) mh)
    (.andR _ _
      (v0Ax (.eq vsT (.add (.mul omT (dfsCube s0T)) ancT)) (by v0in) mh)
      (v0Ax (maskAddModeForm modeT cT omT nmT) (by v0in) mh))

/-- Eliminates `dfsUpDecompForm` into fresh `om > bound` (`om < 512`) and all component equations. -/
def v0_dfsUpDecomp_elim {Γ Δ : List SigmaB0Form}
    (sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) (bound : Nat)
    (h : ∀ om : Nat, bound < om →
      V0ExtProof (.eq sT (.mul s0T (numConst 8)) :: .lt p0T s0T ::
        .eq pT (.add (.mul cT s0T) p0T) :: .lt ancT (dfsCube s0T) ::
        .lt (.var om) (numConst 512) ::
        .eq vsT (.add (.mul (.var om) (dfsCube s0T)) ancT) ::
        maskAddModeForm modeT cT (.var om) nmT :: Γ) Δ) :
    V0ExtProof (dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT :: Γ) Δ := by
  let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
    (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
  dsimp only [dfsUpDecompForm]
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_)))))))
  refine v0BExElimBnd omV (numConst 512) _ (max bound omV + 1)
    (fun om => .and (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) ancT))
      (maskAddModeForm modeT cT (.var om) nmT))
    (fun om _ => dfsUpDecomp_bex_shape sT pT vsT modeT s0T cT p0T nmT ancT (.var om))
    fun om hom => v0SwapL _ _ (v0AndL _ _ ?_)
  exact v0WL (h om (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hom)))
    (by v0m)
private theorem pair_decode_l1_shape (pT b1 b2 : NumTerm) (v1 v2 : Nat)
    (hv1 : pT.maxVar < v1 ∧ b1.maxVar < v1 ∧ b2.maxVar < v1) (hv2 : v1 < v2)
    (x1 : Nat) (hx1 : v2 < x1) :
    SameArithShapeEnv [] (updateEnv NumTerm.var v1 (.var x1)) NumTerm.var
      (.bEx v2 b2 (.eq pT (.add (.mul (.var v1) b2) (.var v2))))
      (.bEx v2 b2 (.eq pT (.add (.mul (.var x1) b2) (.var v2)))) := by
  refine ⟨fun ρ L _ => evalSub_upd_fresh v1 hv1.2.2 (.var x1) ρ L, fun s => ?_⟩
  intro ρ L _
  have hv2p : pT.maxVar < v2 := Nat.lt_trans hv1.1 hv2
  have hv2b : b2.maxVar < v2 := Nat.lt_trans hv1.2.2 hv2
  show evalSub (updateEnv (updateEnv NumTerm.var v1 (.var x1)) v2 s) ρ L pT =
      (updateEnv (updateEnv NumTerm.var v1 (.var x1)) v2 s v1).evalLen ρ L *
        evalSub (updateEnv (updateEnv NumTerm.var v1 (.var x1)) v2 s) ρ L b2 +
        (updateEnv (updateEnv NumTerm.var v1 (.var x1)) v2 s v2).evalLen ρ L ↔
    evalSub (updateEnv NumTerm.var v2 s) ρ L pT =
      (updateEnv NumTerm.var v2 s x1).evalLen ρ L *
        evalSub (updateEnv NumTerm.var v2 s) ρ L b2 +
        (updateEnv NumTerm.var v2 s v2).evalLen ρ L
  rw [evalSub_upd2_ne hv1.1 hv2p, evalSub_upd2_ne hv1.2.2 hv2b,
      evalSub_upd_ne hv2p, evalSub_upd_ne hv2b,
      updateEnv_ne _ _ (Nat.ne_of_lt hv2), updateEnv_ne _ _ (Nat.ne_of_gt hx1)]
  have hs1 : updateEnv (updateEnv NumTerm.var v1 (.var x1)) v2 s v1 = .var x1 := by
    rw [updateEnv_ne _ _ (Nat.ne_of_lt hv2), updateEnv_same]
  have hs2 : updateEnv (updateEnv NumTerm.var v1 (.var x1)) v2 s v2 = s := updateEnv_same _ _ _
  have hs3 : updateEnv NumTerm.var v2 s v2 = s := updateEnv_same _ _ _
  rw [hs2, hs3, updateEnv_same]
private theorem pair_decode_l2_shape (pT b2 : NumTerm) (v2 x1 x2 : Nat)
    (hp : pT.maxVar < v2) (hb2 : b2.maxVar < v2) (hx1 : v2 < x1) :
    SameArithShapeEnv [] (updateEnv NumTerm.var v2 (.var x2)) NumTerm.var
      (.eq pT (.add (.mul (.var x1) b2) (.var v2)))
      (.eq pT (.add (.mul (.var x1) b2) (.var x2))) := by
  intro ρ L _
  show evalSub (updateEnv NumTerm.var v2 (.var x2)) ρ L pT =
      (updateEnv NumTerm.var v2 (.var x2) x1).evalLen ρ L *
        evalSub (updateEnv NumTerm.var v2 (.var x2)) ρ L b2 +
        (updateEnv NumTerm.var v2 (.var x2) v2).evalLen ρ L ↔
    evalSub NumTerm.var ρ L pT =
      (NumTerm.var x1).evalLen ρ L * evalSub NumTerm.var ρ L b2 + (NumTerm.var x2).evalLen ρ L
  rw [evalSub_upd_ne hp, evalSub_upd_ne hb2, updateEnv_ne _ _ (Nat.ne_of_gt hx1), updateEnv_same]
private def v0PairDecodeElim {Γ Δ : List SigmaB0Form} (pT b1 b2 : NumTerm) (bound : Nat)
    (hlt : .lt pT (.mul b1 b2) ∈ Γ)
    (h : ∀ x1 x2 : Nat, bound < x1 → x1 < x2 →
      V0ExtProof (.lt (.var x1) b1 :: .lt (.var x2) b2 ::
        .eq pT (.add (.mul (.var x1) b2) (.var x2)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let v1 := max pT.maxVar (max b1.maxVar b2.maxVar) + 1
  let v2 := v1 + 1
  refine v0CutW (.bEx v1 b1 (.bEx v2 b2 (.eq pT (.add (.mul (.var v1) b2) (.var v2)))))
    (v0_pair_decode pT b1 b2) (v0MemSing hlt) ?_
  refine v0BExElimBnd v1 b1 _ (max bound v2 + 1)
    (fun x1 => .bEx v2 b2 (.eq pT (.add (.mul (.var x1) b2) (.var v2))))
    (fun x1 hx1 => pair_decode_l1_shape pT b1 b2 v1 v2
      ⟨Nat.lt_succ_of_le (Nat.le_max_left _ _),
       Nat.lt_succ_of_le (le_max2R (Nat.le_max_left _ _)),
       Nat.lt_succ_of_le (le_max2R (Nat.le_max_right _ _))⟩
      (Nat.lt_succ_self v1) x1
      (Nat.lt_of_le_of_lt (le_max2R (Nat.le_refl v2)) (Nat.lt_trans (Nat.lt_succ_self _) hx1)))
    fun x1 hx1 => v0SwapL _ _ ?_
  have hv2x1 : v2 < x1 :=
    Nat.lt_of_le_of_lt (le_max2R (Nat.le_refl v2)) (Nat.lt_trans (Nat.lt_succ_self _) hx1)
  refine v0BExElimBnd v2 b2 _ (x1 + 1)
    (fun x2 => .eq pT (.add (.mul (.var x1) b2) (.var x2)))
    (fun x2 _ => pair_decode_l2_shape pT b2 v2 x1 x2
      (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_left _ _)) (Nat.lt_succ_self v1))
      (Nat.lt_trans (Nat.lt_succ_of_le (le_max2R (Nat.le_max_right _ _))) (Nat.lt_succ_self v1))
      hv2x1)
    fun x2 hx2 => v0WL (h x1 x2
        (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hx1))
        (Nat.lt_trans (Nat.lt_succ_self _) hx2)) (mc3 m2 mh m1 fun _ hφ => .tail _ (mt2 hφ))
private theorem sat_lt_mul8 (pT sT s0T : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt pT sT))
    (h2 : satArithAtomP ρ L (.eq sT (.mul s0T (numConst 8)))) :
    satArithAtomP ρ L (.lt pT (.mul (numConst 8) s0T)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
  rw [evalLen_numConst] at h2 ⊢; omega
private theorem sat_lt_512_cube (vsT sT s0T : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt vsT (dfsCube sT)))
    (h2 : satArithAtomP ρ L (.eq sT (.mul s0T (numConst 8)))) :
    satArithAtomP ρ L (.lt vsT (.mul (numConst 512) (dfsCube s0T))) := by
  dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
  rw [evalLen_numConst] at h2 ⊢; rw [h2] at h1
  have hEq512 : (s0T.evalLen ρ L * 8) * ((s0T.evalLen ρ L * 8) * (s0T.evalLen ρ L * 8)) =
      512 * (s0T.evalLen ρ L * (s0T.evalLen ρ L * s0T.evalLen ρ L)) := by ring_nf
  omega
private theorem dfsUpDecomp_tot_nm_shape (modeT : NumTerm) (c om nmV nm : Nat)
    (hmn : modeT.maxVar < nmV) (hcn : c < nmV) (hon : om < nmV) :
    SameArithShapeEnv [] (updateEnv NumTerm.var nmV (.var nm)) NumTerm.var
      (maskAddModeForm modeT (.var c) (.var om) (.var nmV))
      (maskAddModeForm modeT (.var c) (.var om) (.var nm)) :=
  sameArithShapeEnv_maskAddMode
    (fun ρ L _ => evalSub_upd_ne hmn ρ L)
    (fun ρ L _ => evalSub_upd_ne hcn ρ L)
    (fun ρ L _ => evalSub_upd_ne hon ρ L)
    (fun _ _ _ => by show (updateEnv NumTerm.var nmV (.var nm) nmV).evalLen _ _ = _; rw [updateEnv_same]; rfl)
private theorem sat_lt_dfsQ3 (aT bT qT : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt aT (dfsCube bT)))
    (h2 : satArithAtomP ρ L (.lt bT qT)) :
    satArithAtomP ρ L (.lt aT (.mul qT (.mul qT qT))) := by
  dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
  exact Nat.lt_of_lt_of_le h1
    (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2)))
private theorem sat_eq_anc_subst (anc anc1 vsT om s0T : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq anc anc1))
    (h2 : satArithAtomP ρ L (.eq vsT (.add (.mul om (dfsCube s0T)) anc1))) :
    satArithAtomP ρ L (.eq vsT (.add (.mul om (dfsCube s0T)) anc)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2

/-- Totality of `dfsUpDecompForm`: given `sT = s0T * 8`, `s0T < Q`, `pT < sT`, `vsT < sT^3`, and
`1 ≤ modeT < 3`, yields fresh `(c, p0, nm, anc)` satisfying `dfsUpDecompForm` and domain bounds. -/
def v0_dfsUpDecomp_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (sT pT vsT modeT s0T : NumTerm) (bound : Nat)
    (hsEq : .eq sT (.mul s0T (numConst 8)) ∈ Γ)
    (hs0Lt : .lt s0T (walkQ spec) ∈ Γ)
    (hpLt : .lt pT sT ∈ Γ)
    (hvsLt : .lt vsT (dfsCube sT) ∈ Γ)
    (hmGe : .le .one modeT ∈ Γ)
    (hmLt : .lt modeT (numConst 3) ∈ Γ)
    (h : ∀ c p0 nm anc : Nat, bound < c → c < p0 → p0 < nm → nm < anc →
      V0ExtProof (.lt (.var c) (numConst 8) :: .lt (.var p0) (walkQ spec) ::
        .lt (.var nm) (numConst 1024) :: .lt (.var anc) (dfsQ3 spec) ::
        dfsUpDecompForm sT pT vsT modeT s0T (.var c) (.var p0) (.var nm) (.var anc) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0Cut1 (.lt pT (.mul (numConst 8) s0T))
    (v0Arith2 (.lt pT sT) (.eq sT (.mul s0T (numConst 8))) (.lt pT (.mul (numConst 8) s0T))
      rfl rfl rfl (sat_lt_mul8 pT sT s0T) hpLt hsEq mh) ?_
  refine v0Cut1 (.lt vsT (.mul (numConst 512) (dfsCube s0T)))
    (v0Arith2 (.lt vsT (dfsCube sT)) (.eq sT (.mul s0T (numConst 8)))
      (.lt vsT (.mul (numConst 512) (dfsCube s0T)))
      rfl rfl rfl (sat_lt_512_cube vsT sT s0T) (mt1 hvsLt) (mt1 hsEq) mh) ?_
  refine v0PairDecodeElim pT (numConst 8) s0T bound m1 fun c p0 hc hp0 => ?_
  refine v0PairDecodeElim vsT (numConst 512) (dfsCube s0T) p0
    m3 fun om anc1 hom hanc1 => ?_
  let nmV := max modeT.maxVar (max c om) + 1
  refine v0CutW (.bEx nmV (numConst 1024) (maskAddModeForm modeT (.var c) (.var om) (.var nmV)))
    (v0_maskAddMode_tot modeT (.var c) (.var om)) (mc2 (mt8 hmGe) (mt8 hmLt) (v0MemSing mh)) ?_
  refine v0BExElimBnd nmV (numConst 1024) _ (max anc1 nmV + 1)
    (fun nm => maskAddModeForm modeT (.var c) (.var om) (.var nm))
    (fun nm _ => dfsUpDecomp_tot_nm_shape modeT c om nmV nm
      (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.lt_succ_of_le (le_max2R (Nat.le_max_left _ _)))
      (Nat.lt_succ_of_le (le_max2R (Nat.le_max_right _ _))))
    fun nm hnm => ?_
  refine v0LetTerm (.var anc1) nm fun anc hanc => ?_
  refine v0Cut1 (.lt (.var p0) (walkQ spec))
    (v0Arith2 (.lt (.var p0) s0T) (.lt s0T (walkQ spec)) (.lt (.var p0) (walkQ spec))
      rfl rfl rfl (sat_lt_trans (.var p0) s0T (walkQ spec))
      (by v0in) (mt8 (mt2 (mt1 hs0Lt))) mh) ?_
  refine v0EqLtCut (.var anc) (.var anc1) (dfsCube s0T) m1 (by v0in) ?_
  refine v0Cut1 (.lt (.var anc) (dfsQ3 spec))
    (v0Arith2 (.lt (.var anc) (dfsCube s0T)) (.lt s0T (walkQ spec)) (.lt (.var anc) (dfsQ3 spec))
      rfl rfl rfl (sat_lt_dfsQ3 (.var anc) s0T (walkQ spec))
      mh (mt8 (mt4 (mt1 hs0Lt))) mh) ?_
  refine v0Cut1 (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc)))
    (v0Arith2 (.eq (.var anc) (.var anc1))
      (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc1)))
      (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc)))
      rfl rfl rfl (sat_eq_anc_subst (.var anc) (.var anc1) vsT (.var om) s0T)
      (by v0in) (by v0in) mh) ?_
  refine v0CutW (dfsUpDecompForm sT pT vsT modeT s0T (.var c) (.var p0) (.var nm) (.var anc))
    (v0_dfsUpDecomp_intro sT pT vsT modeT s0T (.var c) (.var p0) (.var nm) (.var anc) (.var om))
    (mc3 (mt8 (mt4 (mt2 (mt1 hsEq)))) (by v0in) (by v0in) (mc4 (by v0in) (by v0in) (by v0in) (by v0in) v0MemNil)) ?_
  have hpn : p0 < nm := Nat.lt_trans hom (Nat.lt_trans hanc1
    (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hnm))
  exact v0WL (h c p0 nm anc hc hp0 hpn hanc)
    (v0MemCons (by v0in) (mc4 (by v0in) (by v0in) (by v0in) mh (by v0m)))
private theorem sat_eq_mul8_inj (sT s0₁ s0₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq sT (.mul s0₁ (numConst 8))))
    (h2 : satArithAtomP ρ L (.eq sT (.mul s0₂ (numConst 8)))) :
    satArithAtomP ρ L (.eq s0₁ s0₂) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
  rw [evalLen_numConst] at h1 h2; omega
private theorem sat_lt_subst_r (a b₁ b₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt a b₂)) (h2 : satArithAtomP ρ L (.eq b₁ b₂)) :
    satArithAtomP ρ L (.lt a b₁) := by
  dsimp only [satArithAtomP] at h1 h2 ⊢
  rw [h2]
  exact h1
private theorem sat_eq_divMod_prep (pT s0₁ s0₂ c₁ p0₁ c₂ p0₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq s0₁ s0₂))
    (h2 : satArithAtomP ρ L (.eq pT (.add (.mul c₁ s0₁) p0₁)))
    (h3 : satArithAtomP ρ L (.eq pT (.add (.mul c₂ s0₂) p0₂))) :
    satArithAtomP ρ L (.eq (.add (.mul c₁ s0₁) p0₁) (.add (.mul c₂ s0₁) p0₂)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
  rw [← h1] at h3; omega
private theorem sat_lt_cube_subst_r (anc₂ s0₁ s0₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt anc₂ (dfsCube s0₂)))
    (h2 : satArithAtomP ρ L (.eq s0₁ s0₂)) :
    satArithAtomP ρ L (.lt anc₂ (dfsCube s0₁)) := by
  dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢; rw [← h2] at h1; exact h1
private theorem sat_eq_cube_divMod_prep (vsT s0₁ s0₂ om₁ anc₁ om₂ anc₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq s0₁ s0₂))
    (h2 : satArithAtomP ρ L (.eq vsT (.add (.mul om₁ (dfsCube s0₁)) anc₁)))
    (h3 : satArithAtomP ρ L (.eq vsT (.add (.mul om₂ (dfsCube s0₂)) anc₂))) :
    satArithAtomP ρ L (.eq (.add (.mul om₁ (dfsCube s0₁)) anc₁)
      (.add (.mul om₂ (dfsCube s0₁)) anc₂)) := by
  dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 h3 ⊢
  rw [← h1] at h3; omega
private theorem dfsUpDecomp_fun_mask_shape (modeT c₁ c₂ om₁ om₂ nm₂ : NumTerm) :
    SameArithShapeEnv [.eq c₁ c₂, .eq om₁ om₂] NumTerm.var NumTerm.var
      (maskAddModeForm modeT c₂ om₂ nm₂) (maskAddModeForm modeT c₁ om₁ nm₂) :=
  sameArithShapeEnv_maskAddMode subEq
    (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m1)).symm) subEq
private theorem isArith_pair_eq (a₁ a₂ b₁ b₂ : NumTerm) :
    ∀ γ ∈ ([.eq a₁ a₂, .eq b₁ b₂] : List SigmaB0Form), γ.isArithAtom = true := fun γ hγ => by
  rcases List.mem_cons.mp hγ with rfl | h2
  · rfl
  · rcases List.mem_singleton.mp h2 with rfl; rfl

/-- Functionality of `dfsUpDecompForm` in `V⁰`: uniquely determines `(s0, c, p0, nm, anc)`. -/
def v0_dfsUpDecomp_fun (sT pT vsT modeT s0₁ c₁ p0₁ nm₁ anc₁ s0₂ c₂ p0₂ nm₂ anc₂ : NumTerm) :
    V0ExtProof [dfsUpDecompForm sT pT vsT modeT s0₁ c₁ p0₁ nm₁ anc₁,
      dfsUpDecompForm sT pT vsT modeT s0₂ c₂ p0₂ nm₂ anc₂]
      [.and (.eq s0₁ s0₂)
        (.and (.eq c₁ c₂)
          (.and (.eq p0₁ p0₂)
            (.and (.eq nm₁ nm₂) (.eq anc₁ anc₂))))] := by
  refine v0_dfsUpDecomp_elim sT pT vsT modeT s0₁ c₁ p0₁ nm₁ anc₁ 0 fun om₁ _ => ?_
  refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT s0₂ c₂ p0₂ nm₂ anc₂,
      .eq sT (.mul s0₁ (numConst 8)), .lt p0₁ s0₁,
      .eq pT (.add (.mul c₁ s0₁) p0₁), .lt anc₁ (dfsCube s0₁),
      .eq vsT (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁),
      maskAddModeForm modeT c₁ (.var om₁) nm₁]) ?_ (by v0m)
  refine v0_dfsUpDecomp_elim sT pT vsT modeT s0₂ c₂ p0₂ nm₂ anc₂ om₁ fun om₂ _ => ?_
  refine v0Cut1 (.eq s0₁ s0₂)
    (v0Arith2 (.eq sT (.mul s0₁ (numConst 8))) (.eq sT (.mul s0₂ (numConst 8))) (.eq s0₁ s0₂)
      rfl rfl rfl (sat_eq_mul8_inj sT s0₁ s0₂) (by v0in) (by v0in) mh) ?_
  refine v0Cut1 (.lt p0₂ s0₁)
    (v0Arith2 (.lt p0₂ s0₂) (.eq s0₁ s0₂) (.lt p0₂ s0₁) rfl rfl rfl
      (sat_lt_subst_r p0₂ s0₁ s0₂) (by v0in) mh mh) ?_
  refine v0Cut1 (.eq (.add (.mul c₁ s0₁) p0₁) (.add (.mul c₂ s0₁) p0₂))
    (v0Arith3 (.eq s0₁ s0₂) (.eq pT (.add (.mul c₁ s0₁) p0₁)) (.eq pT (.add (.mul c₂ s0₂) p0₂))
      (.eq (.add (.mul c₁ s0₁) p0₁) (.add (.mul c₂ s0₁) p0₂)) rfl rfl rfl rfl
      (sat_eq_divMod_prep pT s0₁ s0₂ c₁ p0₁ c₂ p0₂)
      (by v0in) (by v0in) (by v0in) mh) ?_
  refine v0CutW (.and (.eq c₁ c₂) (.eq p0₁ p0₂))
    (v0_divMod_unique c₁ p0₁ c₂ p0₂ s0₁) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0Cut1 (.lt anc₂ (dfsCube s0₁))
    (v0Arith2 (.lt anc₂ (dfsCube s0₂)) (.eq s0₁ s0₂) (.lt anc₂ (dfsCube s0₁)) rfl rfl rfl
      (sat_lt_cube_subst_r anc₂ s0₁ s0₂) (by v0in) (by v0in) mh) ?_
  refine v0Cut1 (.eq (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁)
      (.add (.mul (.var om₂) (dfsCube s0₁)) anc₂))
    (v0Arith3 (.eq s0₁ s0₂)
      (.eq vsT (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁))
      (.eq vsT (.add (.mul (.var om₂) (dfsCube s0₂)) anc₂))
      (.eq (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁)
        (.add (.mul (.var om₂) (dfsCube s0₁)) anc₂))
      rfl rfl rfl rfl
      (sat_eq_cube_divMod_prep vsT s0₁ s0₂ (.var om₁) anc₁ (.var om₂) anc₂)
      (by v0in) (by v0in) (by v0in) mh) ?_
  refine v0CutW (.and (.eq (.var om₁) (.var om₂)) (.eq anc₁ anc₂))
    (v0_divMod_unique (.var om₁) anc₁ (.var om₂) anc₂ (dfsCube s0₁)) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0CutW (maskAddModeForm modeT c₁ (.var om₁) nm₂)
    (v0ShapeEqCond [.eq c₁ c₂, .eq (.var om₁) (.var om₂)] (isArith_pair_eq _ _ _ _) _ _
      (dfsUpDecomp_fun_mask_shape modeT c₁ c₂ (.var om₁) (.var om₂) nm₂)).1 (by v0m) ?_
  refine v0CutW (.eq nm₁ nm₂)
    (v0_maskAddMode_fun modeT c₁ (.var om₁) nm₁ nm₂) (by v0m) ?_
  exact .andR _ _ (v0Ax (.eq s0₁ s0₂) (by v0in) mh)
    (.andR _ _ (v0Ax (.eq c₁ c₂) (by v0in) mh)
      (.andR _ _ (v0Ax (.eq p0₁ p0₂) (by v0in) mh)
        (.andR _ _ (v0Ax (.eq nm₁ nm₂) (by v0in) mh)
          (v0Ax (.eq anc₁ anc₂) (by v0in) mh))))

/-- Two-variable bounded existential `∃ v₁ < b₁, ∃ v₂ < b₂, F (.var v₁) (.var v₂)` with fresh
bound variables strictly above `base` and `b₁, b₂`. -/
def dfsBEx2 (base : Nat) (b₁ b₂ : NumTerm) (F : NumTerm → NumTerm → SigmaB0Form) : SigmaB0Form :=
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  let v₂ := v₁ + 1
  .bEx v₁ b₁ (.bEx v₂ b₂ (F (.var v₁) (.var v₂)))

/-- `dfsBEx2` preserves absence of string variable `Z`. -/
theorem dfsBEx2_hasStrVar (base : Nat) (b₁ b₂ : NumTerm) (F : NumTerm → NumTerm → SigmaB0Form)
    (Z : Nat) (hb1 : b₁.hasStrVar Z = false) (hb2 : b₂.hasStrVar Z = false)
    (hF : ∀ v₁ v₂, (F (.var v₁) (.var v₂)).hasStrVar Z = false) :
    (dfsBEx2 base b₁ b₂ F).hasStrVar Z = false := by
  dsimp only [dfsBEx2, SigmaB0Form.hasStrVar]
  simp [hb1, hb2, hF]
private theorem dfsBEx2_l1_shape {C : List SigmaB0Form} (base : Nat) (b₂ : NumTerm)
    (F : NumTerm → NumTerm → SigmaB0Form)
    (hF : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F x₁ y₁) (F x₂ y₂))
    (v₁ v₂ x₁ : Nat) (hb2 : b₂.maxVar < v₁) (hbase : base < v₁) (hv2 : v₁ < v₂) (hx1 : x₁ ≠ v₂) :
    SameArithShapeEnv C (updateEnv NumTerm.var v₁ (.var x₁)) NumTerm.var
      (.bEx v₂ b₂ (F (.var v₁) (.var v₂)))
      (.bEx v₂ b₂ (F (.var x₁) (.var v₂))) := by
  refine ⟨fun ρ L _ => evalSub_upd_ne hb2 ρ L, fun sy => hF ?_ ?_ ?_⟩
  · intro z hz _ _ _
    have h1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hz (Nat.lt_trans hbase hv2))
    have h2 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hbase)
    rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h2, updateEnv_ne _ _ h1]
  · intro _ _ _
    show (updateEnv (updateEnv NumTerm.var v₁ (.var x₁)) v₂ sy v₁).evalLen _ _ =
      (updateEnv NumTerm.var v₂ sy x₁).evalLen _ _
    rw [updateEnv_ne _ _ (Nat.ne_of_lt hv2), updateEnv_same, updateEnv_ne _ _ hx1]
  · intro _ _ _
    show (updateEnv (updateEnv NumTerm.var v₁ (.var x₁)) v₂ sy v₂).evalLen _ _ =
      (updateEnv NumTerm.var v₂ sy v₂).evalLen _ _
    rw [updateEnv_same, updateEnv_same]
private theorem dfsBEx2_l2_shape {C : List SigmaB0Form} (base : Nat)
    (F : NumTerm → NumTerm → SigmaB0Form)
    (hF : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F x₁ y₁) (F x₂ y₂))
    (v₂ x₁ x₂ : Nat) (hbase : base < v₂) (hx1 : x₁ ≠ v₂) :
    SameArithShapeEnv C (updateEnv NumTerm.var v₂ (.var x₂)) NumTerm.var
      (F (.var x₁) (.var v₂))
      (F (.var x₁) (.var x₂)) :=
  hF
    (fun z hz _ _ _ => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hbase))])
    (fun _ _ _ => by
      show (updateEnv NumTerm.var v₂ (.var x₂) x₁).evalLen _ _ = _
      rw [updateEnv_ne _ _ hx1]
      rfl)
    (fun _ _ _ => by
      show (updateEnv NumTerm.var v₂ (.var x₂) v₂).evalLen _ _ = _
      rw [updateEnv_same]
      rfl)

/-- `SameArithShapeEnv` congruence for `dfsBEx2`. -/
theorem sameArithShapeEnv_dfsBEx2 {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    {base₁ base₂ : Nat} {b1₁ b2₁ b1₂ b2₂ : NumTerm}
    {F₁ F₂ : NumTerm → NumTerm → SigmaB0Form}
    (hb1 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L b1₁ = evalSub sub₂ ρ L b1₂)
    (hb2 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L b2₁ = evalSub sub₂ ρ L b2₂)
    (hF : ∀ {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base₁, s₁ z = sub₁ z) →
      (∀ z ≤ base₂, s₂ z = sub₂ z) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F₁ x₁ y₁) (F₂ x₂ y₂)) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsBEx2 base₁ b1₁ b2₁ F₁)
      (dfsBEx2 base₂ b1₂ b2₂ F₂) := by
  let u1 := max base₁ (max b1₁.maxVar b2₁.maxVar) + 1
  let w1 := u1 + 1
  let u2 := max base₂ (max b1₂.maxVar b2₂.maxVar) + 1
  let w2 := u2 + 1
  have hu1b : b2₁.maxVar < u1 := Nat.lt_succ_of_le (le_max2R (le_max2R (Nat.le_refl _)))
  have hu2b : b2₂.maxVar < u2 := Nat.lt_succ_of_le (le_max2R (le_max2R (Nat.le_refl _)))
  have hbase1 : base₁ < u1 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hbase2 : base₂ < u2 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  refine ⟨hb1, fun tx => ⟨fun ρ L hC => ?_, fun ty => ?_⟩⟩
  · rw [evalSub_upd_ne hu1b ρ L, evalSub_upd_ne hu2b ρ L]
    exact hb2 ρ L hC
  · exact hF
      (fun z hz => by
        rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz (Nat.lt_trans hbase1 (Nat.lt_succ_self u1)))),
            updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hbase1))])
      (fun z hz => by
        rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz (Nat.lt_trans hbase2 (Nat.lt_succ_self u2)))),
            updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hbase2))])
      (fun _ _ _ => by
        show (updateEnv (updateEnv sub₁ u1 tx) w1 ty u1).evalLen _ _ =
          (updateEnv (updateEnv sub₂ u2 tx) w2 ty u2).evalLen _ _
        rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self u1)), updateEnv_same,
            updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self u2)), updateEnv_same])
      (fun _ _ _ => by
        show (updateEnv (updateEnv sub₁ u1 tx) w1 ty w1).evalLen _ _ =
          (updateEnv (updateEnv sub₂ u2 tx) w2 ty w2).evalLen _ _
        rw [updateEnv_same, updateEnv_same])

/-- Introduces `dfsBEx2 base b₁ b₂ F` from arbitrary witness terms `t₁, t₂`. -/
def v0_dfsBEx2_intro (base : Nat) (b₁ b₂ t₁ t₂ : NumTerm)
    (F : NumTerm → NumTerm → SigmaB0Form)
    (hF : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F x₁ y₁) (F x₂ y₂)) :
    V0ExtProof [.lt t₁ b₁, .lt t₂ b₂, F t₁ t₂] [dfsBEx2 base b₁ b₂ F] := by
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  let v₂ := v₁ + 1
  dsimp only [dfsBEx2]
  refine v0LetTerm t₁ (max v₂ (max t₁.maxVar t₂.maxVar) + 1) fun a₁ ha₁ => ?_
  refine v0LetTerm t₂ a₁ fun a₂ ha₂ => ?_
  let A : List SigmaB0Form := [.eq (.var a₁) t₁, .eq (.var a₂) t₂]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hRew : V0ExtProof (A ++ [F t₁ t₂]) [F (.var a₁) (.var a₂)] :=
    (v0ShapeEqCond A hA _ _
      (hF specEq
        (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ m1)).symm))).1
  refine v0CutW (F (.var a₁) (.var a₂)) hRew (mc2 m1 mh (v0MemSing m4)) ?_
  refine v0EqLtCut (.var a₁) t₁ b₁ m2
    m3 ?_
  refine v0EqLtCut (.var a₂) t₂ b₂ m2
    m5 ?_
  have hv1b2 : b₂.maxVar < v₁ := Nat.lt_succ_of_le (le_max2R (le_max2R (Nat.le_refl _)))
  have hbv1 : base < v₁ := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hv2a1 : v₂ < a₁ := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) ha₁
  have hbv2 : base < v₂ := Nat.lt_trans hbv1 (Nat.lt_succ_self v₁)
  refine v0BExWit v₁ b₁ (.var a₁)
    (.bEx v₂ b₂ (F (.var v₁) (.var v₂)))
    (.bEx v₂ b₂ (F (.var a₁) (.var v₂)))
    (dfsBEx2_l1_shape base b₂ F hF v₁ v₂ a₁ hv1b2 hbv1 (Nat.lt_succ_self v₁) (Nat.ne_of_gt hv2a1))
    (v0Ax (.lt (.var a₁) b₁) m1 mh) ?_
  exact v0BExWit v₂ b₂ (.var a₂)
    (F (.var a₁) (.var v₂))
    (F (.var a₁) (.var a₂))
    (dfsBEx2_l2_shape base F hF v₂ a₁ a₂ hbv2 (Nat.ne_of_gt hv2a1))
    (v0Ax (.lt (.var a₂) b₂) mh mh)
    (v0Ax (F (.var a₁) (.var a₂)) m2 mh)

/-- Eliminates `dfsBEx2 base b₁ b₂ F` into fresh `x₁, x₂` above `bound` and `base`. -/
def v0_dfsBEx2_elim {Γ Δ : List SigmaB0Form} (base : Nat) (b₁ b₂ : NumTerm)
    (F : NumTerm → NumTerm → SigmaB0Form) (bound : Nat)
    (hF : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F x₁ y₁) (F x₂ y₂))
    (h : ∀ x₁ x₂ : Nat, base < x₁ → bound < x₁ → x₁ < x₂ →
      V0ExtProof (.lt (.var x₁) b₁ :: .lt (.var x₂) b₂ :: F (.var x₁) (.var x₂) :: Γ) Δ) :
    V0ExtProof (dfsBEx2 base b₁ b₂ F :: Γ) Δ := by
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  let v₂ := v₁ + 1
  have hv1b2 : b₂.maxVar < v₁ := Nat.lt_succ_of_le (le_max2R (le_max2R (Nat.le_refl _)))
  have hbv1 : base < v₁ := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hbv2 : base < v₂ := Nat.lt_trans hbv1 (Nat.lt_succ_self v₁)
  dsimp only [dfsBEx2]
  refine v0BExElimBnd v₁ b₁ _ (max bound v₂ + 1)
    (fun x₁ => .bEx v₂ b₂ (F (.var x₁) (.var v₂)))
    (fun x₁ hx₁ => dfsBEx2_l1_shape base b₂ F hF v₁ v₂ x₁ hv1b2 hbv1 (Nat.lt_succ_self v₁)
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (le_max2R (Nat.le_refl v₂)) (Nat.lt_trans (Nat.lt_succ_self _) hx₁))))
    fun x₁ hx₁ => v0SwapL _ _ ?_
  have hv2x1 : v₂ < x₁ := Nat.lt_of_le_of_lt (le_max2R (Nat.le_refl v₂)) (Nat.lt_trans (Nat.lt_succ_self _) hx₁)
  refine v0BExElimBnd v₂ b₂ _ (x₁ + 1)
    (fun x₂ => F (.var x₁) (.var x₂))
    (fun x₂ _ => dfsBEx2_l2_shape base F hF v₂ x₁ x₂ hbv2 (Nat.ne_of_gt hv2x1))
    fun x₂ hx₂ => ?_
  exact v0WL (h x₁ x₂ (Nat.lt_trans hbv2 hv2x1)
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hx₁))
      (Nat.lt_trans (Nat.lt_succ_self x₁) hx₂)) (mc3 m2 mh m1 fun _ hx => .tail _ (mt2 hx))

/-- Guard for upward self-loop states (`s ≤ 1`, `s ≤ p`, `s^3 ≤ vs`, or `s % 8 ≠ 0`). -/
def dfsUpGuardBad (spec : BFVSpec) (sT pT vsT : NumTerm) : SigmaB0Form :=
  .or (.le sT .one)
    (.or (.le sT pT)
      (.or (.le (dfsCube sT) vsT)
        (dfsBEx2 (max (bfvBMax spec) sT.maxVar) (walkQ spec) (numConst 8)
          fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8)))))

/-- `dfsUpGuardBad` preserves absence of string variable `Z`. -/
theorem dfsUpGuardBad_hasStrVar (spec : BFVSpec) (Z : Nat) (sT pT vsT : NumTerm)
    (hZ : spec.hasStrVar Z = false)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false) (hvs : vsT.hasStrVar Z = false) :
    (dfsUpGuardBad spec sT pT vsT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  dsimp only [dfsUpGuardBad, dfsCube, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ (numConst_hasStrVar Z 8) fun _ _ => by
    dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hs, numConst_hasStrVar]]
  simp [hs, hp, hvs]
private theorem sat_lt_mul8_r (sT qT : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt sT qT)) :
    satArithAtomP ρ L (.lt sT (.mul qT (numConst 8))) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  rw [evalLen_numConst]
  omega
private theorem sat_eq_add_zero (a b c : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq c .zero))
    (h2 : satArithAtomP ρ L (.eq a (.add b c))) :
    satArithAtomP ρ L (.eq a b) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
  omega
private theorem dfsUpGuard_bex_shape {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (sT : NumTerm) {x₁ y₁ x₂ y₂ : NumTerm}
    (hsE : ∀ z ≤ sT.maxVar, ∀ ρ L, satArithList C ρ L →
      (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L)
    (hx : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂)
    (hy : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) :
    SameArithShapeEnv C s₁ s₂
      (.and (.lt .zero y₁) (.eq sT (.add (.mul x₁ (numConst 8)) y₁)))
      (.and (.lt .zero y₂) (.eq sT (.add (.mul x₂ (numConst 8)) y₂))) :=
  ⟨fun ρ L hC => by
      show 0 < evalSub s₁ ρ L y₁ ↔ 0 < evalSub s₂ ρ L y₂
      rw [hy ρ L hC],
    fun ρ L hC => by
      have us := evalSub_congr_maxVar s₁ s₂ ρ L sT fun z hz => hsE z hz ρ L hC
      have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show evalSub s₁ ρ L sT = evalSub s₁ ρ L x₁ * evalSub s₁ ρ L (numConst 8) + evalSub s₁ ρ L y₁ ↔
        evalSub s₂ ρ L sT = evalSub s₂ ρ L x₂ * evalSub s₂ ρ L (numConst 8) + evalSub s₂ ρ L y₂
      rw [us, c8_1, c8_2, hx ρ L hC, hy ρ L hC]⟩
private theorem dfsUpGuard_contra_sat (sT s0T : NumTerm) (q8 r8 : Nat) (ρ L : Nat → Nat)
    (hall : ∀ φ ∈ [.lt .zero (.var r8), .lt (.var r8) (numConst 8),
        .eq sT (.add (.mul (.var q8) (numConst 8)) (.var r8)),
        .eq sT (.mul s0T (numConst 8))],
      satArithAtom ρ L φ = true) : False := by
  have h1 := of_decide_eq_true (hall _ mh)
  have h2 := of_decide_eq_true (hall _ m1)
  have h3 := of_decide_eq_true (hall _ m2)
  have h4 := of_decide_eq_true (hall _ m3)
  dsimp only [NumTerm.evalLen] at h1 h2 h3 h4
  rw [evalLen_numConst] at h2 h3 h4
  omega

/-- `SameArithShapeEnv` congruence for `dfsUpGuardBad`. -/
theorem sameArithShapeEnv_dfsUpGuardBad {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) {st₁ pt₁ vst₁ st₂ pt₂ vst₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpGuardBad spec st₁ pt₁ vst₁)
      (dfsUpGuardBad spec st₂ pt₂ vst₂) := by
  have hT := walkTerms_maxVar_le spec
  refine ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L st₁ ≤ 1 ↔ evalSub sub₂ ρ L st₂ ≤ 1
      rw [hs ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L st₁ ≤ evalSub sub₁ ρ L pt₁ ↔
        evalSub sub₂ ρ L st₂ ≤ evalSub sub₂ ρ L pt₂
      rw [hs ρ L hC, hp ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L st₁ * (evalSub sub₁ ρ L st₁ * evalSub sub₁ ρ L st₁) ≤
          evalSub sub₁ ρ L vst₁ ↔
        evalSub sub₂ ρ L st₂ * (evalSub sub₂ ρ L st₂ * evalSub sub₂ ρ L st₂) ≤
          evalSub sub₂ ρ L vst₂
      rw [hs ρ L hC, hvs ρ L hC],
    sameArithShapeEnv_dfsBEx2
      (fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
        hSpec y (Nat.le_trans hy hT.2.1) ρ L hC)
      (fun _ L _ => (evalLen_numConst 8 _ L).trans (evalLen_numConst 8 _ L).symm)
      (fun {s₁ s₂ x₁ y₁ x₂ y₂} hs1 hs2 hx hy => ⟨fun ρ L hC => by
          show 0 < evalSub s₁ ρ L y₁ ↔ 0 < evalSub s₂ ρ L y₂
          rw [hy ρ L hC],
        fun ρ L hC => by
          have us1 := evalSub_congr_maxVar s₁ sub₁ ρ L st₁ fun z hz => by
            rw [hs1 z (le_max2R hz)]
          have us2 := evalSub_congr_maxVar s₂ sub₂ ρ L st₂ fun z hz => by
            rw [hs2 z (le_max2R hz)]
          have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          show evalSub s₁ ρ L st₁ = evalSub s₁ ρ L x₁ * evalSub s₁ ρ L (numConst 8) + evalSub s₁ ρ L y₁ ↔
            evalSub s₂ ρ L st₂ = evalSub s₂ ρ L x₂ * evalSub s₂ ρ L (numConst 8) + evalSub s₂ ρ L y₂
          rw [us1, us2, c8_1, c8_2, hs ρ L hC, hx ρ L hC, hy ρ L hC]⟩)⟩⟩⟩
private def v0_dfsUpGuard_dichotomy {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (sT pT vsT : NumTerm) (bound : Nat)
    (hsLt : .lt sT (walkQ spec) ∈ Γ)
    (hBad : V0ExtProof (dfsUpGuardBad spec sT pT vsT :: Γ) Δ)
    (hGood : ∀ s0 : Nat, bound < s0 →
      V0ExtProof (.lt .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
        .lt (.var s0) (walkQ spec) :: .eq sT (.mul (.var s0) (numConst 8)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0OrLeLt sT .one ?_ ?_
  · refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
      (.orR₁ _ _ (v0Ax (.le sT .one) mh mh)) ?_
    exact v0WL hBad (v0MemCons mh fun _ hx => .tail _ (mt1 hx))
  refine v0OrLeLt sT pT ?_ ?_
  · refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
      (.orR₂ _ _ (.orR₁ _ _ (v0Ax (.le sT pT) mh mh))) ?_
    exact v0WL hBad (v0MemCons mh fun _ hx => .tail _ (mt2 hx))
  refine v0OrLeLt (dfsCube sT) vsT ?_ ?_
  · refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
      (.orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ (v0Ax (.le (dfsCube sT) vsT) mh mh)))) ?_
    exact v0WL hBad (v0MemCons mh fun _ hx => .tail _ (mt2 (mt1 hx)))
  refine v0Cut1 (.lt sT (.mul (walkQ spec) (numConst 8)))
    (v0Arith1 (.lt sT (walkQ spec)) (.lt sT (.mul (walkQ spec) (numConst 8))) rfl rfl
      (sat_lt_mul8_r sT (walkQ spec)) (mt2 (mt1 hsLt)) mh) ?_
  let baseG := max (bfvBMax spec) sT.maxVar
  refine v0PairDecodeElim sT (walkQ spec) (numConst 8) bound mh fun s0 rs hs0 _ => ?_
  refine v0OrEqZeroPos (.var rs) ?_ ?_
  · refine v0Cut1 (.eq sT (.mul (.var s0) (numConst 8)))
      (v0Arith2 (.eq (.var rs) .zero) (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs)))
        (.eq sT (.mul (.var s0) (numConst 8))) rfl rfl rfl
        (sat_eq_add_zero sT (.mul (.var s0) (numConst 8)) (.var rs))
        mh m3 mh) ?_
    exact v0WL (hGood s0 hs0) (v0MemCons m8 (mc4 m7 m6 m2 mh fun _ hφ => .tail _ (mt8 hφ)))
  · let F8 (q8 r8 : NumTerm) : SigmaB0Form :=
      .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8))
    have hEx2 : V0ExtProof
        [.lt (.var s0) (walkQ spec), .lt (.var rs) (numConst 8), F8 (.var s0) (.var rs)]
        [dfsBEx2 baseG (walkQ spec) (numConst 8) F8] :=
      v0_dfsBEx2_intro baseG (walkQ spec) (numConst 8) (.var s0) (.var rs) F8
        fun hsE hx hy => dfsUpGuard_bex_shape sT
          (fun z hz => hsE z (le_max2R hz)) hx hy
    refine v0Cut1 (F8 (.var s0) (.var rs))
      (.andR _ _ (v0Ax (.lt .zero (.var rs)) mh mh)
        (v0Ax (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs)))
          m3 mh)) ?_
    refine v0CutW (dfsBEx2 baseG (walkQ spec) (numConst 8) F8) hEx2 (mc2 m2 m3 (v0MemSing mh)) ?_
    refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
      (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (v0Ax (dfsBEx2 baseG (walkQ spec) (numConst 8) F8)
        mh mh)))) ?_
    exact v0WL hBad (v0MemCons mh
        fun _ hφ => .tail _ (mt8 (mt2 hφ)))
private def v0_dfsUpGuard_contra {Δ : List SigmaB0Form} (spec : BFVSpec)
    (sT pT vsT s0T : NumTerm) :
    V0ExtProof [dfsUpGuardBad spec sT pT vsT,
      .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT), .eq sT (.mul s0T (numConst 8))] Δ := by
  dsimp only [dfsUpGuardBad]
  refine .orL _ _
    (v0BotLtLe .one sT m1 mh)
    (.orL _ _
      (v0BotLtLe pT sT m2 mh)
      (.orL _ _
        (v0BotLtLe vsT (dfsCube sT) m3 mh)
        ?_))
  let F8 (q8 r8 : NumTerm) : SigmaB0Form :=
    .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8))
  refine v0_dfsBEx2_elim (max (bfvBMax spec) sT.maxVar) (walkQ spec) (numConst 8) F8 0
    (fun hsE hx hy => dfsUpGuard_bex_shape sT (fun z hz => hsE z (le_max2R hz)) hx hy)
    fun q8 r8 _ _ _ => ?_
  refine v0WL (Γ := [F8 (.var q8) (.var r8), .lt (.var r8) (numConst 8),
      .eq sT (.mul s0T (numConst 8))]) ?_ (mc2 m2 m1 (v0MemSing m6))
  refine v0AndL _ _ ?_
  exact v0W
    (V0ExtProof.basicArith
      (Γ := [.lt .zero (.var r8), .lt (.var r8) (numConst 8),
             .eq sT (.add (.mul (.var q8) (numConst 8)) (.var r8)),
             .eq sT (.mul s0T (numConst 8))])
      (Δ := [])
      (fun _ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1
        · rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · rfl
          · rcases List.mem_cons.mp h2 with rfl | h3
            · rfl
            · rcases List.mem_singleton.mp h3 with rfl; rfl)
      (fun ρ L hall => False.elim (dfsUpGuard_contra_sat sT s0T q8 r8 ρ L fun φ hφ =>
        hall φ (List.mem_append_left _ hφ)))) (mc3 mh m2 m1 (v0MemSing m3)) v0MemNil

/-- Inner step-outcome formula inside `dfsUpAt` for decomposed `(s0T, cT, p0T, nmT, ancT)`. -/
def dfsUpStepCase (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT s0T cT p0T nmT ancT : NumTerm) : SigmaB0Form :=
  .or (.and (.lt cT (numConst 6))
         (.or (.and (.lt nmT (numConst 512))
                    (.eq vT (dfsPack spec sT (.add pT s0T)
                      (.add (.mul nmT (dfsCube s0T)) ancT) .zero)))
              (.and (.le (numConst 512) nmT) (.eq vT uT))))
      (.and (.le (numConst 6) cT)
         (dfsPopGateAt spec W_walk kT vT s0T p0T ancT nmT))

/-- Combined decomposition + step body inside `dfsUpAt`. -/
def dfsUpInnerBody (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) : SigmaB0Form :=
  .and (dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT)
       (dfsUpStepCase spec W_walk kT uT vT sT pT s0T cT p0T nmT ancT)

/-- `SameArithShapeEnv` congruence for `dfsUpInnerBody`. -/
theorem sameArithShapeEnv_dfsUpInnerBody {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁
     k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L s0₁ = evalSub sub₂ ρ L s0₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ct₁ = evalSub sub₂ ρ L ct₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L p0₁ = evalSub sub₂ ρ L p0₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L nm₁ = evalSub sub₂ ρ L nm₂)
    (han : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L an₁ = evalSub sub₂ ρ L an₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpInnerBody spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁)
      (dfsUpInnerBody spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hSpec y (Nat.le_trans hy hT.2.1) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy =>
      hSpec y (Nat.le_trans hy hDT.1) ρ L hC
  refine ⟨sameArithShapeEnv_dfsUpDecomp hs hp hvs hmd hs0 hc hp0 hnm han,
    ⟨⟨fun ρ L hC => iffLt (hc ρ L hC) (cNum 6 sub₁ sub₂ ρ L),
      ⟨⟨fun ρ L hC => iffLt (hnm ρ L hC) (cNum 512 sub₁ sub₂ ρ L),
        fun ρ L hC => iffEq (hv ρ L hC) (congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg₂ (· + ·)
          (congrArg₂ (· * ·) (congrArg₂ (· + ·) (congrArg₂ (· * ·) (hs ρ L hC) (hQ ρ L hC))
            (congrArg₂ (· + ·) (hp ρ L hC) (hs0 ρ L hC))) (hQ3 ρ L hC))
          (congrArg₂ (· + ·) (congrArg₂ (· * ·) (hnm ρ L hC)
            (congrArg (fun x => x * (x * x)) (hs0 ρ L hC))) (han ρ L hC)))
          (cNum 3 sub₁ sub₂ ρ L)) rfl)⟩,
       ⟨fun ρ L hC => iffLe (cNum 512 sub₁ sub₂ ρ L) (hnm ρ L hC),
        fun ρ L hC => iffEq (hv ρ L hC) (hu ρ L hC)⟩⟩⟩,
     ⟨fun ρ L hC => iffLe (cNum 6 sub₁ sub₂ ρ L) (hc ρ L hC),
      sameArithShapeEnv_dfsPopGateAt spec W_walk hSpec hk hv hs0 hp0 han hnm⟩⟩⟩
private def dfsUpBase (spec : BFVSpec) (kT uT vT sT pT vsT modeT : NumTerm) : Nat :=
  max (bfvBMax spec)
    (max kT.maxVar (max uT.maxVar (max vT.maxVar
      (max sT.maxVar (max pT.maxVar (max vsT.maxVar modeT.maxVar))))))
private theorem dfsUpBase_props (spec : BFVSpec) (kT uT vT sT pT vsT modeT : NumTerm) :
    let b := dfsUpBase spec kT uT vT sT pT vsT modeT
    bfvBMax spec ≤ b ∧ kT.maxVar ≤ b ∧ uT.maxVar ≤ b ∧ vT.maxVar ≤ b ∧
    sT.maxVar ≤ b ∧ pT.maxVar ≤ b ∧ vsT.maxVar ≤ b ∧ modeT.maxVar ≤ b := by
  dsimp only [dfsUpBase]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Upward (`1 ≤ mode < 3`) transition sub-formula from `uT = dfsPack(sT, pT, vsT, modeT)` to `vT`. -/
def dfsUpAt (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) : SigmaB0Form :=
  let b0 := dfsUpBase spec kT uT vT sT pT vsT modeT
  .or (.and (dfsUpGuardBad spec sT pT vsT) (.eq vT uT))
      (.and (.and (.lt .one sT) (.and (.lt pT sT) (.lt vsT (dfsCube sT))))
        (dfsBEx2 b0 (walkQ spec) (numConst 8) fun s0 c =>
          dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
            dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
              (dfsQ3 spec) .one fun anc _ =>
              dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc))

/-- `dfsUpAt` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsUpAt_hasStrVar (spec : BFVSpec) (W_walk Z : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false)
    (hvs : vsT.hasStrVar Z = false) (hm : modeT.hasStrVar Z = false) :
    (dfsUpAt spec W_walk kT uT vT sT pT vsT modeT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsUpAt, SigmaB0Form.hasStrVar]
  rw [dfsUpGuardBad_hasStrVar spec Z sT pT vsT hZ hs hp hvs]
  rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ (numConst_hasStrVar Z 8) fun s0 c => by
    rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ (numConst_hasStrVar Z 1024) fun p0 nm => by
      rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ3 rfl fun anc _ => by
        dsimp only [dfsUpInnerBody, dfsUpStepCase, dfsPack, dfsCube,
          SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        rw [dfsUpDecompForm_hasStrVar sT pT vsT modeT _ _ _ _ _ Z
              hs hp hvs hm rfl rfl rfl rfl rfl,
            dfsPopGateAt_hasStrVar spec W_walk Z kT vT _ _ _ _ hZ hne hk hv rfl rfl rfl rfl]
        simp [hQ, hQ3, hu, hv, hs, hp, numConst_hasStrVar]]]]
  dsimp only [dfsCube, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hu, hv, hs, hp, hvs]
private theorem dfsUpAt_inner_cong {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk b : Nat)
    {kT uT vT sT pT vsT modeT s0T cT p0T nmT x₁ x₂ : NumTerm}
    (hb : bfvBMax spec ≤ b ∧ kT.maxVar ≤ b ∧ uT.maxVar ≤ b ∧ vT.maxVar ≤ b ∧
      sT.maxVar ≤ b ∧ pT.maxVar ≤ b ∧ vsT.maxVar ≤ b ∧ modeT.maxVar ≤ b ∧
      s0T.maxVar ≤ b ∧ cT.maxVar ≤ b ∧ p0T.maxVar ≤ b ∧ nmT.maxVar ≤ b)
    (hsE : ∀ z ≤ b, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L)
    (hx : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT x₁)
      (dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT x₂) :=
  let eqB (t : NumTerm) (ht : t.maxVar ≤ b) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
    evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
  sameArithShapeEnv_dfsUpInnerBody spec W_walk
    (fun y hy => hsE y (Nat.le_trans hy hb.1))
    (eqB kT hb.2.1) (eqB uT hb.2.2.1) (eqB vT hb.2.2.2.1) (eqB sT hb.2.2.2.2.1)
    (eqB pT hb.2.2.2.2.2.1) (eqB vsT hb.2.2.2.2.2.2.1) (eqB modeT hb.2.2.2.2.2.2.2.1)
    (eqB s0T hb.2.2.2.2.2.2.2.2.1) (eqB cT hb.2.2.2.2.2.2.2.2.2.1)
    (eqB p0T hb.2.2.2.2.2.2.2.2.2.2.1) (eqB nmT hb.2.2.2.2.2.2.2.2.2.2.2) hx
private theorem dfsUpAt_l3_shape {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk b0₁ b0₂ : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ c₁ p0₁ nm₁
     k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ c₂ p0₂ nm₂ : NumTerm}
    (hb1 : bfvBMax spec ≤ b0₁ ∧ k₁.maxVar ≤ b0₁ ∧ u₁.maxVar ≤ b0₁ ∧ v₁.maxVar ≤ b0₁ ∧
      st₁.maxVar ≤ b0₁ ∧ pt₁.maxVar ≤ b0₁ ∧ vst₁.maxVar ≤ b0₁ ∧ md₁.maxVar ≤ b0₁)
    (hb2 : bfvBMax spec ≤ b0₂ ∧ k₂.maxVar ≤ b0₂ ∧ u₂.maxVar ≤ b0₂ ∧ v₂.maxVar ≤ b0₂ ∧
      st₂.maxVar ≤ b0₂ ∧ pt₂.maxVar ≤ b0₂ ∧ vst₂.maxVar ≤ b0₂ ∧ md₂.maxVar ≤ b0₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L st₁ = evalSub s₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pt₁ = evalSub s₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vst₁ = evalSub s₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L md₁ = evalSub s₂ ρ L md₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L s0₁ = evalSub s₂ ρ L s0₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p0₁ = evalSub s₂ ρ L p0₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nm₁ = evalSub s₂ ρ L nm₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsBEx2 (max b0₁ (max s0₁.maxVar (max c₁.maxVar (max p0₁.maxVar nm₁.maxVar))))
        (dfsQ3 spec) .one fun anc _ =>
        dfsUpInnerBody spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ c₁ p0₁ nm₁ anc)
      (dfsBEx2 (max b0₂ (max s0₂.maxVar (max c₂.maxVar (max p0₂.maxVar nm₂.maxVar))))
        (dfsQ3 spec) .one fun anc _ =>
        dfsUpInnerBody spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ c₂ p0₂ nm₂ anc) := by
  have hDT := dfsTerms_maxVar_le spec
  let bx1 := max b0₁ (max s0₁.maxVar (max c₁.maxVar (max p0₁.maxVar nm₁.maxVar)))
  let bx2 := max b0₂ (max s0₂.maxVar (max c₂.maxVar (max p0₂.maxVar nm₂.maxVar)))
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsQ3 spec) fun z hz =>
      hSpec z (Nat.le_trans hz hDT.1) ρ L hC) subEq
    fun {sc₁ sc₂ anc₁ _ anc₂ _} hsc1 hsc2 hanc _ => ?_
  have r1 t ht ρ L := evalSub_congr_env hsc1 t ht ρ L
  have r2 t ht ρ L := evalSub_congr_env hsc2 t ht ρ L
  exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
    (cgSpec hsc1 hsc2 (le_max2L hb1.1) (le_max2L hb2.1) hSpec)
    (cgEnv r1 r2 (le_max2L hb1.2.1) (le_max2L hb2.2.1) hk)
    (cgEnv r1 r2 (le_max2L hb1.2.2.1) (le_max2L hb2.2.2.1) hu)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.1) (le_max2L hb2.2.2.2.1) hv)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.1) (le_max2L hb2.2.2.2.2.1) hs)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.2.1) (le_max2L hb2.2.2.2.2.2.1) hp)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.2.2.1) (le_max2L hb2.2.2.2.2.2.2.1) hvs)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.2.2.2) (le_max2L hb2.2.2.2.2.2.2.2) hmd)
    (cgEnv r1 r2 (le_max2R mL0) (le_max2R mL0) hs0)
    (cgEnv r1 r2 (le_max2R mR1L) (le_max2R mR1L) hc)
    (cgEnv r1 r2 (le_max2R mR2L) (le_max2R mR2L) hp0)
    (cgEnv r1 r2 (le_max2R (le_max2R (le_max2R mR0))) (le_max2R (le_max2R (le_max2R mR0))) hnm)
    hanc
private theorem dfsUpAt_l2_shape {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk b0₁ b0₂ : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ c₁
     k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ c₂ : NumTerm}
    (hb1 : bfvBMax spec ≤ b0₁ ∧ k₁.maxVar ≤ b0₁ ∧ u₁.maxVar ≤ b0₁ ∧ v₁.maxVar ≤ b0₁ ∧
      st₁.maxVar ≤ b0₁ ∧ pt₁.maxVar ≤ b0₁ ∧ vst₁.maxVar ≤ b0₁ ∧ md₁.maxVar ≤ b0₁)
    (hb2 : bfvBMax spec ≤ b0₂ ∧ k₂.maxVar ≤ b0₂ ∧ u₂.maxVar ≤ b0₂ ∧ v₂.maxVar ≤ b0₂ ∧
      st₂.maxVar ≤ b0₂ ∧ pt₂.maxVar ≤ b0₂ ∧ vst₂.maxVar ≤ b0₂ ∧ md₂.maxVar ≤ b0₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L st₁ = evalSub s₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pt₁ = evalSub s₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vst₁ = evalSub s₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L md₁ = evalSub s₂ ρ L md₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L s0₁ = evalSub s₂ ρ L s0₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsBEx2 (max b0₁ (max s0₁.maxVar c₁.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
        dfsBEx2 (max b0₁ (max s0₁.maxVar (max c₁.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ c₁ p0 nm anc)
      (dfsBEx2 (max b0₂ (max s0₂.maxVar c₂.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
        dfsBEx2 (max b0₂ (max s0₂.maxVar (max c₂.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ c₂ p0 nm anc) := by
  have hT := walkTerms_maxVar_le spec
  let bx1 := max b0₁ (max s0₁.maxVar c₁.maxVar)
  let bx2 := max b0₂ (max s0₂.maxVar c₂.maxVar)
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun z hz =>
      hSpec z (Nat.le_trans hz hT.2.1) ρ L hC)
    (fun _ L _ => (evalLen_numConst 1024 _ L).trans (evalLen_numConst 1024 _ L).symm)
    fun {sb₁ sb₂ p0₁ nm₁ p0₂ nm₂} hsb1 hsb2 hp0 hnm => ?_
  have r1 t ht ρ L := evalSub_congr_env hsb1 t ht ρ L
  have r2 t ht ρ L := evalSub_congr_env hsb2 t ht ρ L
  exact dfsUpAt_l3_shape spec W_walk b0₁ b0₂ hb1 hb2
    (cgSpec hsb1 hsb2 (le_max2L hb1.1) (le_max2L hb2.1) hSpec)
    (cgEnv r1 r2 (le_max2L hb1.2.1) (le_max2L hb2.2.1) hk)
    (cgEnv r1 r2 (le_max2L hb1.2.2.1) (le_max2L hb2.2.2.1) hu)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.1) (le_max2L hb2.2.2.2.1) hv)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.1) (le_max2L hb2.2.2.2.2.1) hs)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.2.1) (le_max2L hb2.2.2.2.2.2.1) hp)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.2.2.1) (le_max2L hb2.2.2.2.2.2.2.1) hvs)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2.2.2.2.2) (le_max2L hb2.2.2.2.2.2.2.2) hmd)
    (cgEnv r1 r2 (le_max2R mL0) (le_max2R mL0) hs0)
    (cgEnv r1 r2 (le_max2R mR0) (le_max2R mR0) hc)
    hp0 hnm

/-- `SameArithShapeEnv` congruence for `dfsUpAt`. -/
theorem sameArithShapeEnv_dfsUpAt {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpAt spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁)
      (dfsUpAt spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂) := by
  have hT := walkTerms_maxVar_le spec
  let b1 := dfsUpBase spec k₁ u₁ v₁ st₁ pt₁ vst₁ md₁
  let b2 := dfsUpBase spec k₂ u₂ v₂ st₂ pt₂ vst₂ md₂
  have hb1P := dfsUpBase_props spec k₁ u₁ v₁ st₁ pt₁ vst₁ md₁
  have hb2P := dfsUpBase_props spec k₂ u₂ v₂ st₂ pt₂ vst₂ md₂
  refine ⟨⟨sameArithShapeEnv_dfsUpGuardBad spec hSpec hs hp hvs, fun ρ L hC => iffEq (hv ρ L hC) (hu ρ L hC)⟩,
   ⟨⟨fun ρ L hC => iffLt rfl (hs ρ L hC),
     ⟨fun ρ L hC => iffLt (hp ρ L hC) (hs ρ L hC),
      fun ρ L hC => iffLt (hvs ρ L hC) (congrArg (fun x => x * (x * x)) (hs ρ L hC))⟩⟩, ?_⟩⟩
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hSpec y (Nat.le_trans hy hT.2.1) ρ L hC)
    (fun _ L _ => (evalLen_numConst 8 _ L).trans (evalLen_numConst 8 _ L).symm)
    fun {sa₁ sa₂ s0₁ c₁ s0₂ c₂} hsa1 hsa2 hs0 hc => ?_
  have r1 t ht ρ L := evalSub_congr_env hsa1 t ht ρ L
  have r2 t ht ρ L := evalSub_congr_env hsa2 t ht ρ L
  exact dfsUpAt_l2_shape spec W_walk b1 b2 hb1P hb2P
    (cgSpec hsa1 hsa2 hb1P.1 hb2P.1 hSpec)
    (cgEnv r1 r2 hb1P.2.1 hb2P.2.1 hk) (cgEnv r1 r2 hb1P.2.2.1 hb2P.2.2.1 hu)
    (cgEnv r1 r2 hb1P.2.2.2.1 hb2P.2.2.2.1 hv) (cgEnv r1 r2 hb1P.2.2.2.2.1 hb2P.2.2.2.2.1 hs)
    (cgEnv r1 r2 hb1P.2.2.2.2.2.1 hb2P.2.2.2.2.2.1 hp)
    (cgEnv r1 r2 hb1P.2.2.2.2.2.2.1 hb2P.2.2.2.2.2.2.1 hvs)
    (cgEnv r1 r2 hb1P.2.2.2.2.2.2.2 hb2P.2.2.2.2.2.2.2 hmd) hs0 hc

/-- Introduces the active child-return branch of `dfsUpAt`. -/
def v0_dfsUpAt_intro_active (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) :
    V0ExtProof [.lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
      .lt s0T (walkQ spec), .lt cT (numConst 8),
      .lt p0T (walkQ spec), .lt nmT (numConst 1024), .lt ancT (dfsQ3 spec),
      dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT]
      [dfsUpAt spec W_walk kT uT vT sT pT vsT modeT] := by
  let b0 := dfsUpBase spec kT uT vT sT pT vsT modeT
  have hbP := dfsUpBase_props spec kT uT vT sT pT vsT modeT
  dsimp only [dfsUpAt]
  refine .orR₂ _ _ (.andR _ _
    (.andR _ _ (v0Ax (.lt .one sT) mh mh)
      (.andR _ _ (v0Ax (.lt pT sT) m1 mh)
        (v0Ax (.lt vsT (dfsCube sT)) m2 mh))) ?_)
  refine v0Cut1 (.lt .zero .one)
    (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => rfl) v0MemNil) ?_
  let b1 := max b0 (max s0T.maxVar cT.maxVar)
  let b2 := max b0 (max s0T.maxVar (max cT.maxVar (max p0T.maxVar nmT.maxVar)))
  have hL3 : V0ExtProof
      [.lt ancT (dfsQ3 spec), .lt .zero .one,
       dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT]
      [dfsBEx2 b2 (dfsQ3 spec) .one fun anc _ =>
        dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT anc] :=
    v0_dfsBEx2_intro b2 (dfsQ3 spec) .one ancT .zero
      (fun anc _ => dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT anc)
      fun hsE hx _ => dfsUpAt_inner_cong spec W_walk b2
        ⟨le_max2L hbP.1, le_max2L hbP.2.1, le_max2L hbP.2.2.1, le_max2L hbP.2.2.2.1,
         le_max2L hbP.2.2.2.2.1, le_max2L hbP.2.2.2.2.2.1, le_max2L hbP.2.2.2.2.2.2.1,
         le_max2L hbP.2.2.2.2.2.2.2,
         le_max2R (Nat.le_max_left _ _),
         le_max2R (le_max2R (Nat.le_max_left _ _)),
         le_max2R (le_max2R (le_max2R (Nat.le_max_left _ _))),
         le_max2R (le_max2R (le_max2R (Nat.le_max_right _ _)))⟩ hsE hx
  refine v0CutW _ hL3 (mc2 m8 mh (v0MemSing (mt8 m1))) ?_
  have hL2 : V0ExtProof
      [.lt p0T (walkQ spec), .lt nmT (numConst 1024),
       dfsBEx2 b2 (dfsQ3 spec) .one fun anc _ =>
         dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT anc]
      [dfsBEx2 b1 (walkQ spec) (numConst 1024) fun p0 nm =>
        dfsBEx2 (max b0 (max s0T.maxVar (max cT.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0 nm anc] :=
    v0_dfsBEx2_intro b1 (walkQ spec) (numConst 1024) p0T nmT
      (fun p0 nm =>
        dfsBEx2 (max b0 (max s0T.maxVar (max cT.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0 nm anc)
      fun {C s₁ s₂ _ _ _ _} hsE hp0 hnm =>
        let eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
          evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        dfsUpAt_l3_shape spec W_walk b0 b0 hbP hbP
          (fun y hy => hsE y (le_max2L (Nat.le_trans hy hbP.1)))
          (eqB kT (le_max2L hbP.2.1)) (eqB uT (le_max2L hbP.2.2.1)) (eqB vT (le_max2L hbP.2.2.2.1))
          (eqB sT (le_max2L hbP.2.2.2.2.1)) (eqB pT (le_max2L hbP.2.2.2.2.2.1))
          (eqB vsT (le_max2L hbP.2.2.2.2.2.2.1)) (eqB modeT (le_max2L hbP.2.2.2.2.2.2.2))
          (eqB s0T (le_max2R (Nat.le_max_left _ _)))
          (eqB cT (le_max2R (Nat.le_max_right _ _))) hp0 hnm
  refine v0CutW _ hL2 (mc2 m7 m8 (v0MemSing mh)) ?_
  have hL1 : V0ExtProof
      [.lt s0T (walkQ spec), .lt cT (numConst 8),
       dfsBEx2 b1 (walkQ spec) (numConst 1024) fun p0 nm =>
         dfsBEx2 (max b0 (max s0T.maxVar (max cT.maxVar (max p0.maxVar nm.maxVar))))
           (dfsQ3 spec) .one fun anc _ =>
           dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0 nm anc]
      [dfsBEx2 b0 (walkQ spec) (numConst 8) fun s0 c =>
        dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
          dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
            (dfsQ3 spec) .one fun anc _ =>
            dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc] :=
    v0_dfsBEx2_intro b0 (walkQ spec) (numConst 8) s0T cT
      (fun s0 c =>
        dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
          dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
            (dfsQ3 spec) .one fun anc _ =>
            dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc)
      fun {C sa₁ sa₂ _ _ _ _} hsE hs0 hc =>
        let eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
          evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        dfsUpAt_l2_shape spec W_walk b0 b0 hbP hbP
          (fun y hy => hsE y (Nat.le_trans hy hbP.1))
          (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2.1)
          (eqB sT hbP.2.2.2.2.1) (eqB pT hbP.2.2.2.2.2.1)
          (eqB vsT hbP.2.2.2.2.2.2.1) (eqB modeT hbP.2.2.2.2.2.2.2) hs0 hc
  exact v0WL hL1 (mc2 m6 m7 (v0MemSing mh))

/-- Eliminates `dfsUpAt` into either the self-loop branch or fresh `(s0, c, p0, nm, anc)` above `bound`. -/
def v0_dfsUpAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) (bound : Nat)
    (hLoop : V0ExtProof (dfsUpGuardBad spec sT pT vsT :: .eq vT uT :: Γ) Δ)
    (hActive : ∀ s0 c p0 nm anc : Nat,
      bfvBMax spec < s0 → bound < s0 → s0 < c → c < p0 → p0 < nm → nm < anc →
      V0ExtProof (.lt .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
        .lt (.var s0) (walkQ spec) :: .lt (.var c) (numConst 8) ::
        .lt (.var p0) (walkQ spec) :: .lt (.var nm) (numConst 1024) ::
        .lt (.var anc) (dfsQ3 spec) ::
        dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc) :: Γ) Δ) :
    V0ExtProof (dfsUpAt spec W_walk kT uT vT sT pT vsT modeT :: Γ) Δ := by
  let b0 := dfsUpBase spec kT uT vT sT pT vsT modeT
  have hbP := dfsUpBase_props spec kT uT vT sT pT vsT modeT
  dsimp only [dfsUpAt]
  refine .orL _ _ (v0AndL _ _ hLoop) ?_
  refine v0AndL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0WL (Γ := [dfsBEx2 b0 (walkQ spec) (numConst 8) fun s0 c =>
        dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
          dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
            (dfsQ3 spec) .one fun anc _ =>
            dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc,
      .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT)] ++ Γ) ?_ (mc4 m3 m2 mh m1 fun φ hφ => .tail _ (mt2 (mt1 hφ)))
  refine v0_dfsBEx2_elim b0 (walkQ spec) (numConst 8)
    (fun s0 c =>
      dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
        dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc)
    bound
    (fun {C sa₁ sa₂ _ _ _ _} hsE hs0 hc =>
      let eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
        evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      dfsUpAt_l2_shape spec W_walk b0 b0 hbP hbP
        (fun y hy => hsE y (Nat.le_trans hy hbP.1))
        (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2.1)
        (eqB sT hbP.2.2.2.2.1) (eqB pT hbP.2.2.2.2.2.1)
        (eqB vsT hbP.2.2.2.2.2.2.1) (eqB modeT hbP.2.2.2.2.2.2.2) hs0 hc)
    fun s0 c hs0B hs0 hc => v0Pull2 ?_
  let b1 := max b0 (max (NumTerm.var s0).maxVar (NumTerm.var c).maxVar)
  refine v0_dfsBEx2_elim b1 (walkQ spec) (numConst 1024)
    (fun p0 nm =>
      dfsBEx2 (max b0 (max (NumTerm.var s0).maxVar (max (NumTerm.var c).maxVar
        (max p0.maxVar nm.maxVar))))
        (dfsQ3 spec) .one fun anc _ =>
        dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT (.var s0) (.var c) p0 nm anc)
    c
    (fun {C sb₁ sb₂ _ _ _ _} hsE hp0 hnm =>
      let eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
        evalSub_congr_maxVar sb₁ sb₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      dfsUpAt_l3_shape spec W_walk b0 b0 hbP hbP
        (fun y hy => hsE y (le_max2L (Nat.le_trans hy hbP.1)))
        (eqB kT (le_max2L hbP.2.1)) (eqB uT (le_max2L hbP.2.2.1)) (eqB vT (le_max2L hbP.2.2.2.1))
        (eqB sT (le_max2L hbP.2.2.2.2.1)) (eqB pT (le_max2L hbP.2.2.2.2.2.1))
        (eqB vsT (le_max2L hbP.2.2.2.2.2.2.1)) (eqB modeT (le_max2L hbP.2.2.2.2.2.2.2))
        (eqB (.var s0) (le_max2R (Nat.le_max_left _ _)))
        (eqB (.var c) (le_max2R (Nat.le_max_right _ _))) hp0 hnm)
    fun p0 nm _ hp0 hnm => v0Pull2 ?_
  let b2 := max b0 (max (NumTerm.var s0).maxVar
    (max (NumTerm.var c).maxVar (max (NumTerm.var p0).maxVar (NumTerm.var nm).maxVar)))
  refine v0_dfsBEx2_elim b2 (dfsQ3 spec) .one
    (fun anc _ => dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT
      (.var s0) (.var c) (.var p0) (.var nm) anc)
    nm
    (fun hsE hanc _ => dfsUpAt_inner_cong spec W_walk b2
      ⟨le_max2L hbP.1, le_max2L hbP.2.1, le_max2L hbP.2.2.1, le_max2L hbP.2.2.2.1,
       le_max2L hbP.2.2.2.2.1, le_max2L hbP.2.2.2.2.2.1, le_max2L hbP.2.2.2.2.2.2.1,
       le_max2L hbP.2.2.2.2.2.2.2,
       le_max2R (Nat.le_max_left _ _),
       le_max2R (le_max2R (Nat.le_max_left _ _)),
       le_max2R (le_max2R (le_max2R (Nat.le_max_left _ _))),
       le_max2R (le_max2R (le_max2R (Nat.le_max_right _ _)))⟩ hsE hanc)
    fun anc _ _ hanc _ => ?_
  have hs0' : bfvBMax spec < s0 := Nat.lt_of_le_of_lt hbP.1 hs0B
  exact v0WL (hActive s0 c p0 nm anc hs0' hs0 hc hp0 hnm hanc) (v0MemCons m7 (mc4 m8 (mt8 m1) m5 m6 (mc4 m3 m4 mh
    m2 fun φ hφ => .tail _ (mt8 (mt1 hφ)))))
private theorem sat_add_lt_mul8 (c p0 s0 pT : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt c (numConst 6)))
    (h2 : satArithAtomP ρ L (.lt p0 s0))
    (h3 : satArithAtomP ρ L (.eq pT (.add (.mul c s0) p0))) :
    satArithAtomP ρ L (.lt (.add pT s0) (.mul s0 (numConst 8))) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
  rw [evalLen_numConst] at h1 ⊢
  have hc5 : c.evalLen ρ L ≤ 5 := by omega
  have hcs : c.evalLen ρ L * s0.evalLen ρ L ≤ 5 * s0.evalLen ρ L := Nat.mul_le_mul_right _ hc5
  omega
private theorem sat_lt_add_s0_q (pT s0 sT qT : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt (.add pT s0) (.mul s0 (numConst 8))))
    (h2 : satArithAtomP ρ L (.eq sT (.mul s0 (numConst 8))))
    (h3 : satArithAtomP ρ L (.lt sT qT)) :
    satArithAtomP ρ L (.lt (.add pT s0) qT) := by
  dsimp only [satArithAtomP] at h1 h2 h3 ⊢
  omega
private theorem sat_nm_cube_lt_q3 (nm anc s0 sT qT : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt (.add (.mul nm (dfsCube s0)) anc)
      (.mul (numConst 512) (dfsCube s0))))
    (h2 : satArithAtomP ρ L (.eq sT (.mul s0 (numConst 8))))
    (h3 : satArithAtomP ρ L (.lt sT qT)) :
    satArithAtomP ρ L (.lt (.add (.mul nm (dfsCube s0)) anc) (.mul qT (.mul qT qT))) := by
  dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 h3 ⊢
  rw [evalLen_numConst] at h1 h2
  have hEq512 : 512 * (s0.evalLen ρ L * (s0.evalLen ρ L * s0.evalLen ρ L)) =
      (s0.evalLen ρ L * 8) * ((s0.evalLen ρ L * 8) * (s0.evalLen ρ L * 8)) := by ring_nf
  rw [← h2] at hEq512
  have hCube : sT.evalLen ρ L * (sT.evalLen ρ L * sT.evalLen ρ L) ≤
      qT.evalLen ρ L * (qT.evalLen ρ L * qT.evalLen ρ L) :=
    Nat.mul_le_mul (Nat.le_of_lt h3) (Nat.mul_le_mul (Nat.le_of_lt h3) (Nat.le_of_lt h3))
  omega
private theorem sat_s0_add_p0_lt_q (p0 s0 sT qT : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt p0 s0))
    (h2 : satArithAtomP ρ L (.eq sT (.mul s0 (numConst 8))))
    (h3 : satArithAtomP ρ L (.lt sT qT)) :
    satArithAtomP ρ L (.lt (.add s0 p0) qT) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
  rw [evalLen_numConst] at h2
  omega
private theorem dfsUpAt_rewV_shape (spec : BFVSpec) (W_walk : Nat)
    (kT uT vExpr sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) (v : Nat) :
    SameArithShapeEnv [.eq (.var v) vExpr] NumTerm.var NumTerm.var
      (dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT s0T cT p0T nmT ancT)
      (dfsUpInnerBody spec W_walk kT uT (.var v) sT pT vsT modeT s0T cT p0T nmT ancT) :=
  sameArithShapeEnv_dfsUpInnerBody spec W_walk specEq subEq subEq
    (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm) subEq subEq subEq subEq subEq subEq subEq subEq subEq
private def dfsUpAt_finishActive {Γ Γ' Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT sT pT vsT modeT s0T cT p0T nmT ancT vExpr : NumTerm) (bound : Nat)
    (hSub : ∀ φ ∈ Γ, φ ∈ Γ')
    (h1s : .lt .one sT ∈ Γ') (hps : .lt pT sT ∈ Γ') (hvss : .lt vsT (dfsCube sT) ∈ Γ')
    (hs0L : .lt s0T (walkQ spec) ∈ Γ') (hcL : .lt cT (numConst 8) ∈ Γ')
    (hp0L : .lt p0T (walkQ spec) ∈ Γ') (hnmL : .lt nmT (numConst 1024) ∈ Γ')
    (hancL : .lt ancT (dfsQ3 spec) ∈ Γ')
    (hvLt : V0ExtProof Γ' [.lt vExpr (dfsV spec)])
    (hBody : V0ExtProof Γ' [dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT
      s0T cT p0T nmT ancT])
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT :: Γ) Δ) :
    V0ExtProof Γ' Δ := by
  refine v0Cut1 (.lt vExpr (dfsV spec)) hvLt ?_
  refine v0Cut1 (dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT s0T cT p0T nmT ancT)
    (v0WL hBody fun _ hx => .tail _ hx) ?_
  refine v0LetTerm vExpr bound fun v hv => ?_
  refine v0EqLtCut (.var v) vExpr (dfsV spec) mh m2 ?_
  have hRewV : V0ExtProof
      [.eq (.var v) vExpr,
       dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT s0T cT p0T nmT ancT]
      [dfsUpInnerBody spec W_walk kT uT (.var v) sT pT vsT modeT s0T cT p0T nmT ancT] :=
    (v0ShapeEqCond [.eq (.var v) vExpr] (fun _ hφ => List.mem_singleton.mp hφ ▸ rfl) _ _
      (dfsUpAt_rewV_shape spec W_walk kT uT vExpr sT pT vsT modeT s0T cT p0T nmT ancT v)).1
  refine v0CutW (dfsUpInnerBody spec W_walk kT uT (.var v) sT pT vsT modeT s0T cT p0T nmT ancT)
    hRewV (v0MemCons m1 (v0MemSing m2)) ?_
  refine v0CutW (dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT)
    (v0_dfsUpAt_intro_active spec W_walk kT uT (.var v) sT pT vsT modeT s0T cT p0T nmT ancT)
    (mc4 (mt4 (mt1 h1s)) (mt4 (mt1 hps)) (mt4 (mt1 hvss)) (mt4 (mt1 hs0L)) (mc4 (mt4 (mt1 hcL)) (mt4 (mt1 hp0L))
      (mt4 (mt1 hnmL)) (mt4 (mt1 hancL)) (v0MemSing mh))) ?_
  exact v0WL (h v hv) (mc2 m2 mh fun φ hφ => .tail _ (mt4 (mt1 (hSub φ hφ))))

/-- Totality of `dfsUpAt` under `multiRunForm`, `kT < M`, `uT < V_dfs`, and `1 ≤ modeT < 3`. -/
def v0_dfsUpAt_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT sT pT vsT modeT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ) (huLt : .lt uT (dfsV spec) ∈ Γ)
    (hsLt : .lt sT (walkQ spec) ∈ Γ)
    (hmGe : .le .one modeT ∈ Γ) (hmLt : .lt modeT (numConst 3) ∈ Γ)
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0_dfsUpGuard_dichotomy spec sT pT vsT bound hsLt ?_ fun s0 hs0 => ?_
  · refine v0LetTerm uT bound fun v hv => ?_
    refine v0EqLtCut (.var v) uT (dfsV spec) mh (mt2 huLt) ?_
    refine v0Cut1 (dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT)
      (.orR₁ _ _ (.andR _ _
        (v0Ax (dfsUpGuardBad spec sT pT vsT) m2 mh)
        (v0Ax (.eq (.var v) uT) m1 mh))) ?_
    exact v0WL (h v hv) (mc2 m1 mh fun _ hx => .tail _ (mt2 (mt1 hx)))
  · refine v0_dfsUpDecomp_tot spec sT pT vsT modeT (.var s0) s0 m4 m3
      m1 m2 (mt4 (mt1 hmGe)) (mt4 (mt1 hmLt))
      fun c p0 nm anc hc hp0 hnm hanc => ?_
    have hSub0 : ∀ φ ∈ Γ, φ ∈
        (.lt (.var c) (numConst 8) :: .lt (.var p0) (walkQ spec) ::
         .lt (.var nm) (numConst 1024) :: .lt (.var anc) (dfsQ3 spec) ::
         dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) ::
         .lt .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
         .lt (.var s0) (walkQ spec) :: .eq sT (.mul (.var s0) (numConst 8)) :: Γ) :=
      fun _ hx => .tail _ (mt8 (mt1 hx))
    refine v0OrLtLe (.var c) (numConst 6) ?_ ?_
    · refine v0OrLtLe (.var nm) (numConst 512) ?_ ?_
      · refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc),
            .lt (.var nm) (numConst 512), .lt (.var c) (numConst 6),
            .lt (.var c) (numConst 8), .lt (.var p0) (walkQ spec),
            .lt (.var nm) (numConst 1024), .lt (.var anc) (dfsQ3 spec),
            .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
            .lt (.var s0) (walkQ spec), .eq sT (.mul (.var s0) (numConst 8))] ++ Γ) ?_ (mc4 m6 mh m1 m2 (mc4 m3 m4
              m5 (by v0in) (mc4 (by v0in) (by v0in) (by v0in) (by v0in) fun φ hφ => .tail _ (mt1 (hSub0 φ hφ)))))
        refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) anc
          fun om hom => ?_
        refine v0CutW (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
          (v0_dfsUpDecomp_intro sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) (.var om))
          (by v0m) ?_
        refine v0Cut1 (.lt (.add pT (.var s0)) (.mul (.var s0) (numConst 8)))
          (v0Arith3 (.lt (.var c) (numConst 6)) (.lt (.var p0) (.var s0))
            (.eq pT (.add (.mul (.var c) (.var s0)) (.var p0)))
            (.lt (.add pT (.var s0)) (.mul (.var s0) (numConst 8))) rfl rfl rfl rfl
            (sat_add_lt_mul8 (.var c) (.var p0) (.var s0) pT)
            (by v0in) (by v0in) (by v0in) mh) ?_
        refine v0Cut1 (.lt (.add pT (.var s0)) (walkQ spec))
          (v0Arith3 (.lt (.add pT (.var s0)) (.mul (.var s0) (numConst 8)))
            (.eq sT (.mul (.var s0) (numConst 8))) (.lt sT (walkQ spec))
            (.lt (.add pT (.var s0)) (walkQ spec)) rfl rfl rfl rfl
            (sat_lt_add_s0_q pT (.var s0) sT (walkQ spec))
            mh (by v0in) (by v0in) mh) ?_
        refine v0CutW (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc))
            (.mul (numConst 512) (dfsCube (.var s0))))
          (v0_pair_lt (.var nm) (.var anc) (numConst 512) (dfsCube (.var s0))) (by v0m) ?_
        refine v0Cut1 (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) (dfsQ3 spec))
          (v0Arith3 (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc))
              (.mul (numConst 512) (dfsCube (.var s0))))
            (.eq sT (.mul (.var s0) (numConst 8))) (.lt sT (walkQ spec))
            (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) (dfsQ3 spec))
            rfl rfl rfl rfl
            (sat_nm_cube_lt_q3 (.var nm) (.var anc) (.var s0) sT (walkQ spec))
            mh (by v0in) (by v0in) mh) ?_
        let vE := dfsPack spec sT (.add pT (.var s0))
          (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) .zero
        exact dfsUpAt_finishActive spec W_walk kT uT sT pT vsT modeT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc) vE bound
          (fun _ hφ => mt4 (mt8 (mt8 (mt2 (mt1 hφ))))) (mt8 (mt8 m2)) (mt8 (mt8 m3)) (mt8 (mt8 m4))
          (mt8 (mt8 m5)) (mt8 m6) (mt8 m7) (mt8 m8) (mt8 (mt8 m1))
          (v0Cut1 (.lt .zero (numConst 3))
            (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => rfl) v0MemNil)
            (v0WL (v0_dfsPack_lt spec sT (.add pT (.var s0))
                (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) .zero) (mc3 (mt8 (mt8 (mt8 hsLt))) m3 m1
                  (v0MemSing mh))))
          (.andR _ _
            (v0Ax (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
              m4 mh)
            (.orR₁ _ _ (.andR _ _
              (v0Ax (.lt (.var c) (numConst 6)) (mt8 m5) mh)
              (.orR₁ _ _ (.andR _ _
                (v0Ax (.lt (.var nm) (numConst 512)) (mt8 m4) mh)
                (v0EqRefl vE))))))
          h
      · exact dfsUpAt_finishActive spec W_walk kT uT sT pT vsT modeT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc) uT bound
          (fun _ hx => .tail _ (mt1 (hSub0 _ hx))) m7 m8 (mt8 m1) (mt8 m2) m2 m3 m4 m5
          (v0Ax (.lt uT (dfsV spec)) (mt2 (hSub0 _ huLt)) mh)
          (.andR _ _
            (v0Ax (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
              m6 mh)
            (.orR₁ _ _ (.andR _ _
              (v0Ax (.lt (.var c) (numConst 6)) m1 mh)
              (.orR₂ _ _ (.andR _ _
                (v0Ax (.le (numConst 512) (.var nm)) mh mh)
                (v0EqRefl uT))))))
          h
    · refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc),
          .le (numConst 6) (.var c), .lt (.var c) (numConst 8), .lt (.var p0) (walkQ spec),
          .lt (.var nm) (numConst 1024), .lt (.var anc) (dfsQ3 spec),
          .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
          .lt (.var s0) (walkQ spec), .eq sT (.mul (.var s0) (numConst 8))] ++ Γ) ?_ (mc3 m5 mh m1 (mc4 m2 m3 m4
            m6 (mc4 m7 m8 (mt8 m1) (mt8 m2) fun φ hφ => .tail _ (hSub0 φ hφ))))
      refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) anc
        fun om hom => ?_
      refine v0CutW (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
        (v0_dfsUpDecomp_intro sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) (.var om))
        (by v0m) ?_
      refine v0Cut1 (.lt (.add (.var s0) (.var p0)) (walkQ spec))
        (v0Arith3 (.lt (.var p0) (.var s0)) (.eq sT (.mul (.var s0) (numConst 8)))
          (.lt sT (walkQ spec)) (.lt (.add (.var s0) (.var p0)) (walkQ spec)) rfl rfl rfl rfl
          (sat_s0_add_p0_lt_q (.var p0) (.var s0) sT (walkQ spec)) m2 m1 (mt8 (mt8 (mt2 hsLt)))
          mh) ?_
      refine v0_dfsPopGateAt_tot spec W_walk kT (.var s0) (.var p0) (.var anc) (.var nm)
        (max bound om + 1) (mt8 (mt8 (mt2 (mt1 hRun)))) (mt8 (mt8 (mt2 (mt1 hkLt)))) mh (mt8 (mt8 m1)) (mt8 m3)
        (mt8 m5)
        fun vp _ => ?_
      exact dfsUpAt_finishActive spec W_walk kT uT sT pT vsT modeT
        (.var s0) (.var c) (.var p0) (.var nm) (.var anc) (.var vp) bound
        (fun _ hφ => mt4 (mt8 (mt8 (mt1 hφ)))) (mt8 m8) (mt8 (mt8 m1)) (mt8 (mt8 m2)) (mt8 (mt8 m3)) (mt8 m4)
        (mt8 m5) (mt8 m6) (mt8 m7)
        (v0Ax (.lt (.var vp) (dfsV spec)) mh mh)
        (.andR _ _
          (v0Ax (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
            m3 mh)
          (.orR₂ _ _ (.andR _ _
            (v0Ax (.le (numConst 6) (.var c)) (mt8 m3) mh)
            (v0Ax (dfsPopGateAt spec W_walk kT (.var vp) (.var s0) (.var p0) (.var anc) (.var nm))
              m1 mh))))
        h
private theorem dfsUpAt_step2_rew_shape (spec : BFVSpec) (W_walk : Nat)
    (kT uT v₂ sT pT s0₁ c₁ p0₁ nm₁ anc₁ s0₂ c₂ p0₂ nm₂ anc₂ : NumTerm) :
    SameArithShapeEnv
      [.eq s0₁ s0₂, .eq c₁ c₂, .eq p0₁ p0₂, .eq nm₁ nm₂, .eq anc₁ anc₂]
      NumTerm.var NumTerm.var
      (dfsUpStepCase spec W_walk kT uT v₂ sT pT s0₂ c₂ p0₂ nm₂ anc₂)
      (dfsUpStepCase spec W_walk kT uT v₂ sT pT s0₁ c₁ p0₁ nm₁ anc₁) :=
  (sameArithShapeEnv_dfsUpInnerBody (vst₁ := .zero) (vst₂ := .zero) (md₁ := .zero) (md₂ := .zero)
    spec W_walk specEq subEq subEq subEq subEq subEq subEq subEq
    (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m1)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m2)).symm)
    (fun _ _ hsat =>
      (of_decide_eq_true (hsat _ m3)).symm)
    (fun _ _ hsat =>
      (of_decide_eq_true (hsat _ m4)).symm)).2
private theorem mem_eq5_isArith (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : NumTerm) :
    ∀ γ ∈ ([.eq a₁ a₂, .eq b₁ b₂, .eq c₁ c₂, .eq d₁ d₂, .eq e₁ e₂] : List SigmaB0Form),
      γ.isArithAtom = true := by
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | h1
  · rfl
  · rcases List.mem_cons.mp h1 with rfl | h2
    · rfl
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · rcases List.mem_cons.mp h3 with rfl | h4
        · rfl
        · rcases List.mem_singleton.mp h4 with rfl
          rfl

private def dfsUpAt_guard_contra_in {Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT v sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) (bound : Nat) :
    V0ExtProof [dfsUpInnerBody spec W_walk kT uT v sT pT vsT modeT s0T cT p0T nmT ancT,
      dfsUpGuardBad spec sT pT vsT, .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT)] Δ := by
  dsimp only [dfsUpInnerBody]
  refine v0AndL _ _ ?_
  refine v0_dfsUpDecomp_elim sT pT vsT modeT s0T cT p0T nmT ancT bound fun _ _ => ?_
  exact v0WL (v0_dfsUpGuard_contra spec sT pT vsT s0T) (by v0m)

/-- Functionality of `dfsUpAt` under `multiRunForm`, `kT < M`, and `sT < Q`. -/
def v0_dfsUpAt_fun (spec : BFVSpec) (W_walk : Nat)
    (kT uT v₁ v₂ sT pT vsT modeT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt sT (walkQ spec),
      dfsUpAt spec W_walk kT uT v₁ sT pT vsT modeT,
      dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT]
      [.eq v₁ v₂] := by
  refine v0WL (Γ := [dfsUpAt spec W_walk kT uT v₁ sT pT vsT modeT,
      dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
  refine v0_dfsUpAt_elim spec W_walk kT uT v₁ sT pT vsT modeT 0 ?_
    fun s0₁ c₁ p0₁ nm₁ anc₁ _ _ _ _ _ hanc1 => ?_
  · refine v0WL (Γ := [dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT,
        dfsUpGuardBad spec sT pT vsT, .eq v₁ uT]) ?_ (by v0m)
    refine v0_dfsUpAt_elim spec W_walk kT uT v₂ sT pT vsT modeT 0 ?_
      fun s0₂ c₂ p0₂ nm₂ anc₂ _ _ _ _ _ _ => ?_
    · exact v0EqTransR v₁ v₂ uT m3 m1 mh
    · exact v0WL (dfsUpAt_guard_contra_in spec W_walk kT uT v₂ sT pT vsT modeT
        (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂) anc₂) (by v0m)
  · refine v0WL (Γ := [dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT,
        dfsUpInnerBody spec W_walk kT uT v₁ sT pT vsT modeT
          (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
        .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
        multiRunForm (walkJobSpec spec) W_walk,
        .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
    refine v0_dfsUpAt_elim spec W_walk kT uT v₂ sT pT vsT modeT anc₁ ?_
      fun s0₂ c₂ p0₂ nm₂ anc₂ _ _ _ _ _ hanc2 => ?_
    · exact v0WL (dfsUpAt_guard_contra_in spec W_walk kT uT v₁ sT pT vsT modeT
        (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁) anc₁) (by v0m)
    · refine v0WL (Γ := [dfsUpInnerBody spec W_walk kT uT v₂ sT pT vsT modeT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          dfsUpInnerBody spec W_walk kT uT v₁ sT pT vsT modeT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
      dsimp only [dfsUpInnerBody]
      refine v0AndL _ _ ?_
      refine v0WL (Γ := [.and (dfsUpDecompForm sT pT vsT modeT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁))
            (dfsUpStepCase spec W_walk kT uT v₁ sT pT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)),
          dfsUpDecompForm sT pT vsT modeT (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
      refine v0AndL _ _ ?_
      refine v0CutW (.and (.eq (.var s0₁) (.var s0₂))
          (.and (.eq (.var c₁) (.var c₂))
            (.and (.eq (.var p0₁) (.var p0₂))
              (.and (.eq (.var nm₁) (.var nm₂)) (.eq (.var anc₁) (.var anc₂))))))
        (v0_dfsUpDecomp_fun sT pT vsT modeT
          (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)
          (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂)) (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
        (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))))
      refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          .eq (.var s0₁) (.var s0₂), .eq (.var c₁) (.var c₂), .eq (.var p0₁) (.var p0₂),
          .eq (.var nm₁) (.var nm₂), .eq (.var anc₁) (.var anc₂),
          dfsUpStepCase spec W_walk kT uT v₁ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
      refine v0_dfsUpDecomp_elim sT pT vsT modeT
        (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁) anc₂ fun _ _ => ?_
      refine v0Cut1 (.lt (.add (.var s0₁) (.var p0₁)) (walkQ spec))
        (v0Arith3 (.lt (.var p0₁) (.var s0₁)) (.eq sT (.mul (.var s0₁) (numConst 8)))
          (.lt sT (walkQ spec)) (.lt (.add (.var s0₁) (.var p0₁)) (walkQ spec))
          rfl rfl rfl rfl
          (sat_s0_add_p0_lt_q (.var p0₁) (.var s0₁) sT (walkQ spec))
          (by v0in) (by v0in) (by v0in) mh) ?_
      have hStep2Rew : V0ExtProof
          ([.eq (.var s0₁) (.var s0₂), .eq (.var c₁) (.var c₂), .eq (.var p0₁) (.var p0₂),
            .eq (.var nm₁) (.var nm₂), .eq (.var anc₁) (.var anc₂)] ++
            [dfsUpStepCase spec W_walk kT uT v₂ sT pT
              (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂)])
          [dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)] :=
        (v0ShapeEqCond _ (mem_eq5_isArith _ _ _ _ _ _ _ _ _ _) _ _
          (dfsUpAt_step2_rew_shape spec W_walk kT uT v₂ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂))).1
      refine v0CutW (dfsUpStepCase spec W_walk kT uT v₂ sT pT
          (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁))
        hStep2Rew (by v0m) ?_
      refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₁ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt (.add (.var s0₁) (.var p0₁)) (walkQ spec)]) ?_ (by v0m)
      dsimp only [dfsUpStepCase]
      refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
      · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
        · refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₂ sT pT
                (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
              .lt (.var c₁) (numConst 6), .lt (.var nm₁) (numConst 512),
              .eq v₁ (dfsPack spec sT (.add pT (.var s0₁))
                (.add (.mul (.var nm₁) (dfsCube (.var s0₁))) (.var anc₁)) .zero)]) ?_ (by v0m)
          dsimp only [dfsUpStepCase]
          refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
          · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
            · exact v0EqTransR v₁ v₂ _
                m5 m1 mh
            · exact v0BotLtLe (.var nm₁) (numConst 512)
                m4 mh
          · exact v0BotLtLe (.var c₁) (numConst 6) m2 mh
        · refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₂ sT pT
                (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
              .lt (.var c₁) (numConst 6), .le (numConst 512) (.var nm₁),
              .eq v₁ uT]) ?_ (by v0m)
          dsimp only [dfsUpStepCase]
          refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
          · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
            · exact v0BotLtLe (.var nm₁) (numConst 512) mh m4
            · exact v0EqTransR v₁ v₂ uT
                m5 m1 mh
          · exact v0BotLtLe (.var c₁) (numConst 6) m2 mh
      · refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₂ sT pT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
            .le (numConst 6) (.var c₁),
            dfsPopGateAt spec W_walk kT v₁ (.var s0₁) (.var p0₁) (.var anc₁) (.var nm₁),
            multiRunForm (walkJobSpec spec) W_walk,
            .lt kT (walkM spec), .lt (.add (.var s0₁) (.var p0₁)) (walkQ spec)]) ?_ (by v0m)
        dsimp only [dfsUpStepCase]
        refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
        · exact v0BotLtLe (.var c₁) (numConst 6) mh m2
        · exact v0WL (v0_dfsPopGateAt_fun spec W_walk kT v₁ v₂
            (.var s0₁) (.var p0₁) (.var anc₁) (.var nm₁)) (by v0m)

/-! ## Section 2: Multi-Job `DFS` Specification `dfsJobSpec`, `vl_bfv_dfs`, & Persistence -/

/-- Packed initial state `(s = 1, p = 0, vs = 0, mode = 0)` for every `DFS` job `k < M`. -/
def dfsInitPack (spec : BFVSpec) : NumTerm :=
  dfsPack spec .one .zero .zero .zero

/-- `(dfsInitPack spec).maxVar ≤ bfvBMax spec`. -/
theorem dfsInitPack_maxVar_le (spec : BFVSpec) :
    (dfsInitPack spec).maxVar ≤ bfvBMax spec := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsInitPack, dfsPack, NumTerm.maxVar]
  rw [maxVar_numConst 3]
  omega

/-- `dfsInitPack` preserves absence of string variable `Z`. -/
theorem dfsInitPack_hasStrVar (spec : BFVSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
    (dfsInitPack spec).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsInitPack, dfsPack, NumTerm.hasStrVar]
  simp [hQ, hQ3, numConst_hasStrVar]
private theorem sat_init_vPos_q (spec : BFVSpec) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt .zero (dfsV spec))) :
    satArithAtomP ρ L (.lt .one (walkQ spec)) := by
  dsimp only [satArithAtomP, dfsV, dfsQ3, walkQ, NumTerm.evalLen] at h1 ⊢
  rw [evalLen_numConst] at h1 ⊢
  rcases Nat.eq_zero_or_pos (spec.aTerm.evalLen ρ L) with ha0 | hap
  · rw [ha0] at h1; simp at h1
  · have : 1 ≤ spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L) :=
      Nat.mul_le_mul hap (Nat.mul_le_mul hap hap)
    omega
private theorem sat_lt_one_zero (t : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt .one t)) :
    satArithAtomP ρ L (.lt .zero t) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega
private theorem sat_lt_one_q3 (spec : BFVSpec) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt .one (walkQ spec))) :
    satArithAtomP ρ L (.lt .zero (dfsQ3 spec)) := by
  dsimp only [satArithAtomP, dfsQ3, NumTerm.evalLen] at h1 ⊢
  exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
private theorem sat_aPos_vPos (spec : BFVSpec) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt .zero spec.aTerm)) :
    satArithAtomP ρ L (.lt .zero (dfsV spec)) := by
  dsimp only [satArithAtomP, dfsV, dfsQ3, walkQ, NumTerm.evalLen] at h1 ⊢
  simp only [evalLen_numConst]
  have hq : 0 < 16 * (spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos h1 (Nat.mul_pos h1 h1))
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq hq) (Nat.mul_pos hq (Nat.mul_pos hq hq))) (by omega)

/-- `V⁰` bound `dfsInitPack spec < dfsV spec` from `0 < dfsV spec`. -/
def v0_dfsInitPack_lt_of_vPos (spec : BFVSpec) :
    V0ExtProof [.lt .zero (dfsV spec)] [.lt (dfsInitPack spec) (dfsV spec)] := by
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt .zero (dfsV spec)) (.lt .one (walkQ spec)) rfl rfl
      (sat_init_vPos_q spec) mh mh) ?_
  refine v0Cut1 (.lt .zero (walkQ spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (walkQ spec)) rfl rfl
      (sat_lt_one_zero (walkQ spec)) mh mh) ?_
  refine v0Cut1 (.lt .zero (dfsQ3 spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (dfsQ3 spec)) rfl rfl
      (sat_lt_one_q3 spec) m1 mh) ?_
  refine v0Cut1 (.lt .zero (numConst 3))
    (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => rfl) v0MemNil) ?_
  exact v0WL (v0_dfsPack_lt spec .one .zero .zero .zero) (mc3 m3 m2 m1 (v0MemSing mh))

/-- `V⁰` bound `dfsInitPack spec < dfsV spec` from `0 < a`. -/
def v0_dfsInitPack_lt_of_aPos (spec : BFVSpec) :
    V0ExtProof [.lt .zero spec.aTerm] [.lt (dfsInitPack spec) (dfsV spec)] :=
  v0Cut1 (.lt .zero (dfsV spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .zero (dfsV spec)) rfl rfl
      (sat_aPos_vPos spec) mh mh)
    (v0WL (v0_dfsInitPack_lt_of_vPos spec) (v0MemSing mh))

/-- Base variable index above both `bfvBMax spec` and `(multiRunForm (walkJobSpec spec) W_walk).maxVar`. -/
def dfsJobBase (spec : BFVSpec) (W_walk : Nat) : Nat :=
  max (bfvBMax spec) (multiRunForm (walkJobSpec spec) W_walk).maxVar

/-- Inner 3-way dispatch of `DFS` step on unpacked `(sT, pT, vsT, modeT)`. -/
def dfsStepInnerCase (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) : SigmaB0Form :=
  .and (.eq uT (dfsPack spec sT pT vsT modeT))
    (.or (.and (.eq modeT .zero) (dfsDownAt spec W_walk kT uT vT sT pT vsT))
      (.or (.and (.lt .zero modeT)
            (.and (.lt .one sT) (dfsUpAt spec W_walk kT uT vT sT pT vsT modeT)))
           (.and (.lt .zero modeT) (.and (.le sT .one) (.eq vT uT)))))

/-- `SameArithShapeEnv` congruence for `dfsStepInnerCase`. -/
theorem sameArithShapeEnv_dfsStepInnerCase {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepInnerCase spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁)
      (dfsStepInnerCase spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hSpec y (Nat.le_trans hy hT.2.1) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy =>
      hSpec y (Nat.le_trans hy hDT.1) ρ L hC
  refine ⟨fun ρ L hC => by
      have c3_1 : evalSub sub₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      have c3_2 : evalSub sub₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      show evalSub sub₁ ρ L u₁ =
          (((evalSub sub₁ ρ L st₁ * evalSub sub₁ ρ L (walkQ spec) + evalSub sub₁ ρ L pt₁) *
            evalSub sub₁ ρ L (dfsQ3 spec) + evalSub sub₁ ρ L vst₁) *
            evalSub sub₁ ρ L (numConst 3)) + evalSub sub₁ ρ L md₁ ↔
        evalSub sub₂ ρ L u₂ =
          (((evalSub sub₂ ρ L st₂ * evalSub sub₂ ρ L (walkQ spec) + evalSub sub₂ ρ L pt₂) *
            evalSub sub₂ ρ L (dfsQ3 spec) + evalSub sub₂ ρ L vst₂) *
            evalSub sub₂ ρ L (numConst 3)) + evalSub sub₂ ρ L md₂
      rw [c3_1, c3_2, hu ρ L hC, hs ρ L hC, hp ρ L hC, hvs ρ L hC, hmd ρ L hC, hQ ρ L hC, hQ3 ρ L hC],
    ⟨⟨fun ρ L hC => by
        show evalSub sub₁ ρ L md₁ = 0 ↔ evalSub sub₂ ρ L md₂ = 0
        rw [hmd ρ L hC],
      sameArithShapeEnv_dfsDownAt spec W_walk hSpec hk hu hv hs hp hvs⟩,
     ⟨⟨fun ρ L hC => by
        show 0 < evalSub sub₁ ρ L md₁ ↔ 0 < evalSub sub₂ ρ L md₂
        rw [hmd ρ L hC],
       ⟨fun ρ L hC => by
          show 1 < evalSub sub₁ ρ L st₁ ↔ 1 < evalSub sub₂ ρ L st₂
          rw [hs ρ L hC],
        sameArithShapeEnv_dfsUpAt spec W_walk hSpec hk hu hv hs hp hvs hmd⟩⟩,
      ⟨fun ρ L hC => by
        show 0 < evalSub sub₁ ρ L md₁ ↔ 0 < evalSub sub₂ ρ L md₂
        rw [hmd ρ L hC],
       ⟨fun ρ L hC => by
          show evalSub sub₁ ρ L st₁ ≤ 1 ↔ evalSub sub₂ ρ L st₂ ≤ 1
          rw [hs ρ L hC],
        fun ρ L hC => by
          show evalSub sub₁ ρ L v₁ = evalSub sub₁ ρ L u₁ ↔ evalSub sub₂ ρ L v₂ = evalSub sub₂ ρ L u₂
          rw [hv ρ L hC, hu ρ L hC]⟩⟩⟩⟩⟩
private def dfsStepBase (spec : BFVSpec) (kT uT vT : NumTerm) : Nat :=
  max (bfvBMax spec) (max kT.maxVar (max uT.maxVar vT.maxVar))
private theorem dfsStepBase_props (spec : BFVSpec) (kT uT vT : NumTerm) :
    let b := dfsStepBase spec kT uT vT
    bfvBMax spec ≤ b ∧ kT.maxVar ≤ b ∧ uT.maxVar ≤ b ∧ vT.maxVar ≤ b := by
  dsimp only [dfsStepBase]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Active `DFS` step body under `multiRunForm (walkJobSpec spec) W_walk`: unpacks
`(s, p, vs, mode)` from `uT` via two `dfsBEx2` layers and dispatches `dfsStepInnerCase`. -/
def dfsStepActive (spec : BFVSpec) (W_walk : Nat) (kT uT vT : NumTerm) : SigmaB0Form :=
  let b0 := dfsStepBase spec kT uT vT
  dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
    dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
      dfsStepInnerCase spec W_walk kT uT vT s p vs mode

/-- `dfsStepActive` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsStepActive_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (kT uT vT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false) :
    (dfsStepActive spec W_walk kT uT vT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsStepActive]
  rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ hQ fun s p => by
    rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ3 (numConst_hasStrVar Z 3) fun vs mode => by
      dsimp only [dfsStepInnerCase, dfsPack, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      rw [dfsDownAt_hasStrVar spec W_walk Z kT uT vT _ _ _ hZ hne hk hu hv rfl rfl rfl,
          dfsUpAt_hasStrVar spec W_walk Z kT uT vT _ _ _ _ hZ hne hk hu hv rfl rfl rfl rfl]
      simp [hQ, hQ3, hu, hv, numConst_hasStrVar]]]
private theorem dfsStepActive_inner_cong {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk b : Nat) {kT uT vT sT pT vs₁ md₁ vs₂ md₂ : NumTerm}
    (hb : bfvBMax spec ≤ b ∧ kT.maxVar ≤ b ∧ uT.maxVar ≤ b ∧ vT.maxVar ≤ b ∧
      sT.maxVar ≤ b ∧ pT.maxVar ≤ b)
    (hsE : ∀ z ≤ b, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vs₁ = evalSub s₂ ρ L vs₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L md₁ = evalSub s₂ ρ L md₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsStepInnerCase spec W_walk kT uT vT sT pT vs₁ md₁)
      (dfsStepInnerCase spec W_walk kT uT vT sT pT vs₂ md₂) :=
  let eqB (t : NumTerm) (ht : t.maxVar ≤ b) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
    evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
  sameArithShapeEnv_dfsStepInnerCase spec W_walk
    (fun y hy => hsE y (Nat.le_trans hy hb.1))
    (eqB kT hb.2.1) (eqB uT hb.2.2.1) (eqB vT hb.2.2.2.1)
    (eqB sT hb.2.2.2.2.1) (eqB pT hb.2.2.2.2.2) hvs hmd
private theorem dfsStepActive_l2_shape {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk b0₁ b0₂ : Nat) {k₁ u₁ v₁ st₁ pt₁ k₂ u₂ v₂ st₂ pt₂ : NumTerm}
    (hb1 : bfvBMax spec ≤ b0₁ ∧ k₁.maxVar ≤ b0₁ ∧ u₁.maxVar ≤ b0₁ ∧ v₁.maxVar ≤ b0₁)
    (hb2 : bfvBMax spec ≤ b0₂ ∧ k₂.maxVar ≤ b0₂ ∧ u₂.maxVar ≤ b0₂ ∧ v₂.maxVar ≤ b0₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L st₁ = evalSub s₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pt₁ = evalSub s₂ ρ L pt₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsBEx2 (max b0₁ (max st₁.maxVar pt₁.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsStepInnerCase spec W_walk k₁ u₁ v₁ st₁ pt₁ vs mode)
      (dfsBEx2 (max b0₂ (max st₂.maxVar pt₂.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsStepInnerCase spec W_walk k₂ u₂ v₂ st₂ pt₂ vs mode) := by
  have hDT := dfsTerms_maxVar_le spec
  let bx1 := max b0₁ (max st₁.maxVar pt₁.maxVar)
  let bx2 := max b0₂ (max st₂.maxVar pt₂.maxVar)
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsQ3 spec) fun z hz =>
      hSpec z (Nat.le_trans hz hDT.1) ρ L hC)
    (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
    fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
  have r1 t ht ρ L := evalSub_congr_env hsb1 t ht ρ L
  have r2 t ht ρ L := evalSub_congr_env hsb2 t ht ρ L
  exact sameArithShapeEnv_dfsStepInnerCase spec W_walk
    (cgSpec hsb1 hsb2 (le_max2L hb1.1) (le_max2L hb2.1) hSpec)
    (cgEnv r1 r2 (le_max2L hb1.2.1) (le_max2L hb2.2.1) hk)
    (cgEnv r1 r2 (le_max2L hb1.2.2.1) (le_max2L hb2.2.2.1) hu)
    (cgEnv r1 r2 (le_max2L hb1.2.2.2) (le_max2L hb2.2.2.2) hv)
    (cgEnv r1 r2 (le_max2R mL0) (le_max2R mL0) hs)
    (cgEnv r1 r2 (le_max2R mR0) (le_max2R mR0) hp)
    hvs hmd

/-- `SameArithShapeEnv` congruence for `dfsStepActive`. -/
theorem sameArithShapeEnv_dfsStepActive {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ k₂ u₂ v₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepActive spec W_walk k₁ u₁ v₁)
      (dfsStepActive spec W_walk k₂ u₂ v₂) := by
  have hT := walkTerms_maxVar_le spec
  let b1 := dfsStepBase spec k₁ u₁ v₁
  let b2 := dfsStepBase spec k₂ u₂ v₂
  have hb1P := dfsStepBase_props spec k₁ u₁ v₁
  have hb2P := dfsStepBase_props spec k₂ u₂ v₂
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hSpec y (Nat.le_trans hy hT.2.1) ρ L hC
  dsimp only [dfsStepActive]
  refine sameArithShapeEnv_dfsBEx2 hQ hQ fun {sa₁ sa₂ s₁ p₁ s₂ p₂} hsa1 hsa2 hs hp => ?_
  have r1 (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat) :
      evalSub sa₁ ρ L t = evalSub sub₁ ρ L t :=
    evalSub_congr_env hsa1 t ht ρ L
  have r2 (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat) :
      evalSub sa₂ ρ L t = evalSub sub₂ ρ L t :=
    evalSub_congr_env hsa2 t ht ρ L
  exact dfsStepActive_l2_shape spec W_walk b1 b2 hb1P hb2P
    (fun y hy ρ L hC => by
      rw [congrArg (fun u => u.evalLen ρ L) (hsa1 y (Nat.le_trans hy hb1P.1)),
          congrArg (fun u => u.evalLen ρ L) (hsa2 y (Nat.le_trans hy hb2P.1))]
      exact hSpec y hy ρ L hC)
    (fun ρ L hC => by rw [r1 k₁ hb1P.2.1, r2 k₂ hb2P.2.1]; exact hk ρ L hC)
    (fun ρ L hC => by rw [r1 u₁ hb1P.2.2.1, r2 u₂ hb2P.2.2.1]; exact hu ρ L hC)
    (fun ρ L hC => by rw [r1 v₁ hb1P.2.2.2, r2 v₂ hb2P.2.2.2]; exact hv ρ L hC)
    hs hp

/-- Introduces `dfsStepActive` from component bounds and `dfsStepInnerCase`. -/
def v0_dfsStepActive_intro (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) :
    V0ExtProof [.lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      dfsStepInnerCase spec W_walk kT uT vT sT pT vsT modeT]
      [dfsStepActive spec W_walk kT uT vT] := by
  let b0 := dfsStepBase spec kT uT vT
  have hbP := dfsStepBase_props spec kT uT vT
  dsimp only [dfsStepActive]
  let b1 := max b0 (max sT.maxVar pT.maxVar)
  have hL2 : V0ExtProof
      [.lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
       dfsStepInnerCase spec W_walk kT uT vT sT pT vsT modeT]
      [dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsStepInnerCase spec W_walk kT uT vT sT pT vs mode] :=
    v0_dfsBEx2_intro b1 (dfsQ3 spec) (numConst 3) vsT modeT
      (fun vs mode => dfsStepInnerCase spec W_walk kT uT vT sT pT vs mode)
      fun hsE hvs hmd => dfsStepActive_inner_cong spec W_walk b1
        ⟨le_max2L hbP.1, le_max2L hbP.2.1, le_max2L hbP.2.2.1, le_max2L hbP.2.2.2,
         le_max2R (Nat.le_max_left _ _), le_max2R (Nat.le_max_right _ _)⟩ hsE hvs hmd
  refine v0CutW _ hL2 (mc2 m2 m3 (v0MemSing m4)) ?_
  have hL1 : V0ExtProof
      [.lt sT (walkQ spec), .lt pT (walkQ spec),
       dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
         dfsStepInnerCase spec W_walk kT uT vT sT pT vs mode]
      [dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsStepInnerCase spec W_walk kT uT vT s p vs mode] :=
    v0_dfsBEx2_intro b0 (walkQ spec) (walkQ spec) sT pT
      (fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsStepInnerCase spec W_walk kT uT vT s p vs mode)
      fun {C sa₁ sa₂ _ _ _ _} hsE hs hp =>
        let eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
          evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        dfsStepActive_l2_shape spec W_walk b0 b0 hbP hbP
          (fun y hy => hsE y (Nat.le_trans hy hbP.1))
          (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2) hs hp
  exact v0WL hL1 (mc2 m1 m2 (v0MemSing mh))

/-- Eliminates `dfsStepActive` into fresh `(s, p, vs, mode)` above `bound` and `bfvBMax`. -/
def v0_dfsStepActive_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT : NumTerm) (bound : Nat)
    (h : ∀ s p vs mode : Nat,
      bfvBMax spec < s → bound < s → s < p → p < vs → vs < mode →
      V0ExtProof (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
        .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
        dfsStepInnerCase spec W_walk kT uT vT (.var s) (.var p) (.var vs) (.var mode) :: Γ) Δ) :
    V0ExtProof (dfsStepActive spec W_walk kT uT vT :: Γ) Δ := by
  let b0 := dfsStepBase spec kT uT vT
  have hbP := dfsStepBase_props spec kT uT vT
  dsimp only [dfsStepActive]
  refine v0_dfsBEx2_elim b0 (walkQ spec) (walkQ spec)
    (fun s p =>
      dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsStepInnerCase spec W_walk kT uT vT s p vs mode)
    bound
    (fun {C sa₁ sa₂ _ _ _ _} hsE hs hp =>
      let eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :=
        evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      dfsStepActive_l2_shape spec W_walk b0 b0 hbP hbP
        (fun y hy => hsE y (Nat.le_trans hy hbP.1))
        (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2) hs hp)
    fun s p hsB hs hp => v0Pull2 ?_
  let b1 := max b0 (max (NumTerm.var s).maxVar (NumTerm.var p).maxVar)
  refine v0_dfsBEx2_elim b1 (dfsQ3 spec) (numConst 3)
    (fun vs mode => dfsStepInnerCase spec W_walk kT uT vT (.var s) (.var p) vs mode)
    p
    (fun hsE hvs hmd => dfsStepActive_inner_cong spec W_walk b1
      ⟨le_max2L hbP.1, le_max2L hbP.2.1, le_max2L hbP.2.2.1, le_max2L hbP.2.2.2,
       le_max2R (Nat.le_max_left _ _), le_max2R (Nat.le_max_right _ _)⟩ hsE hvs hmd)
    fun vs mode _ hvs hmode => ?_
  have hs' : bfvBMax spec < s := Nat.lt_of_le_of_lt hbP.1 hsB
  exact v0WL (h s p vs mode hs' hs hp hvs hmode) (v0MemCons m3 (mc4 m4 mh m1 m2 fun _ hx => .tail _ (mt4 hx)))
private theorem sat_lt_zero_to_le_one (t : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt .zero t)) :
    satArithAtomP ρ L (.le .one t) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega
private def dfsStepActive_emit {Γ Γ' Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT sT pT vsT modeT : NumTerm) (bound v : Nat) (hv : bound < v)
    (hSub : ∀ φ ∈ Γ, φ ∈ Γ')
    (hs : .lt sT (walkQ spec) ∈ Γ') (hp : .lt pT (walkQ spec) ∈ Γ')
    (hvs : .lt vsT (dfsQ3 spec) ∈ Γ') (hm : .lt modeT (numConst 3) ∈ Γ')
    (hvLt : .lt (.var v) (dfsV spec) ∈ Γ')
    (hInner : V0ExtProof Γ' [dfsStepInnerCase spec W_walk kT uT (.var v) sT pT vsT modeT])
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsStepActive spec W_walk kT uT (.var v) :: Γ) Δ) :
    V0ExtProof Γ' Δ := by
  refine v0Cut1 (dfsStepInnerCase spec W_walk kT uT (.var v) sT pT vsT modeT) hInner ?_
  refine v0CutW (dfsStepActive spec W_walk kT uT (.var v))
    (v0_dfsStepActive_intro spec W_walk kT uT (.var v) sT pT vsT modeT)
    (mc4 (mt1 hs) (mt1 hp) (mt1 hvs) (mt1 hm) (v0MemSing mh)) ?_
  exact v0WL (h v hv) (mc2 (mt2 hvLt) mh fun _ hx => .tail _ (mt1 (hSub _ hx)))

/-- Totality of `dfsStepActive` under `multiRunForm (walkJobSpec spec) W_walk`, `kT < M`, `uT < V_dfs`. -/
def v0_dfsStepActive_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ)
    (huLt : .lt uT (dfsV spec) ∈ Γ)
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsStepActive spec W_walk kT uT (.var v) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0WL (Γ := .lt uT (dfsV spec) :: Γ) ?_ (v0MemCons huLt fun _ hx => hx)
  refine v0_dfsPack_decode_elim spec uT (max bound (bfvBMax spec) + 1)
    fun s p vs mode hs hp hvs hmode => ?_
  have hSub0 : ∀ φ ∈ Γ, φ ∈ (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
      .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
      .eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)) :: Γ) :=
    fun _ hx => .tail _ (mt4 hx)
  have hbL : bound < mode := Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans hs (Nat.lt_trans hp (Nat.lt_trans hvs hmode))))
  refine v0OrEqZeroPos (.var mode) ?_ ?_
  · refine v0_dfsDownAt_tot spec W_walk kT uT (.var s) (.var p) (.var vs)
      (max bound mode + 1) (mt1 (hSub0 _ hRun)) (mt1 (hSub0 _ hkLt)) (mt1 (hSub0 _ huLt))
      m1 m2 m3
      fun v hv => ?_
    exact dfsStepActive_emit spec W_walk kT uT (.var s) (.var p) (.var vs) (.var mode) bound v
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hv))
      (fun _ hx => .tail _ (mt2 (hSub0 _ hx))) m3 m4 m5 m6 mh
      (.andR _ _
        (v0Ax (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode))) m7 mh)
        (.orR₁ _ _ (.andR _ _
          (v0Ax (.eq (.var mode) .zero) m2 mh)
          (v0Ax (dfsDownAt spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs))
            m1 mh))))
      h
  · refine v0OrLtLe .one (.var s) ?_ ?_
    · refine v0Cut1 (.le .one (.var mode))
        (v0Arith1 (.lt .zero (.var mode)) (.le .one (.var mode)) rfl rfl
          (sat_lt_zero_to_le_one (.var mode)) m1 mh) ?_
      refine v0_dfsUpAt_tot spec W_walk kT uT (.var s) (.var p) (.var vs) (.var mode)
        (max bound mode + 1) (mt2 (mt1 (hSub0 _ hRun))) (mt2 (mt1 (hSub0 _ hkLt))) (mt2 (mt1 (hSub0 _ huLt))) m3
        mh m6
        fun v hv => ?_
      exact dfsStepActive_emit spec W_walk kT uT (.var s) (.var p) (.var vs) (.var mode) bound v
        (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hv))
        (fun _ hx => .tail _ (mt4 (hSub0 _ hx))) m5 m6 m7 m8 mh
        (.andR _ _
          (v0Ax (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode))) (mt8 m1) mh)
          (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
            (v0Ax (.lt .zero (.var mode)) m4 mh)
            (.andR _ _
              (v0Ax (.lt .one (.var s)) m3 mh)
              (v0Ax (dfsUpAt spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
                m1 mh))))))
        h
    · refine v0LetTerm uT (max bound mode + 1) fun v hv => ?_
      refine v0EqLtCut (.var v) uT (dfsV spec) mh (mt2 (mt1 (hSub0 _ huLt))) ?_
      exact dfsStepActive_emit spec W_walk kT uT (.var s) (.var p) (.var vs) (.var mode) bound v
        (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hv))
        (fun _ hx => .tail _ (mt2 (mt1 (hSub0 _ hx)))) m4 m5 m6 m7 mh
        (.andR _ _
          (v0Ax (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode))) m8 mh)
          (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
            (v0Ax (.lt .zero (.var mode)) m3 mh)
            (.andR _ _
              (v0Ax (.le (.var s) .one) m2 mh)
              (v0Ax (.eq (.var v) uT) m1 mh))))))
        h
private theorem dfsStepActive_disp_rew_shape (spec : BFVSpec) (W_walk : Nat)
    (kT uT v₂ : NumTerm) (s₁ p₁ vs₁ m₁ s₂ p₂ vs₂ m₂ : Nat) :
    SameArithShapeEnv
      [.eq (.var s₁) (.var s₂), .eq (.var p₁) (.var p₂),
       .eq (.var vs₁) (.var vs₂), .eq (.var m₁) (.var m₂)]
      NumTerm.var NumTerm.var
      (.or (.and (.eq (.var m₂) .zero) (dfsDownAt spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂)))
        (.or (.and (.lt .zero (.var m₂))
              (.and (.lt .one (.var s₂))
                (dfsUpAt spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂) (.var m₂))))
             (.and (.lt .zero (.var m₂)) (.and (.le (.var s₂) .one) (.eq v₂ uT)))))
      (.or (.and (.eq (.var m₁) .zero) (dfsDownAt spec W_walk kT uT v₂ (.var s₁) (.var p₁) (.var vs₁)))
        (.or (.and (.lt .zero (.var m₁))
              (.and (.lt .one (.var s₁))
                (dfsUpAt spec W_walk kT uT v₂ (.var s₁) (.var p₁) (.var vs₁) (.var m₁))))
             (.and (.lt .zero (.var m₁)) (.and (.le (.var s₁) .one) (.eq v₂ uT))))) :=
  (sameArithShapeEnv_dfsStepInnerCase (u₁ := uT) (u₂ := uT) spec W_walk specEq subEq subEq subEq
    (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m1)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m2)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m3)).symm)).2
private theorem mem_eq4_isArith (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : NumTerm) :
    ∀ γ ∈ ([.eq a₁ a₂, .eq b₁ b₂, .eq c₁ c₂, .eq d₁ d₂] : List SigmaB0Form),
      γ.isArithAtom = true := by
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | h1
  · rfl
  · rcases List.mem_cons.mp h1 with rfl | h2
    · rfl
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · rcases List.mem_singleton.mp h3 with rfl
        rfl
private theorem sat_eq_trans_l (a b c : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq c a)) (h2 : satArithAtomP ρ L (.eq c b)) :
    satArithAtomP ρ L (.eq a b) := h1.symm.trans h2

/-- Functionality of `dfsStepActive` under `multiRunForm (walkJobSpec spec) W_walk` and `kT < M`. -/
def v0_dfsStepActive_fun (spec : BFVSpec) (W_walk : Nat) (kT uT v₁ v₂ : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec),
      dfsStepActive spec W_walk kT uT v₁, dfsStepActive spec W_walk kT uT v₂]
      [.eq v₁ v₂] := by
  refine v0WL (Γ := [dfsStepActive spec W_walk kT uT v₁, dfsStepActive spec W_walk kT uT v₂,
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0_dfsStepActive_elim spec W_walk kT uT v₁ 0 fun s₁ p₁ vs₁ m₁ _ _ _ _ _ => ?_
  refine v0WL (Γ := [dfsStepActive spec W_walk kT uT v₂,
      .lt (.var s₁) (walkQ spec), .lt (.var p₁) (walkQ spec),
      .lt (.var vs₁) (dfsQ3 spec), .lt (.var m₁) (numConst 3),
      dfsStepInnerCase spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0_dfsStepActive_elim spec W_walk kT uT v₂ m₁ fun s₂ p₂ vs₂ m₂ _ _ _ _ _ => ?_
  dsimp only [dfsStepInnerCase]
  refine v0WL (Γ := [dfsStepInnerCase spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂) (.var m₂),
      dfsStepInnerCase spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁),
      .lt (.var s₁) (walkQ spec), .lt (.var p₁) (walkQ spec),
      .lt (.var vs₁) (dfsQ3 spec), .lt (.var m₁) (numConst 3),
      .lt (.var p₂) (walkQ spec), .lt (.var vs₂) (dfsQ3 spec), .lt (.var m₂) (numConst 3),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  dsimp only [dfsStepInnerCase]
  refine v0AndL _ _ ?_
  refine v0SwapL _ _ (v0SwapL _ _ ?_)
  refine v0WL (Γ := [.and (.eq uT (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁)))
        (.or (.and (.eq (.var m₁) .zero) (dfsDownAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁)))
          (.or (.and (.lt .zero (.var m₁))
                (.and (.lt .one (.var s₁))
                  (dfsUpAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁))))
               (.and (.lt .zero (.var m₁)) (.and (.le (.var s₁) .one) (.eq v₁ uT))))),
      .eq uT (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)),
      .or (.and (.eq (.var m₂) .zero) (dfsDownAt spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂)))
        (.or (.and (.lt .zero (.var m₂))
              (.and (.lt .one (.var s₂))
                (dfsUpAt spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂) (.var m₂))))
             (.and (.lt .zero (.var m₂)) (.and (.le (.var s₂) .one) (.eq v₂ uT)))),
      .lt (.var s₁) (walkQ spec), .lt (.var p₁) (walkQ spec),
      .lt (.var vs₁) (dfsQ3 spec), .lt (.var m₁) (numConst 3),
      .lt (.var p₂) (walkQ spec), .lt (.var vs₂) (dfsQ3 spec), .lt (.var m₂) (numConst 3),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0AndL _ _ ?_
  refine v0Cut1 (.eq (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
      (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)))
    (v0Arith2 (.eq uT (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁)))
      (.eq uT (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)))
      (.eq (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
        (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)))
      rfl rfl rfl
      (sat_eq_trans_l (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
        (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)) uT)
      mh m2 mh) ?_
  refine v0CutW (.and (.eq (.var s₁) (.var s₂))
      (.and (.eq (.var p₁) (.var p₂)) (.and (.eq (.var vs₁) (.var vs₂)) (.eq (.var m₁) (.var m₂)))))
    (v0_dfsPack_inj spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁)
      (.var s₂) (.var p₂) (.var vs₂) (.var m₂)) (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  let cDisp (vT : NumTerm) (s p vs m : Nat) : SigmaB0Form :=
    .or (.and (.eq (.var m) .zero) (dfsDownAt spec W_walk kT uT vT (.var s) (.var p) (.var vs)))
      (.or (.and (.lt .zero (.var m))
            (.and (.lt .one (.var s))
              (dfsUpAt spec W_walk kT uT vT (.var s) (.var p) (.var vs) (.var m))))
           (.and (.lt .zero (.var m)) (.and (.le (.var s) .one) (.eq vT uT))))
  have hDispRew : V0ExtProof
      ([.eq (.var s₁) (.var s₂), .eq (.var p₁) (.var p₂),
        .eq (.var vs₁) (.var vs₂), .eq (.var m₁) (.var m₂)] ++ [cDisp v₂ s₂ p₂ vs₂ m₂])
      [cDisp v₂ s₁ p₁ vs₁ m₁] :=
    (v0ShapeEqCond _ (mem_eq4_isArith _ _ _ _ _ _ _ _) _ _
      (dfsStepActive_disp_rew_shape spec W_walk kT uT v₂ s₁ p₁ vs₁ m₁ s₂ p₂ vs₂ m₂)).1
  refine v0CutW (cDisp v₂ s₁ p₁ vs₁ m₁) hDispRew (by v0m) ?_
  refine v0WL (Γ := [cDisp v₁ s₁ p₁ vs₁ m₁, cDisp v₂ s₁ p₁ vs₁ m₁,
      .lt (.var s₁) (walkQ spec),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  dsimp only [cDisp]
  refine .orL _ _ (v0AndL _ _ ?_)
    (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
              (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  · refine v0WL (Γ := [cDisp v₂ s₁ p₁ vs₁ m₁, .eq (.var m₁) .zero,
        dfsDownAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁),
        multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
    dsimp only [cDisp]
    refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
    · exact v0WL (v0_dfsDownAt_fun spec W_walk kT uT v₁ v₂ (.var s₁) (.var p₁) (.var vs₁)) (by v0m)
    · exact v0BotEqZeroPos (.var m₁) m2 mh
    · exact v0BotEqZeroPos (.var m₁) m2 mh
  · refine v0WL (Γ := [cDisp v₂ s₁ p₁ vs₁ m₁, .lt .zero (.var m₁), .lt .one (.var s₁),
        dfsUpAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁),
        .lt (.var s₁) (walkQ spec),
        multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
    dsimp only [cDisp]
    refine .orL _ _ (v0AndL _ _ ?_)
      (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
                (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    · exact v0BotEqZeroPos (.var m₁) mh m2
    · exact v0WL (v0_dfsUpAt_fun spec W_walk kT uT v₁ v₂ (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
        (by v0m)
    · exact v0BotLtLe .one (.var s₁) m4 mh
  · refine v0WL (Γ := [cDisp v₂ s₁ p₁ vs₁ m₁, .lt .zero (.var m₁), .le (.var s₁) .one,
        .eq v₁ uT]) ?_ (by v0m)
    dsimp only [cDisp]
    refine .orL _ _ (v0AndL _ _ ?_)
      (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
                (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    · exact v0BotEqZeroPos (.var m₁) mh m2
    · exact v0BotLtLe .one (.var s₁) mh m4
    · exact v0EqTransR v₁ v₂ uT m5 m1 mh

/-- Unconditionally total and functional `DFS` step body `dfsStepBody spec W_walk kT uT vT`:
executes `dfsStepActive` when `multiRunForm (walkJobSpec spec) W_walk` holds, and self-loops
(`vT = uT`) otherwise. -/
def dfsStepBody (spec : BFVSpec) (W_walk : Nat) (kT uT vT : NumTerm) : SigmaB0Form :=
  .or (.and (.neg (multiRunForm (walkJobSpec spec) W_walk)) (.eq vT uT))
      (.and (multiRunForm (walkJobSpec spec) W_walk) (dfsStepActive spec W_walk kT uT vT))

/-- `dfsStepBody` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsStepBody_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (kT uT vT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false) :
    (dfsStepBody spec W_walk kT uT vT).hasStrVar Z = false := by
  have hRunZ : (multiRunForm (walkJobSpec spec) W_walk).hasStrVar Z = false :=
    multiRunForm_hasStrVar (walkJobSpec spec) W_walk Z hne.symm (walkJobSpec_hasStrVar spec Z hZ)
  dsimp only [dfsStepBody, SigmaB0Form.hasStrVar]
  rw [hRunZ, dfsStepActive_hasStrVar spec W_walk Z kT uT vT hZ hne hk hu hv]
  simp [hu, hv]

/-- `SameArithShapeEnv` congruence for `dfsStepBody` under agreement up to `dfsJobBase`. -/
theorem sameArithShapeEnv_dfsStepBody {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ k₂ u₂ v₂ : NumTerm}
    (hBase : ∀ y ≤ dfsJobBase spec W_walk, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepBody spec W_walk k₁ u₁ v₁)
      (dfsStepBody spec W_walk k₂ u₂ v₂) := by
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have hbR : (multiRunForm (walkJobSpec spec) W_walk).maxVar ≤ dfsJobBase spec W_walk :=
    Nat.le_max_right _ _
  have hRun : SameArithShapeEnv C sub₁ sub₂
      (multiRunForm (walkJobSpec spec) W_walk)
      (multiRunForm (walkJobSpec spec) W_walk) :=
    sameArithShapeEnv_self C _ sub₁ sub₂ fun y hy => hBase y (Nat.le_trans hy hbR)
  exact ⟨⟨hRun, fun ρ L hC => by
      show evalSub sub₁ ρ L v₁ = evalSub sub₁ ρ L u₁ ↔ evalSub sub₂ ρ L v₂ = evalSub sub₂ ρ L u₂
      rw [hv ρ L hC, hu ρ L hC]⟩,
    ⟨hRun, sameArithShapeEnv_dfsStepActive spec W_walk
      (fun y hy => hBase y (Nat.le_trans hy hbL)) hk hu hv⟩⟩

/-- Multi-job specification for iterative binary-tree `DFS` across all `M = 2 * a * W` root nodes. -/
def dfsJobSpec (spec : BFVSpec) (W_walk : Nat) : VLJobSpec where
  kTerm := walkM spec
  vTerm := dfsV spec
  sTerm := dfsS spec
  kVar := dfsJobBase spec W_walk + 1
  uVar := dfsJobBase spec W_walk + 2
  vVar := dfsJobBase spec W_walk + 3
  init := .eq (.var (dfsJobBase spec W_walk + 2)) (dfsInitPack spec)
  step := dfsStepBody spec W_walk
    (.var (dfsJobBase spec W_walk + 1))
    (.var (dfsJobBase spec W_walk + 2))
    (.var (dfsJobBase spec W_walk + 3))
  vars_distinct := by omega
  kTerm_fresh := by
    have := (walkTerms_maxVar_le spec).1
    have : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
    omega
  vTerm_fresh := by
    have := (dfsTerms_maxVar_le spec).2.2
    have : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
    omega
  sTerm_fresh := by
    have := (dfsTerms_maxVar_le spec).2.1
    have : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
    omega

/-- `dfsJobBase spec W_walk + 3 ≤ (dfsJobSpec spec W_walk).maxNumVar`. -/
theorem dfsJobBase_add3_le_dfsJobMax (spec : BFVSpec) (W_walk : Nat) :
    dfsJobBase spec W_walk + 3 ≤ (dfsJobSpec spec W_walk).maxNumVar := by
  show (dfsJobSpec spec W_walk).vVar ≤ (dfsJobSpec spec W_walk).maxNumVar
  exact Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

/-- `bfvBMax spec < (dfsJobSpec spec W_walk).maxNumVar`. -/
theorem bfvBMax_lt_dfsJobMax (spec : BFVSpec) (W_walk : Nat) :
    bfvBMax spec < (dfsJobSpec spec W_walk).maxNumVar := by
  have h1 : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have h2 := dfsJobBase_add3_le_dfsJobMax spec W_walk
  omega

/-- `dfsJobSpec` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsJobSpec_hasStrVar (spec : BFVSpec) (W_walk Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z) :
    (dfsJobSpec spec W_walk).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  have hM : (walkM spec).hasStrVar Z = false := by
    dsimp only [walkM, BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [hA, hW]
  have hDT := dfsTerms_hasStrVar spec Z hZ
  have hInit := dfsInitPack_hasStrVar spec Z hZ
  have hStep := dfsStepBody_hasStrVar spec W_walk Z
    (.var (dfsJobBase spec W_walk + 1))
    (.var (dfsJobBase spec W_walk + 2))
    (.var (dfsJobBase spec W_walk + 3))
    hZ hne rfl rfl rfl
  dsimp only [dfsJobSpec, VLJobSpec.hasStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hM, hDT.2.1, hDT.2.2, hInit, hStep]
private theorem dfs_var_ne_of_lt (spec : BFVSpec) (W_walk : Nat) {m v : Nat}
    (h1 : m ≤ (dfsJobSpec spec W_walk).maxNumVar)
    (h2 : (dfsJobSpec spec W_walk).maxNumVar < v) : v ≠ m :=
  Nat.ne_of_gt (Nat.lt_of_le_of_lt h1 h2)
private theorem dfsInit_subK_shape (spec : BFVSpec) (W_walk k : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k) (su : NumTerm) :
    let job := dfsJobSpec spec W_walk
    SameArithShapeEnv [] (updateEnv NumTerm.var job.uVar su) (updateEnv NumTerm.var job.uVar su)
      (job.init.substNum job.kVar (.var k))
      (.eq (.var job.uVar) (dfsInitPack spec)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hInitM := dfsInitPack_maxVar_le spec
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have hkv : job.kVar = dfsJobBase spec W_walk + 1 := rfl
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  have hk_ne_u : k ≠ job.uVar := by omega
  have h1 := sameArithShapeEnv_substVar (A := []) job.kVar k job.init
    (updateEnv NumTerm.var job.uVar su)
  rw [updateEnv_ne _ _ hk_ne_u] at h1
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k))
      (updateEnv NumTerm.var job.uVar su)
      job.init (.eq (.var job.uVar) (dfsInitPack spec)) := by
    intro ρ L _
    have hR := evalSub_congr_maxVar
      (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k))
      (updateEnv NumTerm.var job.uVar su) ρ L (dfsInitPack spec) fun y hy => by
        rw [updateEnv_ne _ _ (by omega)]
    show (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k) job.uVar).evalLen ρ L =
        evalSub (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k)) ρ L
          (dfsInitPack spec) ↔
      (updateEnv NumTerm.var job.uVar su job.uVar).evalLen ρ L =
        evalSub (updateEnv NumTerm.var job.uVar su) ρ L (dfsInitPack spec)
    rw [hR, updateEnv_ne _ _ (by omega)]
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2
private theorem dfsInitAt_shape (spec : BFVSpec) (W_walk k u : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (_hu : (dfsJobSpec spec W_walk).maxNumVar < u) :
    SameArithShapeEnv [] NumTerm.var NumTerm.var
      ((dfsJobSpec spec W_walk).initAt k u) (.eq (.var u) (dfsInitPack spec)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hInitM := dfsInitPack_maxVar_le spec
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have hkv : job.kVar = dfsJobBase spec W_walk + 1 := rfl
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  have h1 := job.initAt_shape (A := []) k u hk
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
      NumTerm.var job.init (.eq (.var u) (dfsInitPack spec)) := by
    intro ρ L _
    have hR := evalSub_congr_maxVar
      (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
      NumTerm.var ρ L (dfsInitPack spec) fun y hy => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    show (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u) job.uVar).evalLen ρ L =
        evalSub (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u)) ρ L
          (dfsInitPack spec) ↔
      ρ u = evalSub NumTerm.var ρ L (dfsInitPack spec)
    rw [hR, updateEnv_same]
    rfl
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2
private theorem dfsInit_tot_shape (spec : BFVSpec) (W_walk k : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k) :
    let job := dfsJobSpec spec W_walk
    SameArithShapeEnv [] (updateEnv NumTerm.var job.uVar (dfsInitPack spec)) NumTerm.var
      (job.init.substNum job.kVar (.var k))
      (.eq (dfsInitPack spec) (dfsInitPack spec)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hInitM := dfsInitPack_maxVar_le spec
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  refine sameArithShapeEnv_trans (dfsInit_subK_shape spec W_walk k hk (dfsInitPack spec))
    fun ρ L _ => ?_
  have hR := evalSub_upd_fresh job.uVar (t := dfsInitPack spec) (by omega) (dfsInitPack spec) ρ L
  show (updateEnv NumTerm.var job.uVar (dfsInitPack spec) job.uVar).evalLen ρ L =
      evalSub (updateEnv NumTerm.var job.uVar (dfsInitPack spec)) ρ L (dfsInitPack spec) ↔
    (dfsInitPack spec).evalLen ρ L = (dfsInitPack spec).evalLen ρ L
  rw [hR, updateEnv_same]

/-- Totality of `(dfsJobSpec spec W_walk).init` in `V⁰`. -/
def v0_dfsInit_tot (spec : BFVSpec) (W_walk k : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
      [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))] := by
  let job := dfsJobSpec spec W_walk
  refine v0CutW (.lt (dfsInitPack spec) job.vTerm)
    (v0_dfsInitPack_lt_of_vPos spec) (v0MemSing m1) ?_
  exact v0BExWit job.uVar job.vTerm (dfsInitPack spec)
    (job.init.substNum job.kVar (.var k)) (.eq (dfsInitPack spec) (dfsInitPack spec))
    (dfsInit_tot_shape spec W_walk k hk)
    (v0Ax (.lt (dfsInitPack spec) job.vTerm) mh mh)
    (v0WL (v0EqRefl (dfsInitPack spec)) v0MemNil)

/-- Functionality of `(dfsJobSpec spec W_walk).init` in `V⁰`. -/
def v0_dfsInit_fun (spec : BFVSpec) (W_walk k u₁ u₂ : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu1 : (dfsJobSpec spec W_walk).maxNumVar < u₁)
    (hu2 : (dfsJobSpec spec W_walk).maxNumVar < u₂) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
      job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)] := by
  let job := dfsJobSpec spec W_walk
  refine v0CutW (.eq (.var u₁) (dfsInitPack spec))
    (v0ShapeEq _ _ (dfsInitAt_shape spec W_walk k u₁ hk hu1)).1 (v0MemSing m3) ?_
  refine v0CutW (.eq (.var u₂) (dfsInitPack spec))
    (v0ShapeEq _ _ (dfsInitAt_shape spec W_walk k u₂ hk hu2)).1 (v0MemSing m5) ?_
  exact v0EqTransR (.var u₁) (.var u₂) (dfsInitPack spec)
    m1 mh mh
private theorem dfsStep_subKU_shape (spec : BFVSpec) (W_walk k u : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u) (sv : NumTerm) :
    let job := dfsJobSpec spec W_walk
    SameArithShapeEnv [] (updateEnv NumTerm.var job.vVar sv) (updateEnv NumTerm.var job.vVar sv)
      ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
      (dfsStepBody spec W_walk (.var k) (.var u) (.var job.vVar)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hkv : job.kVar = dfsJobBase spec W_walk + 1 := rfl
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  have hvv : job.vVar = dfsJobBase spec W_walk + 3 := rfl
  have hu_ne_v : u ≠ job.vVar := by omega
  have hk_ne_v : k ≠ job.vVar := by omega
  have hk_ne_u : k ≠ job.uVar := by omega
  have h1 := sameArithShapeEnv_substVar (A := []) job.uVar u
    (job.step.substNum job.kVar (.var k)) (updateEnv NumTerm.var job.vVar sv)
  rw [updateEnv_ne _ _ hu_ne_v] at h1
  have h2 := sameArithShapeEnv_substVar (A := []) job.kVar k job.step
    (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
  rw [updateEnv_ne _ _ hk_ne_u, updateEnv_ne _ _ hk_ne_v] at h2
  have h3 : SameArithShapeEnv []
      (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u)) job.kVar (.var k))
      (updateEnv NumTerm.var job.vVar sv)
      job.step (dfsStepBody spec W_walk (.var k) (.var u) (.var job.vVar)) :=
    sameArithShapeEnv_dfsStepBody spec W_walk
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
              job.kVar (.var k) job.kVar).evalLen _ _ =
          (updateEnv NumTerm.var job.vVar sv k).evalLen _ _
        rw [updateEnv_same, updateEnv_ne _ _ hk_ne_v])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
              job.kVar (.var k) job.uVar).evalLen _ _ =
          (updateEnv NumTerm.var job.vVar sv u).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ hu_ne_v])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
              job.kVar (.var k) job.vVar).evalLen _ _ =
          (updateEnv NumTerm.var job.vVar sv job.vVar).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same])
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
    (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2) h3)
private theorem dfsStep_v_shape (spec : BFVSpec) (W_walk k u v : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u) :
    let job := dfsJobSpec spec W_walk
    SameArithShapeEnv [] (updateEnv NumTerm.var job.vVar (.var v)) NumTerm.var
      ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
      (dfsStepBody spec W_walk (.var k) (.var u) (.var v)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hvv : job.vVar = dfsJobBase spec W_walk + 3 := rfl
  refine sameArithShapeEnv_trans (dfsStep_subKU_shape spec W_walk k u hk hu (.var v))
    (sameArithShapeEnv_dfsStepBody spec W_walk
      (fun y hy _ _ _ => by
        show (updateEnv NumTerm.var job.vVar (.var v) y).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv NumTerm.var job.vVar (.var v) k).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)]
        rfl)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var job.vVar (.var v) u).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)]
        rfl)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen _ _ = _
        rw [updateEnv_same]
        rfl))

/-- Bidirectional `V⁰` bridge between `(dfsJobSpec spec W_walk).stepAt k u v` and
`dfsStepBody spec W_walk (.var k) (.var u) (.var v)`. -/
def v0_dfsStepAt_bridge (spec : BFVSpec) (W_walk k u v : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u)
    (_hv : (dfsJobSpec spec W_walk).maxNumVar < v) :
    V0ExtProof [(dfsJobSpec spec W_walk).stepAt k u v]
      [dfsStepBody spec W_walk (.var k) (.var u) (.var v)] ×
    V0ExtProof [dfsStepBody spec W_walk (.var k) (.var u) (.var v)]
      [(dfsJobSpec spec W_walk).stepAt k u v] :=
  let job := dfsJobSpec spec W_walk
  v0SubstShape job.vVar (.var v)
    ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
    (dfsStepBody spec W_walk (.var k) (.var u) (.var v))
    (dfsStep_v_shape spec W_walk k u v hk hu)

/-- Totality of `(dfsJobSpec spec W_walk).step` in `V⁰`. -/
def v0_dfsStep_tot (spec : BFVSpec) (W_walk k u : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
      [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))] := by
  let job := dfsJobSpec spec W_walk
  have witV : ∀ {Γ : List SigmaB0Form} (v : Nat),
      V0ExtProof Γ [.lt (.var v) job.vTerm] →
      V0ExtProof Γ [dfsStepBody spec W_walk (.var k) (.var u) (.var v)] →
      V0ExtProof Γ [.bEx job.vVar job.vTerm
        ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))] :=
    fun v hvLt hvBody =>
      v0BExWit job.vVar job.vTerm (.var v)
        ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
        (dfsStepBody spec W_walk (.var k) (.var u) (.var v))
        (dfsStep_v_shape spec W_walk k u v hk hu) hvLt hvBody
  refine v0LEM (multiRunForm (walkJobSpec spec) W_walk) ?_ ?_
  · refine v0_dfsStepActive_tot spec W_walk (.var k) (.var u) (max k u + 1)
      mh m1 m2 fun v _ => ?_
    exact witV v (v0Ax (.lt (.var v) job.vTerm) mh mh)
      (.orR₂ _ _ (.andR _ _
        (v0Ax (multiRunForm (walkJobSpec spec) W_walk) m2 mh)
        (v0Ax (dfsStepActive spec W_walk (.var k) (.var u) (.var v)) m1 mh)))
  · exact witV u (v0Ax (.lt (.var u) job.vTerm) m2 mh)
      (.orR₁ _ _ (.andR _ _
        (v0Ax (.neg (multiRunForm (walkJobSpec spec) W_walk)) mh mh)
        (v0WL (v0EqRefl (.var u)) v0MemNil)))

/-- Functionality of `(dfsJobSpec spec W_walk).step` in `V⁰`. -/
def v0_dfsStep_fun (spec : BFVSpec) (W_walk k u v₁ v₂ : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u)
    (hv1 : (dfsJobSpec spec W_walk).maxNumVar < v₁)
    (hv2 : (dfsJobSpec spec W_walk).maxNumVar < v₂) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
      .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
      job.stepAt k u v₁, job.stepAt k u v₂]
      [.eq (.var v₁) (.var v₂)] := by
  let job := dfsJobSpec spec W_walk
  refine v0WL (Γ := [job.stepAt k u v₁, job.stepAt k u v₂, .lt (.var k) job.kTerm]) ?_ (mc2 m4 m5 (v0MemSing mh))
  refine v0Cut1 (dfsStepBody spec W_walk (.var k) (.var u) (.var v₁))
    (v0WL (v0_dfsStepAt_bridge spec W_walk k u v₁ hk hu hv1).1 (v0MemSing mh)) ?_
  refine v0WL (Γ := [job.stepAt k u v₂, dfsStepBody spec W_walk (.var k) (.var u) (.var v₁),
      .lt (.var k) (walkM spec)]) ?_ (mc2 m2 mh (v0MemSing m3))
  refine v0Cut1 (dfsStepBody spec W_walk (.var k) (.var u) (.var v₂))
    (v0WL (v0_dfsStepAt_bridge spec W_walk k u v₂ hk hu hv2).1 (v0MemSing mh)) ?_
  refine v0WL (Γ := [dfsStepBody spec W_walk (.var k) (.var u) (.var v₁),
      dfsStepBody spec W_walk (.var k) (.var u) (.var v₂),
      .lt (.var k) (walkM spec)]) ?_ (mc2 m2 mh (v0MemSing m3))
  dsimp only [dfsStepBody]
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
  · refine v0Pull2 (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
    · exact v0EqTransR (.var v₁) (.var v₂) (.var u)
        m3 m1 mh
    · exact v0W (.negL (multiRunForm (walkJobSpec spec) W_walk)
        (.ax (multiRunForm (walkJobSpec spec) W_walk))) (v0MemCons m2 (v0MemSing mh)) v0MemNil
  · refine v0Pull2 (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
    · exact v0W (.negL (multiRunForm (walkJobSpec spec) W_walk)
        (.ax (multiRunForm (walkJobSpec spec) W_walk))) (v0MemCons mh (v0MemSing m2)) v0MemNil
    · exact v0WL (v0_dfsStepActive_fun spec W_walk (.var k) (.var u) (.var v₁) (.var v₂)) (mc3 mh m4 m3 (v0MemSing
      m1))

/-- **`VL` Multi-Job Iterative `BFV` Tree-Walk `DFS` Executor (`vl_bfv_dfs`):**
In `VL`, for any `BFVSpec`, `W_walk`, and fresh string variable `W_dfs ≠ W_walk`, there exists the
trajectory bitstring `W_dfs` of length `M * (S_dfs + 1) * V_dfs` satisfying
`multiRunForm (dfsJobSpec spec W_walk) W_dfs`. -/
def vl_bfv_dfs (spec : BFVSpec) (W_walk W_dfs : Nat)
    (hW : spec.hasStrVar W_dfs = false) (hne : W_walk ≠ W_dfs)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) :
    VLProof L Γ (.bExStr W_dfs (dfsJobSpec spec W_walk).lenTerm
      (multiRunForm (dfsJobSpec spec W_walk) W_dfs) :: Δ) :=
  vl_multi_run (dfsJobSpec spec W_walk) W_dfs (dfsJobSpec_hasStrVar spec W_walk W_dfs hW hne)
    (v0_dfsInit_tot spec W_walk) (v0_dfsInit_fun spec W_walk)
    (v0_dfsStep_tot spec W_walk) (v0_dfsStep_fun spec W_walk) L Γ Δ
private theorem dfsCell_congr_shape (spec : BFVSpec) (W_walk W_dfs : Nat)
    (k₁ t₁ u₁ k₂ t₂ u₂ : NumTerm) :
    SameArithShapeEnv [.eq k₁ k₂, .eq t₁ t₂, .eq u₁ u₂] NumTerm.var NumTerm.var
      (.mem ((dfsJobSpec spec W_walk).cellIdx k₁ t₁ u₁) W_dfs)
      (.mem ((dfsJobSpec spec W_walk).cellIdx k₂ t₂ u₂) W_dfs) :=
  ⟨rfl, fun ρ L hsat => by
    have hk : k₁.evalLen ρ L = k₂.evalLen ρ L := of_decide_eq_true (hsat _ mh)
    have ht : t₁.evalLen ρ L = t₂.evalLen ρ L := of_decide_eq_true (hsat _ m1)
    have hu : u₁.evalLen ρ L = u₂.evalLen ρ L :=
      of_decide_eq_true (hsat _ m2)
    dsimp only [dfsJobSpec, VLJobSpec.cellIdx, evalSub, NumTerm.evalLen]
    rw [hk, ht, hu]⟩
private theorem mem_eq3_isArith (a₁ a₂ b₁ b₂ c₁ c₂ : NumTerm) :
    ∀ γ ∈ ([.eq a₁ a₂, .eq b₁ b₂, .eq c₁ c₂] : List SigmaB0Form),
      γ.isArithAtom = true := by
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | h1
  · rfl
  · rcases List.mem_cons.mp h1 with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl
      rfl
private def v0_dfsCell_congr (spec : BFVSpec) (W_walk W_dfs : Nat)
    (k₁ t₁ u₁ k₂ t₂ u₂ : NumTerm) :
    V0ExtProof [.eq k₁ k₂, .eq t₁ t₂, .eq u₁ u₂,
      .mem ((dfsJobSpec spec W_walk).cellIdx k₁ t₁ u₁) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx k₂ t₂ u₂) W_dfs] :=
  (v0ShapeEqCond [.eq k₁ k₂, .eq t₁ t₂, .eq u₁ u₂] (mem_eq3_isArith _ _ _ _ _ _)
    (.mem ((dfsJobSpec spec W_walk).cellIdx k₁ t₁ u₁) W_dfs)
    (.mem ((dfsJobSpec spec W_walk).cellIdx k₂ t₂ u₂) W_dfs)
    (dfsCell_congr_shape spec W_walk W_dfs k₁ t₁ u₁ k₂ t₂ u₂)).1
private theorem lt_succ_of_add2_lt {m k : Nat} (h : m + 2 < k) : m + 1 < k :=
  Nat.lt_trans (Nat.lt_succ_self _) h

/-- Base-step membership: every `DFS` job `kT < M` starts at `dfsInitPack spec` at `t = 0` when `0 < a`. -/
def v0_dfs_init_mem (spec : BFVSpec) (W_walk W_dfs : Nat) (kT : NumTerm) :
    V0ExtProof [multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt .zero spec.aTerm]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT .zero (dfsInitPack spec)) W_dfs] := by
  let job := dfsJobSpec spec W_walk
  refine v0CutW (.lt (dfsInitPack spec) (dfsV spec))
    (v0_dfsInitPack_lt_of_aPos spec) (v0MemSing m2) ?_
  refine v0LetTerm kT (job.maxNumVar + 2) fun k hk => ?_
  refine v0LetTerm (dfsInitPack spec) k fun u hu => ?_
  refine v0EqLtCut (.var k) kT job.kTerm m1
    m4 ?_
  refine v0EqLtCut (.var u) (dfsInitPack spec) job.vTerm m1
    m3 ?_
  have hkM : job.maxNumVar + 1 < k := lt_succ_of_add2_lt hk
  have huM : job.maxNumVar + 1 < u := Nat.lt_trans hkM hu
  have hk0 : job.maxNumVar < k := Nat.lt_trans (Nat.lt_succ_self _) hkM
  have hu0 : job.maxNumVar < u := Nat.lt_trans (Nat.lt_succ_self _) huM
  refine v0CutW (job.initAt k u)
    (v0ShapeEq _ _ (dfsInitAt_shape spec W_walk k u hk0 hu0)).2 (v0MemSing m2) ?_
  refine v0Cut1 (.mem (job.cellIdx (.var k) .zero (.var u)) W_dfs)
    (v0IffMPR (.mem (job.cellIdx (.var k) .zero (.var u)) W_dfs) (job.initAt k u)
      (v0WL (v0_multiRun_base job W_dfs k u hkM huM) (mc2 m6 m2 (v0MemSing m1)))
      (v0Ax (job.initAt k u) mh mh)) ?_
  refine v0Cut1 (.eq .zero .zero) (v0WL (v0EqRefl .zero) v0MemNil) ?_
  exact v0WL (v0_dfsCell_congr spec W_walk W_dfs (.var k) .zero (.var u) kT .zero (dfsInitPack spec))
    (mc3 m6 mh m5 (v0MemSing m1))
private theorem dfsStepActive_act_rew_shape (spec : BFVSpec) (W_walk : Nat)
    (k₁ u₁ v₁ k₂ u₂ v₂ : NumTerm) :
    SameArithShapeEnv [.eq k₁ k₂, .eq u₁ u₂, .eq v₁ v₂] NumTerm.var NumTerm.var
      (dfsStepActive spec W_walk k₂ u₂ v₂)
      (dfsStepActive spec W_walk k₁ u₁ v₁) :=
  sameArithShapeEnv_dfsStepActive spec W_walk specEq
    (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m1)).symm)
    (fun _ _ hsat => (of_decide_eq_true (hsat _ m2)).symm)
private theorem sat_eq_add_one (t₁ t₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.eq t₁ t₂)) :
    satArithAtomP ρ L (.eq (.add t₁ .one) (.add t₂ .one)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega

/-- Forward `DFS` step: `W_dfs[kT, tT, uT]` and `dfsStepActive spec W_walk kT uT vT` yield
`W_dfs[kT, tT + 1, vT]`. -/
def v0_dfs_step_fwd (spec : BFVSpec) (W_walk W_dfs : Nat) (kT tT uT vT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt tT (dfsS spec), .lt uT (dfsV spec), .lt vT (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx kT tT uT) W_dfs,
      dfsStepActive spec W_walk kT uT vT]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT (.add tT .one) vT) W_dfs] := by
  let job := dfsJobSpec spec W_walk
  refine v0LetTerm kT (job.maxNumVar + 2) fun k hk => ?_
  refine v0LetTerm tT k fun t ht => ?_
  refine v0LetTerm uT t fun u hu => ?_
  refine v0LetTerm vT u fun v hv => ?_
  have hActRew : V0ExtProof
      ([.eq (.var k) kT, .eq (.var u) uT, .eq (.var v) vT] ++ [dfsStepActive spec W_walk kT uT vT])
      [dfsStepActive spec W_walk (.var k) (.var u) (.var v)] :=
    (v0ShapeEqCond _ (mem_eq3_isArith _ _ _ _ _ _) _ _
      (dfsStepActive_act_rew_shape spec W_walk (.var k) (.var u) (.var v) kT uT vT)).1
  refine v0CutW (dfsStepActive spec W_walk (.var k) (.var u) (.var v)) hActRew (mc3 m3 m1 mh (v0MemSing (by
    v0in))) ?_
  refine v0Cut1 (dfsStepBody spec W_walk (.var k) (.var u) (.var v))
    (.orR₂ _ _ (.andR _ _
      (v0Ax (multiRunForm (walkJobSpec spec) W_walk) (by v0in) mh)
      (v0Ax (dfsStepActive spec W_walk (.var k) (.var u) (.var v)) mh mh))) ?_
  have hkM : job.maxNumVar + 1 < k := lt_succ_of_add2_lt hk
  have htM : job.maxNumVar + 1 < t := Nat.lt_trans hkM ht
  have huM : job.maxNumVar + 1 < u := Nat.lt_trans htM hu
  have hvM : job.maxNumVar + 1 < v := Nat.lt_trans huM hv
  refine v0CutW (job.stepAt k u v)
    (v0_dfsStepAt_bridge spec W_walk k u v
      (Nat.lt_trans (Nat.lt_succ_self _) hkM)
      (Nat.lt_trans (Nat.lt_succ_self _) huM)
      (Nat.lt_trans (Nat.lt_succ_self _) hvM)).2 (v0MemSing mh) ?_
  refine v0EqSymmCut (.var k) kT (by v0in) ?_
  refine v0EqSymmCut (.var t) tT (by v0in) ?_
  refine v0EqSymmCut (.var u) uT (by v0in) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.var t) (.var u)) W_dfs)
    (v0_dfsCell_congr spec W_walk W_dfs kT tT uT (.var k) (.var t) (.var u)) (mc3 m2 m1 mh (v0MemSing (by v0in))) ?_
  refine v0EqLtCut (.var k) kT job.kTerm (by v0in) (by v0in) ?_
  refine v0EqLtCut (.var t) tT job.sTerm (by v0in) (by v0in) ?_
  refine v0EqLtCut (.var u) uT job.vTerm (by v0in) (by v0in) ?_
  refine v0EqLtCut (.var v) vT job.vTerm (by v0in) (by v0in) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) W_dfs)
    (v0_multiRun_step_bwd_y job W_dfs k t u v hkM htM huM hvM) (mc2 (by v0in) m3 (mc4 m2 m1 mh m4 (v0MemSing (by
      v0in)))) ?_
  refine v0Cut1 (.eq (.add (.var t) .one) (.add tT .one))
    (v0Arith1 (.eq (.var t) tT) (.eq (.add (.var t) .one) (.add tT .one)) rfl rfl
      (sat_eq_add_one (.var t) tT) (by v0in) mh) ?_
  exact v0WL (v0_dfsCell_congr spec W_walk W_dfs
    (.var k) (.add (.var t) .one) (.var v) kT (.add tT .one) vT) (mc3 (by v0in) mh (by v0in) (v0MemSing m1))
private theorem sat_lt_to_le_add_one (t₁ t₂ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt t₁ t₂)) :
    satArithAtomP ρ L (.le (.add t₁ .one) t₂) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega
private theorem dfsStepActive_v_rew_shape (spec : BFVSpec) (W_walk : Nat) (kT uT v₁ v₂ : NumTerm) :
    SameArithShapeEnv [.eq v₁ v₂] NumTerm.var NumTerm.var
      (dfsStepActive spec W_walk kT uT v₂)
      (dfsStepActive spec W_walk kT uT v₁) :=
  sameArithShapeEnv_dfsStepActive spec W_walk specEq subEq subEq
    (fun _ _ hsat => (of_decide_eq_true (hsat _ mh)).symm)

/-- Inverse `DFS` step: `W_dfs[kT, tT, uT]` and `W_dfs[kT, tT + 1, vT]` imply
`dfsStepActive spec W_walk kT uT vT`. -/
def v0_dfs_step_inv (spec : BFVSpec) (W_walk W_dfs : Nat) (kT tT uT vT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt tT (dfsS spec), .lt uT (dfsV spec), .lt vT (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx kT tT uT) W_dfs,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT (.add tT .one) vT) W_dfs]
      [dfsStepActive spec W_walk kT uT vT] := by
  let job := dfsJobSpec spec W_walk
  refine v0_dfsStepActive_tot spec W_walk kT uT 0
    mh m2 m4
    fun v' _ => ?_
  refine v0CutW (.mem (job.cellIdx kT (.add tT .one) (.var v')) W_dfs)
    (v0_dfs_step_fwd spec W_walk W_dfs kT tT uT (.var v')) (by v0m) ?_
  refine v0LetTerm kT (max (job.maxNumVar + 2) v' + 1) fun k hk => ?_
  refine v0EqSymmCut (.var k) kT mh ?_
  refine v0Cut1 (.eq (.add tT .one) (.add tT .one)) (v0WL (v0EqRefl (.add tT .one)) v0MemNil) ?_
  refine v0Cut1 (.eq vT vT) (v0WL (v0EqRefl vT) v0MemNil) ?_
  refine v0Cut1 (.eq (.var v') (.var v')) (v0WL (v0EqRefl (.var v')) v0MemNil) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add tT .one) vT) W_dfs)
    (v0_dfsCell_congr spec W_walk W_dfs kT (.add tT .one) vT (.var k) (.add tT .one) vT) (mc3 m3 m2 m1 (v0MemSing
      (by v0in))) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add tT .one) (.var v')) W_dfs)
    (v0_dfsCell_congr spec W_walk W_dfs kT (.add tT .one) (.var v') (.var k) (.add tT .one) (.var v'))
    (mc3 m4 m3 m1 (v0MemSing (by v0in))) ?_
  refine v0EqLtCut (.var k) kT job.kTerm (by v0in) (by v0in) ?_
  refine v0Cut1 (.le (.add tT .one) job.sTerm)
    (v0Arith1 (.lt tT (dfsS spec)) (.le (.add tT .one) job.sTerm) rfl rfl
      (sat_lt_to_le_add_one tT job.sTerm) (by v0in) mh) ?_
  have hkM : job.maxNumVar + 1 < k :=
    lt_succ_of_add2_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hk))
  refine v0CutW (.eq vT (.var v'))
    (v0_multiRun_unique job W_dfs k (v0_dfsInit_fun spec W_walk) (v0_dfsStep_fun spec W_walk)
      hkM (.add tT .one) vT (.var v')) (mc2 (by v0in) m1 (mc4 mh (by v0in) (by v0in) m3 (v0MemSing m2))) ?_
  exact v0WL ((v0ShapeEqCond [.eq vT (.var v')] (fun _ hφ => List.mem_singleton.mp hφ ▸ rfl) _ _
    (dfsStepActive_v_rew_shape spec W_walk kT uT vT (.var v'))).1) (v0MemCons mh (v0MemSing (by v0in)))
private theorem dfsPersist_B_props (spec : BFVSpec) (kT t₁ uT : NumTerm) :
    let B := max (bfvBMax spec) (max kT.maxVar (max t₁.maxVar uT.maxVar))
    bfvBMax spec ≤ B ∧ kT.maxVar ≤ B ∧ t₁.maxVar ≤ B ∧ uT.maxVar ≤ B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
private def dfsPersistPred (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT t₁ uT : NumTerm) : TermPredForm :=
  let B := max (bfvBMax spec) (max kT.maxVar (max t₁.maxVar uT.maxVar))
  { boundVar := B + 1
    pred := fun τ =>
      .imp (.and (.le t₁ τ) (.le τ (dfsS spec)))
        (.mem ((dfsJobSpec spec W_walk).cellIdx kT τ uT) W_dfs)
    pred_maxVar := fun τ => by
      have hDT := dfsTerms_maxVar_le spec
      have hb := dfsPersist_B_props spec kT t₁ uT
      dsimp only [dfsJobSpec, VLJobSpec.cellIdx, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      have hDT := dfsTerms_maxVar_le spec
      have hb := dfsPersist_B_props spec kT t₁ uT
      have hS : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (dfsS spec) = evalSub s₂ ρ L (dfsS spec) :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsS spec) fun y hy =>
          hf y (Nat.le_trans hy (Nat.le_trans hDT.2.1 (Nat.le_succ_of_le hb.1))) ρ L hC
      have hV : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (dfsV spec) = evalSub s₂ ρ L (dfsV spec) :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsV spec) fun y hy =>
          hf y (Nat.le_trans hy (Nat.le_trans hDT.2.2 (Nat.le_succ_of_le hb.1))) ρ L hC
      have hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L kT = evalSub s₂ ρ L kT :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L kT fun y hy =>
          hf y (Nat.le_trans hy (Nat.le_succ_of_le hb.2.1)) ρ L hC
      have ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₁ :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L t₁ fun y hy =>
          hf y (Nat.le_trans hy (Nat.le_succ_of_le hb.2.2.1)) ρ L hC
      have hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L uT = evalSub s₂ ρ L uT :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L uT fun y hy =>
          hf y (Nat.le_trans hy (Nat.le_succ_of_le hb.2.2.2)) ρ L hC
      exact ⟨⟨fun ρ L hC => by
          show evalSub s₁ ρ L t₁ ≤ evalSub s₁ ρ L τ₁ ↔ evalSub s₂ ρ L t₁ ≤ evalSub s₂ ρ L τ₂
          rw [ht1 ρ L hC, hτ ρ L hC],
        fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L (dfsS spec) ↔
            evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L (dfsS spec)
          rw [hτ ρ L hC, hS ρ L hC]⟩,
        ⟨rfl, fun ρ L hC => by
          dsimp only [dfsJobSpec, VLJobSpec.cellIdx]
          show ((evalSub s₁ ρ L kT * (evalSub s₁ ρ L (dfsS spec) + 1)) + evalSub s₁ ρ L τ₁) *
              evalSub s₁ ρ L (dfsV spec) + evalSub s₁ ρ L uT =
            ((evalSub s₂ ρ L kT * (evalSub s₂ ρ L (dfsS spec) + 1)) + evalSub s₂ ρ L τ₂) *
              evalSub s₂ ρ L (dfsV spec) + evalSub s₂ ρ L uT
          rw [hk ρ L hC, hS ρ L hC, hτ ρ L hC, hV ρ L hC, hu ρ L hC]⟩⟩ }
private theorem sat_le_zero_eq_zero (t : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.le t .zero)) :
    satArithAtomP ρ L (.eq t .zero) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega
private theorem sat_eq_add_one_of_lt_le (z : Nat) (t₁ : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.lt (.var z) t₁))
    (h2 : satArithAtomP ρ L (.le t₁ (.add (.var z) .one))) :
    satArithAtomP ρ L (.eq t₁ (.add (.var z) .one)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
  omega
private theorem sat_le_add1_le (a b : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.le (.add a .one) b)) :
    satArithAtomP ρ L (.le a b) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega
private theorem sat_le_add1_lt (a b : NumTerm) (ρ L : Nat → Nat)
    (h1 : satArithAtomP ρ L (.le (.add a .one) b)) :
    satArithAtomP ρ L (.lt a b) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
  omega
private def v0_dfs_fixedPoint_persist (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT t₁ t₂ uT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt uT (dfsV spec),
      dfsStepActive spec W_walk kT uT uT,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT t₁ uT) W_dfs,
      .le t₁ t₂, .le t₂ (dfsS spec)]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT t₂ uT) W_dfs] := by
  let Pr := dfsPersistPred spec W_walk W_dfs kT t₁ uT
  let Γ0 : List SigmaB0Form :=
    [multiRunForm (walkJobSpec spec) W_walk,
     multiRunForm (dfsJobSpec spec W_walk) W_dfs,
     .lt kT (walkM spec), .lt uT (dfsV spec),
     dfsStepActive spec W_walk kT uT uT,
     .mem ((dfsJobSpec spec W_walk).cellIdx kT t₁ uT) W_dfs]
  have hind : V0ExtProof Γ0 [Pr.pred t₂] :=
    v0IndPred Pr Γ0 [] t₂
      (by
        dsimp only [Pr, dfsPersistPred]
        refine v0ImpR _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.eq t₁ .zero)
          (v0Arith1 (.le t₁ .zero) (.eq t₁ .zero) rfl rfl (sat_le_zero_eq_zero t₁)
            mh mh) ?_
        refine v0Cut1 (.eq kT kT) (v0WL (v0EqRefl kT) v0MemNil) ?_
        refine v0Cut1 (.eq uT uT) (v0WL (v0EqRefl uT) v0MemNil) ?_
        exact v0WL (v0_dfsCell_congr spec W_walk W_dfs kT t₁ uT kT .zero uT) (mc3 m1 m2 mh (v0MemSing (by v0in))))
      (fun z _ => by
        dsimp only [Pr, dfsPersistPred]
        refine v0ImpR _ _ (v0AndL _ _ ?_)
        refine v0OrLtLe (.var z) t₁ ?_ ?_
        · refine v0Cut1 (.eq t₁ (.add (.var z) .one))
            (v0Arith2 (.lt (.var z) t₁) (.le t₁ (.add (.var z) .one))
              (.eq t₁ (.add (.var z) .one)) rfl rfl rfl (sat_eq_add_one_of_lt_le z t₁)
              mh m1 mh) ?_
          refine v0Cut1 (.eq kT kT) (v0WL (v0EqRefl kT) v0MemNil) ?_
          refine v0Cut1 (.eq uT uT) (v0WL (v0EqRefl uT) v0MemNil) ?_
          exact v0WL (v0_dfsCell_congr spec W_walk W_dfs kT t₁ uT kT (.add (.var z) .one) uT)
            (mc3 m1 m2 mh (v0MemSing (by v0in)))
        · refine v0Cut1 (.le (.var z) (dfsS spec))
            (v0Arith1 (.le (.add (.var z) .one) (dfsS spec)) (.le (.var z) (dfsS spec)) rfl rfl
              (sat_le_add1_le (.var z) (dfsS spec)) m2 mh) ?_
          refine v0Cut1 (.lt (.var z) (dfsS spec))
            (v0Arith1 (.le (.add (.var z) .one) (dfsS spec)) (.lt (.var z) (dfsS spec)) rfl rfl
              (sat_le_add1_lt (.var z) (dfsS spec)) m3
              mh) ?_
          refine v0WL (Γ := [.imp (.and (.le t₁ (.var z)) (.le (.var z) (dfsS spec)))
                (.mem ((dfsJobSpec spec W_walk).cellIdx kT (.var z) uT) W_dfs),
              .le t₁ (.var z), .le (.var z) (dfsS spec), .lt (.var z) (dfsS spec),
              multiRunForm (walkJobSpec spec) W_walk,
              multiRunForm (dfsJobSpec spec W_walk) W_dfs,
              .lt kT (walkM spec), .lt uT (dfsV spec),
              dfsStepActive spec W_walk kT uT uT]) ?_ (by v0m)
          refine v0ImpL _ _
            (.andR _ _ (v0Ax (.le t₁ (.var z)) mh mh)
              (v0Ax (.le (.var z) (dfsS spec)) m1 mh)) ?_
          exact v0WL (v0_dfs_step_fwd spec W_walk W_dfs kT (.var z) uT uT)
            (mc3 (by v0in) (by v0in) (by v0in) (mc4 (by v0in) (by v0in) (by v0in) mh (v0MemSing (by v0in)))))
  refine v0CutW (Pr.pred t₂) hind (v0MemCons mh (mc4 m1 m2 m3 m4 (v0MemSing m5))) ?_
  dsimp only [Pr, dfsPersistPred]
  exact v0ImpL _ _
    (.andR _ _ (v0Ax (.le t₁ t₂) (by v0in) mh) (v0Ax (.le t₂ (dfsS spec)) (by v0in) mh))
    (v0Ax (.mem ((dfsJobSpec spec W_walk).cellIdx kT t₂ uT) W_dfs) mh mh)

/-- Root-halted persistence: once `DFS` job `kT < M` reaches a halted root state
`dfsPack spec sT pT vsT modeT` (`sT ≤ 1`, `0 < modeT < 3`) at step `t₁`, it stays in that exact
packed state at every step `t₂` with `t₁ ≤ t₂ ≤ S_dfs`. -/
def v0_dfs_halted_persist (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT t₁ t₂ sT pT vsT modeT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .le t₁ t₂, .le t₂ (dfsS spec),
      .lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .le sT .one, .lt .zero modeT,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT t₁ (dfsPack spec sT pT vsT modeT)) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT t₂ (dfsPack spec sT pT vsT modeT)) W_dfs] := by
  let uH := dfsPack spec sT pT vsT modeT
  refine v0CutW (.lt uH (dfsV spec)) (v0_dfsPack_lt spec sT pT vsT modeT)
    (mc3 (by v0in) (by v0in) (by v0in) (v0MemSing (by v0in))) ?_
  refine v0Cut1 (dfsStepInnerCase spec W_walk kT uH uH sT pT vsT modeT)
    (.andR _ _ (v0WL (v0EqRefl uH) v0MemNil)
      (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
        (v0Ax (.lt .zero modeT) (by v0in) mh)
        (.andR _ _ (v0Ax (.le sT .one) (by v0in) mh) (v0WL (v0EqRefl uH) v0MemNil)))))) ?_
  refine v0CutW (dfsStepActive spec W_walk kT uH uH)
    (v0_dfsStepActive_intro spec W_walk kT uH uH sT pT vsT modeT)
    (mc4 (by v0in) (by v0in) (by v0in) (by v0in) (v0MemSing mh)) ?_
  exact v0WL (v0_dfs_fixedPoint_persist spec W_walk W_dfs kT t₁ t₂ uH)
    (mc3 (by v0in) (by v0in) (by v0in) (mc4 m2 mh (by v0in) (by v0in) (v0MemSing (by v0in))))

end PNP.VLVNLSecondOrder
