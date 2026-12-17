/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10ProtocolPartitionIPCore

/-!
# Quasi-Additive LP `LP(T)`, Exact Dual `D(T)` of `PN(T)`'s Relaxation, & Weak Duality

This module formalizes Ueno's quasi-additive linear program `LP(T)` and proves algebraically
(without strong LP duality or external solvers) that `LP(T)` is identical to the dual `D(T)`
of the linear programming relaxation of Kamiyama's integer program `PN(T)` (`arXiv:1012.5130`,
Section 2.1 and Corollary 8):

1. **Core `Rat` Summation Infrastructure (`Section 1`):**
   - `ratListSum`, linearity, monotonicity, nested summation exchange (`ratListSum_swap`),
     `Nodup` splitting (`ratListSum_split_mem`), and `Nat`-to-`Rat` casting (`ratListSum_natCast`).
2. **LP Relaxation `PN_LP(T)`, Exact Dual `D(T)`, & `LP(T)` Equivalence (`Section 2`):**
   - `PNRelaxFeasible` and `pnFeasible_to_pnRelaxFeasible`.
   - `QuasiAdditiveFeasible` (`LP(T)`) with sign-unconstrained variables `φ, ψ : Rat`
     (avoiding the sign-restriction collapse where `ψ ≥ 0` reduces `QA` below `C^P`).
   - Explicit variable substitution `alphaOfPsi` (`λ_R = ∑_{c ∉ R} ψ_{c, R}`, with `λ_{C_T} = 0`)
     and canonical inverse lifting `psiOfLambda`, proving **Corollary 8**
     (`lp_equiv_dual_of_pnRelax`).
3. **Algebraic Weak Duality & KKN Rectangle LP Bounds (`Section 3`):**
   - Pure finite-sum weak duality (`pnRelaxDual_weak_duality`, `qa_obj_le_pnRelax_obj`).
   - Classical fractional rectangle cover LP `KKNRectCoverFeasible`, exact cover
     `KKNPartitionCoverFeasible`, dual `KKNDualFeasible`, `kkn_weak_duality`, and proof
     that `ψ ≥ 0` collapses `LP(T)` below any fractional rectangle partition
     (`qa_nonneg_psi_le_kkn_partition`).
-/

set_option autoImplicit false

namespace PNP.Kamiyama10QuasiAdditiveLPDualityCore

open PNP.FMP82FullBasisFormulaCore (listSum listSum_nil listSum_cons)
open PNP.Kamiyama10ProtocolPartitionIPCore

/-! ## Section 1: Rational List Summation & Core `Rat` Algebra Helpers -/

/-- Sum of `f` over a list `l` in lean core `Rat`. -/
def ratListSum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + ratListSum l f

/-- `ratListSum` on the empty list is `0`. -/
@[simp] theorem ratListSum_nil {α : Type} (f : α → Rat) : ratListSum [] f = 0 := rfl

/-- `ratListSum` on a cons cell splits off the head term. -/
@[simp] theorem ratListSum_cons {α : Type} (a : α) (l : List α) (f : α → Rat) :
    ratListSum (a :: l) f = f a + ratListSum l f := rfl

/-- `ratListSum` distributes over list append. -/
theorem ratListSum_append {α : Type} (l₁ l₂ : List α) (f : α → Rat) :
    ratListSum (l₁ ++ l₂) f = ratListSum l₁ f + ratListSum l₂ f := by
  induction l₁ with
  | nil => simp [Rat.zero_add]
  | cons a l₁ ih => simp [ih, Rat.add_assoc]

/-- Pointwise agreement on list members implies equal `ratListSum`. -/
theorem ratListSum_congr {α : Type} {l : List α} {f g : α → Rat}
    (h : ∀ x ∈ l, f x = g x) : ratListSum l f = ratListSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [ratListSum_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `ratListSum` is additive in the summand function. -/
theorem ratListSum_add {α : Type} (l : List α) (f g : α → Rat) :
    ratListSum l (fun x => f x + g x) = ratListSum l f + ratListSum l g := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons a l ih =>
      simp only [ratListSum_cons, ih, Rat.add_assoc]; congr 1
      rw [← Rat.add_assoc, Rat.add_comm (g a) (ratListSum l f), Rat.add_assoc]

/-- `ratListSum` of the constant zero function is `0`. -/
theorem ratListSum_zero {α : Type} (l : List α) : ratListSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [ih, Rat.zero_add]

/-- `ratListSum` vanishes when every element on the list maps to `0`. -/
theorem ratListSum_eq_zero_of_forall {α : Type} {l : List α} {f : α → Rat}
    (h : ∀ x ∈ l, f x = 0) : ratListSum l f = 0 := by
  rw [ratListSum_congr h, ratListSum_zero]

/-- A constant factor on the left pulls out of `ratListSum`. -/
theorem ratListSum_mul_left {α : Type} (c : Rat) (l : List α) (f : α → Rat) :
    c * ratListSum l f = ratListSum l (fun x => c * f x) := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons a l ih => simp only [ratListSum_cons, Rat.mul_add, ih]

/-- A constant factor on the right pulls out of `ratListSum`. -/
theorem ratListSum_mul_right {α : Type} (l : List α) (f : α → Rat) (c : Rat) :
    ratListSum l f * c = ratListSum l (fun x => f x * c) := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons a l ih => simp only [ratListSum_cons, Rat.add_mul, ih]

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

/-- Nonnegativity on every member of `l` implies `0 ≤ ratListSum l f`. -/
theorem ratListSum_nonneg {α : Type} {l : List α} {f : α → Rat}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ ratListSum l f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
      rw [ratListSum_cons, ← Rat.zero_add 0]
      exact rat_add_le_add (h a List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Pointwise `≤` on list members implies `ratListSum l f ≤ ratListSum l g`. -/
theorem ratListSum_le_ratListSum {α : Type} {l : List α} {f g : α → Rat}
    (h : ∀ x ∈ l, f x ≤ g x) : ratListSum l f ≤ ratListSum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
      simp only [ratListSum_cons]
      exact rat_add_le_add (h a List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Order of nested `ratListSum`s commutes. -/
theorem ratListSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    ratListSum l₁ (fun a => ratListSum l₂ (fun b => f a b)) =
      ratListSum l₂ (fun b => ratListSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [ratListSum_zero]
  | cons a l₁ ih => simp only [ratListSum_cons, ih, ← ratListSum_add]

/-- Casting a `Nat` `listSum` to `Rat` equals the `ratListSum` of cast terms. -/
theorem ratListSum_natCast {α : Type} (l : List α) (f : α → Nat) :
    ((listSum l f : Nat) : Rat) = ratListSum l (fun x => ((f x : Nat) : Rat)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listSum_cons, ratListSum_cons, Rat.natCast_add, ih]

/-- On a `Nodup` list `l`, if `f` vanishes away from `a ∈ l`, then `ratListSum l f = f a`. -/
theorem ratListSum_eq_single {α : Type} {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l)
    {f : α → Rat} (hf : ∀ b ∈ l, b ≠ a → f b = 0) : ratListSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      rw [ratListSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have hzero : ratListSum l f = 0 := ratListSum_eq_zero_of_forall fun b hb =>
          hf b (List.mem_cons_of_mem x hb) (fun hbx => hnd.1 (hbx ▸ hb))
        rw [hzero, Rat.add_zero]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hfx : f x = 0 := hf x List.mem_cons_self hxa
        rw [hfx, Rat.zero_add]
        exact ih hnd.2 hal (fun b hb hba => hf b (List.mem_cons_of_mem x hb) hba)

/-- Split a `ratListSum` over a `Nodup` list by isolating a single element `a ∈ l`. -/
theorem ratListSum_split_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Rat) {a : α} (ha : a ∈ l) :
    ratListSum l f = f a + ratListSum l (fun x => if x = a then 0 else f x) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      simp only [ratListSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have htail : ratListSum l (fun y => if y = x then 0 else f y) = ratListSum l f :=
          ratListSum_congr fun y hy => by have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hyx]
        simp only [↓reduceIte, Rat.zero_add, htail]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp only [hxa, ↓reduceIte, ih hnd.2 hal]
        rw [← Rat.add_assoc, Rat.add_comm (f x) (f a), Rat.add_assoc]

/-- Rewrite a `ratListSum` over `allMonoRects T` as a gated `ratListSum` over `allRects nx ny`. -/
theorem ratListSum_allMonoRects_eq {nx ny nz : Nat} (T : CommRel nx ny nz) (f : Rect nx ny → Rat) :
    ratListSum (allMonoRects T) f =
      ratListSum (allRects nx ny) (fun R => if T.isMonoBool R then f R else 0) := by
  unfold allMonoRects
  induction (allRects nx ny) with
  | nil => rfl
  | cons R l ih => cases hb : T.isMonoBool R <;> simp [hb, ih, Rat.zero_add]

/-! ## Section 2: LP Relaxation `PN_LP(T)`, Exact Dual `D(T)`, & Corollary 8 (`LP(T) ≃ D(T)`) -/

/-- Feasibility for the linear programming relaxation `PN_LP(T)` of integer program `PN(T)`
over nonnegative rationals `x : Rect nx ny → Rat` and `y : (R : Rect nx ny) → RectPart R → Rat`. -/
structure PNRelaxFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (x : Rect nx ny → Rat) (y : (R : Rect nx ny) → RectPart R → Rat) : Prop where
  -- Nonnegativity of rectangle weights `x_R ≥ 0`.
  x_nonneg : ∀ R, 0 ≤ x R
  -- Nonnegativity of split weights `y_{R, P} ≥ 0`.
  y_nonneg : ∀ R P, 0 ≤ y R P
  -- LP constraint `(1)`: every cell `c ∈ C_T` receives total weight `1`.
  c1 : ∀ c : Fin nx × Fin ny,
    ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) = 1
  -- LP constraint `(2)`: flow conservation for every proper subrectangle `R ∈ R*(T)`.
  c2 : ∀ R : Rect nx ny, R ≠ Rect.top nx ny T.nx_pos T.ny_pos →
    ratListSum (allRects nx ny) (fun V => ratListSum (allParts V) (fun P => if P.mem R then y V P else 0)) =
      ratListSum (allParts R) (fun P => y R P) + (if T.isMonoBool R then x R else 0)

/-- Objective value `∑_{R ∈ M(T)} x_R` of the LP relaxation `PN_LP(T)`. -/
def pnRelaxObj {nx ny nz : Nat} (T : CommRel nx ny nz) (x : Rect nx ny → Rat) : Rat :=
  ratListSum (allMonoRects T) x

/-- Specification of the exact LP relaxation optimum `LP_relax(PN(T)) = v`. -/
def IsMinPNRelaxObj {nx ny nz : Nat} (T : CommRel nx ny nz) (v : Rat) : Prop :=
  (∃ x y, PNRelaxFeasible T x y ∧ pnRelaxObj T x ≤ v) ∧
  ∀ x y, PNRelaxFeasible T x y → v ≤ pnRelaxObj T x

/-- Every integer feasible solution `(x, y)` of `PN(T)` embeds into `PNRelaxFeasible T` with
rational objective `((pnObj T x : Nat) : Rat)`. -/
theorem pnFeasible_to_pnRelaxFeasible {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Nat} {y : (R : Rect nx ny) → RectPart R → Nat} (hf : PNFeasible T x y) :
    let xr : Rect nx ny → Rat := fun R => ((x R : Nat) : Rat)
    let yr : (R : Rect nx ny) → RectPart R → Rat := fun R P => ((y R P : Nat) : Rat)
    PNRelaxFeasible T xr yr ∧ pnRelaxObj T xr = ((pnObj T x : Nat) : Rat) := by
  refine ⟨⟨fun _ => Rat.natCast_nonneg, fun _ _ => Rat.natCast_nonneg, ?_, ?_⟩, ?_⟩
  · intro c
    have h1 := congrArg (fun n : Nat => (n : Rat)) (hf.c1 c)
    rw [ratListSum_natCast] at h1
    calc ratListSum (allMonoRects T) (fun R => if R.memCell c then ((x R : Nat) : Rat) else 0)
        = ratListSum (allMonoRects T) (fun R => (((if R.memCell c then x R else 0 : Nat) : Rat))) :=
            ratListSum_congr fun R _ => by cases R.memCell c <;> rfl
      _ = 1 := h1
  · intro R hne
    have h2 := congrArg (fun n : Nat => (n : Rat)) (hf.c2 R hne)
    rw [ratListSum_natCast, Rat.natCast_add, ratListSum_natCast] at h2
    have hlhs : ratListSum (allRects nx ny) (fun V => ratListSum (allParts V)
        (fun P => if P.mem R then ((y V P : Nat) : Rat) else 0)) =
        ratListSum (allRects nx ny) (fun V => ((listSum (allParts V)
          (fun P => if P.mem R then y V P else 0) : Nat) : Rat)) :=
      ratListSum_congr fun V _ => by
        rw [ratListSum_natCast]; exact ratListSum_congr fun P _ => by cases P.mem R <;> rfl
    have hrhs_mono : (if T.isMonoBool R then ((x R : Nat) : Rat) else 0) =
        (((if T.isMonoBool R then x R else 0 : Nat) : Rat)) := by
      cases T.isMonoBool R <;> rfl
    rw [hlhs, h2, ← hrhs_mono]
  · simp [pnRelaxObj, pnObj, ratListSum_natCast]

/-- Exact LP dual `D(T)` of `PN_LP(T)` with sign-unconstrained dual variables `φ : Fin nx × Fin ny → Rat`
and `λ : Rect nx ny → Rat` normalized by `λ_{C_T} = 0`. -/
structure PNRelaxDualFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (φ : Fin nx × Fin ny → Rat) (lam : Rect nx ny → Rat) : Prop where
  -- Normalization at the full communication matrix `C_T` (outside `R*(T)`).
  lam_top : lam (Rect.top nx ny T.nx_pos T.ny_pos) = 0
  -- Dual inequality for every monochromatic rectangle `R ∈ M(T)`.
  d_mono : ∀ R, T.IsMono R →
    ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) + lam R ≤ 1
  -- Dual inequality for every rectangle `R` and canonical bipartition `P ∈ P(R)`.
  d_split : ∀ R, ∀ P : RectPart R, lam R ≤ lam P.fst + lam P.snd

/-- Ueno's quasi-additive linear program `LP(T)` (`arXiv:1012.5130`, Section 2.1): both
`φ : Fin nx × Fin ny → Rat` and `ψ : (Fin nx × Fin ny) → Rect nx ny → Rat` are sign-unconstrained. -/
structure QuasiAdditiveFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (φ : Fin nx × Fin ny → Rat) (ψ : (Fin nx × Fin ny) → Rect nx ny → Rat) : Prop where
  -- Monochromatic rectangle constraint: `∑_{c ∈ R} φ_c + ∑_{c ∉ R} ψ_{c, R} ≤ 1` for `R ∈ M(T)`.
  c_mono : ∀ R, T.IsMono R →
    ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) +
      ratListSum (allCells nx ny) (fun c => if !R.memCell c then ψ c R else 0) ≤ 1
  -- Subadditivity of outside corrections across every canonical partition `{V, W} ∈ P(R)`.
  c_split : ∀ R, ∀ P : RectPart R,
    ratListSum (allCells nx ny) (fun c => if !R.memCell c then ψ c R else 0) ≤
      ratListSum (allCells nx ny) (fun c => if !P.fst.memCell c then ψ c P.fst else 0) +
      ratListSum (allCells nx ny) (fun c => if !P.snd.memCell c then ψ c P.snd else 0)

/-- Objective value `∑_{c ∈ C_T} φ_c` of `LP(T)` (and identically of `D(T)`). -/
def qaObj {nx ny nz : Nat} (_T : CommRel nx ny nz) (φ : Fin nx × Fin ny → Rat) : Rat :=
  ratListSum (allCells nx ny) φ

/-- Specification of the exact optimal objective value `QA(T) = v` of `LP(T)`. -/
def IsMaxQAObj {nx ny nz : Nat} (T : CommRel nx ny nz) (v : Rat) : Prop :=
  (∃ φ ψ, QuasiAdditiveFeasible T φ ψ ∧ v ≤ qaObj T φ) ∧
  ∀ φ ψ, QuasiAdditiveFeasible T φ ψ → qaObj T φ ≤ v

/-- Algebraic substitution `α_R := ∑_{c ∈ C_T \ R} ψ_{c, R}` mapping `LP(T)` solutions
to `PN_LP(T)` dual solutions `D(T)`. -/
def alphaOfPsi {nx ny : Nat} (ψ : (Fin nx × Fin ny) → Rect nx ny → Rat) (R : Rect nx ny) : Rat :=
  ratListSum (allCells nx ny) (fun c => if !R.memCell c then ψ c R else 0)

/-- On the full rectangle `C_T`, `alphaOfPsi ψ (Rect.top ...) = 0` unconditionally. -/
theorem alphaOfPsi_top {nx ny : Nat} (hnx : 0 < nx) (hny : 0 < ny)
    (ψ : (Fin nx × Fin ny) → Rect nx ny → Rat) :
    alphaOfPsi ψ (Rect.top nx ny hnx hny) = 0 :=
  ratListSum_eq_zero_of_forall fun c _ => by simp [Rect.memCell_top hnx hny c]

/-- Forward direction of **Corollary 8**: every `LP(T)` feasible pair `(φ, ψ)` yields a
feasible solution `(φ, alphaOfPsi ψ)` to the exact dual `D(T)` of `PN_LP(T)`. -/
theorem qaFeasible_to_pnRelaxDual {nx ny nz : Nat} {T : CommRel nx ny nz}
    {φ : Fin nx × Fin ny → Rat} {ψ : (Fin nx × Fin ny) → Rect nx ny → Rat}
    (hf : QuasiAdditiveFeasible T φ ψ) :
    PNRelaxDualFeasible T φ (alphaOfPsi ψ) :=
  ⟨alphaOfPsi_top T.nx_pos T.ny_pos ψ, hf.c_mono, hf.c_split⟩

private def firstFalseInList {nx ny : Nat} (R : Rect nx ny) :
    List (Fin nx × Fin ny) → Option (Fin nx × Fin ny)
  | [] => none
  | c :: cs => if !R.memCell c then some c else firstFalseInList R cs

private theorem firstFalseInList_some {nx ny : Nat} {R : Rect nx ny}
    {l : List (Fin nx × Fin ny)} {c₀ : Fin nx × Fin ny}
    (hsub : ∀ c ∈ l, c ∈ allCells nx ny) (h : firstFalseInList R l = some c₀) :
    c₀ ∈ allCells nx ny ∧ R.memCell c₀ = false := by
  induction l with
  | nil => cases h
  | cons a cs ih =>
      unfold firstFalseInList at h
      cases hma : R.memCell a <;> simp [hma] at h
      · subst h; exact ⟨hsub a List.mem_cons_self, hma⟩
      · exact ih (fun c hc => hsub c (List.mem_cons_of_mem a hc)) h

private theorem firstFalseInList_none {nx ny : Nat} {R : Rect nx ny}
    {l : List (Fin nx × Fin ny)} (h : firstFalseInList R l = none) :
    ∀ c ∈ l, R.memCell c = true := by
  induction l with
  | nil => intro _ hc; cases hc
  | cons a cs ih =>
      unfold firstFalseInList at h
      cases hma : R.memCell a <;> simp [hma] at h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact hma
      · exact ih h c hcs

/-- Canonical cell `c_R ∈ C_T \ R` for every proper rectangle `R ≠ C_T` (and `none` for `C_T`). -/
def outsideCell? {nx ny : Nat} (R : Rect nx ny) : Option (Fin nx × Fin ny) :=
  firstFalseInList R (allCells nx ny)

/-- Inverse lifting from dual variables `lam : Rect nx ny → Rat` of `D(T)` to edge/cell weights
`ψ : (Fin nx × Fin ny) → Rect nx ny → Rat` of `LP(T)`. -/
def psiOfLambda {nx ny : Nat} (lam : Rect nx ny → Rat)
    (c : Fin nx × Fin ny) (R : Rect nx ny) : Rat :=
  match outsideCell? R with
  | none => 0
  | some c₀ => if c = c₀ then lam R else 0

/-- For any dual vector `lam` with `lam (Rect.top ...) = 0`, `alphaOfPsi (psiOfLambda lam)`
recovers `lam` identically on every rectangle `R`. -/
theorem alphaOfPsi_psiOfLambda {nx ny : Nat} (hnx : 0 < nx) (hny : 0 < ny)
    {lam : Rect nx ny → Rat} (htop : lam (Rect.top nx ny hnx hny) = 0) (R : Rect nx ny) :
    alphaOfPsi (psiOfLambda lam) R = lam R := by
  unfold alphaOfPsi psiOfLambda outsideCell?
  cases h : firstFalseInList R (allCells nx ny) with
  | none =>
      have hall : ∀ c ∈ allCells nx ny, R.memCell c = true := firstFalseInList_none h
      have htop_eq : R = Rect.top nx ny hnx hny :=
        Rect.eq_top_of_forall_memCell hnx hny fun c => hall c (mem_allCells c)
      subst htop_eq
      rw [htop]
      exact ratListSum_eq_zero_of_forall fun c _ => by simp [Rect.memCell_top hnx hny c]
  | some c₀ =>
      obtain ⟨hc₀_mem, hc₀_out⟩ := firstFalseInList_some (fun _ h => h) h
      rw [ratListSum_eq_single (allCells_nodup nx ny) hc₀_mem]
      · simp [hc₀_out]
      · intro c _ hne; cases R.memCell c <;> simp [hne]

/-- Backward direction of **Corollary 8**: every feasible `(φ, lam)` for `D(T)` lifts to a
feasible `(φ, psiOfLambda lam)` for `LP(T)` with the same objective `φ`. -/
theorem pnRelaxDual_to_qaFeasible {nx ny nz : Nat} {T : CommRel nx ny nz}
    {φ : Fin nx × Fin ny → Rat} {lam : Rect nx ny → Rat}
    (hd : PNRelaxDualFeasible T φ lam) :
    QuasiAdditiveFeasible T φ (psiOfLambda lam) := by
  refine ⟨fun R hm => ?_, fun R P => ?_⟩
  · have h := hd.d_mono R hm
    rwa [← alphaOfPsi_psiOfLambda T.nx_pos T.ny_pos hd.lam_top R] at h
  · have h := hd.d_split R P
    rwa [← alphaOfPsi_psiOfLambda T.nx_pos T.ny_pos hd.lam_top R,
      ← alphaOfPsi_psiOfLambda T.nx_pos T.ny_pos hd.lam_top P.fst,
      ← alphaOfPsi_psiOfLambda T.nx_pos T.ny_pos hd.lam_top P.snd] at h

/-- **Corollary 8 (Kamiyama 2010):** `LP(T)` and the LP dual `D(T)` of `PN_LP(T)` have the
exact same set of feasible objective vectors `φ : Fin nx × Fin ny → Rat`. -/
theorem lp_equiv_dual_of_pnRelax {nx ny nz : Nat} (T : CommRel nx ny nz)
    (φ : Fin nx × Fin ny → Rat) :
    (∃ ψ, QuasiAdditiveFeasible T φ ψ) ↔ (∃ lam, PNRelaxDualFeasible T φ lam) :=
  ⟨fun ⟨_, h⟩ => ⟨_, qaFeasible_to_pnRelaxDual h⟩, fun ⟨_, h⟩ => ⟨_, pnRelaxDual_to_qaFeasible h⟩⟩

/-! ## Section 3: Algebraic Weak Duality & KKN Rectangle LP Bounds -/

private theorem ratListSum_part_mem {nx ny : Nat} (f : Rect nx ny → Rat) {V : Rect nx ny}
    (P : RectPart V) :
    ratListSum (allRects nx ny) (fun R => if P.mem R then f R else 0) = f P.fst + f P.snd := by
  have h1 := ratListSum_split_mem (allRects_nodup nx ny)
    (fun R => if P.mem R then f R else 0) (mem_allRects P.fst)
  have h2 := ratListSum_split_mem (allRects_nodup nx ny)
    (fun R => if R = P.fst then 0 else if P.mem R then f R else 0) (mem_allRects P.snd)
  have hzero : ratListSum (allRects nx ny)
      (fun R => if R = P.snd then 0 else if R = P.fst then 0 else if P.mem R then f R else 0) = 0 :=
    ratListSum_eq_zero_of_forall fun R _ => by
      simp only [RectPart.mem, decide_eq_true_eq]
      by_cases hR1 : R = P.fst <;> by_cases hR2 : R = P.snd <;> simp [hR1, hR2]
  have hm1 : P.mem P.fst = true := by simp [RectPart.mem]
  have hm2 : P.mem P.snd = true := by simp [RectPart.mem]
  rw [h1, h2, hzero, Rat.add_zero]
  simp only [hm1, hm2, P.fst_ne_snd.symm, ↓reduceIte]

/-- **Algebraic Weak Duality (`D(T) ≤ PN_LP(T)`):** Every feasible `(φ, lam)` for `D(T)` has
objective at most every feasible `(x, y)` for `PN_LP(T)`. -/
theorem pnRelaxDual_weak_duality {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Rat} {y : (R : Rect nx ny) → RectPart R → Rat}
    {φ : Fin nx × Fin ny → Rat} {lam : Rect nx ny → Rat}
    (hp : PNRelaxFeasible T x y) (hd : PNRelaxDualFeasible T φ lam) :
    qaObj T φ ≤ pnRelaxObj T x := by
  let S_x : Rat := ratListSum (allMonoRects T) (fun R => x R * lam R)
  let S_y_in : Rat := ratListSum (allRects nx ny)
    (fun V => ratListSum (allParts V) (fun P => y V P * (lam P.fst + lam P.snd)))
  let S_y_out : Rat := ratListSum (allRects nx ny)
    (fun V => ratListSum (allParts V) (fun P => y V P * lam V))
  have hphi_expand : qaObj T φ = ratListSum (allMonoRects T)
      (fun R => x R * ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0)) := by
    unfold qaObj
    have h1 : ratListSum (allCells nx ny) φ =
        ratListSum (allCells nx ny) (fun c => ratListSum (allMonoRects T)
          (fun R => if R.memCell c then x R else 0) * φ c) :=
      ratListSum_congr fun c _ => by rw [hp.c1 c, Rat.one_mul]
    rw [h1]
    have h2 : ratListSum (allCells nx ny) (fun c => ratListSum (allMonoRects T)
          (fun R => if R.memCell c then x R else 0) * φ c) =
        ratListSum (allCells nx ny) (fun c => ratListSum (allMonoRects T)
          (fun R => if R.memCell c then x R * φ c else 0)) :=
      ratListSum_congr fun c _ => by
        rw [ratListSum_mul_right]
        exact ratListSum_congr fun R _ => by cases R.memCell c <;> simp [Rat.zero_mul]
    rw [h2, ratListSum_swap]
    exact ratListSum_congr fun R _ => by
      rw [ratListSum_mul_left]
      exact ratListSum_congr fun c _ => by cases R.memCell c <;> simp [Rat.mul_zero]
  have hflow_bal : S_y_in = S_y_out + S_x := by
    have hR : ∀ R : Rect nx ny,
        ratListSum (allRects nx ny)
          (fun V => ratListSum (allParts V) (fun P => if P.mem R then y V P * lam R else 0)) =
        ratListSum (allParts R) (fun P => y R P * lam R) +
          (if T.isMonoBool R then x R * lam R else 0) := by
      intro R
      have hLHS : ratListSum (allRects nx ny)
            (fun V => ratListSum (allParts V) (fun P => if P.mem R then y V P * lam R else 0)) =
          ratListSum (allRects nx ny)
            (fun V => ratListSum (allParts V) (fun P => if P.mem R then y V P else 0)) * lam R := by
        rw [ratListSum_mul_right]
        exact ratListSum_congr fun V _ => by
          rw [ratListSum_mul_right]
          exact ratListSum_congr fun P _ => by cases P.mem R <;> simp [Rat.zero_mul]
      have hRHS_y : ratListSum (allParts R) (fun P => y R P * lam R) =
          ratListSum (allParts R) (fun P => y R P) * lam R := (ratListSum_mul_right _ _ _).symm
      have hRHS_x : (if T.isMonoBool R then x R * lam R else 0) =
          (if T.isMonoBool R then x R else 0) * lam R := by
        cases T.isMonoBool R <;> simp [Rat.zero_mul]
      rw [hLHS, hRHS_y, hRHS_x, ← Rat.add_mul]
      by_cases htop : R = Rect.top nx ny T.nx_pos T.ny_pos
      · subst htop; rw [hd.lam_top, Rat.mul_zero, Rat.mul_zero]
      · rw [hp.c2 R htop]
    have hsumR := ratListSum_congr (l := allRects nx ny) fun R _ => hR R
    have hLHS_swap : ratListSum (allRects nx ny) (fun R => ratListSum (allRects nx ny)
          (fun V => ratListSum (allParts V) (fun P => if P.mem R then y V P * lam R else 0))) =
        S_y_in := by
      rw [ratListSum_swap]
      refine ratListSum_congr fun V _ => ?_
      rw [ratListSum_swap]
      refine ratListSum_congr fun P _ => ?_
      have heq : ratListSum (allRects nx ny) (fun R => if P.mem R then y V P * lam R else 0) =
          ratListSum (allRects nx ny) (fun R => if P.mem R then y V P * lam R else 0) := rfl
      rw [ratListSum_part_mem (fun R => y V P * lam R) P, ← Rat.mul_add]
    have hRHS_split : ratListSum (allRects nx ny) (fun R =>
          ratListSum (allParts R) (fun P => y R P * lam R) +
            (if T.isMonoBool R then x R * lam R else 0)) =
        S_y_out + S_x := by
      rw [ratListSum_add, ← ratListSum_allMonoRects_eq T (fun R => x R * lam R)]
    rw [hLHS_swap, hRHS_split] at hsumR
    exact hsumR
  have hmono_le : qaObj T φ + S_x ≤ pnRelaxObj T x := by
    rw [hphi_expand, ← ratListSum_add]
    refine ratListSum_le_ratListSum fun R hRm => ?_
    rw [← Rat.mul_add]
    have hm : T.IsMono R := (mem_allMonoRects T R).mp hRm
    simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hd.d_mono R hm) (hp.x_nonneg R)
  have hsplit_le : S_y_out ≤ S_y_in := by
    refine ratListSum_le_ratListSum fun R _ => ratListSum_le_ratListSum fun P _ => ?_
    exact Rat.mul_le_mul_of_nonneg_left (hd.d_split R P) (hp.y_nonneg R P)
  have hcomb := rat_add_le_add hmono_le hsplit_le
  have hrew : qaObj T φ + S_x + S_y_out = qaObj T φ + (S_x + S_y_out) := Rat.add_assoc _ _ _
  have hrew2 : pnRelaxObj T x + S_y_in = pnRelaxObj T x + (S_x + S_y_out) := by
    rw [hflow_bal, Rat.add_comm S_y_out S_x]
  rw [hrew, hrew2] at hcomb
  exact Rat.add_le_add_right.mp hcomb

/-- **Weak Duality (`QA(T) ≤ LP_relax(PN(T))`):** Every `LP(T)` feasible pair `(φ, ψ)` has
objective `qaObj T φ ≤ pnRelaxObj T x` for every `PNRelaxFeasible T x y`. -/
theorem qa_obj_le_pnRelax_obj {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Rat} {y : (R : Rect nx ny) → RectPart R → Rat}
    {φ : Fin nx × Fin ny → Rat} {ψ : (Fin nx × Fin ny) → Rect nx ny → Rat}
    (hp : PNRelaxFeasible T x y) (hq : QuasiAdditiveFeasible T φ ψ) :
    qaObj T φ ≤ pnRelaxObj T x :=
  pnRelaxDual_weak_duality hp (qaFeasible_to_pnRelaxDual hq)

/-- If an explicit cover `x` has `pnRelaxObj T x < qaObj T φ` for some `LP(T)` witness `(φ, ψ)`,
then `x` admits NO flow extension `y` satisfying `PNRelaxFeasible T x y`. -/
theorem pnRelax_infeasible_of_qa_gt {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Rat} {φ : Fin nx × Fin ny → Rat}
    {ψ : (Fin nx × Fin ny) → Rect nx ny → Rat}
    (hq : QuasiAdditiveFeasible T φ ψ) (hlt : pnRelaxObj T x < qaObj T φ) :
    ¬ ∃ y, PNRelaxFeasible T x y := fun ⟨_, hp⟩ =>
  Rat.not_le.mpr hlt (qa_obj_le_pnRelax_obj hp hq)

/-- Classical Karchmer–Kushilevitz–Nisan fractional monochromatic rectangle cover LP `KKN_rect_LP`:
every cell `c ∈ C_T` receives covering weight at least `1` from `M(T)`. -/
structure KKNRectCoverFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (x : Rect nx ny → Rat) : Prop where
  -- Nonnegativity of rectangle weights `x_R ≥ 0`.
  x_nonneg : ∀ R, 0 ≤ x R
  -- Covering constraint: every cell `c ∈ C_T` receives total weight at least `1`.
  cover : ∀ c : Fin nx × Fin ny,
    1 ≤ ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0)

/-- Exact fractional monochromatic rectangle partition cover (without tree-flow constraint `(2)`):
every cell `c ∈ C_T` receives total weight strictly equal to `1`. -/
structure KKNPartitionCoverFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (x : Rect nx ny → Rat) : Prop where
  -- Nonnegativity of rectangle weights `x_R ≥ 0`.
  x_nonneg : ∀ R, 0 ≤ x R
  -- Exact partitioning constraint: every cell `c ∈ C_T` receives total weight `1`.
  part : ∀ c : Fin nx × Fin ny,
    ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) = 1

/-- Dual of the classical KKN fractional rectangle cover LP: nonnegative cell weights `w_c ≥ 0`
summing to at most `1` on every monochromatic rectangle `R ∈ M(T)`. -/
structure KKNDualFeasible {nx ny nz : Nat} (T : CommRel nx ny nz)
    (w : Fin nx × Fin ny → Rat) : Prop where
  -- Nonnegativity of cell weights `w_c ≥ 0`.
  w_nonneg : ∀ c, 0 ≤ w c
  -- Rectangle packing constraint: `∑_{c ∈ R} w_c ≤ 1` for every `R ∈ M(T)`.
  pack : ∀ R, T.IsMono R →
    ratListSum (allCells nx ny) (fun c => if R.memCell c then w c else 0) ≤ 1

/-- Every `PNRelaxFeasible T x y` induces a `KKNRectCoverFeasible T x` by forgetting `(2)`. -/
theorem pnRelaxFeasible_to_kknRectCover {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Rat} {y : (R : Rect nx ny) → RectPart R → Rat}
    (hp : PNRelaxFeasible T x y) : KKNRectCoverFeasible T x :=
  ⟨hp.x_nonneg, fun c => by rw [hp.c1 c]; exact Rat.le_refl⟩

/-- Every `KKNPartitionCoverFeasible T x` is also a `KKNRectCoverFeasible T x`. -/
theorem kknPartition_to_kknRectCover {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Rat} (hp : KKNPartitionCoverFeasible T x) : KKNRectCoverFeasible T x :=
  ⟨hp.x_nonneg, fun c => by rw [hp.part c]; exact Rat.le_refl⟩

/-- Weak duality for the classical KKN rectangle LP: `∑_c w_c ≤ ∑_{R ∈ M(T)} x_R`. -/
theorem kkn_weak_duality {nx ny nz : Nat} {T : CommRel nx ny nz}
    {x : Rect nx ny → Rat} {w : Fin nx × Fin ny → Rat}
    (hp : KKNRectCoverFeasible T x) (hd : KKNDualFeasible T w) :
    qaObj T w ≤ pnRelaxObj T x := by
  have h1 : qaObj T w ≤ ratListSum (allCells nx ny) (fun c =>
      ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) * w c) :=
    ratListSum_le_ratListSum fun c _ => by
      simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right (hp.cover c) (hd.w_nonneg c)
  have h2 : ratListSum (allCells nx ny) (fun c =>
        ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) * w c) =
      ratListSum (allMonoRects T) (fun R =>
        x R * ratListSum (allCells nx ny) (fun c => if R.memCell c then w c else 0)) := by
    have ha : ratListSum (allCells nx ny) (fun c =>
          ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) * w c) =
        ratListSum (allCells nx ny) (fun c =>
          ratListSum (allMonoRects T) (fun R => if R.memCell c then x R * w c else 0)) :=
      ratListSum_congr fun c _ => by
        rw [ratListSum_mul_right]
        exact ratListSum_congr fun R _ => by cases R.memCell c <;> simp [Rat.zero_mul]
    rw [ha, ratListSum_swap]
    exact ratListSum_congr fun R _ => by
      rw [ratListSum_mul_left]
      exact ratListSum_congr fun c _ => by cases R.memCell c <;> simp [Rat.mul_zero]
  have h3 : ratListSum (allMonoRects T) (fun R =>
        x R * ratListSum (allCells nx ny) (fun c => if R.memCell c then w c else 0)) ≤
      pnRelaxObj T x :=
    ratListSum_le_ratListSum fun R hRm => by
      have hm := (mem_allMonoRects T R).mp hRm
      simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hd.pack R hm) (hp.x_nonneg R)
  rw [h2] at h1
  exact Rat.le_trans h1 h3

/-- Necessity of sign-unconstrained `ψ` in `LP(T)`: restricting `ψ ≥ 0` forces
`∑_{c ∈ R} φ_c ≤ 1` on every monochromatic `R ∈ M(T)`, collapsing `qaObj T φ` below any exact
monochromatic rectangle partition `KKNPartitionCoverFeasible T x` (e.g., `5 < 6` on the
`3×3` pinwheel `T_pin`). -/
theorem qa_nonneg_psi_le_kkn_partition {nx ny nz : Nat} {T : CommRel nx ny nz}
    {φ : Fin nx × Fin ny → Rat} {ψ : (Fin nx × Fin ny) → Rect nx ny → Rat}
    {x : Rect nx ny → Rat}
    (hq : QuasiAdditiveFeasible T φ ψ) (hpsi : ∀ c R, 0 ≤ ψ c R)
    (hp : KKNPartitionCoverFeasible T x) :
    qaObj T φ ≤ pnRelaxObj T x := by
  have h1 : qaObj T φ = ratListSum (allMonoRects T)
      (fun R => x R * ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0)) := by
    unfold qaObj
    have ha : ratListSum (allCells nx ny) φ =
        ratListSum (allCells nx ny) (fun c =>
          ratListSum (allMonoRects T) (fun R => if R.memCell c then x R * φ c else 0)) :=
      ratListSum_congr fun c _ => by
        calc φ c = 1 * φ c := (Rat.one_mul _).symm
          _ = ratListSum (allMonoRects T) (fun R => if R.memCell c then x R else 0) * φ c := by
                rw [hp.part c]
          _ = ratListSum (allMonoRects T) (fun R => if R.memCell c then x R * φ c else 0) := by
                rw [ratListSum_mul_right]
                exact ratListSum_congr fun R _ => by cases R.memCell c <;> simp [Rat.zero_mul]
    rw [ha, ratListSum_swap]
    exact ratListSum_congr fun R _ => by
      rw [ratListSum_mul_left]
      exact ratListSum_congr fun c _ => by cases R.memCell c <;> simp [Rat.mul_zero]
  rw [h1]
  refine ratListSum_le_ratListSum fun R hRm => ?_
  have hm := (mem_allMonoRects T R).mp hRm
  have halpha_nn : 0 ≤ alphaOfPsi ψ R := ratListSum_nonneg fun c _ => by
    cases R.memCell c <;> simp [hpsi c R]
  have hpack : ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) ≤ 1 := by
    have hc := hq.c_mono R hm
    change ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) +
      alphaOfPsi ψ R ≤ 1 at hc
    have hle1 : ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) + 0 ≤
        ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) + alphaOfPsi ψ R :=
      Rat.add_le_add_left.mpr halpha_nn
    rw [Rat.add_zero] at hle1
    exact Rat.le_trans hle1 hc
  simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hpack (hp.x_nonneg R)

end PNP.Kamiyama10QuasiAdditiveLPDualityCore
