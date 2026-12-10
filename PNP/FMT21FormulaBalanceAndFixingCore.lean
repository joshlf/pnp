/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98FormulaShrinkCore
import PNP.KRWBlockCompositionCore

/-!
# Random Projections, Formula Balancing, and Fixing Shrinkage (`FMT '21`, §§2–3)

This module formalizes the foundational carrier bridge, constructive Bonet–Buss (1994)
arbitrary-exponent formula balancing (`Theorem 2.4`), finite random projections, and
the quadratic De Morgan formula shrinkage theorem for `(q₀, q₁)`-fixing projections
from Yuval Filmus, Or Meir, and Avishay Tal, *Shrinkage under Random Projections, and
Cubic Formula Lower Bounds for `AC⁰`* (*ITCS 2021*,
`https://doi.org/10.4230/LIPIcs.ITCS.2021.89` ; ECCC TR20-180,
`https://eccc.weizmann.ac.il/report/2020/180/`):

1. **`DMFormula.ConstFree` Carrier & `KW` Protocol Bridge (`Section 1`):**
   - Bridges `Hastad98FormulaShrinkCore.DMFormula` (`const` leaf size `0`) with
     `KRWBlockCompositionCore.DeMorganFormula` (`const` leaf size `1`) strictly across
     `DMFormula.ConstFree` (`minDeMorganLeafSize_eq_minLeafSize_of_nonConstant`), and
     equips `CommProtocol` with `Fin π.leafCount`-indexed combinatorial rectangle sets
     (`commLeafAliceMem`, `commLeafBobMem`, `commLeafIndex`).
2. **Constructive Bonet–Buss (1994) Formula Balancing (`Section 2`, `Theorem 2.4`):**
   - Formalizes single-hole monotone De Morgan contexts `DMContext n` with the identity
     `C(A) ≡ C(0) ∨ (C(1) ∧ A)` and proves `fmt21_bb94_balancing`: for every `k ≥ 1`,
     every `φ : DMFormula n` has an equivalent formula `ψ` with
     `ψ.depth ≤ 3 * 4 ^ k * (Nat.log2 φ.leafSize + 1)` and
     `ψ.leafSize ^ k ≤ φ.leafSize ^ (k + 1)`.
3. **Finite Projections & `(q₀, q₁)`-Fixing Projections (`Section 3`, `Definitions 3.1, 3.4`):**
   - Defines `ProjAtom m`, `Projection n m`, constructive `ℚ`-valued distributions
     `FinDist α`, and `(q₀, q₁)`-fixing projections `IsFixingProj`.
4. **Fixing Shrinkage (`Section 4`, `Lemmas 3.8, 3.11, 3.13`, `Corollary 3.14`, `Theorem 3.6`, `Corollary 3.7`):**
   - Proves single-leaf shrinkage `fmt21_lemma3_8` (`Pr[L(f|_π) = 1] ≤ √(q₀ q₁) √L(f)`),
     conditional single-leaf shrinkage `fmt21_lemma3_11` via `fmt21_prop3_16_fixing_condI`
     and filter closure `fmt21_prop3_18_fixing_filter`, structural gate decomposition
     `fmt21_lemma3_13`, `fmt21_cor3_14`, balanced shrinkage `fmt21_thm3_6_fixing_shrinkage`,
     and general depth-free shrinkage `fmt21_cor3_7_fixing_shrinkage_general`.
-/

set_option autoImplicit false

namespace PNP.FMT21FormulaBalanceAndFixingCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.Hastad98FormulaShrinkCore
  (DMFormula minLeafSize exists_minimal_dmFormula minLeafSize_le_leafSize
   minLeafSize_congr minLeafSize_const minLeafSize_eq_zero_iff minLeafSize_eq_one_iff
   minLeafSize_and_le minLeafSize_or_le minLeafSize_update_le)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula CommProtocol SolvesKW NonConstant
   minDeMorganLeafSize minDeMorganLeafSize_achievable minDeMorganLeafSize_le_leafSize
   kw_nonmonotone_leafCount_iff)

/-! ## Section 1: `DMFormula.ConstFree` Bridge & `CommProtocol` Rectangles -/

section CarrierAndKWBridge

/-- Translate a `Hastad98FormulaShrinkCore.DMFormula n` to a
`KRWBlockCompositionCore.DeMorganFormula n`. -/
def dmToKRW {n : Nat} : DMFormula n → DeMorganFormula n
  | .const b => .const b
  | .lit i pos => .atom i pos
  | .and a b => .and (dmToKRW a) (dmToKRW b)
  | .or a b => .or (dmToKRW a) (dmToKRW b)

/-- Translate a `KRWBlockCompositionCore.DeMorganFormula n` to a
`Hastad98FormulaShrinkCore.DMFormula n`. -/
def krwToDM {n : Nat} : DeMorganFormula n → DMFormula n
  | .const b => .const b
  | .atom v pos => .lit v pos
  | .and l r => .and (krwToDM l) (krwToDM r)
  | .or l r => .or (krwToDM l) (krwToDM r)

/-- Evaluation is preserved identically by `dmToKRW`. -/
@[simp] theorem dmToKRW_eval {n : Nat} :
    ∀ (φ : DMFormula n) (x : Assignment n), (dmToKRW φ).eval x = φ.eval x
  | .const _, _ => rfl
  | .lit i pos, x => by
      dsimp only [dmToKRW, DeMorganFormula.eval, DMFormula.eval]
      cases x i <;> cases pos <;> rfl
  | .and a b, x => by
      simp [dmToKRW, DeMorganFormula.eval, DMFormula.eval, dmToKRW_eval a x, dmToKRW_eval b x]
  | .or a b, x => by
      simp [dmToKRW, DeMorganFormula.eval, DMFormula.eval, dmToKRW_eval a x, dmToKRW_eval b x]

/-- Evaluation is preserved identically by `krwToDM`. -/
@[simp] theorem krwToDM_eval {n : Nat} :
    ∀ (ψ : DeMorganFormula n) (x : Assignment n), (krwToDM ψ).eval x = ψ.eval x
  | .const _, _ => rfl
  | .atom v pos, x => by
      dsimp only [krwToDM, DMFormula.eval, DeMorganFormula.eval]
      cases x v <;> cases pos <;> rfl
  | .and l r, x => by
      simp [krwToDM, DMFormula.eval, DeMorganFormula.eval, krwToDM_eval l x, krwToDM_eval r x]
  | .or l r, x => by
      simp [krwToDM, DMFormula.eval, DeMorganFormula.eval, krwToDM_eval l x, krwToDM_eval r x]

/-- Constant-free `DMFormula` preserves `leafSize` exactly under `dmToKRW`. -/
theorem dmToKRW_leafSize_eq_of_constFree {n : Nat} :
    ∀ {φ : DMFormula n}, φ.ConstFree → (dmToKRW φ).leafSize = φ.leafSize
  | .const _, hcf => False.elim hcf
  | .lit _ _, _ => rfl
  | .and a b, hcf => by
      simp only [dmToKRW, DeMorganFormula.leafSize, DMFormula.leafSize,
        dmToKRW_leafSize_eq_of_constFree hcf.1, dmToKRW_leafSize_eq_of_constFree hcf.2]
  | .or a b, hcf => by
      simp only [dmToKRW, DeMorganFormula.leafSize, DMFormula.leafSize,
        dmToKRW_leafSize_eq_of_constFree hcf.1, dmToKRW_leafSize_eq_of_constFree hcf.2]

/-- `krwToDM` never increases leaf size (`.const` shrinks from `1` to `0`). -/
theorem krwToDM_leafSize_le {n : Nat} :
    ∀ ψ : DeMorganFormula n, (krwToDM ψ).leafSize ≤ ψ.leafSize
  | .const _ => Nat.zero_le 1
  | .atom _ _ => le_rfl
  | .and l r => by
      have hl := krwToDM_leafSize_le l
      have hr := krwToDM_leafSize_le r
      simp only [krwToDM, DMFormula.leafSize, DeMorganFormula.leafSize]
      omega
  | .or l r => by
      have hl := krwToDM_leafSize_le l
      have hr := krwToDM_leafSize_le r
      simp only [krwToDM, DMFormula.leafSize, DeMorganFormula.leafSize]
      omega

/-- `minLeafSize f` is always at most `minDeMorganLeafSize f`. -/
theorem minLeafSize_le_minDeMorganLeafSize {n : Nat} (f : Assignment n → Bool) :
    minLeafSize f ≤ minDeMorganLeafSize f := by
  obtain ⟨ψ, hsz, hev⟩ := minDeMorganLeafSize_achievable f
  calc minLeafSize f ≤ (krwToDM ψ).leafSize :=
        minLeafSize_le_leafSize (fun x => by simp [hev x])
    _ ≤ ψ.leafSize := krwToDM_leafSize_le ψ
    _ ≤ minDeMorganLeafSize f := hsz

/-- For every non-constant Boolean function `f`, `minDeMorganLeafSize f = minLeafSize f`. -/
theorem minDeMorganLeafSize_eq_minLeafSize_of_nonConstant {n : Nat}
    {f : Assignment n → Bool} (hnc : NonConstant f) :
    minDeMorganLeafSize f = minLeafSize f := by
  apply Nat.le_antisymm _ (minLeafSize_le_minDeMorganLeafSize f)
  obtain ⟨φ, hev, hsz, hc⟩ := exists_minimal_dmFormula f
  rcases hc with ⟨b, rfl⟩ | hcf
  · obtain ⟨x, y, hx, hy⟩ := hnc
    have h1 := hev x
    have h2 := hev y
    simp only [DMFormula.eval] at h1 h2
    rw [← h1] at hx
    rw [← h2] at hy
    rw [hx] at hy
    cases hy
  · calc minDeMorganLeafSize f ≤ (dmToKRW φ).leafSize :=
          minDeMorganLeafSize_le_leafSize f (fun x => by simp [hev x])
      _ = φ.leafSize := dmToKRW_leafSize_eq_of_constFree hcf
      _ = minLeafSize f := hsz

/-- Any non-constant `f` on `n > 0` inputs has a `KW(f)` protocol with
`π.leafCount ≤ minLeafSize f`. -/
theorem exists_kw_protocol_of_nonConstant {n : Nat} (hn : 0 < n)
    {f : Assignment n → Bool} (hnc : NonConstant f) :
    ∃ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.leafCount ≤ minLeafSize f ∧ SolvesKW π f := by
  obtain ⟨φ, hev, hsz, hc⟩ := exists_minimal_dmFormula f
  rcases hc with ⟨b, rfl⟩ | hcf
  · obtain ⟨x, y, hx, hy⟩ := hnc
    have h1 := hev x
    have h2 := hev y
    simp only [DMFormula.eval] at h1 h2
    rw [← h1] at hx
    rw [← h2] at hy
    rw [hx] at hy
    cases hy
  · refine (kw_nonmonotone_leafCount_iff hn f (minLeafSize f)).mpr
      ⟨dmToKRW φ, ?_, fun x => by simp [hev x]⟩
    rw [dmToKRW_leafSize_eq_of_constFree hcf, hsz]

/-- Index of the leaf reached by `π` on `(x, y)` in `{0, ..., π.leafCount - 1}`. -/
def commLeafIndex {X Y Out : Type} :
    CommProtocol X Y Out → X → Y → Nat
  | .leaf _, _, _ => 0
  | .alice bit onF onT, x, y =>
      if bit x then onF.leafCount + commLeafIndex onT x y else commLeafIndex onF x y
  | .bob bit onF onT, x, y =>
      if bit y then onF.leafCount + commLeafIndex onT x y else commLeafIndex onF x y

/-- Every execution `(x, y)` hits a leaf index strictly below `π.leafCount`. -/
theorem commLeafIndex_lt {X Y Out : Type} :
    ∀ (π : CommProtocol X Y Out) (x : X) (y : Y), commLeafIndex π x y < π.leafCount
  | .leaf _, _, _ => Nat.zero_lt_one
  | .alice bit onF onT, x, y => by
      dsimp only [commLeafIndex, CommProtocol.leafCount]
      split_ifs
      · have := commLeafIndex_lt onT x y; omega
      · have := commLeafIndex_lt onF x y; omega
  | .bob bit onF onT, x, y => by
      dsimp only [commLeafIndex, CommProtocol.leafCount]
      split_ifs
      · have := commLeafIndex_lt onT x y; omega
      · have := commLeafIndex_lt onF x y; omega

/-- Output label stored at leaf index `ℓ : Nat` of `π`. -/
def commLeafOutput {X Y Out : Type} : CommProtocol X Y Out → Nat → Out
  | .leaf o, _ => o
  | .alice _ onF onT, ℓ =>
      if ℓ < onF.leafCount then commLeafOutput onF ℓ
      else commLeafOutput onT (ℓ - onF.leafCount)
  | .bob _ onF onT, ℓ =>
      if ℓ < onF.leafCount then commLeafOutput onF ℓ
      else commLeafOutput onT (ℓ - onF.leafCount)

/-- `π.run x y` equals the output stored at `commLeafIndex π x y`. -/
theorem commLeafOutput_leafIndex {X Y Out : Type} :
    ∀ (π : CommProtocol X Y Out) (x : X) (y : Y),
      commLeafOutput π (commLeafIndex π x y) = π.run x y
  | .leaf _, _, _ => rfl
  | .alice bit onF onT, x, y => by
      dsimp only [commLeafIndex, commLeafOutput, CommProtocol.run]
      cases hbx : bit x
      · simp only [Bool.false_eq_true, ↓reduceIte, commLeafIndex_lt onF x y]
        exact commLeafOutput_leafIndex onF x y
      · simp only [↓reduceIte,
          show ¬ (onF.leafCount + commLeafIndex onT x y < onF.leafCount) by omega,
          Nat.add_sub_cancel_left]
        exact commLeafOutput_leafIndex onT x y
  | .bob bit onF onT, x, y => by
      dsimp only [commLeafIndex, commLeafOutput, CommProtocol.run]
      cases hby : bit y
      · simp only [Bool.false_eq_true, ↓reduceIte, commLeafIndex_lt onF x y]
        exact commLeafOutput_leafIndex onF x y
      · simp only [↓reduceIte,
          show ¬ (onF.leafCount + commLeafIndex onT x y < onF.leafCount) by omega,
          Nat.add_sub_cancel_left]
        exact commLeafOutput_leafIndex onT x y

/-- Alice-side combinatorial rectangle membership `x ∈ A_ℓ` for leaf `ℓ`. -/
def commLeafAliceMem {X Y Out : Type} : CommProtocol X Y Out → Nat → X → Bool
  | .leaf _, ℓ, _ => decide (ℓ = 0)
  | .alice bit onF onT, ℓ, x =>
      if ℓ < onF.leafCount then (!bit x) && commLeafAliceMem onF ℓ x
      else bit x && commLeafAliceMem onT (ℓ - onF.leafCount) x
  | .bob _ onF onT, ℓ, x =>
      if ℓ < onF.leafCount then commLeafAliceMem onF ℓ x
      else commLeafAliceMem onT (ℓ - onF.leafCount) x

/-- Bob-side combinatorial rectangle membership `y ∈ B_ℓ` for leaf `ℓ`. -/
def commLeafBobMem {X Y Out : Type} : CommProtocol X Y Out → Nat → Y → Bool
  | .leaf _, ℓ, _ => decide (ℓ = 0)
  | .alice _ onF onT, ℓ, y =>
      if ℓ < onF.leafCount then commLeafBobMem onF ℓ y
      else commLeafBobMem onT (ℓ - onF.leafCount) y
  | .bob bit onF onT, ℓ, y =>
      if ℓ < onF.leafCount then (!bit y) && commLeafBobMem onF ℓ y
      else bit y && commLeafBobMem onT (ℓ - onF.leafCount) y

/-- Rectangle characterization: `commLeafIndex π x y = ℓ` iff
`commLeafAliceMem π ℓ x = true ∧ commLeafBobMem π ℓ y = true`. -/
theorem commLeafIndex_eq_iff {X Y Out : Type} :
    ∀ (π : CommProtocol X Y Out) (ℓ : Nat) (x : X) (y : Y),
      commLeafIndex π x y = ℓ ↔
        commLeafAliceMem π ℓ x = true ∧ commLeafBobMem π ℓ y = true
  | .leaf _, ℓ, _, _ => by
      simp [commLeafIndex, commLeafAliceMem, commLeafBobMem, eq_comm]
  | .alice bit onF onT, ℓ, x, y => by
      dsimp only [commLeafIndex, commLeafAliceMem, commLeafBobMem]
      by_cases hlt : ℓ < onF.leafCount
      · cases hbx : bit x
        · simp [hlt]
          exact commLeafIndex_eq_iff onF ℓ x y
        · simp [hlt]
          omega
      · cases hbx : bit x
        · simp [hlt]
          have := commLeafIndex_lt onF x y
          omega
        · simp [hlt]
          rw [← commLeafIndex_eq_iff onT (ℓ - onF.leafCount) x y]
          omega
  | .bob bit onF onT, ℓ, x, y => by
      dsimp only [commLeafIndex, commLeafAliceMem, commLeafBobMem]
      by_cases hlt : ℓ < onF.leafCount
      · cases hby : bit y
        · simp [hlt]
          exact commLeafIndex_eq_iff onF ℓ x y
        · simp [hlt]
          omega
      · cases hby : bit y
        · simp [hlt]
          have := commLeafIndex_lt onF x y
          omega
        · simp [hlt]
          rw [← commLeafIndex_eq_iff onT (ℓ - onF.leafCount) x y]
          omega

end CarrierAndKWBridge

/-! ## Section 2: Constructive Bonet–Buss (1994) `[BB94]` Formula Balancing -/

section BB94Balancing

/-- Single-hole De Morgan formula context over `n` variables. -/
inductive DMContext (n : Nat) : Type where
  | hole : DMContext n
  | andL (C : DMContext n) (r : DMFormula n) : DMContext n
  | andR (l : DMFormula n) (C : DMContext n) : DMContext n
  | orL (C : DMContext n) (r : DMFormula n) : DMContext n
  | orR (l : DMFormula n) (C : DMContext n) : DMContext n
  deriving DecidableEq, Repr

/-- Plug a subformula `v` into the single hole of `C`. -/
def DMContext.plug {n : Nat} : DMContext n → DMFormula n → DMFormula n
  | .hole, v => v
  | .andL C r, v => .and (C.plug v) r
  | .andR l C, v => .and l (C.plug v)
  | .orL C r, v => .or (C.plug v) r
  | .orR l C, v => .or l (C.plug v)

/-- Number of literal leaves strictly inside the context `C` outside its hole. -/
def DMContext.leafSize {n : Nat} : DMContext n → Nat
  | .hole => 0
  | .andL C r => C.leafSize + r.leafSize
  | .andR l C => l.leafSize + C.leafSize
  | .orL C r => C.leafSize + r.leafSize
  | .orR l C => l.leafSize + C.leafSize

/-- Plugging `v` into `C` adds their leaf sizes exactly. -/
@[simp] theorem DMContext.leafSize_plug {n : Nat} (C : DMContext n) (v : DMFormula n) :
    (C.plug v).leafSize = C.leafSize + v.leafSize := by
  induction C with
  | hole => simp [plug, leafSize]
  | andL C r ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega
  | andR l C ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega
  | orL C r ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega
  | orR l C ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega

/-- Single-hole `DMContext` evaluation is monotone in the plugged subformula. -/
theorem DMContext.monotone {n : Nat} (C : DMContext n) {a b : DMFormula n} (x : Assignment n)
    (hab : a.eval x = true → b.eval x = true) :
    (C.plug a).eval x = true → (C.plug b).eval x = true := by
  induction C with
  | hole => exact hab
  | andL C r ih =>
      simp only [plug, DMFormula.eval, Bool.and_eq_true]
      exact fun ⟨hc, hr⟩ => ⟨ih hc, hr⟩
  | andR l C ih =>
      simp only [plug, DMFormula.eval, Bool.and_eq_true]
      exact fun ⟨hl, hc⟩ => ⟨hl, ih hc⟩
  | orL C r ih =>
      simp only [plug, DMFormula.eval, Bool.or_eq_true]
      exact fun h => h.elim (fun hc => Or.inl (ih hc)) Or.inr
  | orR l C ih =>
      simp only [plug, DMFormula.eval, Bool.or_eq_true]
      exact fun h => h.elim Or.inl (fun hc => Or.inr (ih hc))

/-- Exact Shannon decomposition across any single-hole context:
`C(v) ≡ C(0) ∨ (C(1) ∧ v)` (`[BB94]` monotone-context trick). -/
theorem DMContext.eval_decompose {n : Nat} (C : DMContext n) (v : DMFormula n)
    (x : Assignment n) :
    (C.plug v).eval x =
      ((C.plug (.const false)).eval x || ((C.plug (.const true)).eval x && v.eval x)) := by
  cases hv : v.eval x
  · suffices h : (C.plug v).eval x = (C.plug (.const false)).eval x by
      simpa [hv] using h
    induction C with
    | hole => simpa [plug, DMFormula.eval] using hv
    | andL C r ih => simp [plug, DMFormula.eval, ih]
    | andR l C ih => simp [plug, DMFormula.eval, ih]
    | orL C r ih => simp [plug, DMFormula.eval, ih]
    | orR l C ih => simp [plug, DMFormula.eval, ih]
  · have h1 : (C.plug v).eval x = (C.plug (.const true)).eval x := by
      induction C with
      | hole => simpa [plug, DMFormula.eval] using hv
      | andL C r ih => simp [plug, DMFormula.eval, ih]
      | andR l C ih => simp [plug, DMFormula.eval, ih]
      | orL C r ih => simp [plug, DMFormula.eval, ih]
      | orR l C ih => simp [plug, DMFormula.eval, ih]
    rw [h1]
    cases h0 : (C.plug (.const false)).eval x
    · simp
    · have htrue := C.monotone (a := .const false) (b := .const true) x (fun h => by cases h) h0
      simp [htrue]

/-- Split a constant-free formula `φ` of size `> T` (`1 ≤ T`) into `(C, a, b, isAnd)`
where `C.plug (gate a b) = φ`, `a.leafSize ≤ T`, `b.leafSize ≤ T`, and
`T < a.leafSize + b.leafSize`. -/
def findHeavySplit {n : Nat} (φ : DMFormula n) (T : Nat) (hcf : φ.ConstFree) (hT : 1 ≤ T)
    (hlt : T < φ.leafSize) :
    {res : DMContext n × DMFormula n × DMFormula n × Bool //
      res.1.plug (if res.2.2.2 then .and res.2.1 res.2.2.1 else .or res.2.1 res.2.2.1) = φ ∧
      res.2.1.ConstFree ∧ res.2.2.1.ConstFree ∧
      res.2.1.leafSize ≤ T ∧ res.2.2.1.leafSize ≤ T ∧
      T < res.2.1.leafSize + res.2.2.1.leafSize} :=
  match φ with
  | .const _ => False.elim hcf
  | .lit _ _ =>
      by exfalso; dsimp only [DMFormula.leafSize] at hlt; omega
  | .and a b =>
      if ha : T < a.leafSize then
        let sub := findHeavySplit a T hcf.1 hT ha
        ⟨(.andL sub.1.1 b, sub.1.2), by
          rcases sub.2 with ⟨hp, h1, h2, h3, h4, h5⟩
          exact ⟨by simp [DMContext.plug, hp], h1, h2, h3, h4, h5⟩⟩
      else if hb : T < b.leafSize then
        let sub := findHeavySplit b T hcf.2 hT hb
        ⟨(.andR a sub.1.1, sub.1.2), by
          rcases sub.2 with ⟨hp, h1, h2, h3, h4, h5⟩
          exact ⟨by simp [DMContext.plug, hp], h1, h2, h3, h4, h5⟩⟩
      else
        ⟨(.hole, a, b, true),
          ⟨rfl, hcf.1, hcf.2, Nat.le_of_not_lt ha, Nat.le_of_not_lt hb, hlt⟩⟩
  | .or a b =>
      if ha : T < a.leafSize then
        let sub := findHeavySplit a T hcf.1 hT ha
        ⟨(.orL sub.1.1 b, sub.1.2), by
          rcases sub.2 with ⟨hp, h1, h2, h3, h4, h5⟩
          exact ⟨by simp [DMContext.plug, hp], h1, h2, h3, h4, h5⟩⟩
      else if hb : T < b.leafSize then
        let sub := findHeavySplit b T hcf.2 hT hb
        ⟨(.orR a sub.1.1, sub.1.2), by
          rcases sub.2 with ⟨hp, h1, h2, h3, h4, h5⟩
          exact ⟨by simp [DMContext.plug, hp], h1, h2, h3, h4, h5⟩⟩
      else
        ⟨(.hole, a, b, false),
          ⟨rfl, hcf.1, hcf.2, Nat.le_of_not_lt ha, Nat.le_of_not_lt hb, hlt⟩⟩
termination_by φ.leafSize
decreasing_by
  all_goals
    simp only [DMFormula.leafSize]
    try have := DMFormula.one_le_leafSize_of_constFree hcf.1
    try have := DMFormula.one_le_leafSize_of_constFree hcf.2
    omega

/-- Depth-step recurrence `bbStepBound m s` for `[BB94]` balancing with threshold `1 / m`. -/
def bbStepBound (m s : Nat) : Nat :=
  if m ≤ 1 then s
  else if s ≤ m then s
  else bbStepBound m (((m - 1) * s) / m) + 1
termination_by s
decreasing_by
  have h1 : (m - 1) * s < m * s := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact Nat.div_lt_of_lt_mul h1

/-- `bbStepBound m` is monotone in `s`. -/
theorem bbStepBound_mono (m : Nat) :
    ∀ {a b : Nat}, a ≤ b → bbStepBound m a ≤ bbStepBound m b := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      by_cases hm : m ≤ 1
      · simp [bbStepBound, hm, hab]
      · have hm2 : 2 ≤ m := by omega
        by_cases hb : b ≤ m
        · have ha : a ≤ m := le_trans hab hb
          conv_lhs => rw [bbStepBound]; simp only [hm, ha, ↓reduceIte]
          conv_rhs => rw [bbStepBound]; simp only [hm, hb, ↓reduceIte]
          exact hab
        · have hbgt : m < b := by omega
          by_cases ha : a ≤ m
          · conv_lhs => rw [bbStepBound]; simp only [hm, ha, ↓reduceIte]
            conv_rhs => rw [bbStepBound]; simp only [hm, hb, ↓reduceIte]
            have hstep : m - 1 ≤ ((m - 1) * b) / m := by
              rw [Nat.le_div_iff_mul_le (by omega)]
              exact Nat.mul_le_mul_left _ (le_of_lt hbgt)
            have hlt : ((m - 1) * b) / m < b := by
              apply Nat.div_lt_of_lt_mul
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            have ihm := ih (((m - 1) * b) / m) hlt hstep
            have hbm1 : bbStepBound m (m - 1) = m - 1 := by
              rw [bbStepBound]; simp only [hm, show m - 1 ≤ m by omega, ↓reduceIte]
            rw [hbm1] at ihm
            omega
          · conv_lhs => rw [bbStepBound]; simp only [hm, ha, ↓reduceIte]
            conv_rhs => rw [bbStepBound]; simp only [hm, hb, ↓reduceIte]
            have hlt : ((m - 1) * b) / m < b := by
              apply Nat.div_lt_of_lt_mul
              exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            have hdiv : ((m - 1) * a) / m ≤ ((m - 1) * b) / m :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ hab)
            exact Nat.add_le_add_right (ih _ hlt hdiv) 1

private def bbDecayStep (m s : Nat) : Nat := ((m - 1) * s) / m

private theorem bbDecayStep_iterate_le_half {m : Nat} (hm : 2 ≤ m) :
    ∀ (s : Nat), 1 ≤ s → (bbDecayStep m)^[m] s ≤ s / 2 := by
  intro s hs
  have hm0 : (0 : ℚ) < (m : ℚ) := by positivity
  have hm1_pos : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hm1_ne : (m : ℚ) - 1 ≠ 0 := ne_of_gt hm1_pos
  have hstep_rat : ∀ x : Nat,
      ((bbDecayStep m x : Nat) : ℚ) ≤ ((m - 1 : ℚ) / (m : ℚ)) * (x : ℚ) := by
    intro x
    unfold bbDecayStep
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    have hnat : ((m - 1) * x / m) * m ≤ (m - 1) * x := Nat.div_mul_le_self _ _
    have hcast : (((m - 1) * x / m : Nat) : ℚ) * (m : ℚ) ≤ ((m - 1 : Nat) : ℚ) * (x : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
    exact hcast
  have hpow_rat : ∀ t : Nat, (((bbDecayStep m)^[t] s : Nat) : ℚ) ≤
      ((m - 1 : ℚ) / (m : ℚ)) ^ t * (s : ℚ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hm1 : (0 : ℚ) ≤ (m - 1 : ℚ) / (m : ℚ) := by positivity
        calc (((bbDecayStep m ((bbDecayStep m)^[t] s) : Nat) : ℚ))
            ≤ ((m - 1 : ℚ) / (m : ℚ)) * (((bbDecayStep m)^[t] s : Nat) : ℚ) := hstep_rat _
          _ ≤ ((m - 1 : ℚ) / (m : ℚ)) * (((m - 1 : ℚ) / (m : ℚ)) ^ t * (s : ℚ)) :=
              mul_le_mul_of_nonneg_left ih hm1
          _ = ((m - 1 : ℚ) / (m : ℚ)) ^ (t + 1) * (s : ℚ) := by
              rw [pow_succ', mul_assoc]
  have hber_nat : ∀ t : Nat, 1 + (t : ℚ) * (1 / ((m : ℚ) - 1)) ≤ (1 + 1 / ((m : ℚ) - 1)) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have hc : (0 : ℚ) ≤ 1 / ((m : ℚ) - 1) := by positivity
        have ht_nn : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
        have htc_nn : 0 ≤ (t : ℚ) * (1 / ((m : ℚ) - 1)) * (1 / ((m : ℚ) - 1)) := by positivity
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        calc 1 + ((t : ℚ) + 1) * (1 / ((m : ℚ) - 1))
            = (1 + (t : ℚ) * (1 / ((m : ℚ) - 1))) + 1 / ((m : ℚ) - 1) := by ring
          _ ≤ (1 + (t : ℚ) * (1 / ((m : ℚ) - 1))) * (1 + 1 / ((m : ℚ) - 1)) := by linarith
          _ ≤ (1 + 1 / ((m : ℚ) - 1)) ^ t * (1 + 1 / ((m : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_right ih (by positivity)
  have hber : (2 : ℚ) < ((m : ℚ) / ((m : ℚ) - 1)) ^ m := by
    have hsplit : (m : ℚ) / ((m : ℚ) - 1) = 1 + 1 / ((m : ℚ) - 1) := by
      field_simp [hm1_ne]
      ring
    rw [hsplit]
    have h1 := hber_nat m
    have hlt2 : (2 : ℚ) < 1 + (m : ℚ) * (1 / ((m : ℚ) - 1)) := by
      rw [← sub_pos]
      have heq : 1 + (m : ℚ) * (1 / ((m : ℚ) - 1)) - 2 = 1 / ((m : ℚ) - 1) := by
        field_simp [hm1_ne]
        ring
      rw [heq]
      positivity
    exact lt_of_lt_of_le hlt2 h1
  have hfrac_lt : ((m - 1 : ℚ) / (m : ℚ)) ^ m < 1 / 2 := by
    have hinv : (((m : ℚ) - 1) / (m : ℚ)) ^ m = (((m : ℚ) / ((m : ℚ) - 1)) ^ m)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv]
    exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have h2s : (((bbDecayStep m)^[m] s : Nat) : ℚ) < (s : ℚ) / 2 := by
    calc (((bbDecayStep m)^[m] s : Nat) : ℚ)
        ≤ ((m - 1 : ℚ) / (m : ℚ)) ^ m * (s : ℚ) := hpow_rat m
      _ < (1 / 2 : ℚ) * (s : ℚ) := mul_lt_mul_of_pos_right hfrac_lt hs_pos
      _ = (s : ℚ) / 2 := by ring
  have hnat_lt : 2 * (bbDecayStep m)^[m] s < s := by
    have : (2 * ((bbDecayStep m)^[m] s : Nat) : ℚ) < (s : ℚ) := by linarith
    exact_mod_cast this
  omega

/-- `bbStepBound m s ≤ m * (Nat.log2 s + 1)` whenever `2 ≤ m` and `1 ≤ s`. -/
theorem bbStepBound_le_mul_log2 {m : Nat} (hm : 2 ≤ m) :
    ∀ {s : Nat}, 1 ≤ s → bbStepBound m s ≤ m * (Nat.log2 s + 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro hs
      by_cases hsm : s ≤ m
      · rw [bbStepBound]
        simp only [show ¬ m ≤ 1 by omega, ↓reduceIte, hsm]
        exact le_trans hsm (Nat.le_mul_of_pos_right m (Nat.succ_pos _))
      · have hm_lt_s : m < s := by omega
        have hchain : ∀ t s₀ : Nat,
            bbStepBound m s₀ ≤ t + max m (bbStepBound m ((bbDecayStep m)^[t] s₀)) := by
          intro t
          induction t with
          | zero => intro s₀; simp
          | succ t iht =>
              intro s₀
              by_cases hs₀ : s₀ ≤ m
              · rw [bbStepBound]; simp only [show ¬ m ≤ 1 by omega, hs₀, ↓reduceIte]
                exact le_trans hs₀ (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
              · conv_lhs => rw [bbStepBound]; simp only [show ¬ m ≤ 1 by omega, hs₀, ↓reduceIte]
                have hsub := iht (bbDecayStep m s₀)
                dsimp only [bbDecayStep] at hsub
                rw [Function.iterate_succ_apply]
                change bbStepBound m (((m - 1) * s₀) / m) + 1 ≤
                  t + 1 + max m (bbStepBound m ((bbDecayStep m)^[t] (((m - 1) * s₀) / m)))
                omega
        have hstep_m := hchain m s
        have hhalf := bbDecayStep_iterate_le_half hm s hs
        have hlog_s : 1 ≤ Nat.log2 s := by
          by_contra h0
          have hz : Nat.log2 s = 0 := by omega
          have hlt : s < 2 ^ 1 := (Nat.log2_lt (by omega)).mp (by omega)
          omega
        by_cases hzero : (bbDecayStep m)^[m] s = 0
        · rw [hzero] at hstep_m
          have hb0 : bbStepBound m 0 = 0 := by
            rw [bbStepBound]
            simp [show ¬ m ≤ 1 by omega]
          rw [hb0] at hstep_m
          have h2m : m + max m 0 ≤ m * (Nat.log2 s + 1) := by
            have : m + max m 0 = m * 2 := by omega
            rw [this]
            exact Nat.mul_le_mul_left m (by omega)
          exact le_trans hstep_m h2m
        · have hs'_pos : 1 ≤ (bbDecayStep m)^[m] s := Nat.pos_of_ne_zero hzero
          have hs'_lt : (bbDecayStep m)^[m] s < s := by omega
          have hih := ih _ hs'_lt hs'_pos
          have hlog_half : Nat.log2 ((bbDecayStep m)^[m] s) + 1 ≤ Nat.log2 s := by
            have h2pow : 2 ^ (Nat.log2 ((bbDecayStep m)^[m] s) + 1) ≤ s := by
              have h1 := (Nat.log2_self_le hzero)
              rw [pow_succ, Nat.mul_two]
              omega
            exact (Nat.le_log2 (by omega)).mpr h2pow
          have hb_le : bbStepBound m ((bbDecayStep m)^[m] s) ≤ m * Nat.log2 s :=
            le_trans hih (Nat.mul_le_mul_left m hlog_half)
          have hm_le : m ≤ m * Nat.log2 s := Nat.le_mul_of_pos_right m hlog_s
          have hmax : max m (bbStepBound m ((bbDecayStep m)^[m] s)) ≤ m * Nat.log2 s :=
            max_le hm_le hb_le
          have hmul : m + m * Nat.log2 s = m * (Nat.log2 s + 1) := by ring
          omega

private theorem rpow_one_add_inv_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : Nat}
    (hk : 1 ≤ k) :
    a ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) + b ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ≤
      (a + b) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp : ((k + 1 : Nat) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    push_cast; field_simp
  rw [hexp]
  have ha_pow : a ^ (1 + 1 / (k : ℝ)) = a * a ^ (1 / (k : ℝ)) := by
    by_cases ha0 : a = 0
    · subst ha0; rw [Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0)), Real.rpow_one]
  have hb_pow : b ^ (1 + 1 / (k : ℝ)) = b * b ^ (1 / (k : ℝ)) := by
    by_cases hb0 : b = 0
    · subst hb0; rw [Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add (lt_of_le_of_ne hb (Ne.symm hb0)), Real.rpow_one]
  have hab_pow : (a + b) ^ (1 + 1 / (k : ℝ)) = (a + b) * (a + b) ^ (1 / (k : ℝ)) := by
    by_cases hab0 : a + b = 0
    · rw [hab0, Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab0)), Real.rpow_one]
  rw [ha_pow, hb_pow, hab_pow]
  have ha_le : a ^ (1 / (k : ℝ)) ≤ (a + b) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) (by positivity)
  have hb_le : b ^ (1 / (k : ℝ)) ≤ (a + b) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) (by positivity)
  nlinarith

private theorem rpow_bb94_combine {c s : ℝ} (hc : 0 ≤ c) {k : Nat} (hk : 1 ≤ k)
    (hmc : c ≤ s / ((2 : ℝ) ^ k)) :
    (s - c) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) +
      2 * c ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ≤
      s ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs0 : 0 ≤ s := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have : 0 ≤ s / (2 : ℝ) ^ k := le_trans hc hmc
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hpow))
  have hc_le_s : c ≤ s := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact le_trans hmc (div_le_self hs0 h1)
  have hexp : ((k + 1 : Nat) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    push_cast; field_simp
  rw [hexp]
  have hsc_pow : (s - c) ^ (1 + 1 / (k : ℝ)) = (s - c) * (s - c) ^ (1 / (k : ℝ)) := by
    by_cases h0 : s - c = 0
    · rw [h0, Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add (lt_of_le_of_ne (sub_nonneg.mpr hc_le_s) (Ne.symm h0)), Real.rpow_one]
  have hc_pow : c ^ (1 + 1 / (k : ℝ)) = c * c ^ (1 / (k : ℝ)) := by
    by_cases h0 : c = 0
    · subst h0; rw [Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add (lt_of_le_of_ne hc (Ne.symm h0)), Real.rpow_one]
  have hs_pow : s ^ (1 + 1 / (k : ℝ)) = s * s ^ (1 / (k : ℝ)) := by
    by_cases h0 : s = 0
    · subst h0; rw [Real.zero_rpow (by positivity), zero_mul]
    · rw [Real.rpow_add (lt_of_le_of_ne hs0 (Ne.symm h0)), Real.rpow_one]
  rw [hsc_pow, hc_pow, hs_pow]
  have h1 : (s - c) ^ (1 / (k : ℝ)) ≤ s ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hc_le_s) (sub_le_self s hc) (by positivity)
  have h2 : c ^ (1 / (k : ℝ)) ≤ (s / (2 : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow hc hmc (by positivity)
  have hdiv : (s / (2 : ℝ) ^ k) ^ (1 / (k : ℝ)) = s ^ (1 / (k : ℝ)) / 2 := by
    rw [Real.div_rpow hs0 (by positivity)]
    have hpow2 : ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rw [hpow2]
  have hc_bound : 2 * (c * c ^ (1 / (k : ℝ))) ≤ c * s ^ (1 / (k : ℝ)) := by
    have h2' : 2 * c ^ (1 / (k : ℝ)) ≤ s ^ (1 / (k : ℝ)) := by linarith [h2, hdiv]
    calc 2 * (c * c ^ (1 / (k : ℝ))) = c * (2 * c ^ (1 / (k : ℝ))) := by ring
      _ ≤ c * s ^ (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left h2' hc
  have hsc_bound : (s - c) * (s - c) ^ (1 / (k : ℝ)) ≤ (s - c) * s ^ (1 / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc_le_s)
  linarith

private theorem dmFormula_depth_lt_leafSize {n : Nat} :
    ∀ {φ : DMFormula n}, φ.ConstFree → φ.depth + 1 ≤ φ.leafSize
  | .const _, hcf => False.elim hcf
  | .lit _ _, _ => by simp [DMFormula.depth, DMFormula.leafSize]
  | .and a b, hcf => by
      have ha := dmFormula_depth_lt_leafSize hcf.1
      have hb := dmFormula_depth_lt_leafSize hcf.2
      simp only [DMFormula.depth, DMFormula.leafSize]
      omega
  | .or a b, hcf => by
      have ha := dmFormula_depth_lt_leafSize hcf.1
      have hb := dmFormula_depth_lt_leafSize hcf.2
      simp only [DMFormula.depth, DMFormula.leafSize]
      omega

private theorem depth_mkAnd_le {n : Nat} (a b : DMFormula n) :
    (a.mkAnd b).depth ≤ max a.depth b.depth + 1 := by
  cases a with
  | const ca =>
      cases ca
      · simp [DMFormula.mkAnd, DMFormula.depth]
      · cases b with
        | const cb => cases cb <;> simp [DMFormula.mkAnd, DMFormula.depth]
        | «lit» _ _ | and _ _ | or _ _ => simp [DMFormula.mkAnd, DMFormula.depth]
  | «lit» _ _ | and _ _ | or _ _ =>
      cases b with
      | const cb => cases cb <;> simp [DMFormula.mkAnd, DMFormula.depth]
      | «lit» _ _ | and _ _ | or _ _ => simp [DMFormula.mkAnd, DMFormula.depth]

private theorem depth_mkOr_le {n : Nat} (a b : DMFormula n) :
    (a.mkOr b).depth ≤ max a.depth b.depth + 1 := by
  cases a with
  | const ca =>
      cases ca
      · cases b with
        | const cb => cases cb <;> simp [DMFormula.mkOr, DMFormula.depth]
        | «lit» _ _ | and _ _ | or _ _ => simp [DMFormula.mkOr, DMFormula.depth]
      · simp [DMFormula.mkOr, DMFormula.depth]
  | «lit» _ _ | and _ _ | or _ _ =>
      cases b with
      | const cb => cases cb <;> simp [DMFormula.mkOr, DMFormula.depth]
      | «lit» _ _ | and _ _ | or _ _ => simp [DMFormula.mkOr, DMFormula.depth]

private theorem constFree_or_const_mkAnd {n : Nat} {a b : DMFormula n}
    (ha : a.ConstFree ∨ ∃ c, a = DMFormula.const c)
    (hb : b.ConstFree ∨ ∃ c, b = DMFormula.const c) :
    (a.mkAnd b).ConstFree ∨ ∃ c, a.mkAnd b = DMFormula.const c := by
  rcases DMFormula.mkAnd_const_or_constFree
      (ha.elim Or.inr Or.inl) (hb.elim Or.inr Or.inl) with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem constFree_or_const_mkOr {n : Nat} {a b : DMFormula n}
    (ha : a.ConstFree ∨ ∃ c, a = DMFormula.const c)
    (hb : b.ConstFree ∨ ∃ c, b = DMFormula.const c) :
    (a.mkOr b).ConstFree ∨ ∃ c, a.mkOr b = DMFormula.const c := by
  rcases DMFormula.mkOr_const_or_constFree
      (ha.elim Or.inr Or.inl) (hb.elim Or.inr Or.inl) with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le ha) h)

private theorem bb94_constFree_core {n : Nat} (k : Nat) (hk : 1 ≤ k) :
    ∀ (s : Nat) (φ : DMFormula n), φ.ConstFree → φ.leafSize ≤ s →
      ∃ ψ : DMFormula n,
        (∀ x, ψ.eval x = φ.eval x) ∧
        ψ.depth ≤ 3 * bbStepBound (4 ^ k) s ∧
        (ψ.leafSize : ℝ) ≤ (φ.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ∧
        (ψ.ConstFree ∨ ∃ b, ψ = .const b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro φ hcf hle
      let m := 4 ^ k
      have hm4 : 4 ≤ m := by
        have h4 : 4 ^ 1 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
        simpa [m] using h4
      have hm2 : 2 ≤ m := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hφ_pos : 1 ≤ φ.leafSize := DMFormula.one_le_leafSize_of_constFree hcf
      by_cases hsmall : φ.leafSize ≤ m
      · refine ⟨φ, fun _ => rfl, ?_, ?_, Or.inl hcf⟩
        · have hdep := dmFormula_depth_lt_leafSize hcf
          have hmono := bbStepBound_mono m (show φ.leafSize ≤ s from hle)
          have hbf : bbStepBound m φ.leafSize = φ.leafSize := by
            rw [bbStepBound]; simp [show ¬ m ≤ 1 by omega, hsmall]
          rw [hbf] at hmono
          change φ.depth ≤ 3 * bbStepBound m s
          omega
        · have h1 : (1 : ℝ) ≤ (φ.leafSize : ℝ) := by exact_mod_cast hφ_pos
          have hexp : (1 : ℝ) ≤ ((k + 1 : Nat) : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos]; push_cast; linarith
          calc (φ.leafSize : ℝ) = (φ.leafSize : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (φ.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le h1 hexp
      · have hs_gt_m : m < φ.leafSize := Nat.lt_of_not_ge hsmall
        have hs0_gt_m : m < s := lt_of_lt_of_le hs_gt_m hle
        let s₀ := φ.leafSize
        let T := ((m - 1) * s₀) / m
        have hT1 : 1 ≤ T := by
          rw [Nat.le_div_iff_mul_le (by omega), Nat.one_mul]
          have hm1 : 1 ≤ m - 1 := by omega
          have hm_le : m ≤ (m - 1) * m := by
            simpa [Nat.one_mul] using Nat.mul_le_mul_right m hm1
          have hms : (m - 1) * m ≤ (m - 1) * s₀ := Nat.mul_le_mul_left (m - 1) (le_of_lt hs_gt_m)
          exact le_trans hm_le hms
        have hT_lt : T < s₀ := by
          apply Nat.div_lt_of_lt_mul
          exact Nat.mul_lt_mul_of_pos_right (by omega : m - 1 < m) (by omega : 0 < s₀)
        obtain ⟨⟨C, a, b, isAnd⟩, hplug, hca, hcb, hla, hlb, htab⟩ :=
          findHeavySplit φ T hcf hT1 hT_lt
        have hsz_sum : s₀ = C.leafSize + (a.leafSize + b.leafSize) := by
          dsimp only at hplug
          have hpl := C.leafSize_plug (if isAnd then .and a b else .or a b)
          rw [hplug] at hpl
          cases isAnd <;> simp only [↓reduceIte, Bool.false_eq_true, DMFormula.leafSize] at hpl <;> omega
        have hc_le_div : C.leafSize ≤ (s₀ - 1) / m := by
          have hmT : m * (T + 1) > (m - 1) * s₀ := by
            have hdm := Nat.div_add_mod ((m - 1) * s₀) m
            have hmod : ((m - 1) * s₀) % m < m := Nat.mod_lt _ (by omega : 0 < m)
            change m * (((m - 1) * s₀) / m + 1) > (m - 1) * s₀
            nlinarith
          have hc_le : C.leafSize ≤ s₀ - (T + 1) := by
            dsimp only at htab
            omega
          have hmul_c : m * C.leafSize ≤ m * s₀ - m * (T + 1) := by
            have := Nat.mul_le_mul_left m hc_le
            rwa [Nat.mul_sub] at this
          have hm_c : m * C.leafSize ≤ s₀ - 1 := by
            have hm_eq : m * s₀ = (m - 1) * s₀ + s₀ := by
              calc m * s₀ = (m - 1 + 1) * s₀ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
                _ = (m - 1) * s₀ + s₀ := by ring
            omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hm_c)
        have hc_le_T : C.leafSize ≤ T := by
          have h1 : s₀ - 1 ≤ (m - 1) * s₀ := by
            have hle_mul : s₀ ≤ (m - 1) * s₀ :=
              by simpa [Nat.one_mul] using Nat.mul_le_mul_right s₀ (by omega : 1 ≤ m - 1)
            exact le_trans (Nat.sub_le s₀ 1) hle_mul
          exact le_trans hc_le_div (Nat.div_le_div_right h1)
        have hT_le_S : T ≤ ((m - 1) * s) / m :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)
        have hS_step_lt : ((m - 1) * s) / m < s := by
          apply Nat.div_lt_of_lt_mul
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        obtain ⟨ψa, heva, hda, hsza, hcfa⟩ := ih T (lt_of_le_of_lt hT_le_S hS_step_lt) a hca hla
        obtain ⟨ψb, hevb, hdb, hszb, hcfb⟩ := ih T (lt_of_le_of_lt hT_le_S hS_step_lt) b hcb hlb
        have balCtx : ∀ (val : Bool), ∃ ψc : DMFormula n,
            (∀ x, ψc.eval x = (C.plug (.const val)).eval x) ∧
            ψc.depth ≤ 3 * bbStepBound m T ∧
            (ψc.leafSize : ℝ) ≤ (C.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ∧
            (ψc.ConstFree ∨ ∃ b, ψc = .const b) := by
          intro val
          let raw := (C.plug (.const val)).simplifyConst
          have hraw_ev : ∀ x, raw.eval x = (C.plug (.const val)).eval x :=
            fun x => DMFormula.eval_simplifyConst _ x
          have hraw_sz : raw.leafSize ≤ C.leafSize := by
            have := DMFormula.leafSize_simplifyConst_le (C.plug (.const val))
            simpa [DMFormula.leafSize] using this
          rcases DMFormula.simplifyConst_const_or_constFree (C.plug (.const val)) with
            ⟨bc, hbc⟩ | hccf
          · refine ⟨.const bc, fun x => by dsimp only [raw] at hraw_ev; rw [← hraw_ev x, hbc], ?_, ?_, Or.inr ⟨bc, rfl⟩⟩
            · simp [DMFormula.depth]
            · simp only [DMFormula.leafSize, Nat.cast_zero]
              exact Real.rpow_nonneg (Nat.cast_nonneg _) _
          · obtain ⟨ψc, hevc, hdc, hszc, hcfc⟩ :=
              ih T (lt_of_le_of_lt hT_le_S hS_step_lt) raw hccf (le_trans hraw_sz hc_le_T)
            refine ⟨ψc, fun x => by rw [hevc x, hraw_ev x], hdc, ?_, hcfc⟩
            have hrp : (raw.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ≤
                (C.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hraw_sz) (by positivity)
            exact le_trans hszc hrp
        obtain ⟨ψ0, hev0, hd0, hsz0, hcf0⟩ := balCtx false
        obtain ⟨ψ1, hev1, hd1, hsz1, hcf1⟩ := balCtx true
        let inner := if isAnd then DMFormula.mkAnd ψa ψb else DMFormula.mkOr ψa ψb
        let ψ := ψ0.mkOr (ψ1.mkAnd inner)
        refine ⟨ψ, ?_, ?_, ?_, ?_⟩
        · intro x
          have hev_inner : inner.eval x =
              (if isAnd then DMFormula.and a b else DMFormula.or a b).eval x := by
            cases isAnd <;> simp [inner, DMFormula.eval, heva, hevb]
          rw [← hplug, C.eval_decompose _ x]
          simp [ψ, hev0, hev1, hev_inner]
        · have hd_inner : inner.depth ≤ max ψa.depth ψb.depth + 1 := by
            cases isAnd
            · simpa [inner] using depth_mkOr_le ψa ψb
            · simpa [inner] using depth_mkAnd_le ψa ψb
          have hd_and : (ψ1.mkAnd inner).depth ≤ max ψ1.depth inner.depth + 1 :=
            depth_mkAnd_le ψ1 inner
          have hd_ψ : ψ.depth ≤ max ψ0.depth (max ψ1.depth inner.depth + 1) + 1 :=
            le_trans (depth_mkOr_le _ _) (Nat.add_le_add_right
              (max_le (le_max_left _ _) (le_trans hd_and (le_max_right _ _))) 1)
          have hb_step : bbStepBound m T + 1 ≤ bbStepBound m s := by
            have hmono := bbStepBound_mono m hT_le_S
            conv_rhs => rw [bbStepBound]; simp only [show ¬ m ≤ 1 by omega, show ¬ s ≤ m by omega, ↓reduceIte]
            exact Nat.add_le_add_right hmono 1
          have hda' : ψa.depth ≤ 3 * bbStepBound m T := hda
          have hdb' : ψb.depth ≤ 3 * bbStepBound m T := hdb
          have h_lhs : ψ.depth ≤ 3 * bbStepBound m T + 3 := by omega
          have h_rhs : 3 * bbStepBound m T + 3 ≤ 3 * bbStepBound m s := by omega
          exact le_trans h_lhs h_rhs
        · have hsz_inner : inner.leafSize ≤ ψa.leafSize + ψb.leafSize := by
            cases isAnd
            · simpa [inner] using DMFormula.leafSize_mkOr_le ψa ψb
            · simpa [inner] using DMFormula.leafSize_mkAnd_le ψa ψb
          have hsz_ψ : ψ.leafSize ≤ ψ0.leafSize + (ψ1.leafSize + inner.leafSize) :=
            le_trans (DMFormula.leafSize_mkOr_le _ _)
              (Nat.add_le_add_left (DMFormula.leafSize_mkAnd_le _ _) _)
          have hsz_real : (ψ.leafSize : ℝ) ≤
              (ψ0.leafSize : ℝ) + (ψ1.leafSize : ℝ) + ((ψa.leafSize : ℝ) + (ψb.leafSize : ℝ)) := by
            have : ψ.leafSize ≤ ψ0.leafSize + ψ1.leafSize + (ψa.leafSize + ψb.leafSize) := by omega
            exact_mod_cast this
          have hab_rpow : (a.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) +
              (b.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ≤
              ((s₀ : ℝ) - (C.leafSize : ℝ)) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) := by
            have h1 := rpow_one_add_inv_add_le (a := (a.leafSize : ℝ)) (b := (b.leafSize : ℝ))
              (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk
            have heq : (a.leafSize : ℝ) + (b.leafSize : ℝ) = (s₀ : ℝ) - (C.leafSize : ℝ) := by
              have hcast : (s₀ : ℝ) = (C.leafSize : ℝ) + ((a.leafSize : ℝ) + (b.leafSize : ℝ)) := by
                exact_mod_cast hsz_sum
              linarith
            rwa [heq] at h1
          have hmc : (C.leafSize : ℝ) ≤ (s₀ : ℝ) / ((2 : ℝ) ^ k) := by
            have h2pow : (2 : Nat) ^ k ≤ m := Nat.pow_le_pow_left (by omega) k
            have hm_mul : (2 ^ k : Nat) * C.leafSize ≤ s₀ := by
              have hmc_nat : m * C.leafSize ≤ s₀ := by
                have := Nat.div_mul_le_self (s₀ - 1) m
                calc m * C.leafSize ≤ m * ((s₀ - 1) / m) := Nat.mul_le_mul_left m hc_le_div
                  _ = ((s₀ - 1) / m) * m := Nat.mul_comm _ _
                  _ ≤ s₀ - 1 := this
                  _ ≤ s₀ := Nat.sub_le _ _
              exact le_trans (Nat.mul_le_mul_right _ h2pow) hmc_nat
            have hcast : ((2 : ℝ) ^ k) * (C.leafSize : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hm_mul
            exact (le_div_iff₀ (by positivity)).mpr (by linarith)
          have hcomb := rpow_bb94_combine (Nat.cast_nonneg C.leafSize) hk hmc
          linarith
        · have hcf_inner : inner.ConstFree ∨ ∃ c, inner = .const c := by
            cases isAnd
            · simpa [inner] using constFree_or_const_mkOr hcfa hcfb
            · simpa [inner] using constFree_or_const_mkAnd hcfa hcfb
          exact constFree_or_const_mkOr hcf0 (constFree_or_const_mkAnd hcf1 hcf_inner)

/-- **Bonet–Buss (1994) Constructive Formula Balancing (`Theorem 2.4` of `FMT '21`):**
For every integer parameter `k ≥ 1` (`α = 1 / k`) and every De Morgan formula `φ`, there exists
an equivalent formula `ψ` with `ψ.depth ≤ 3 * 4 ^ k * (Nat.log2 φ.leafSize + 1)` and
`ψ.leafSize ^ k ≤ φ.leafSize ^ (k + 1)` (equivalently `ψ.leafSize ≤ φ.leafSize ^ (1 + 1 / k)`). -/
theorem fmt21_bb94_balancing {n : Nat} (k : Nat) (hk : 1 ≤ k) (φ : DMFormula n) :
    ∃ ψ : DMFormula n,
      (∀ x, ψ.eval x = φ.eval x) ∧
      ψ.depth ≤ 3 * 4 ^ k * (Nat.log2 φ.leafSize + 1) ∧
      ψ.leafSize ^ k ≤ φ.leafSize ^ (k + 1) ∧
      (ψ.ConstFree ∨ ∃ b, ψ = .const b) := by
  let raw := φ.simplifyConst
  have hraw_ev : ∀ x, raw.eval x = φ.eval x := fun x => DMFormula.eval_simplifyConst φ x
  have hraw_sz : raw.leafSize ≤ φ.leafSize := DMFormula.leafSize_simplifyConst_le φ
  rcases DMFormula.simplifyConst_const_or_constFree φ with ⟨b, hb⟩ | hcf
  · refine ⟨.const b, fun x => by dsimp only [raw] at hraw_ev; rw [← hraw_ev x, hb], ?_, ?_, Or.inr ⟨b, rfl⟩⟩
    · simp [DMFormula.depth]
    · rw [DMFormula.leafSize, Nat.zero_pow (by omega : 0 < k)]
      exact Nat.zero_le _
  · obtain ⟨ψ, hev, hdep, hsz_real, hcfψ⟩ :=
      bb94_constFree_core k hk raw.leafSize raw hcf le_rfl
    have hm4 : 2 ≤ 4 ^ k := le_trans (by omega) (Nat.pow_le_pow_right (by omega) hk)
    have hraw_pos : 1 ≤ raw.leafSize := DMFormula.one_le_leafSize_of_constFree hcf
    have hstep_le : bbStepBound (4 ^ k) raw.leafSize ≤ 4 ^ k * (Nat.log2 raw.leafSize + 1) :=
      bbStepBound_le_mul_log2 hm4 hraw_pos
    have hlog_le : Nat.log2 raw.leafSize ≤ Nat.log2 φ.leafSize :=
      nat_log2_mono hraw_sz
    have hdep' : ψ.depth ≤ 3 * 4 ^ k * (Nat.log2 φ.leafSize + 1) := by
      have h1 : 3 * bbStepBound (4 ^ k) raw.leafSize ≤ 3 * (4 ^ k * (Nat.log2 raw.leafSize + 1)) :=
        Nat.mul_le_mul_left 3 hstep_le
      have h2 : 3 * (4 ^ k * (Nat.log2 raw.leafSize + 1)) ≤ 3 * 4 ^ k * (Nat.log2 φ.leafSize + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (4 ^ k) (Nat.add_le_add_right hlog_le 1))
      omega
    have hpow_real : ((ψ.leafSize : ℝ) ^ k) ≤ ((φ.leafSize : ℝ) ^ (k + 1)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hrp_mono : (raw.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) ≤
          (φ.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hraw_sz) (by positivity)
      have hle_rpow := le_trans hsz_real hrp_mono
      have hk_pow : (ψ.leafSize : ℝ) ^ k ≤
          ((φ.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle_rpow k
      have hrpow_id : ((φ.leafSize : ℝ) ^ (((k + 1 : Nat) : ℝ) / (k : ℝ))) ^ k =
          (φ.leafSize : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have hmul : (((k + 1 : Nat) : ℝ) / (k : ℝ)) * (k : ℝ) = ((k + 1 : Nat) : ℝ) := by
          field_simp
        rw [hmul, Real.rpow_natCast]
      rwa [hrpow_id] at hk_pow
    have hpow_nat : ψ.leafSize ^ k ≤ φ.leafSize ^ (k + 1) := by exact_mod_cast hpow_real
    exact ⟨ψ, fun x => by rw [hev x, hraw_ev x], hdep', hpow_nat, hcfψ⟩

end BB94Balancing

/-! ## Section 3: Finite Distributions, Projections, and Fixing Projections -/

section FixingProjections

/-- Constructive discrete probability distribution over a finite type `α` with `ℚ` weights. -/
structure FinDist (α : Type*) [Fintype α] where
  -- Point-mass probability assigned to each element `a : α`.
  prob : α → ℚ
  -- Nonnegativity of every point mass.
  nonneg : ∀ a : α, 0 ≤ prob a
  -- Total probability mass sums to `1`.
  sum_eq_one : ∑ a : α, prob a = 1

/-- Probability of a decidable event `P` under finite distribution `D`. -/
def FinDist.probOf {α : Type*} [Fintype α] (D : FinDist α) (P : α → Prop)
    [DecidablePred P] : ℚ :=
  ∑ a : α, if P a then D.prob a else 0

/-- Expectation of a rational-valued function `f` under `D`. -/
def FinDist.expect {α : Type*} [Fintype α] (D : FinDist α) (f : α → ℚ) : ℚ :=
  ∑ a : α, D.prob a * f a

/-- Conditional probability `Pr[A | B]` under `D` (returns `0` if `Pr[B] = 0`). -/
def FinDist.condProb {α : Type*} [Fintype α] (D : FinDist α) (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] : ℚ :=
  D.probOf (fun a => A a ∧ B a) / D.probOf B

/-- Pushforward distribution of `D : FinDist α` along `g : α → β`. -/
def FinDist.mapDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FinDist α) (g : α → β) : FinDist β where
  prob b := ∑ a : α, if g a = b then D.prob a else 0
  nonneg b := Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact D.nonneg a; exact le_rfl])
  sum_eq_one := by
    rw [Finset.sum_comm]
    calc ∑ a : α, ∑ b : β, (if g a = b then D.prob a else 0)
        = ∑ a : α, D.prob a := by
            apply Finset.sum_congr rfl
            intro a _
            simp [Finset.mem_univ]
      _ = 1 := D.sum_eq_one

/-- Product distribution of two independent finite distributions `D₁` and `D₂`. -/
def FinDist.prodDist {α β : Type*} [Fintype α] [Fintype β]
    (D₁ : FinDist α) (D₂ : FinDist β) : FinDist (α × β) where
  prob p := D₁.prob p.1 * D₂.prob p.2
  nonneg p := mul_nonneg (D₁.nonneg p.1) (D₂.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, D₂.sum_eq_one, mul_one, D₁.sum_eq_one]

/-- Condition `D` on a positive-probability event `E`. -/
def FinDist.condDist {α : Type*} [Fintype α] (D : FinDist α) (E : α → Prop)
    [DecidablePred E] (hE : 0 < D.probOf E) : FinDist α where
  prob a := if E a then D.prob a / D.probOf E else 0
  nonneg a := by
    split_ifs
    · exact div_nonneg (D.nonneg a) (le_of_lt hE)
    · exact le_rfl
  sum_eq_one := by
    have hne : D.probOf E ≠ 0 := ne_of_gt hE
    calc ∑ a : α, (if E a then D.prob a / D.probOf E else 0)
        = ∑ a : α, (if E a then D.prob a else 0) / D.probOf E := by
            apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp
      _ = (∑ a : α, if E a then D.prob a else 0) / D.probOf E := (Finset.sum_div _ _ _).symm
      _ = D.probOf E / D.probOf E := rfl
      _ = 1 := div_self hne

/-- `probOf` is always nonnegative. -/
theorem FinDist.probOf_nonneg {α : Type*} [Fintype α] (D : FinDist α) (P : α → Prop)
    [DecidablePred P] : 0 ≤ D.probOf P :=
  Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact D.nonneg a; exact le_rfl])

/-- `probOf` is always at most `1`. -/
theorem FinDist.probOf_le_one {α : Type*} [Fintype α] (D : FinDist α) (P : α → Prop)
    [DecidablePred P] : D.probOf P ≤ 1 := by
  calc D.probOf P ≤ ∑ a : α, D.prob a := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs <;> [exact le_rfl; exact D.nonneg a]
    _ = 1 := D.sum_eq_one

/-- `probOf` is monotone under event implication. -/
theorem FinDist.probOf_mono {α : Type*} [Fintype α] (D : FinDist α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    D.probOf P ≤ D.probOf Q := by
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : P a
  · simp [hp, h a hp]
  · simp [hp]
    split_ifs <;> [exact D.nonneg a; exact le_rfl]

/-- Additivity of `probOf` on disjoint events (`P` and `Q` mutually exclusive). -/
theorem FinDist.probOf_add_le_one_of_disjoint {α : Type*} [Fintype α] (D : FinDist α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ a, ¬ (P a ∧ Q a)) :
    D.probOf P + D.probOf Q ≤ 1 := by
  have hsum : D.probOf P + D.probOf Q = D.probOf (fun a => P a ∨ Q a) := by
    unfold FinDist.probOf
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hp : P a <;> by_cases hq : Q a
    · exact False.elim (h a ⟨hp, hq⟩)
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]
  rw [hsum]
  exact D.probOf_le_one _

/-- Union bound `probOf (P ∨ Q) ≤ probOf P + probOf Q`. -/
theorem FinDist.probOf_or_le {α : Type*} [Fintype α] (D : FinDist α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    D.probOf (fun a => P a ∨ Q a) ≤ D.probOf P + D.probOf Q := by
  unfold FinDist.probOf
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hnn := D.nonneg a
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq, hnn]

/-- Fiberwise decomposition of `probOf` over an `Option β`-valued map. -/
theorem FinDist.probOf_option_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FinDist α) (g : α → Option β) (P : β → Prop) [DecidablePred P] :
    D.probOf (fun a => ∃ b : β, g a = some b ∧ P b) =
      ∑ b : β, if P b then D.probOf (fun a => g a = some b) else 0 := by
  unfold FinDist.probOf
  have h1 : (∑ b : β, if P b then ∑ a : α, (if g a = some b then D.prob a else 0) else 0) =
      ∑ b : β, ∑ a : α, (if P b ∧ g a = some b then D.prob a else 0) := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hp : P b <;> simp [hp]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  cases hga : g a with
  | none => simp [hga]
  | some b₀ =>
      simp only [hga, Option.some.injEq]
      by_cases hp : P b₀
      · have hex : ∃ b : β, b₀ = b ∧ P b := ⟨b₀, rfl, hp⟩
        simp only [hex, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single b₀]
        · simp [hp]
        · intro b _ hne
          simp [Ne.symm hne]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      · have hnex : ¬ ∃ b : β, b₀ = b ∧ P b := by
          rintro ⟨b, rfl, hpb⟩
          exact hp hpb
        simp only [hnex, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro b _
        by_cases hbb : b = b₀
        · subst hbb; simp [hp]
        · simp [Ne.symm hbb]

/-- Pushforward `probOf` equals preimage `probOf`. -/
theorem FinDist.probOf_mapDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (D : FinDist α) (g : α → β) (P : β → Prop) [DecidablePred P] :
    (D.mapDist g).probOf P = D.probOf (fun a => P (g a)) := by
  unfold FinDist.probOf FinDist.mapDist
  have h1 : (∑ b : β, if P b then ∑ a : α, (if g a = b then D.prob a else 0) else 0) =
      ∑ b : β, ∑ a : α, (if P b ∧ g a = b then D.prob a else 0) := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hp : P b
    · simp [hp]
    · simp [hp]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P (g a)
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single (g a)]
    · simp [hp]
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hp, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with h
    · exact False.elim (hp (h.2 ▸ h.1))
    · rfl

/-- Single-coordinate target of a projection onto `m` formal variables `y₁, ..., yₘ`. -/
inductive ProjAtom (m : Nat) : Type where
  | const (b : Bool) : ProjAtom m
  | pvar (j : Fin m) (pos : Bool) : ProjAtom m
  deriving DecidableEq, Repr

instance {m : Nat} : Fintype (ProjAtom m) :=
  Fintype.ofEquiv (Bool ⊕ (Fin m × Bool))
    { toFun := fun
        | .inl b => .const b
        | .inr (j, pos) => .pvar j pos
      invFun := fun
        | .const b => .inl b
        | .pvar j pos => .inr (j, pos)
      left_inv := fun
        | .inl _ => rfl
        | .inr (_, _) => rfl
      right_inv := fun
        | .const _ => rfl
        | .pvar _ _ => rfl }

/-- Evaluate a `ProjAtom m` on assignment `y : Assignment m`. -/
def ProjAtom.eval {m : Nat} : ProjAtom m → Assignment m → Bool
  | .const b, _ => b
  | .pvar j pos, y => if pos then y j else !y j

/-- Underlying target variable index (`none` for constants). -/
def ProjAtom.var? {m : Nat} : ProjAtom m → Option (Fin m)
  | .const _ => none
  | .pvar j _ => some j

/-- Substitute constant `σ` for variable `j` inside a `ProjAtom m`. -/
def ProjAtom.substVar {m : Nat} (a : ProjAtom m) (j : Fin m) (σ : Bool) : ProjAtom m :=
  match a with
  | .const b => .const b
  | .pvar j' pos => if j' = j then .const (if pos then σ else !σ) else .pvar j' pos

/-- Evaluating `a.substVar j σ` at `y` equals evaluating `a` at `Function.update y j σ`. -/
@[simp] theorem ProjAtom.eval_substVar {m : Nat} (a : ProjAtom m) (j : Fin m) (σ : Bool)
    (y : Assignment m) :
    (a.substVar j σ).eval y = a.eval (Function.update y j σ) := by
  cases a with
  | const _ => rfl
  | pvar j' pos =>
      dsimp only [substVar]
      by_cases h : j' = j
      · subst h; simp [eval]
      · simp [eval, h]

/-- Projection from `n` variables to `m` formal variables (`TR20-180 Def 3.1`). -/
abbrev Projection (n m : Nat) := Fin n → ProjAtom m

/-- Substitute `y_j ← σ` throughout projection `p` (`Notation 3.2`). -/
def Projection.substVar {n m : Nat} (p : Projection n m) (j : Fin m) (σ : Bool) :
    Projection n m :=
  fun i => (p i).substVar j σ

/-- Apply projection `p` to Boolean function `f` (`f|_p : Assignment m → Bool`). -/
def Projection.applyFn {n m : Nat} (p : Projection n m) (f : Assignment n → Bool) :
    Assignment m → Bool :=
  fun y => f (fun i => (p i).eval y)

/-- Evaluate all projected coordinates at all-`false` (`Notation 3.3` / `Lemma 3.8`). -/
def Projection.toAssign {n m : Nat} (p : Projection n m) : Assignment n :=
  fun i => (p i).eval (fun _ => false)

/-- Applying `p.substVar j σ` to `f` updates coordinate `j` to `σ` in `p.applyFn f`. -/
theorem Projection.applyFn_substVar {n m : Nat} (p : Projection n m) (f : Assignment n → Bool)
    (j : Fin m) (σ : Bool) (y : Assignment m) :
    (p.substVar j σ).applyFn f y = p.applyFn f (Function.update y j σ) := by
  simp [applyFn, substVar]

/-- If `(p i).var? = some j`, returns `some (p.substVar j σ)`; if constant, returns `none`. -/
def Projection.substAtom {n m : Nat} (p : Projection n m) (i : Fin n) (σ : Bool) :
    Option (Projection n m) :=
  match (p i).var? with
  | none => none
  | some j => some (p.substVar j σ)

/-- `(q₀, q₁)`-fixing random projection (`TR20-180 Def 3.4`):
for every `π₀`, bit `σ`, and coordinate `i`,
`Pr[π(x_i) ∉ {0, 1} ∧ π_{var(π(x_i)) ← σ} = π₀] ≤ q_σ * Pr[π = π₀]`. -/
def IsFixingProj {n m : Nat} (π : FinDist (Projection n m)) (q0 q1 : ℚ) : Prop :=
  0 ≤ q0 ∧ 0 ≤ q1 ∧
  ∀ (π₀ : Projection n m) (σ : Bool) (i : Fin n),
    π.probOf (fun p => p.substAtom i σ = some π₀) ≤ (if σ then q1 else q0) * π.prob π₀

end FixingProjections

/-! ## Section 4: Shrinkage under Fixing Projections (`§3`) -/

section FixingShrinkage

/-- Predicate that `f : Assignment m → Bool` equals the literal `y_j^pos`. -/
def isLiteralFn {m : Nat} (f : Assignment m → Bool) (j : Fin m) (pos : Bool) : Prop :=
  ∀ y : Assignment m, f y = if pos then y j else !y j

noncomputable instance {m : Nat} (f : Assignment m → Bool) (j : Fin m) (pos : Bool) :
    Decidable (isLiteralFn f j pos) :=
  Classical.propDecidable _

private noncomputable def chooseLiteralVar? {m : Nat} (f : Assignment m → Bool) (pos : Bool) :
    Option (Fin m) :=
  (List.finRange m).find? (fun j => decide (isLiteralFn f j pos))

private theorem chooseLiteralVar?_spec {m : Nat} (f : Assignment m → Bool) (pos : Bool)
    (h : ∃ j : Fin m, isLiteralFn f j pos) :
    ∃ j : Fin m, chooseLiteralVar? f pos = some j ∧ isLiteralFn f j pos := by
  unfold chooseLiteralVar?
  obtain ⟨j₀, hj₀⟩ := h
  have hex : ∃ j, (List.finRange m).find? (fun j => decide (isLiteralFn f j pos)) = some j := by
    cases hfind : (List.finRange m).find? (fun j => decide (isLiteralFn f j pos)) with
    | some j => exact ⟨j, rfl⟩
    | none =>
        have hfalse := List.find?_eq_none.mp hfind j₀ (List.mem_finRange j₀)
        exact False.elim (hfalse (decide_eq_true hj₀))
  obtain ⟨j, hj⟩ := hex
  have hp : (fun j' => decide (isLiteralFn f j' pos)) j = true :=
    List.find?_some (p := fun j' => decide (isLiteralFn f j' pos)) hj
  exact ⟨j, hj, of_decide_eq_true hp⟩

private theorem rat_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℚ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : (0 : ℚ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℚ) * ∑ i ∈ s, (f i) ^ 2 - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i : ι, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℚ) * f i ^ 2 - 2 * (f i * ∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : ∑ i ∈ s, (s.card : ℚ) * f i ^ 2 = (s.card : ℚ) * ∑ i ∈ s, f i ^ 2 :=
      (Finset.mul_sum s (fun i => f i ^ 2) (s.card : ℚ)).symm
    have hdouble : ∑ i ∈ s, 2 * (f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hcard, hdouble]
    ring
  linarith

private theorem probOf_proj_sq_le_branch {n m : Nat}
    {π : FinDist (Projection n m)} {q0 q1 : ℚ} (hfix : IsFixingProj π q0 q1)
    {f : Assignment n → Bool} (prot : CommProtocol (Assignment n) (Assignment n) (Fin n))
    (hprot_sz : prot.leafCount ≤ minLeafSize f) (hprot_sol : SolvesKW prot f) (pos : Bool) :
    (π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j pos)) ^ 2 ≤
      (1 / 4 : ℚ) * q0 * q1 * (minLeafSize f : ℚ) := by
  let A : Projection n m → Prop := fun p => ∀ y, p.applyFn f y = true
  let B : Projection n m → Prop := fun p => ∀ y, p.applyFn f y = false
  let E : Projection n m → Prop := fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j pos
  let leafOf (p : Projection n m) : Nat :=
    match chooseLiteralVar? (p.applyFn f) pos with
    | none => 0
    | some j => commLeafIndex prot (p.substVar j pos).toAssign (p.substVar j (!pos)).toAssign
  have hleaf_spec : ∀ p : Projection n m, E p →
      ∃ j : Fin m, isLiteralFn (p.applyFn f) j pos ∧
        A (p.substVar j pos) ∧ B (p.substVar j (!pos)) ∧
        let i := commLeafOutput prot (leafOf p)
        (p i).var? = some j ∧
        leafOf p < prot.leafCount ∧
        commLeafAliceMem prot (leafOf p) (p.substVar j pos).toAssign = true ∧
        commLeafBobMem prot (leafOf p) (p.substVar j (!pos)).toAssign = true := by
    intro p hp
    obtain ⟨j, hch, hj⟩ := chooseLiteralVar?_spec (p.applyFn f) pos hp
    have hA : A (p.substVar j pos) := by
      intro y
      rw [Projection.applyFn_substVar, hj]
      cases pos <;> simp
    have hB : B (p.substVar j (!pos)) := by
      intro y
      rw [Projection.applyFn_substVar, hj]
      cases pos <;> simp
    have hlf : leafOf p = commLeafIndex prot (p.substVar j pos).toAssign
        (p.substVar j (!pos)).toAssign := by
      simp [leafOf, hch]
    have hlt : leafOf p < prot.leafCount := by
      rw [hlf]; exact commLeafIndex_lt prot _ _
    have hfa : f (p.substVar j pos).toAssign = true := by
      change (p.substVar j pos).applyFn f (fun _ => false) = true
      exact hA (fun _ => false)
    have hfb : (!f (p.substVar j (!pos)).toAssign) = true := by
      have h0 : f (p.substVar j (!pos)).toAssign = false := by
        change (p.substVar j (!pos)).applyFn f (fun _ => false) = false
        exact hB (fun _ => false)
      simp [h0]
    have hdiff := hprot_sol (p.substVar j pos).toAssign (p.substVar j (!pos)).toAssign hfa hfb
    have hrun_eq : prot.run (p.substVar j pos).toAssign (p.substVar j (!pos)).toAssign =
        commLeafOutput prot (leafOf p) := by
      rw [hlf, commLeafOutput_leafIndex]
    rw [hrun_eq] at hdiff
    let i := commLeafOutput prot (leafOf p)
    change (p.substVar j pos).toAssign i ≠ (p.substVar j (!pos)).toAssign i at hdiff
    have hvar : (p i).var? = some j := by
      cases hpi : p i with
      | const b =>
          exfalso
          apply hdiff
          simp [Projection.toAssign, Projection.substVar, ProjAtom.substVar, hpi, ProjAtom.eval]
      | pvar j' s =>
          by_cases hj' : j' = j
          · subst hj'; simp [ProjAtom.var?]
          · exfalso
            apply hdiff
            simp [Projection.toAssign, Projection.substVar, ProjAtom.substVar, hpi, hj',
              ProjAtom.eval]
    obtain ⟨ha_mem, hb_mem⟩ :=
      (commLeafIndex_eq_iff prot (leafOf p) (p.substVar j pos).toAssign
        (p.substVar j (!pos)).toAssign).mp hlf.symm
    exact ⟨j, hj, hA, hB, hvar, hlt, ha_mem, hb_mem⟩
  have hleaf_bound : ∀ ℓ : Fin prot.leafCount,
      (π.probOf (fun p => E p ∧ leafOf p = ℓ.val)) ^ 2 ≤
        q0 * q1 *
          π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
          π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true) := by
    intro ℓ
    let i := commLeafOutput prot ℓ.val
    have hσ : ∀ (σ : Bool) (S : Projection n m → Prop) [DecidablePred S],
        (∀ p, E p ∧ leafOf p = ℓ.val →
          ∃ j, (p i).var? = some j ∧ S (p.substVar j σ)) →
        π.probOf (fun p => E p ∧ leafOf p = ℓ.val) ≤
          (if σ then q1 else q0) * π.probOf S := by
      intro σ S _ hinc
      have h1 : π.probOf (fun p => E p ∧ leafOf p = ℓ.val) ≤
          π.probOf (fun p => ∃ π₀, p.substAtom i σ = some π₀ ∧ S π₀) := by
        apply π.probOf_mono
        intro p hp
        obtain ⟨j, hvar, hS⟩ := hinc p hp
        refine ⟨p.substVar j σ, ?_, hS⟩
        simp [Projection.substAtom, hvar]
      rw [π.probOf_option_fiber] at h1
      have h2 : ∑ π₀ : Projection n m,
          (if S π₀ then π.probOf (fun p => p.substAtom i σ = some π₀) else 0) ≤
          ∑ π₀ : Projection n m, (if S π₀ then (if σ then q1 else q0) * π.prob π₀ else 0) := by
        apply Finset.sum_le_sum
        intro π₀ _
        by_cases hS : S π₀
        · simp only [hS, ↓reduceIte]; exact hfix.2.2 π₀ σ i
        · simp only [hS, ↓reduceIte]; exact le_rfl
      have h3 : (∑ π₀ : Projection n m, if S π₀ then (if σ then q1 else q0) * π.prob π₀ else 0) =
          (if σ then q1 else q0) * π.probOf S := by
        unfold FinDist.probOf
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro π₀ _
        by_cases hS : S π₀
        · simp only [hS, ↓reduceIte]
        · simp only [hS, ↓reduceIte, mul_zero]
      exact le_trans h1 (h3 ▸ h2)
    have hpos_le := hσ pos (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true)
      (fun p ⟨hp, hlf⟩ => by
        obtain ⟨j, _, hA, _, hvar, _, ha_mem, _⟩ := hleaf_spec p hp
        have hi : commLeafOutput prot (leafOf p) = i := by simp [i, hlf]
        rw [hi] at hvar
        rw [hlf] at ha_mem
        exact ⟨j, hvar, hA, ha_mem⟩)
    have hneg_le := hσ (!pos) (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true)
      (fun p ⟨hp, hlf⟩ => by
        obtain ⟨j, _, _, hB, hvar, _, _, hb_mem⟩ := hleaf_spec p hp
        have hi : commLeafOutput prot (leafOf p) = i := by simp [i, hlf]
        rw [hi] at hvar
        rw [hlf] at hb_mem
        exact ⟨j, hvar, hB, hb_mem⟩)
    have hp_nn : 0 ≤ π.probOf (fun p => E p ∧ leafOf p = ℓ.val) := π.probOf_nonneg _
    have hq_pos : (if pos then q1 else q0) * (if !pos then q1 else q0) = q0 * q1 := by
      cases pos <;> simp [mul_comm]
    have hmul : (π.probOf (fun p => E p ∧ leafOf p = ℓ.val)) ^ 2 ≤
        ((if pos then q1 else q0) *
          π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true)) *
        ((if !pos then q1 else q0) *
          π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true)) := by
      rw [sq]
      exact mul_le_mul hpos_le hneg_le hp_nn
        (mul_nonneg (by cases pos <;> [exact hfix.1; exact hfix.2.1]) (π.probOf_nonneg _))
    calc (π.probOf (fun p => E p ∧ leafOf p = ℓ.val)) ^ 2
        ≤ _ := hmul
      _ = q0 * q1 *
            π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
            π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true) := by
          have : ((if pos then q1 else q0) *
              π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true)) *
              ((if !pos then q1 else q0) *
              π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true)) =
              ((if pos then q1 else q0) * (if !pos then q1 else q0)) *
              π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
              π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true) := by ring
          rw [this, hq_pos]
  have hsum_E : π.probOf E = ∑ ℓ : Fin prot.leafCount, π.probOf (fun p => E p ∧ leafOf p = ℓ.val) := by
    unfold FinDist.probOf
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : E p
    · obtain ⟨_, _, _, _, _, hlt, _, _⟩ := hleaf_spec p hp
      simp only [hp, ↓reduceIte, true_and]
      symm
      rw [Finset.sum_eq_single ⟨leafOf p, hlt⟩]
      · simp
      · intro ℓ _ hne
        have : leafOf p ≠ ℓ.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp [hp]
  have hcs : (π.probOf E) ^ 2 ≤
      (prot.leafCount : ℚ) * ∑ ℓ : Fin prot.leafCount,
        (π.probOf (fun p => E p ∧ leafOf p = ℓ.val)) ^ 2 := by
    rw [hsum_E]
    have hsq := rat_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin prot.leafCount))
      (fun ℓ => π.probOf (fun p => E p ∧ leafOf p = ℓ.val))
    simpa using hsq
  have hrect_sum : ∑ ℓ : Fin prot.leafCount,
      π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
      π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true) ≤
      π.probOf A * π.probOf B := by
    let wA (ℓ : Fin prot.leafCount) (p₁ : Projection n m) : ℚ :=
      if A p₁ ∧ commLeafAliceMem prot ℓ.val p₁.toAssign = true then π.prob p₁ else 0
    let wB (ℓ : Fin prot.leafCount) (p₀ : Projection n m) : ℚ :=
      if B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true then π.prob p₀ else 0
    have hmul_eq : ∑ ℓ : Fin prot.leafCount,
        π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
        π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true) =
        ∑ p₁ : Projection n m, ∑ p₀ : Projection n m,
          ∑ ℓ : Fin prot.leafCount, wA ℓ p₁ * wB ℓ p₀ := by
      simp_rw [FinDist.probOf, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p₁ _
      rw [Finset.sum_comm]
    rw [hmul_eq]
    have hprod_eq : π.probOf A * π.probOf B =
        ∑ p₁ : Projection n m, ∑ p₀ : Projection n m,
          (if A p₁ ∧ B p₀ then π.prob p₁ * π.prob p₀ else 0) := by
      unfold FinDist.probOf
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p₀ _
      by_cases ha : A p₁ <;> by_cases hb : B p₀ <;> simp [ha, hb]
    rw [hprod_eq]
    apply Finset.sum_le_sum; intro p₁ _
    apply Finset.sum_le_sum; intro p₀ _
    by_cases hab : A p₁ ∧ B p₀
    · simp only [hab]
      have hidx_lt := commLeafIndex_lt prot p₁.toAssign p₀.toAssign
      let ℓ₀ : Fin prot.leafCount := ⟨commLeafIndex prot p₁.toAssign p₀.toAssign, hidx_lt⟩
      rw [Finset.sum_eq_single ℓ₀]
      · dsimp only [wA, wB]
        obtain ⟨ha, hb⟩ := (commLeafIndex_eq_iff prot ℓ₀.val p₁.toAssign p₀.toAssign).mp rfl
        simp [hab.1, hab.2, ha, hb]
      · intro ℓ _ hne
        have hnot : ¬ (commLeafAliceMem prot ℓ.val p₁.toAssign = true ∧
            commLeafBobMem prot ℓ.val p₀.toAssign = true) := by
          intro hmem
          have heq := (commLeafIndex_eq_iff prot ℓ.val p₁.toAssign p₀.toAssign).mpr hmem
          exact hne (Fin.ext heq.symm)
        dsimp only [wA, wB]
        by_cases ha : commLeafAliceMem prot ℓ.val p₁.toAssign = true
        · by_cases hb : commLeafBobMem prot ℓ.val p₀.toAssign = true
          · exact False.elim (hnot ⟨ha, hb⟩)
          · simp [hb]
        · simp [ha]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [hab, ↓reduceIte]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro ℓ _
      dsimp only [wA, wB]
      by_cases ha : A p₁
      · by_cases hb : B p₀
        · exact False.elim (hab ⟨ha, hb⟩)
        · simp [hb]
      · simp [ha]
  have hAB_disj : ∀ p : Projection n m, ¬ (A p ∧ B p) := by
    intro p ⟨ha, hb⟩
    have h1 := ha (fun _ => false)
    have h0 := hb (fun _ => false)
    rw [h1] at h0
    cases h0
  have hAB_sum : π.probOf A + π.probOf B ≤ 1 := π.probOf_add_le_one_of_disjoint hAB_disj
  have hAB_prod : π.probOf A * π.probOf B ≤ (1 / 4 : ℚ) := by
    have hnnA := π.probOf_nonneg A
    have hnnB := π.probOf_nonneg B
    nlinarith [sq_nonneg (π.probOf A - π.probOf B), sq_nonneg (1 - (π.probOf A + π.probOf B))]
  have hq01 : 0 ≤ q0 * q1 := mul_nonneg hfix.1 hfix.2.1
  calc (π.probOf E) ^ 2
      ≤ (prot.leafCount : ℚ) * ∑ ℓ : Fin prot.leafCount,
          (π.probOf (fun p => E p ∧ leafOf p = ℓ.val)) ^ 2 := hcs
    _ ≤ (prot.leafCount : ℚ) * ∑ ℓ : Fin prot.leafCount, (q0 * q1 *
          (π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
           π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Finset.sum_le_sum
          intro ℓ _
          have := hleaf_bound ℓ
          linarith
    _ = (prot.leafCount : ℚ) * (q0 * q1) * ∑ ℓ : Fin prot.leafCount,
          π.probOf (fun p₀ => A p₀ ∧ commLeafAliceMem prot ℓ.val p₀.toAssign = true) *
          π.probOf (fun p₀ => B p₀ ∧ commLeafBobMem prot ℓ.val p₀.toAssign = true) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ (prot.leafCount : ℚ) * (q0 * q1) * (1 / 4 : ℚ) := by
          apply mul_le_mul_of_nonneg_left (le_trans hrect_sum hAB_prod)
            (mul_nonneg (Nat.cast_nonneg _) hq01)
    _ ≤ (1 / 4 : ℚ) * q0 * q1 * (minLeafSize f : ℚ) := by
          have hsz_q : (prot.leafCount : ℚ) ≤ (minLeafSize f : ℚ) := by exact_mod_cast hprot_sz
          nlinarith

/-- **Lemma 3.8 (`TR20-180`, Rational Squared Form):**
For any `(q₀, q₁)`-fixing projection `π` and Boolean function `f`,
`Pr[L(f|_π) = 1] ^ 2 ≤ q₀ * q₁ * L(f)`. -/
theorem fmt21_lemma3_8_sq {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) (f : Assignment n → Bool) :
    (π.probOf (fun p => minLeafSize (p.applyFn f) = 1)) ^ 2 ≤
      q0 * q1 * (minLeafSize f : ℚ) := by
  by_cases hnc : NonConstant f
  · have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨x, y, hx, hy⟩ := hnc
      have hxy : x = y := funext (fun i => i.elim0)
      subst hxy
      rw [hx] at hy
      cases hy
    obtain ⟨prot, hprot_sz, hprot_sol⟩ := exists_kw_protocol_of_nonConstant hn hnc
    have hT := probOf_proj_sq_le_branch hfix prot hprot_sz hprot_sol true
    have hF := probOf_proj_sq_le_branch hfix prot hprot_sz hprot_sol false
    have hsplit : π.probOf (fun p => minLeafSize (p.applyFn f) = 1) ≤
        π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j true) +
        π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j false) := by
      have hsub : π.probOf (fun p => minLeafSize (p.applyFn f) = 1) ≤
          π.probOf (fun p =>
            (∃ j : Fin m, isLiteralFn (p.applyFn f) j true) ∨
            (∃ j : Fin m, isLiteralFn (p.applyFn f) j false)) := by
        apply π.probOf_mono
        intro p hp
        obtain ⟨j, pos, hj⟩ := (minLeafSize_eq_one_iff _).mp hp
        cases pos
        · exact Or.inr ⟨j, by simpa [isLiteralFn] using hj⟩
        · exact Or.inl ⟨j, by simpa [isLiteralFn] using hj⟩
      exact le_trans hsub (π.probOf_or_le _ _)
    have hnn : 0 ≤ π.probOf (fun p => minLeafSize (p.applyFn f) = 1) := π.probOf_nonneg _
    have hsq_le : (π.probOf (fun p => minLeafSize (p.applyFn f) = 1)) ^ 2 ≤
        2 * ((π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j true)) ^ 2 +
             (π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j false)) ^ 2) := by
      have hp1 : (π.probOf (fun p => minLeafSize (p.applyFn f) = 1)) ^ 2 ≤
          (π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j true) +
           π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j false)) ^ 2 :=
        pow_le_pow_left₀ hnn hsplit 2
      nlinarith [sq_nonneg
        (π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j true) -
         π.probOf (fun p => ∃ j : Fin m, isLiteralFn (p.applyFn f) j false))]
    linarith
  · have hconst : ∃ b : Bool, ∀ x, f x = b := by
      by_cases hx : ∃ x, f x = true
      · obtain ⟨x, hx⟩ := hx
        refine ⟨true, fun y => ?_⟩
        by_contra hy
        have hyf : f y = false := Bool.eq_false_iff.mpr hy
        exact hnc ⟨x, y, hx, hyf⟩
      · refine ⟨false, fun y => ?_⟩
        by_contra hy
        have hyt : f y = true := by cases h : f y <;> simp_all
        exact hx ⟨y, hyt⟩
    obtain ⟨b, hb⟩ := hconst
    have hzero : π.probOf (fun p => minLeafSize (p.applyFn f) = 1) = 0 := by
      unfold FinDist.probOf
      apply Finset.sum_eq_zero
      intro p _
      have hfn : p.applyFn f = fun _ => b := by funext y; exact hb _
      have hm0 : minLeafSize (p.applyFn f) = 0 := by rw [hfn]; exact minLeafSize_const b
      simp [hm0]
    rw [hzero]
    have : (0 : ℚ) ≤ q0 * q1 * (minLeafSize f : ℚ) :=
      mul_nonneg (mul_nonneg hfix.1 hfix.2.1) (Nat.cast_nonneg _)
    simpa using this

/-- **Lemma 3.8 (`TR20-180`):**
For any `(q₀, q₁)`-fixing projection `π` and Boolean function `f`,
`Pr[L(f|_π) = 1] ≤ √(q₀ * q₁) * √L(f)`. -/
theorem fmt21_lemma3_8 {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) (f : Assignment n → Bool) :
    ((π.probOf (fun p => minLeafSize (p.applyFn f) = 1) : ℚ) : ℝ) ≤
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize f : ℝ) := by
  have hsq : ((π.probOf (fun p => minLeafSize (p.applyFn f) = 1) : ℚ) : ℝ) ^ 2 ≤
      ((q0 * q1 : ℚ) : ℝ) * (minLeafSize f : ℝ) := by
    exact_mod_cast fmt21_lemma3_8_sq π hfix f
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by exact_mod_cast π.probOf_nonneg _),
      Real.sqrt_mul (by exact_mod_cast mul_nonneg hfix.1 hfix.2.1)] at h1
  exact h1

/-- Predicate that a projection family `E` is a filter (closed under variable-to-constant
substitution `p.substVar j τ`). -/
def IsProjFilter {n m : Nat} (E : Projection n m → Prop) : Prop :=
  ∀ p : Projection n m, E p → ∀ (j : Fin m) (τ : Bool), E (p.substVar j τ)

/-- **Proposition 3.18 (`TR20-180`):** Conditioning a `(q₀, q₁)`-fixing projection on a
positive-probability filter `E` preserves `(q₀, q₁)`-fixing. -/
theorem fmt21_prop3_18_fixing_filter {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) {E : Projection n m → Prop} [DecidablePred E]
    (hfilt : IsProjFilter E) (hE : 0 < π.probOf E) :
    IsFixingProj (π.condDist E hE) q0 q1 := by
  refine ⟨hfix.1, hfix.2.1, fun π₀ σ i => ?_⟩
  by_cases hπ₀ : E π₀
  · have hsub : (π.condDist E hE).probOf (fun p => p.substAtom i σ = some π₀) ≤
        π.probOf (fun p => p.substAtom i σ = some π₀) / π.probOf E := by
      change (∑ p : Projection n m,
          if p.substAtom i σ = some π₀ then (π.condDist E hE).prob p else 0) ≤
        (∑ p : Projection n m, if p.substAtom i σ = some π₀ then π.prob p else 0) / π.probOf E
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p _
      by_cases h1 : p.substAtom i σ = some π₀ <;> by_cases h2 : E p
      · simp only [h1, h2, FinDist.condDist, ↓reduceIte, le_rfl]
      · simp only [h1, h2, FinDist.condDist, ↓reduceIte]
        exact div_nonneg (π.nonneg p) (le_of_lt hE)
      · simp [h1]
      · simp [h1]
    have hfix_i := div_le_div_of_nonneg_right (hfix.2.2 π₀ σ i) (le_of_lt hE)
    have hrhs : (if σ then q1 else q0) * π.prob π₀ / π.probOf E =
        (if σ then q1 else q0) * (π.condDist E hE).prob π₀ := by
      simp only [FinDist.condDist, hπ₀, ↓reduceIte]
      cases σ <;> ring
    exact le_trans hsub (hrhs ▸ hfix_i)
  · have hzero : (π.condDist E hE).probOf (fun p => p.substAtom i σ = some π₀) = 0 := by
      unfold FinDist.probOf FinDist.condDist
      apply Finset.sum_eq_zero
      intro p _
      by_cases hsub : p.substAtom i σ = some π₀
      · by_cases hp : E p
        · exfalso
          cases hvar : (p i).var? with
          | none => simp [Projection.substAtom, hvar] at hsub
          | some j =>
              simp only [Projection.substAtom, hvar, Option.some.injEq] at hsub
              exact hπ₀ (hsub ▸ hfilt p hp j σ)
        · simp [hsub, hp]
      · simp [hsub]
    rw [hzero]
    exact mul_nonneg (by cases σ <;> [exact hfix.1; exact hfix.2.1])
      ((π.condDist E hE).nonneg π₀)

/-- Restrict a projection `p` to coordinates outside `I⁺ ∪ I⁻` by setting `I⁺ ∪ I⁻` to
`const false`. -/
def maskProj {n m : Nat} (Ipos Ineg : Finset (Fin n)) (p : Projection n m) : Projection n m :=
  fun i => if i ∈ Ipos ∪ Ineg then .const false else p i

/-- Fiber indicator `I(p)` recording exact `j`-positive and `j`-negative preimages of `p`. -/
def projPreimages {n m : Nat} (p : Projection n m) (j : Fin m) :
    Finset (Fin n) × Finset (Fin n) :=
  (Finset.univ.filter (fun i => p i = .pvar j true),
   Finset.univ.filter (fun i => p i = .pvar j false))

/-- Reconstruct a projection from masked `p'` and disjoint `(I⁺, I⁻)` sets at variable `j`. -/
def unmaskProj {n m : Nat} (j : Fin m) (Ipos Ineg : Finset (Fin n))
    (p' : Projection n m) : Projection n m :=
  fun i => if i ∈ Ipos then .pvar j true else if i ∈ Ineg then .pvar j false else p' i

private theorem projPreimages_mem_iff {n m : Nat} {p : Projection n m} {j : Fin m}
    {Ipos Ineg : Finset (Fin n)} (hpre : projPreimages p j = (Ipos, Ineg)) (i : Fin n) :
    (i ∈ Ipos ↔ p i = .pvar j true) ∧ (i ∈ Ineg ↔ p i = .pvar j false) := by
  constructor
  · have hfst := Finset.ext_iff.mp (congrArg Prod.fst hpre) i
    simpa [projPreimages] using hfst.symm
  · have hsnd := Finset.ext_iff.mp (congrArg Prod.snd hpre) i
    simpa [projPreimages] using hsnd.symm

private theorem unmask_mask_of_preimages {n m : Nat} {p : Projection n m} {j : Fin m}
    {Ipos Ineg : Finset (Fin n)} (hpre : projPreimages p j = (Ipos, Ineg)) :
    unmaskProj j Ipos Ineg (maskProj Ipos Ineg p) = p := by
  funext i
  obtain ⟨hpos, hneg⟩ := projPreimages_mem_iff hpre i
  dsimp only [unmaskProj, maskProj]
  by_cases h1 : i ∈ Ipos
  · exact ((hpos.mp h1).symm ▸ by simp [h1])
  · by_cases h2 : i ∈ Ineg
    · simp [h1, h2, (hneg.mp h2).symm]
    · simp [h1, h2]

private theorem maskProj_substVar_comm {n m : Nat} (Ipos Ineg : Finset (Fin n))
    (p : Projection n m) {j' : Fin m} (σ : Bool) :
    maskProj Ipos Ineg (p.substVar j' σ) = (maskProj Ipos Ineg p).substVar j' σ := by
  funext i
  dsimp only [maskProj, Projection.substVar]
  split_ifs <;> rfl

private theorem projPreimages_var_ne {n m : Nat} {p : Projection n m} {j j' : Fin m}
    {Ipos Ineg : Finset (Fin n)} (hpE : projPreimages p j = (Ipos, Ineg))
    {i : Fin n} (hi : i ∉ Ipos ∪ Ineg) (hvar : (p i).var? = some j') : j' ≠ j := by
  intro heq
  cases hpi : p i with
  | const _ => simp [hpi, ProjAtom.var?] at hvar
  | pvar j'' pos =>
      have hj'' : j'' = j := by
        have h1 : j'' = j' := by simpa [hpi, ProjAtom.var?] using hvar
        exact h1.trans heq
      subst hj''
      obtain ⟨hpos, hneg⟩ := projPreimages_mem_iff hpE i
      cases pos
      · exact hi (Finset.mem_union_right _ (hneg.mpr hpi))
      · exact hi (Finset.mem_union_left _ (hpos.mpr hpi))

private theorem projPreimages_substVar_eq {n m : Nat} {p : Projection n m} {j j' : Fin m}
    {Ipos Ineg : Finset (Fin n)} (hpE : projPreimages p j = (Ipos, Ineg))
    (hne : j' ≠ j) (σ : Bool) :
    projPreimages (p.substVar j' σ) j = (Ipos, Ineg) := by
  have hp_pre : ∀ r : Fin n,
      ((p.substVar j' σ) r = .pvar j true ↔ p r = .pvar j true) ∧
      ((p.substVar j' σ) r = .pvar j false ↔ p r = .pvar j false) := by
    intro r
    cases hpr : p r with
    | const _ => simp [Projection.substVar, ProjAtom.substVar, hpr]
    | pvar k b =>
        by_cases hkj' : k = j'
        · subst hkj'; simp [Projection.substVar, ProjAtom.substVar, hpr, hne]
        · simp [Projection.substVar, ProjAtom.substVar, hpr, hkj']
  apply Prod.ext
  · ext r
    have hpos := (projPreimages_mem_iff hpE r).1
    simpa [projPreimages, (hp_pre r).1] using hpos.symm
  · ext r
    have hneg := (projPreimages_mem_iff hpE r).2
    simpa [projPreimages, (hp_pre r).2] using hneg.symm

/-- **Proposition 3.16 (`TR20-180`):** Conditioning `(q₀, q₁)`-fixing projection `π` on the
preimage event `projPreimages p j = (Ipos, Ineg)` and masking out `Ipos ∪ Ineg` preserves
`(q₀, q₁)`-fixing. -/
theorem fmt21_prop3_16_fixing_condI {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) (j : Fin m) (Ipos Ineg : Finset (Fin n))
    (hI : 0 < π.probOf (fun p => projPreimages p j = (Ipos, Ineg))) :
    IsFixingProj ((π.condDist _ hI).mapDist (maskProj Ipos Ineg)) q0 q1 := by
  let E := fun p : Projection n m => projPreimages p j = (Ipos, Ineg)
  let πc := π.condDist E hI
  refine ⟨hfix.1, hfix.2.1, fun π₀ σ i => ?_⟩
  rw [FinDist.probOf_mapDist]
  by_cases hi : i ∈ Ipos ∪ Ineg
  · have hzero : πc.probOf (fun p => (maskProj Ipos Ineg p).substAtom i σ = some π₀) = 0 := by
      unfold FinDist.probOf
      apply Finset.sum_eq_zero
      intro p _
      simp [Projection.substAtom, maskProj, hi, ProjAtom.var?]
    rw [hzero]
    exact mul_nonneg (by cases σ <;> [exact hfix.1; exact hfix.2.1])
      ((πc.mapDist (maskProj Ipos Ineg)).nonneg π₀)
  · by_cases hπ₀_valid : ∃ p₀ : Projection n m, E p₀ ∧ maskProj Ipos Ineg p₀ = π₀
    · obtain ⟨p₀, hp₀E, hp₀mask⟩ := hπ₀_valid
      have hp₀_eq : p₀ = unmaskProj j Ipos Ineg π₀ := by
        rw [← hp₀mask]
        exact (unmask_mask_of_preimages hp₀E).symm
      have hprob_π₀ : (πc.mapDist (maskProj Ipos Ineg)).prob π₀ = π.prob p₀ / π.probOf E := by
        dsimp only [FinDist.mapDist]
        rw [Finset.sum_eq_single p₀]
        · simp [hp₀mask, πc, FinDist.condDist, hp₀E]
        · intro q _ hne
          by_cases hmask : maskProj Ipos Ineg q = π₀
          · by_cases hqE : E q
            · exfalso; apply hne
              calc q = unmaskProj j Ipos Ineg (maskProj Ipos Ineg q) :=
                      (unmask_mask_of_preimages hqE).symm
                _ = unmaskProj j Ipos Ineg π₀ := by rw [hmask]
                _ = p₀ := hp₀_eq.symm
            · simp [hmask, πc, FinDist.condDist, hqE]
          · simp [hmask]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hle_orig : πc.probOf (fun p => (maskProj Ipos Ineg p).substAtom i σ = some π₀) ≤
          π.probOf (fun p => p.substAtom i σ = some p₀) / π.probOf E := by
        change (∑ p : Projection n m,
            if (maskProj Ipos Ineg p).substAtom i σ = some π₀ then πc.prob p else 0) ≤
          (∑ p : Projection n m, if p.substAtom i σ = some p₀ then π.prob p else 0) / π.probOf E
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro p _
        by_cases hsub : (maskProj Ipos Ineg p).substAtom i σ = some π₀
        · by_cases hpE : E p
          · have hpi_eq : (maskProj Ipos Ineg p) i = p i := by simp [maskProj, hi]
            have hvar_eq : ((maskProj Ipos Ineg p) i).var? = (p i).var? := by rw [hpi_eq]
            cases hvar : (p i).var? with
            | none => simp [Projection.substAtom, hvar_eq, hvar] at hsub
            | some j' =>
                have hj'_ne : j' ≠ j := projPreimages_var_ne hpE hi hvar
                have hp_sub_E : E (p.substVar j' σ) := projPreimages_substVar_eq hpE hj'_ne σ
                have hmask_sub : maskProj Ipos Ineg (p.substVar j' σ) = π₀ := by
                  rw [maskProj_substVar_comm]
                  simpa [Projection.substAtom, hvar_eq, hvar] using hsub
                have hsub_orig : p.substAtom i σ = some p₀ := by
                  simp only [Projection.substAtom, hvar, Option.some.injEq]
                  calc p.substVar j' σ
                      = unmaskProj j Ipos Ineg (maskProj Ipos Ineg (p.substVar j' σ)) :=
                          (unmask_mask_of_preimages hp_sub_E).symm
                    _ = unmaskProj j Ipos Ineg π₀ := by rw [hmask_sub]
                    _ = p₀ := hp₀_eq.symm
                simp only [hsub, hsub_orig, πc, FinDist.condDist, hpE, ↓reduceIte, le_rfl]
          · simp only [hsub, πc, FinDist.condDist, hpE, ↓reduceIte]
            by_cases hso : p.substAtom i σ = some p₀
            · simp only [hso, ↓reduceIte]
              exact div_nonneg (π.nonneg p) (le_of_lt hI)
            · simp [hso]
        · simp only [hsub, ↓reduceIte]
          by_cases hso : p.substAtom i σ = some p₀
          · simp only [hso, ↓reduceIte]
            exact div_nonneg (π.nonneg p) (le_of_lt hI)
          · simp [hso]
      have hfix_p₀ := div_le_div_of_nonneg_right (hfix.2.2 p₀ σ i) (le_of_lt hI)
      rw [hprob_π₀]
      calc πc.probOf (fun p => (maskProj Ipos Ineg p).substAtom i σ = some π₀)
          ≤ π.probOf (fun p => p.substAtom i σ = some p₀) / π.probOf E := hle_orig
        _ ≤ ((if σ then q1 else q0) * π.prob p₀) / π.probOf E := hfix_p₀
        _ = (if σ then q1 else q0) * (π.prob p₀ / π.probOf E) := by ring
    · have hzero : πc.probOf (fun p => (maskProj Ipos Ineg p).substAtom i σ = some π₀) = 0 := by
        unfold FinDist.probOf
        apply Finset.sum_eq_zero
        intro p _
        by_cases hsub : (maskProj Ipos Ineg p).substAtom i σ = some π₀
        · by_cases hpE : E p
          · exfalso
            have hpi_eq : (maskProj Ipos Ineg p) i = p i := by simp [maskProj, hi]
            have hvar_eq : ((maskProj Ipos Ineg p) i).var? = (p i).var? := by rw [hpi_eq]
            cases hvar : (p i).var? with
            | none => simp [Projection.substAtom, hvar_eq, hvar] at hsub
            | some j' =>
                have hj'_ne : j' ≠ j := projPreimages_var_ne hpE hi hvar
                have hp_sub_E : E (p.substVar j' σ) := projPreimages_substVar_eq hpE hj'_ne σ
                have hmask_sub : maskProj Ipos Ineg (p.substVar j' σ) = π₀ := by
                  rw [maskProj_substVar_comm]
                  simpa [Projection.substAtom, hvar_eq, hvar] using hsub
                exact hπ₀_valid ⟨p.substVar j' σ, hp_sub_E, hmask_sub⟩
          · simp [πc, FinDist.condDist, hpE]
        · simp [hsub]
      rw [hzero]
      exact mul_nonneg (by cases σ <;> [exact hfix.1; exact hfix.2.1])
        ((πc.mapDist (maskProj Ipos Ineg)).nonneg π₀)

/-- Restrict Boolean function `f` by hardwiring coordinates in `Ipos` to `σ` and `Ineg` to `!σ`. -/
def hardwireSets {n : Nat} (f : Assignment n → Bool) (Ipos Ineg : Finset (Fin n)) (σ : Bool) :
    Assignment n → Bool :=
  fun x => f (fun i => if i ∈ Ipos then σ else if i ∈ Ineg then !σ else x i)

private def substSets {n : Nat} (Ipos Ineg : Finset (Fin n)) (σ : Bool) :
    DMFormula n → DMFormula n
  | .const b => .const b
  | .lit i pos =>
      if i ∈ Ipos then .const (if pos then σ else !σ)
      else if i ∈ Ineg then .const (if pos then !σ else σ)
      else .lit i pos
  | .and a b => .and (substSets Ipos Ineg σ a) (substSets Ipos Ineg σ b)
  | .or a b => .or (substSets Ipos Ineg σ a) (substSets Ipos Ineg σ b)

private theorem eval_substSets {n : Nat} (Ipos Ineg : Finset (Fin n)) (σ : Bool)
    (φ : DMFormula n) (x : Assignment n) :
    (substSets Ipos Ineg σ φ).eval x =
      φ.eval (fun i => if i ∈ Ipos then σ else if i ∈ Ineg then !σ else x i) := by
  induction φ with
  | const _ => rfl
  | «lit» i pos =>
      dsimp only [substSets, DMFormula.eval]
      by_cases h1 : i ∈ Ipos
      · cases pos <;> simp [h1, DMFormula.eval]
      · by_cases h2 : i ∈ Ineg <;> cases pos <;> simp [h1, h2, DMFormula.eval]
  | and _ _ iha ihb => simp [substSets, DMFormula.eval, iha, ihb]
  | or _ _ iha ihb => simp [substSets, DMFormula.eval, iha, ihb]

private theorem leafSize_substSets_le {n : Nat} (Ipos Ineg : Finset (Fin n)) (σ : Bool)
    (φ : DMFormula n) : (substSets Ipos Ineg σ φ).leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => exact le_rfl
  | «lit» i pos =>
      dsimp only [substSets]
      split_ifs <;> simp [DMFormula.leafSize]
  | and _ _ iha ihb => simp only [substSets, DMFormula.leafSize]; omega
  | or _ _ iha ihb => simp only [substSets, DMFormula.leafSize]; omega

private theorem minLeafSize_hardwireSets_le {n : Nat} (f : Assignment n → Bool)
    (Ipos Ineg : Finset (Fin n)) (σ : Bool) :
    minLeafSize (hardwireSets f Ipos Ineg σ) ≤ minLeafSize f := by
  obtain ⟨φ, hev, hsz, _⟩ := exists_minimal_dmFormula f
  calc minLeafSize (hardwireSets f Ipos Ineg σ)
      ≤ (substSets Ipos Ineg σ φ).leafSize :=
          minLeafSize_le_leafSize (fun x => by
            rw [eval_substSets]; exact hev _)
    _ ≤ φ.leafSize := leafSize_substSets_le Ipos Ineg σ φ
    _ = minLeafSize f := hsz

/-- **Lemma 3.11 (`TR20-180`, Rational Conditional Form):**
For any `(q₀, q₁)`-fixing projection `π`, functions `f₁, f₂`, variable `y_j`, and bits
`σ, τ : Bool`, whenever `Pr[f₁|_π = y_j^τ] > 0`,
`Pr[L(f₂|_{π_{y_j ← σ}}) = 1 | f₁|_π = y_j^τ] ≤ √(q₀ * q₁ * L(f₂))`. -/
theorem fmt21_lemma3_11 {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) (f₁ f₂ : Assignment n → Bool) (j : Fin m)
    (σ τ : Bool) (hpos : 0 < π.probOf (fun p => isLiteralFn (p.applyFn f₁) j τ)) :
    ((π.condProb (fun p => minLeafSize ((p.substVar j σ).applyFn f₂) = 1)
        (fun p => isLiteralFn (p.applyFn f₁) j τ) : ℚ) : ℝ) ≤
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize f₂ : ℝ) := by
  let CondE : Projection n m → Prop := fun p => isLiteralFn (p.applyFn f₁) j τ
  let EvA : Projection n m → Prop := fun p => minLeafSize ((p.substVar j σ).applyFn f₂) = 1
  have hQ_nn : 0 ≤ Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize f₂ : ℝ) := by positivity
  suffices hnum : ((π.probOf (fun p => EvA p ∧ CondE p) : ℚ) : ℝ) ≤
      (Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize f₂ : ℝ)) *
        ((π.probOf CondE : ℚ) : ℝ) by
    unfold FinDist.condProb
    rw [Rat.cast_div, div_le_iff₀ (by exact_mod_cast hpos)]
    exact hnum
  let allPairs := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n)))
  have hpart_sum : ∀ (P : Projection n m → Prop) [DecidablePred P],
      π.probOf P = ∑ ab ∈ allPairs, π.probOf (fun p => P p ∧ projPreimages p j = ab) := by
    intro P _
    unfold FinDist.probOf
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : P p
    · simp only [hp, ↓reduceIte, true_and]
      symm
      rw [Finset.sum_eq_single (projPreimages p j)]
      · simp
      · intro ab _ hne; simp [Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp [hp]
  have hterm_le : ∀ ab ∈ allPairs,
      ((π.probOf (fun p => (EvA p ∧ CondE p) ∧ projPreimages p j = ab) : ℚ) : ℝ) ≤
      (Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize f₂ : ℝ)) *
        ((π.probOf (fun p => CondE p ∧ projPreimages p j = ab) : ℚ) : ℝ) := by
    intro ⟨Ipos, Ineg⟩ _
    by_cases hI : 0 < π.probOf (fun p => projPreimages p j = (Ipos, Ineg))
    · let πI := (π.condDist (fun p => projPreimages p j = (Ipos, Ineg)) hI).mapDist
        (maskProj Ipos Ineg)
      have hfixI : IsFixingProj πI q0 q1 := fmt21_prop3_16_fixing_condI π hfix j Ipos Ineg hI
      let f1Mask (p' : Projection n m) : Prop :=
        (∀ i : Fin n, (p' i).var? ≠ some j) ∧
        ∀ y : Assignment m,
          f₁ (fun i => if i ∈ Ipos then y j else if i ∈ Ineg then !y j else (p' i).eval y) =
            (if τ then y j else !y j)
      let _instF1 : DecidablePred f1Mask := fun p' => Classical.propDecidable (f1Mask p')
      have hfilt : IsProjFilter f1Mask := by
        intro p' ⟨hno_j, hp'⟩ j' β
        by_cases hj' : j' = j
        · subst hj'
          have hsub_id : p'.substVar j' β = p' := by
            funext i
            have hi := hno_j i
            cases hpi : p' i with
            | const _ => simp [Projection.substVar, ProjAtom.substVar, hpi]
            | pvar k b =>
                have hne : k ≠ j' := by simpa [hpi, ProjAtom.var?] using hi
                simp [Projection.substVar, ProjAtom.substVar, hpi, hne]
          rw [hsub_id]
          exact ⟨hno_j, hp'⟩
        · constructor
          · intro i
            cases hpi : p' i with
            | const _ => simp [Projection.substVar, ProjAtom.substVar, hpi, ProjAtom.var?]
            | pvar k b =>
                by_cases hkj' : k = j'
                · subst hkj'; simp [Projection.substVar, ProjAtom.substVar, hpi, ProjAtom.var?]
                · have hi := hno_j i
                  simp only [Projection.substVar, ProjAtom.substVar, hpi, hkj', ↓reduceIte,
                    ProjAtom.var?]
                  simpa [hpi, ProjAtom.var?] using hi
          · intro y
            have hupd := hp' (Function.update y j' β)
            have hvec : (fun i => if i ∈ Ipos then y j else if i ∈ Ineg then !y j
                  else ((p'.substVar j' β) i).eval y) =
                (fun i => if i ∈ Ipos then (Function.update y j' β) j
                  else if i ∈ Ineg then !(Function.update y j' β) j
                  else (p' i).eval (Function.update y j' β)) := by
              funext i
              simp only [Projection.substVar, ProjAtom.eval_substVar,
                Function.update_of_ne (Ne.symm hj')]
            rw [hvec, hupd]
            simp [Function.update_of_ne (Ne.symm hj')]
      have hcond_eq : ∀ p, projPreimages p j = (Ipos, Ineg) →
          (CondE p ↔ f1Mask (maskProj Ipos Ineg p)) := by
        intro p hp_pre
        have hmem_i := projPreimages_mem_iff hp_pre
        have hno_j_mask : ∀ i : Fin n, (maskProj Ipos Ineg p i).var? ≠ some j := by
          intro i
          dsimp only [maskProj]
          by_cases h1 : i ∈ Ipos ∪ Ineg
          · simp [h1, ProjAtom.var?]
          · simp only [h1, ↓reduceIte]
            cases hpi : p i with
            | const _ => simp [ProjAtom.var?]
            | pvar k b =>
                intro heq
                have hkj : k = j := by simpa [ProjAtom.var?] using heq
                subst hkj
                cases b
                · exact h1 (Finset.mem_union_right _ ((hmem_i i).2.mpr hpi))
                · exact h1 (Finset.mem_union_left _ ((hmem_i i).1.mpr hpi))
        have hvec : ∀ y : Assignment m,
            (fun i => (p i).eval y) =
            (fun i => if i ∈ Ipos then y j else if i ∈ Ineg then !y j
              else (maskProj Ipos Ineg p i).eval y) := by
          intro y; funext i
          dsimp only [maskProj]
          by_cases h1 : i ∈ Ipos
          · simp [h1, (hmem_i i).1.mp h1, ProjAtom.eval]
          · by_cases h2 : i ∈ Ineg
            · simp [h1, h2, (hmem_i i).2.mp h2, ProjAtom.eval]
            · simp [h1, h2]
        simp only [CondE, isLiteralFn, Projection.applyFn, f1Mask]
        constructor
        · intro h
          exact ⟨hno_j_mask, fun y => by rw [← hvec y]; exact h y⟩
        · intro ⟨_, h⟩ y
          rw [hvec y]
          exact h y
      have heva_eq : ∀ p, projPreimages p j = (Ipos, Ineg) →
          ((p.substVar j σ).applyFn f₂ = (maskProj Ipos Ineg p).applyFn (hardwireSets f₂ Ipos Ineg σ)) := by
        intro p hp_pre
        have hmem_i := projPreimages_mem_iff hp_pre
        funext y
        simp only [Projection.applyFn, hardwireSets]
        congr 1; funext i
        simp only [Projection.substVar, maskProj]
        by_cases h1 : i ∈ Ipos
        · rw [(hmem_i i).1.mp h1]; simp [h1, ProjAtom.substVar, ProjAtom.eval]
        · by_cases h2 : i ∈ Ineg
          · rw [(hmem_i i).2.mp h2]; simp [h1, h2, ProjAtom.substVar, ProjAtom.eval]
          · cases hpi : p i with
            | const b => simp [h1, h2, ProjAtom.substVar, ProjAtom.eval]
            | pvar j' pos =>
                have hne : j' ≠ j := by
                  intro heq; subst heq
                  cases pos
                  · exact h2 ((hmem_i i).2.mpr hpi)
                  · exact h1 ((hmem_i i).1.mpr hpi)
                simp [h1, h2, ProjAtom.substVar, hne]
      by_cases hE_pos : 0 < π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg))
      · have hE'_pos : 0 < πI.probOf f1Mask := by
          dsimp only [πI]
          rw [FinDist.probOf_mapDist]
          have hpos_c : 0 < (π.condDist _ hI).probOf (fun p => f1Mask (maskProj Ipos Ineg p)) := by
            have h1 : (π.condDist _ hI).probOf (fun p => f1Mask (maskProj Ipos Ineg p)) =
                π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg)) /
                  π.probOf (fun p => projPreimages p j = (Ipos, Ineg)) := by
              change (∑ p : Projection n m,
                  if f1Mask (maskProj Ipos Ineg p) then (π.condDist _ hI).prob p else 0) =
                (∑ p : Projection n m,
                  if CondE p ∧ projPreimages p j = (Ipos, Ineg) then π.prob p else 0) /
                  π.probOf (fun p => projPreimages p j = (Ipos, Ineg))
              dsimp only [FinDist.condDist]
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro p _
              by_cases hp : projPreimages p j = (Ipos, Ineg)
              · by_cases hc : CondE p
                · have hf := (hcond_eq p hp).mp hc; simp [hp, hc, hf]
                · have hf := mt (hcond_eq p hp).mpr hc; simp [hp, hc, hf]
              · simp [hp]
            rw [h1]
            exact div_pos hE_pos hI
          exact hpos_c
        let πE := πI.condDist f1Mask hE'_pos
        have hfixE : IsFixingProj πE q0 q1 := fmt21_prop3_18_fixing_filter πI hfixI hfilt hE'_pos
        have hlem38 := fmt21_lemma3_8 πE hfixE (hardwireSets f₂ Ipos Ineg σ)
        have hsz_le : Real.sqrt (minLeafSize (hardwireSets f₂ Ipos Ineg σ) : ℝ) ≤
            Real.sqrt (minLeafSize f₂ : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast minLeafSize_hardwireSets_le f₂ Ipos Ineg σ)
        have hbound_E : ((πE.probOf (fun p' =>
            minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1) : ℚ) : ℝ) ≤
            Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize f₂ : ℝ) :=
          le_trans hlem38 (mul_le_mul_of_nonneg_left hsz_le (Real.sqrt_nonneg _))
        have hnum_eq : π.probOf (fun p => (EvA p ∧ CondE p) ∧ projPreimages p j = (Ipos, Ineg)) =
            πE.probOf (fun p' => minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1) *
              π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg)) := by
          have h1 : πE.probOf (fun p' => minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1) =
              πI.probOf (fun p' => minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 ∧ f1Mask p') /
                πI.probOf f1Mask := by
            change (∑ p' : Projection n m,
                if minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1
                then (πI.condDist f1Mask hE'_pos).prob p' else 0) =
              (∑ p' : Projection n m,
                if minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 ∧ f1Mask p'
                then πI.prob p' else 0) / πI.probOf f1Mask
            dsimp only [FinDist.condDist]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro p' _
            by_cases h1 : minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 <;>
              by_cases h2 : f1Mask p' <;> simp [h1, h2]
          have h2 : πI.probOf f1Mask =
              π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg)) /
                π.probOf (fun p => projPreimages p j = (Ipos, Ineg)) := by
            dsimp only [πI]
            rw [FinDist.probOf_mapDist]
            change (∑ p : Projection n m,
                if f1Mask (maskProj Ipos Ineg p) then (π.condDist _ hI).prob p else 0) =
              (∑ p : Projection n m,
                if CondE p ∧ projPreimages p j = (Ipos, Ineg) then π.prob p else 0) /
                π.probOf (fun p => projPreimages p j = (Ipos, Ineg))
            dsimp only [FinDist.condDist]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro p _
            by_cases hp : projPreimages p j = (Ipos, Ineg)
            · by_cases hc : CondE p
              · have hf := (hcond_eq p hp).mp hc; simp [hp, hc, hf]
              · have hf := mt (hcond_eq p hp).mpr hc; simp [hp, hc, hf]
            · simp [hp]
          have h3 : πI.probOf (fun p' =>
              minLeafSize (p'.applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 ∧ f1Mask p') =
              π.probOf (fun p => (EvA p ∧ CondE p) ∧ projPreimages p j = (Ipos, Ineg)) /
                π.probOf (fun p => projPreimages p j = (Ipos, Ineg)) := by
            dsimp only [πI]
            rw [FinDist.probOf_mapDist]
            change (∑ p : Projection n m,
                if minLeafSize ((maskProj Ipos Ineg p).applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 ∧
                  f1Mask (maskProj Ipos Ineg p)
                then (π.condDist _ hI).prob p else 0) =
              (∑ p : Projection n m,
                if (EvA p ∧ CondE p) ∧ projPreimages p j = (Ipos, Ineg) then π.prob p else 0) /
                π.probOf (fun p => projPreimages p j = (Ipos, Ineg))
            dsimp only [FinDist.condDist]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro p _
            by_cases hp : projPreimages p j = (Ipos, Ineg)
            · simp only [hp, ↓reduceIte, and_true]
              have hc := hcond_eq p hp
              have he := heva_eq p hp
              have : (minLeafSize ((maskProj Ipos Ineg p).applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 ∧
                  f1Mask (maskProj Ipos Ineg p)) ↔ (EvA p ∧ CondE p) := by
                simp only [EvA, he, hc]
              by_cases hlhs : minLeafSize ((maskProj Ipos Ineg p).applyFn (hardwireSets f₂ Ipos Ineg σ)) = 1 ∧
                  f1Mask (maskProj Ipos Ineg p)
              · simp [hlhs, this.mp hlhs]
              · simp [hlhs, mt this.mpr hlhs]
            · simp [hp]
          rw [h1, h2, h3]
          have hI_ne : π.probOf (fun p => projPreimages p j = (Ipos, Ineg)) ≠ 0 := ne_of_gt hI
          have hE_ne : π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg)) ≠ 0 :=
            ne_of_gt hE_pos
          field_simp
        rw [hnum_eq, Rat.cast_mul]
        exact mul_le_mul_of_nonneg_right hbound_E (by exact_mod_cast π.probOf_nonneg _)
      · have hE0 : π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg)) = 0 :=
          le_antisymm (le_of_not_gt hE_pos) (π.probOf_nonneg _)
        have hA0 : π.probOf (fun p => (EvA p ∧ CondE p) ∧ projPreimages p j = (Ipos, Ineg)) = 0 :=
          le_antisymm (le_trans (π.probOf_mono (fun p h => ⟨h.1.2, h.2⟩)) (le_of_eq hE0))
            (π.probOf_nonneg _)
        rw [hA0, hE0]
        simp
    · have hI0 : π.probOf (fun p => projPreimages p j = (Ipos, Ineg)) = 0 :=
        le_antisymm (le_of_not_gt hI) (π.probOf_nonneg _)
      have hE0 : π.probOf (fun p => CondE p ∧ projPreimages p j = (Ipos, Ineg)) = 0 :=
        le_antisymm (le_trans (π.probOf_mono (fun p h => h.2)) (le_of_eq hI0)) (π.probOf_nonneg _)
      have hA0 : π.probOf (fun p => (EvA p ∧ CondE p) ∧ projPreimages p j = (Ipos, Ineg)) = 0 :=
        le_antisymm (le_trans (π.probOf_mono (fun p h => h.2)) (le_of_eq hI0)) (π.probOf_nonneg _)
      rw [hA0, hE0]
      simp
  rw [hpart_sum (fun p => EvA p ∧ CondE p), hpart_sum CondE]
  push_cast at hterm_le ⊢
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm_le

private def gateShrinkEvent {n m : Nat} (isOr : Bool) (a b : DMFormula n) (p : Projection n m) :
    Prop :=
  ∃ (j : Fin m) (pos : Bool),
    isLiteralFn (p.applyFn a.eval) j pos ∧
    minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1

private noncomputable instance {n m : Nat} (isOr : Bool) (a b : DMFormula n) :
    DecidablePred (gateShrinkEvent isOr a b (m := m)) :=
  fun _ => Classical.propDecidable _

/-- Structural gate shrinkage indicator sum `∑_{internal g} (d₀ + depth(g) + 2) * 1_{E_{g,p}}`
from `TR20-180 Lemma 3.13`. -/
noncomputable def gateShrinkSum {n m : Nat} (p : Projection n m) (d₀ : Nat) : DMFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and a b =>
      (if gateShrinkEvent false a b p then d₀ + 2 else 0) +
      gateShrinkSum p (d₀ + 1) a + gateShrinkSum p (d₀ + 1) b
  | .or a b =>
      (if gateShrinkEvent true a b p then d₀ + 2 else 0) +
      gateShrinkSum p (d₀ + 1) a + gateShrinkSum p (d₀ + 1) b

/-- Count of internal gates `g` in `φ` where `E_{g, p}` occurs. -/
noncomputable def gateShrinkCount {n m : Nat} (p : Projection n m) : DMFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and a b =>
      (if gateShrinkEvent false a b p then 1 else 0) +
      gateShrinkCount p a + gateShrinkCount p b
  | .or a b =>
      (if gateShrinkEvent true a b p then 1 else 0) +
      gateShrinkCount p a + gateShrinkCount p b

private theorem gateShrinkSum_succ {n m : Nat} (p : Projection n m) (d₀ : Nat) :
    ∀ φ : DMFormula n, gateShrinkSum p (d₀ + 1) φ = gateShrinkSum p d₀ φ + gateShrinkCount p φ
  | .const _ => rfl
  | .lit _ _ => rfl
  | .and a b => by
      have ha := gateShrinkSum_succ p (d₀ + 1) a
      have hb := gateShrinkSum_succ p (d₀ + 1) b
      dsimp only [gateShrinkSum, gateShrinkCount]
      split_ifs <;> omega
  | .or a b => by
      have ha := gateShrinkSum_succ p (d₀ + 1) a
      have hb := gateShrinkSum_succ p (d₀ + 1) b
      dsimp only [gateShrinkSum, gateShrinkCount]
      split_ifs <;> omega

private theorem fact3_12_or {m : Nat} (h : Assignment m → Bool) (j : Fin m) (pos : Bool)
    (y : Assignment m) :
    ((if pos then y j else !y j) || h y) =
      ((if pos then y j else !y j) || h (Function.update y j (!pos))) := by
  by_cases hy : y j = pos
  · have : (if pos then y j else !y j) = true := by cases pos <;> simp_all
    simp [this]
  · have hy_eq : y j = !pos := by cases pos <;> cases h' : y j <;> simp_all
    have hupd : Function.update y j (!pos) = y := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hy_eq]
      · simp [Function.update_of_ne hk]
    rw [hupd]

private theorem fact3_12_and {m : Nat} (h : Assignment m → Bool) (j : Fin m) (pos : Bool)
    (y : Assignment m) :
    ((if pos then y j else !y j) && h y) =
      ((if pos then y j else !y j) && h (Function.update y j pos)) := by
  by_cases hy : y j = pos
  · have hupd : Function.update y j pos = y := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [hy]
      · simp [Function.update_of_ne hk]
    rw [hupd]
  · have : (if pos then y j else !y j) = false := by cases pos <;> cases h' : y j <;> simp_all
    simp [this]

private theorem gateShrinkSum_eq_zero_of_count {n m : Nat} (p : Projection n m) :
    ∀ (d : Nat) (φ : DMFormula n), gateShrinkCount p φ = 0 → gateShrinkSum p d φ = 0
  | _, .const _, _ => rfl
  | _, .lit _ _, _ => rfl
  | d, .and u v, hc => by
      dsimp only [gateShrinkCount, gateShrinkSum] at hc ⊢
      split_ifs at hc ⊢ <;>
        [omega; rw [gateShrinkSum_eq_zero_of_count p (d + 1) u (by omega),
          gateShrinkSum_eq_zero_of_count p (d + 1) v (by omega)]]
  | d, .or u v, hc => by
      dsimp only [gateShrinkCount, gateShrinkSum] at hc ⊢
      split_ifs at hc ⊢ <;>
        [omega; rw [gateShrinkSum_eq_zero_of_count p (d + 1) u (by omega),
          gateShrinkSum_eq_zero_of_count p (d + 1) v (by omega)]]

private theorem gate_shrink_step {n m : Nat} (p : Projection n m) (isOr : Bool) (a b : DMFormula n)
    (iha : minLeafSize (p.applyFn a.eval) ≤
      gateShrinkSum p 0 a + (if minLeafSize (p.applyFn a.eval) = 1 then 1 else 0))
    (ihb : minLeafSize (p.applyFn b.eval) ≤
      gateShrinkSum p 0 b + (if minLeafSize (p.applyFn b.eval) = 1 then 1 else 0)) :
    let φ := if isOr then DMFormula.or a b else DMFormula.and a b
    minLeafSize (p.applyFn φ.eval) ≤
      (if gateShrinkEvent isOr a b p then 2 else 0) +
        gateShrinkSum p 1 a + gateShrinkSum p 1 b +
        (if minLeafSize (p.applyFn φ.eval) = 1 then 1 else 0) := by
  dsimp only
  let φ := if isOr then DMFormula.or a b else DMFormula.and a b
  let Lφ := minLeafSize (p.applyFn φ.eval)
  let La := minLeafSize (p.applyFn a.eval)
  let Lb := minLeafSize (p.applyFn b.eval)
  have hsub : Lφ ≤ La + Lb := by
    have hsplit : p.applyFn φ.eval =
        if isOr then (fun y => p.applyFn a.eval y || p.applyFn b.eval y)
        else (fun y => p.applyFn a.eval y && p.applyFn b.eval y) := by
      cases isOr <;> rfl
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsplit
    · dsimp only [Lφ, La, Lb]; rw [hsplit]; exact minLeafSize_and_le _ _
    · dsimp only [Lφ, La, Lb]; rw [hsplit]; exact minLeafSize_or_le _ _
  have hgs_a : gateShrinkSum p 1 a = gateShrinkSum p 0 a + gateShrinkCount p a :=
    gateShrinkSum_succ p 0 a
  have hgs_b : gateShrinkSum p 1 b = gateShrinkSum p 0 b + gateShrinkCount p b :=
    gateShrinkSum_succ p 0 b
  by_cases hL1 : Lφ ≤ 1
  · by_cases hEq1 : Lφ = 1
    · change Lφ ≤ _ + (if Lφ = 1 then 1 else 0)
      simp only [hEq1, ↓reduceIte]; omega
    · change Lφ ≤ _ + (if Lφ = 1 then 1 else 0)
      simp only [hEq1, ↓reduceIte]; omega
  · have hL2 : 2 ≤ Lφ := by omega
    have hLnot1 : Lφ ≠ 1 := by omega
    by_cases hLa2 : 2 ≤ La
    · have ha1 : La ≠ 1 := by omega
      simp only [La, ha1, ↓reduceIte, Nat.add_zero] at iha
      have hca : 1 ≤ gateShrinkCount p a := by
        by_contra hc0
        have hcz : gateShrinkCount p a = 0 := by omega
        rw [gateShrinkSum_eq_zero_of_count p 0 a hcz] at iha
        omega
      have ha_strict : La + 1 ≤ gateShrinkSum p 1 a := by omega
      have hb_le : Lb ≤ gateShrinkSum p 1 b + 1 := by
        by_cases hb1 : Lb = 1 <;> simp only [Lb, hb1, ↓reduceIte] at ihb <;> omega
      have hres : Lφ ≤ gateShrinkSum p 1 a + gateShrinkSum p 1 b := by omega
      change Lφ ≤ _ + (if Lφ = 1 then 1 else 0)
      simp only [hLnot1, ↓reduceIte, Nat.add_zero]
      omega
    · by_cases hLb2 : 2 ≤ Lb
      · have hb1 : Lb ≠ 1 := by omega
        simp only [Lb, hb1, ↓reduceIte, Nat.add_zero] at ihb
        have hcb : 1 ≤ gateShrinkCount p b := by
          by_contra hc0
          have hcz : gateShrinkCount p b = 0 := by omega
          rw [gateShrinkSum_eq_zero_of_count p 0 b hcz] at ihb
          omega
        have hb_strict : Lb + 1 ≤ gateShrinkSum p 1 b := by omega
        have ha_le : La ≤ gateShrinkSum p 1 a + 1 := by
          by_cases ha1 : La = 1 <;> simp only [La, ha1, ↓reduceIte] at iha <;> omega
        have hres : Lφ ≤ gateShrinkSum p 1 a + gateShrinkSum p 1 b := by omega
        change Lφ ≤ _ + (if Lφ = 1 then 1 else 0)
        simp only [hLnot1, ↓reduceIte, Nat.add_zero]
        omega
      · have hconst_drop : ∀ (c : Bool) (eval_side : Assignment m → Bool),
            (∀ y, p.applyFn φ.eval y = if c = isOr then isOr else eval_side y) →
            (Lφ = 0 ∨ Lφ = minLeafSize eval_side) := by
          intro c eval_side hspec
          by_cases hci : c = isOr
          · left
            dsimp only [Lφ]
            rw [minLeafSize_congr (g := fun _ => isOr) (fun y => by simp [hspec y, hci])]
            exact minLeafSize_const isOr
          · right
            dsimp only [Lφ]
            exact minLeafSize_congr (fun y => by simp [hspec y, hci])
        have hLa1 : La = 1 := by
          by_contra hne
          have ha0 : La = 0 := by omega
          obtain ⟨c, hc⟩ := (minLeafSize_eq_zero_iff _).mp ha0
          rcases hconst_drop c (p.applyFn b.eval) (fun y => by
            have hcy : a.eval (fun i => (p i).eval y) = c := hc y
            cases isOr <;> cases c <;> simp [φ, Projection.applyFn, DMFormula.eval, hcy]) with
            h0 | hL
          · omega
          · omega
        have hLb1 : Lb = 1 := by
          by_contra hne
          have hb0 : Lb = 0 := by omega
          obtain ⟨c, hc⟩ := (minLeafSize_eq_zero_iff _).mp hb0
          rcases hconst_drop c (p.applyFn a.eval) (fun y => by
            have hcy : b.eval (fun i => (p i).eval y) = c := hc y
            cases isOr <;> cases c <;> simp [φ, Projection.applyFn, DMFormula.eval, hcy]) with
            h0 | hL
          · omega
          · omega
        have hL_eq2 : Lφ = 2 := by omega
        obtain ⟨j, pos, hj⟩ := (minLeafSize_eq_one_iff _).mp hLa1
        let σ := if isOr then !pos else pos
        have h1_upd : minLeafSize ((p.substVar j σ).applyFn b.eval) ≤ 1 := by
          have hle_b := minLeafSize_update_le (p.applyFn b.eval) j σ
          have heq_f : (p.substVar j σ).applyFn b.eval =
              fun y => p.applyFn b.eval (Function.update y j σ) :=
            funext (p.applyFn_substVar b.eval j σ)
          rw [heq_f]
          omega
        have hne0 : minLeafSize ((p.substVar j σ).applyFn b.eval) ≠ 0 := by
          intro h0
          obtain ⟨c, hc⟩ := (minLeafSize_eq_zero_iff _).mp h0
          have heq_φ : ∀ y, p.applyFn φ.eval y =
              (if isOr then (if pos then y j else !y j) || c else (if pos then y j else !y j) && c) := by
            intro y
            have hjy : a.eval (fun i => (p i).eval y) = (if pos then y j else !y j) := hj y
            cases isOr
            · dsimp only [φ, Projection.applyFn, DMFormula.eval]
              change (a.eval (fun i => (p i).eval y) && p.applyFn b.eval y) =
                ((if pos then y j else !y j) && c)
              rw [hjy, fact3_12_and (p.applyFn b.eval) j pos y]
              have hc' := hc y
              rw [Projection.applyFn_substVar] at hc'
              simp only [σ, Bool.false_eq_true, ↓reduceIte] at hc'
              rw [hc']
            · dsimp only [φ, Projection.applyFn, DMFormula.eval]
              change (a.eval (fun i => (p i).eval y) || p.applyFn b.eval y) =
                ((if pos then y j else !y j) || c)
              rw [hjy, fact3_12_or (p.applyFn b.eval) j pos y]
              have hc' := hc y
              rw [Projection.applyFn_substVar] at hc'
              simp only [σ, ↓reduceIte] at hc'
              rw [hc']
          cases isOr <;> cases c
          · have h0φ : Lφ = 0 := by
              dsimp only [Lφ]
              rw [minLeafSize_congr (g := fun _ => false) (fun y => by simp [heq_φ y])]
              exact minLeafSize_const false
            omega
          · have h1φ : Lφ ≤ 1 := by
              dsimp only [Lφ]
              rw [minLeafSize_congr (g := fun y => if pos then y j else !y j)
                (fun y => by simp [heq_φ y])]
              exact Hastad98FormulaShrinkCore.minLeafSize_lit_le j pos
            omega
          · have h1φ : Lφ ≤ 1 := by
              dsimp only [Lφ]
              rw [minLeafSize_congr (g := fun y => if pos then y j else !y j)
                (fun y => by simp [heq_φ y])]
              exact Hastad98FormulaShrinkCore.minLeafSize_lit_le j pos
            omega
          · have h0φ : Lφ = 0 := by
              dsimp only [Lφ]
              rw [minLeafSize_congr (g := fun _ => true) (fun y => by simp [heq_φ y])]
              exact minLeafSize_const true
            omega
        have hb_eq1 : minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1 := by
          change minLeafSize ((p.substVar j σ).applyFn b.eval) = 1
          omega
        have hEv : gateShrinkEvent isOr a b p := ⟨j, pos, hj, hb_eq1⟩
        change Lφ ≤ (if gateShrinkEvent isOr a b p then 2 else 0) +
          gateShrinkSum p 1 a + gateShrinkSum p 1 b + (if Lφ = 1 then 1 else 0)
        simp only [hEv, hLnot1, ↓reduceIte, Nat.add_zero]
        omega

/-- **Lemma 3.13 (`TR20-180`):**
For every projection `p` and De Morgan formula `φ`,
`L(φ|_p) ≤ gateShrinkSum p 0 φ + 1_{L(φ|_p) = 1}`. -/
theorem fmt21_lemma3_13 {n m : Nat} (p : Projection n m) :
    ∀ φ : DMFormula n,
      minLeafSize (p.applyFn φ.eval) ≤
        gateShrinkSum p 0 φ + (if minLeafSize (p.applyFn φ.eval) = 1 then 1 else 0) := by
  intro φ
  induction φ with
  | const b =>
      have : p.applyFn (DMFormula.const b).eval = fun _ => b := rfl
      rw [this, minLeafSize_const]
      omega
  | «lit» i pos =>
      by_cases h1 : minLeafSize (p.applyFn (DMFormula.lit i pos).eval) = 1
      · simp [h1, gateShrinkSum]
      · have hle : minLeafSize (p.applyFn (DMFormula.lit i pos).eval) ≤ 1 := by
          cases hpi : p i with
          | const b =>
              have : p.applyFn (DMFormula.lit i pos).eval = fun _ => if pos then b else !b := by
                funext y; simp [Projection.applyFn, DMFormula.eval, hpi, ProjAtom.eval]
              rw [this, minLeafSize_const]
              exact Nat.zero_le 1
          | pvar j s =>
              refine minLeafSize_le_leafSize (φ := .lit j (if pos then s else !s)) (fun y => ?_)
              simp [Projection.applyFn, DMFormula.eval, hpi, ProjAtom.eval]
              cases pos <;> cases s <;> simp
        omega
  | and a b iha ihb =>
      simpa [gateShrinkSum] using gate_shrink_step p false a b iha ihb
  | or a b iha ihb =>
      simpa [gateShrinkSum] using gate_shrink_step p true a b iha ihb

/-- **Corollary 3.14 (`TR20-180`):**
For every `(q₀, q₁)`-fixing projection `π` and pair of subformulas `(a, b)`,
`Pr[E_{g, π}] ≤ (1 / 2) * q₀ * q₁ * (a.leafSize + b.leafSize)`. -/
theorem fmt21_cor3_14 {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) (isOr : Bool) (a b : DMFormula n) :
    (π.probOf (gateShrinkEvent isOr a b) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((a.leafSize : ℝ) + (b.leafSize : ℝ)) := by
  let S := (Finset.univ : Finset (Fin m × Bool))
  have hsum_le : (π.probOf (gateShrinkEvent isOr a b) : ℝ) ≤
      ∑ jp ∈ S, (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
        minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1) : ℝ) := by
    have hq : π.probOf (gateShrinkEvent isOr a b) ≤
        ∑ jp ∈ S, π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
          minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1) := by
      unfold FinDist.probOf
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro p _
      let fjp (jp : Fin m × Bool) : ℚ :=
        if isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
          minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1
        then π.prob p else 0
      change (if gateShrinkEvent isOr a b p then π.prob p else 0) ≤ ∑ jp ∈ S, fjp jp
      by_cases hE : gateShrinkEvent isOr a b p
      · have ⟨j, pos, hj, hb⟩ := hE
        simp only [hE, ↓reduceIte]
        have hmem : (j, pos) ∈ S := Finset.mem_univ _
        have hcond : isLiteralFn (p.applyFn a.eval) j pos ∧
            minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1 :=
          ⟨hj, hb⟩
        calc π.prob p
            = fjp (j, pos) := by dsimp only [fjp]; rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
          _ ≤ ∑ jp ∈ S, fjp jp := Finset.single_le_sum (fun jp _ => by
              dsimp only [fjp]
              by_cases hjp : isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
                  minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1
              · rw [ite_eq_left_iff.mpr (fun h => absurd hjp h)]; exact π.nonneg p
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hjp)]) hmem
      · simp only [hE, ↓reduceIte]
        exact Finset.sum_nonneg (fun jp _ => by
          dsimp only [fjp]
          by_cases hjp : isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
              minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hjp h)]; exact π.nonneg p
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hjp)])
    exact_mod_cast hq
  have hterm : ∀ jp ∈ S,
      (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
        minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1) : ℝ) ≤
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize b.eval : ℝ) *
        (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2) : ℝ) := by
    intro ⟨j, pos⟩ _
    by_cases hpos : 0 < π.probOf (fun p => isLiteralFn (p.applyFn a.eval) j pos)
    · have hlem := fmt21_lemma3_11 π hfix a.eval b.eval j (if isOr then !pos else pos) pos hpos
      unfold FinDist.condProb at hlem
      have hprob_eq : π.probOf (fun p =>
          minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1 ∧
          isLiteralFn (p.applyFn a.eval) j pos) =
          π.probOf (fun p =>
          isLiteralFn (p.applyFn a.eval) j pos ∧
          minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1) := by
        unfold FinDist.probOf
        apply Finset.sum_congr rfl
        intro p _
        by_cases ha : isLiteralFn (p.applyFn a.eval) j pos <;>
          by_cases hb : minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1 <;>
          simp [ha, hb]
      rw [hprob_eq, Rat.cast_div, div_le_iff₀ (by exact_mod_cast hpos)] at hlem
      dsimp only
      exact hlem
    · have hz : π.probOf (fun p => isLiteralFn (p.applyFn a.eval) j pos) = 0 :=
        le_antisymm (le_of_not_gt hpos) (π.probOf_nonneg _)
      have hz2 : π.probOf (fun p => isLiteralFn (p.applyFn a.eval) j pos ∧
          minLeafSize ((p.substVar j (if isOr then !pos else pos)).applyFn b.eval) = 1) = 0 :=
        le_antisymm (le_trans (π.probOf_mono (fun _ h => h.1)) (le_of_eq hz)) (π.probOf_nonneg _)
      dsimp only
      simp [hz, hz2]
  have hsum_lit : (∑ jp ∈ S, (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2) : ℝ)) ≤
      (π.probOf (fun p => minLeafSize (p.applyFn a.eval) = 1) : ℝ) := by
    have hq : ∑ jp ∈ S, π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2) ≤
        π.probOf (fun p => minLeafSize (p.applyFn a.eval) = 1) := by
      unfold FinDist.probOf
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro p _
      by_cases h1 : minLeafSize (p.applyFn a.eval) = 1
      · simp only [h1, ↓reduceIte]
        have huniq : ∀ jp₁ jp₂ : Fin m × Bool,
            isLiteralFn (p.applyFn a.eval) jp₁.1 jp₁.2 →
            isLiteralFn (p.applyFn a.eval) jp₂.1 jp₂.2 → jp₁ = jp₂ := by
          intro ⟨j₁, p₁⟩ ⟨j₂, p₂⟩ hj₁ hj₂
          have hfalse := (hj₁ (fun _ => false)).symm.trans (hj₂ (fun _ => false))
          have hp_eq : p₁ = p₂ := by cases p₁ <;> cases p₂ <;> simp_all
          subst hp_eq
          by_cases hj_eq : j₁ = j₂
          · subst hj_eq; rfl
          · exfalso
            let y : Assignment m := fun k => if k = j₁ then true else false
            have hdiff := (hj₁ y).symm.trans (hj₂ y)
            cases p₁ <;> (simp [y] at hdiff; exact hj_eq hdiff.symm)
        by_cases hex : ∃ jp : Fin m × Bool, isLiteralFn (p.applyFn a.eval) jp.1 jp.2
        · obtain ⟨jp₀, hjp₀⟩ := hex
          rw [Finset.sum_eq_single jp₀]
          · simp [hjp₀]
          · intro jp _ hne
            have : ¬ isLiteralFn (p.applyFn a.eval) jp.1 jp.2 :=
              fun h => hne (huniq jp jp₀ h hjp₀)
            simp [this]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have hex' : ∀ jp : Fin m × Bool, ¬ isLiteralFn (p.applyFn a.eval) jp.1 jp.2 :=
            fun jp h => hex ⟨jp, h⟩
          have : ∑ jp ∈ S, (if isLiteralFn (p.applyFn a.eval) jp.1 jp.2 then π.prob p else 0) = 0 :=
            Finset.sum_eq_zero (fun jp _ => by simp only [hex' jp, ↓reduceIte])
          rw [this]
          exact π.nonneg p
      · simp only [h1, ↓reduceIte]
        have : ∀ jp : Fin m × Bool, ¬ isLiteralFn (p.applyFn a.eval) jp.1 jp.2 := by
          intro ⟨j, pos⟩ hj
          exact h1 ((minLeafSize_eq_one_iff _).mpr ⟨j, pos, hj⟩)
        exact le_of_eq (Finset.sum_eq_zero
          (fun jp _ => by simp only [this jp, ↓reduceIte]))
    exact_mod_cast hq
  have hlem38_a := fmt21_lemma3_8 π hfix a.eval
  have hq01_nn : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by exact_mod_cast mul_nonneg hfix.1 hfix.2.1
  have hLa_le : Real.sqrt (minLeafSize a.eval : ℝ) ≤ Real.sqrt (a.leafSize : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast minLeafSize_le_leafSize (φ := a) (fun _ => rfl))
  have hLb_le : Real.sqrt (minLeafSize b.eval : ℝ) ≤ Real.sqrt (b.leafSize : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast minLeafSize_le_leafSize (φ := b) (fun _ => rfl))
  have ham_gm : Real.sqrt (a.leafSize : ℝ) * Real.sqrt (b.leafSize : ℝ) ≤
      (1 / 2 : ℝ) * ((a.leafSize : ℝ) + (b.leafSize : ℝ)) := by
    nlinarith [sq_nonneg (Real.sqrt (a.leafSize : ℝ) - Real.sqrt (b.leafSize : ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg a.leafSize), Real.sq_sqrt (Nat.cast_nonneg b.leafSize)]
  calc (π.probOf (gateShrinkEvent isOr a b) : ℝ)
      ≤ ∑ jp ∈ S, (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2 ∧
          minLeafSize ((p.substVar jp.1 (if isOr then !jp.2 else jp.2)).applyFn b.eval) = 1) : ℝ) :=
          hsum_le
    _ ≤ ∑ jp ∈ S, Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize b.eval : ℝ) *
          (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2) : ℝ) :=
          Finset.sum_le_sum hterm
    _ = Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize b.eval : ℝ) *
          ∑ jp ∈ S, (π.probOf (fun p => isLiteralFn (p.applyFn a.eval) jp.1 jp.2) : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize b.eval : ℝ) *
          (Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize a.eval : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (le_trans hsum_lit hlem38_a) (by positivity)
    _ = ((q0 * q1 : ℚ) : ℝ) * (Real.sqrt (minLeafSize a.eval : ℝ) *
          Real.sqrt (minLeafSize b.eval : ℝ)) := by
          calc Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize b.eval : ℝ) *
                (Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (minLeafSize a.eval : ℝ))
              = (Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt ((q0 * q1 : ℚ) : ℝ)) *
                  (Real.sqrt (minLeafSize a.eval : ℝ) * Real.sqrt (minLeafSize b.eval : ℝ)) := by
                  ring
            _ = ((q0 * q1 : ℚ) : ℝ) * (Real.sqrt (minLeafSize a.eval : ℝ) *
                  Real.sqrt (minLeafSize b.eval : ℝ)) := by
                  rw [Real.mul_self_sqrt hq01_nn]
    _ ≤ ((q0 * q1 : ℚ) : ℝ) * (Real.sqrt (a.leafSize : ℝ) * Real.sqrt (b.leafSize : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hLa_le hLb_le (by positivity) (by positivity))
            hq01_nn
    _ ≤ ((q0 * q1 : ℚ) : ℝ) * ((1 / 2 : ℝ) * ((a.leafSize : ℝ) + (b.leafSize : ℝ))) :=
          mul_le_mul_of_nonneg_left ham_gm hq01_nn
    _ = (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((a.leafSize : ℝ) + (b.leafSize : ℝ)) := by ring

private def ancestorLeafSum {n : Nat} : DMFormula n → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .and a b => (a.leafSize + b.leafSize) + ancestorLeafSum a + ancestorLeafSum b
  | .or a b => (a.leafSize + b.leafSize) + ancestorLeafSum a + ancestorLeafSum b

private theorem ancestorLeafSum_le {n : Nat} :
    ∀ φ : DMFormula n, ancestorLeafSum φ ≤ φ.depth * φ.leafSize
  | .const _ => by simp [ancestorLeafSum]
  | .lit _ _ => by simp [ancestorLeafSum]
  | .and a b => by
      have ha := ancestorLeafSum_le a
      have hb := ancestorLeafSum_le b
      dsimp only [ancestorLeafSum, DMFormula.depth, DMFormula.leafSize]
      have h1 : a.depth * a.leafSize ≤ max a.depth b.depth * a.leafSize :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : b.depth * b.leafSize ≤ max a.depth b.depth * b.leafSize :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
  | .or a b => by
      have ha := ancestorLeafSum_le a
      have hb := ancestorLeafSum_le b
      dsimp only [ancestorLeafSum, DMFormula.depth, DMFormula.leafSize]
      have h1 : a.depth * a.leafSize ≤ max a.depth b.depth * a.leafSize :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : b.depth * b.leafSize ≤ max a.depth b.depth * b.leafSize :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega

private theorem expect_gateShrinkSum_gate_step {n m : Nat} (π : FinDist (Projection n m))
    {q0 q1 : ℚ} (hfix : IsFixingProj π q0 q1) (isOr : Bool) (d₀ : Nat) (a b : DMFormula n)
    (iha : (π.expect (fun p => (gateShrinkSum p (d₀ + 1) a : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * (((d₀ + 1 : Nat) : ℝ) + (a.depth : ℝ) + 2) *
        (ancestorLeafSum a : ℝ))
    (ihb : (π.expect (fun p => (gateShrinkSum p (d₀ + 1) b : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * (((d₀ + 1 : Nat) : ℝ) + (b.depth : ℝ) + 2) *
        (ancestorLeafSum b : ℝ)) :
    let φ := if isOr then DMFormula.or a b else DMFormula.and a b
    (π.expect (fun p => (gateShrinkSum p d₀ φ : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((d₀ : ℝ) + (φ.depth : ℝ) + 2) *
        (ancestorLeafSum φ : ℝ) := by
  dsimp only
  let φ := if isOr then DMFormula.or a b else DMFormula.and a b
  have hgs_eq : ∀ p : Projection n m, (gateShrinkSum p d₀ φ : ℚ) =
      (if gateShrinkEvent isOr a b p then (d₀ : ℚ) + 2 else 0) +
        (gateShrinkSum p (d₀ + 1) a : ℚ) + (gateShrinkSum p (d₀ + 1) b : ℚ) := by
    intro p
    cases isOr
    · change (gateShrinkSum p d₀ (.and a b) : ℚ) = _
      dsimp only [gateShrinkSum]
      by_cases hEv : gateShrinkEvent false a b p
      · simp only [hEv, ↓reduceIte]; push_cast; ring
      · simp only [hEv, ↓reduceIte]; push_cast; ring
    · change (gateShrinkSum p d₀ (.or a b) : ℚ) = _
      dsimp only [gateShrinkSum]
      by_cases hEv : gateShrinkEvent true a b p
      · simp only [hEv, ↓reduceIte]; push_cast; ring
      · simp only [hEv, ↓reduceIte]; push_cast; ring
  have hexp : (π.expect (fun p => (gateShrinkSum p d₀ φ : ℚ)) : ℝ) =
      ((d₀ : ℝ) + 2) * (π.probOf (gateShrinkEvent isOr a b) : ℝ) +
      (π.expect (fun p => (gateShrinkSum p (d₀ + 1) a : ℚ)) : ℝ) +
      (π.expect (fun p => (gateShrinkSum p (d₀ + 1) b : ℚ)) : ℝ) := by
    unfold FinDist.expect FinDist.probOf
    have hq : ∑ p : Projection n m, π.prob p * (gateShrinkSum p d₀ φ : ℚ) =
        ((d₀ : ℚ) + 2) * (∑ p : Projection n m, if gateShrinkEvent isOr a b p then π.prob p else 0) +
        ∑ p : Projection n m, π.prob p * (gateShrinkSum p (d₀ + 1) a : ℚ) +
        ∑ p : Projection n m, π.prob p * (gateShrinkSum p (d₀ + 1) b : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [hgs_eq p]
      split_ifs <;> ring
    exact_mod_cast hq
  have hcor := fmt21_cor3_14 π hfix isOr a b
  have hq01 : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by exact_mod_cast mul_nonneg hfix.1 hfix.2.1
  let D : ℝ := (d₀ : ℝ) + (φ.depth : ℝ) + 2
  have hD_nn : 0 ≤ D := by positivity
  have hdep_root : (d₀ : ℝ) + 2 ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) φ.depth]
  have hdep_a : ((d₀ + 1 : Nat) : ℝ) + (a.depth : ℝ) + 2 ≤ D := by
    have : a.depth + 1 ≤ φ.depth := by cases isOr <;> simp [φ, DMFormula.depth]
    have : (a.depth : ℝ) + 1 ≤ (φ.depth : ℝ) := by exact_mod_cast this
    dsimp only [D]; push_cast; linarith
  have hdep_b : ((d₀ + 1 : Nat) : ℝ) + (b.depth : ℝ) + 2 ≤ D := by
    have : b.depth + 1 ≤ φ.depth := by cases isOr <;> simp [φ, DMFormula.depth]
    have : (b.depth : ℝ) + 1 ≤ (φ.depth : ℝ) := by exact_mod_cast this
    dsimp only [D]; push_cast; linarith
  have hc_nn : 0 ≤ (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) := by positivity
  have ht1 : ((d₀ : ℝ) + 2) * (π.probOf (gateShrinkEvent isOr a b) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * ((a.leafSize : ℝ) + (b.leafSize : ℝ)) := by
    calc ((d₀ : ℝ) + 2) * (π.probOf (gateShrinkEvent isOr a b) : ℝ)
        ≤ ((d₀ : ℝ) + 2) * ((1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) *
            ((a.leafSize : ℝ) + (b.leafSize : ℝ))) :=
          mul_le_mul_of_nonneg_left hcor (by positivity)
      _ = ((1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ)) * ((d₀ : ℝ) + 2) *
            ((a.leafSize : ℝ) + (b.leafSize : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ)) * D * ((a.leafSize : ℝ) + (b.leafSize : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdep_root hc_nn) (by positivity)
  have ht2 : (π.expect (fun p => (gateShrinkSum p (d₀ + 1) a : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * (ancestorLeafSum a : ℝ) :=
    le_trans iha (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdep_a hc_nn)
      (Nat.cast_nonneg _))
  have ht3 : (π.expect (fun p => (gateShrinkSum p (d₀ + 1) b : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * (ancestorLeafSum b : ℝ) :=
    le_trans ihb (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdep_b hc_nn)
      (Nat.cast_nonneg _))
  have hans_sum : (ancestorLeafSum φ : ℝ) =
      ((a.leafSize : ℝ) + (b.leafSize : ℝ)) + (ancestorLeafSum a : ℝ) + (ancestorLeafSum b : ℝ) := by
    cases isOr <;> simp [φ, ancestorLeafSum]
  calc (π.expect (fun p => (gateShrinkSum p d₀ φ : ℚ)) : ℝ)
      = ((d₀ : ℝ) + 2) * (π.probOf (gateShrinkEvent isOr a b) : ℝ) +
          (π.expect (fun p => (gateShrinkSum p (d₀ + 1) a : ℚ)) : ℝ) +
          (π.expect (fun p => (gateShrinkSum p (d₀ + 1) b : ℚ)) : ℝ) := hexp
    _ ≤ (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * ((a.leafSize : ℝ) + (b.leafSize : ℝ)) +
          (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * (ancestorLeafSum a : ℝ) +
          (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * (ancestorLeafSum b : ℝ) := by linarith
    _ = (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * D * (ancestorLeafSum φ : ℝ) := by
          rw [hans_sum]; ring

private theorem expect_gateShrinkSum_le {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) :
    ∀ (d₀ : Nat) (φ : DMFormula n),
      (π.expect (fun p => (gateShrinkSum p d₀ φ : ℚ)) : ℝ) ≤
        (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((d₀ : ℝ) + (φ.depth : ℝ) + 2) *
          (ancestorLeafSum φ : ℝ) := by
  intro d₀ φ
  induction φ generalizing d₀ with
  | const _ => simp [FinDist.expect, gateShrinkSum, ancestorLeafSum]
  | «lit» _ _ => simp [FinDist.expect, gateShrinkSum, ancestorLeafSum]
  | and a b iha ihb =>
      exact expect_gateShrinkSum_gate_step π hfix false d₀ a b (iha (d₀ + 1)) (ihb (d₀ + 1))
  | or a b iha ihb =>
      exact expect_gateShrinkSum_gate_step π hfix true d₀ a b (iha (d₀ + 1)) (ihb (d₀ + 1))

/-- **Theorem 3.6 (`TR20-180`):**
For any De Morgan formula `φ` and `(q₀, q₁)`-fixing projection `π`,
`𝔼[L(φ|_π)] ≤ (1 / 2) * q₀ * q₁ * (φ.depth + 2) * φ.depth * φ.leafSize + √(q₀ * q₁) * √(φ.leafSize)`. -/
theorem fmt21_thm3_6_fixing_shrinkage {n m : Nat} (π : FinDist (Projection n m)) {q0 q1 : ℚ}
    (hfix : IsFixingProj π q0 q1) (φ : DMFormula n) :
    (π.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((φ.depth : ℝ) + 2) * (φ.depth : ℝ) *
        (φ.leafSize : ℝ) +
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (φ.leafSize : ℝ) := by
  have hpoint : π.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) ≤
      π.expect (fun p => (gateShrinkSum p 0 φ : ℚ)) +
        π.probOf (fun p => minLeafSize (p.applyFn φ.eval) = 1) := by
    unfold FinDist.expect FinDist.probOf
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have h13 : (minLeafSize (p.applyFn φ.eval) : ℚ) ≤
        (gateShrinkSum p 0 φ : ℚ) + (if minLeafSize (p.applyFn φ.eval) = 1 then 1 else 0) := by
      exact_mod_cast fmt21_lemma3_13 p φ
    have hnn := π.nonneg p
    have h13' := mul_le_mul_of_nonneg_left h13 hnn
    by_cases h1 : minLeafSize (p.applyFn φ.eval) = 1 <;>
      simp only [h1, ↓reduceIte] at h13' ⊢ <;> linarith
  have hreal : (π.expect (fun p => (minLeafSize (p.applyFn φ.eval) : ℚ)) : ℝ) ≤
      (π.expect (fun p => (gateShrinkSum p 0 φ : ℚ)) : ℝ) +
        (π.probOf (fun p => minLeafSize (p.applyFn φ.eval) = 1) : ℝ) := by
    exact_mod_cast hpoint
  have hexp := expect_gateShrinkSum_le π hfix 0 φ
  simp only [CharP.cast_eq_zero, zero_add] at hexp
  have hans : (ancestorLeafSum φ : ℝ) ≤ (φ.depth : ℝ) * (φ.leafSize : ℝ) := by
    exact_mod_cast ancestorLeafSum_le φ
  have hq01 : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by exact_mod_cast mul_nonneg hfix.1 hfix.2.1
  have hsum_part : (π.expect (fun p => (gateShrinkSum p 0 φ : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((φ.depth : ℝ) + 2) * (φ.depth : ℝ) *
        (φ.leafSize : ℝ) := by
    calc (π.expect (fun p => (gateShrinkSum p 0 φ : ℚ)) : ℝ)
        ≤ (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((φ.depth : ℝ) + 2) * (ancestorLeafSum φ : ℝ) := hexp
      _ ≤ (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((φ.depth : ℝ) + 2) *
            ((φ.depth : ℝ) * (φ.leafSize : ℝ)) :=
          mul_le_mul_of_nonneg_left hans (by positivity)
      _ = _ := by ring
  have hlem38 := fmt21_lemma3_8 π hfix φ.eval
  have hleaf_le : Real.sqrt (minLeafSize φ.eval : ℝ) ≤ Real.sqrt (φ.leafSize : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast minLeafSize_le_leafSize (φ := φ) (fun _ => rfl))
  have hprob_part : (π.probOf (fun p => minLeafSize (p.applyFn φ.eval) = 1) : ℝ) ≤
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (φ.leafSize : ℝ) :=
    le_trans hlem38 (mul_le_mul_of_nonneg_left hleaf_le (Real.sqrt_nonneg _))
  linarith

private theorem nat_succ_le_two_pow : ∀ k : Nat, k + 1 ≤ 2 ^ k
  | 0 => le_rfl
  | k + 1 => by
      have ih := nat_succ_le_two_pow k
      rw [pow_succ, Nat.mul_two]
      omega

/-- **Corollary 3.7 (`TR20-180`):**
Depth-free shrinkage under `(q₀, q₁)`-fixing projections via `[BB94]` balancing.
For any function `f` of minimal leaf size `s = minLeafSize f ≥ 2`, with
`k := Nat.sqrt (Nat.log2 s)`,
`𝔼[L(f|_π)] ≤ 45 * q² * s^{1 + 9 / k} + q * s^{1/2 + 1 / (2k)}`. -/
theorem fmt21_cor3_7_fixing_shrinkage_general {n m : Nat} (π : FinDist (Projection n m))
    {q0 q1 : ℚ} (hfix : IsFixingProj π q0 q1) (f : Assignment n → Bool)
    (hs2 : 2 ≤ minLeafSize f) :
    let s := minLeafSize f
    let k := Nat.sqrt (Nat.log2 s)
    (π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) : ℝ) ≤
      45 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (k : ℝ)) +
        Real.sqrt ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
  intro s k
  have hlog_pos : 1 ≤ Nat.log2 s := by
    by_contra h0
    have hz : Nat.log2 s = 0 := by omega
    have hlt : s < 2 ^ 1 := (Nat.log2_lt (by omega)).mp (by omega)
    omega
  have hk_pos : 1 ≤ k := Nat.sqrt_pos.mpr hlog_pos
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  obtain ⟨φ, hev, hsz_min, _⟩ := exists_minimal_dmFormula f
  obtain ⟨ψ, hevψ, hdepψ, hszψ, _⟩ := fmt21_bb94_balancing k hk_pos φ
  have hthm := fmt21_thm3_6_fixing_shrinkage π hfix ψ
  have heq_f : ∀ p : Projection n m, minLeafSize (p.applyFn ψ.eval) = minLeafSize (p.applyFn f) := by
    intro p
    exact minLeafSize_congr (fun y => by simp [Projection.applyFn, hevψ, hev])
  have hthm_f : (π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) : ℝ) ≤
      (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((ψ.depth : ℝ) + 2) * (ψ.depth : ℝ) *
        (ψ.leafSize : ℝ) +
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (ψ.leafSize : ℝ) := by
    have heq_exp : π.expect (fun p => (minLeafSize (p.applyFn f) : ℚ)) =
        π.expect (fun p => (minLeafSize (p.applyFn ψ.eval) : ℚ)) := by
      unfold FinDist.expect
      apply Finset.sum_congr rfl
      intro p _
      dsimp only
      rw [heq_f p]
    rwa [heq_exp]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have h2pow_le_s : 2 ^ (Nat.log2 s) ≤ s := Nat.log2_self_le (by omega)
  have hk_sq : k * k ≤ Nat.log2 s := Nat.sqrt_le (Nat.log2 s)
  have hlog_lt_sq : Nat.log2 s + 1 ≤ (k + 1) ^ 2 := by
    have hlt : Nat.log2 s < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (Nat.log2 s)
    rw [Nat.pow_two]
    exact hlt
  have h4k_pow : (4 ^ k) ^ k ≤ s ^ 2 := by
    calc (4 ^ k) ^ k = ((2 ^ 2) ^ k) ^ k := by rw [show (4 : Nat) = 2 ^ 2 by rfl]
      _ = (2 ^ (2 * k)) ^ k := by rw [← pow_mul 2 2 k]
      _ = 2 ^ ((2 * k) * k) := by rw [← pow_mul]
      _ = 2 ^ (2 * (k * k)) := by rw [mul_assoc]
      _ ≤ 2 ^ (2 * Nat.log2 s) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hk_sq)
      _ = (2 ^ (Nat.log2 s)) ^ 2 := by rw [Nat.mul_comm 2 _, pow_mul]
      _ ≤ s ^ 2 := Nat.pow_le_pow_left h2pow_le_s 2
  have hlog_pow : (Nat.log2 s + 1) ^ k ≤ s ^ 2 := by
    have hsucc := nat_succ_le_two_pow k
    have hle4k : Nat.log2 s + 1 ≤ 4 ^ k := by
      calc Nat.log2 s + 1 ≤ (k + 1) ^ 2 := hlog_lt_sq
        _ ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hsucc 2
        _ = 4 ^ k := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul, show (2 : Nat) ^ 2 = 4 by rfl]
    exact le_trans (Nat.pow_le_pow_left hle4k k) h4k_pow
  have h4k_real : ((4 ^ k : Nat) : ℝ) ≤ (s : ℝ) ^ (2 / (k : ℝ)) := by
    have h1 : (((4 ^ k : Nat) : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ (((s : ℝ) ^ 2) ^ (1 / (k : ℝ))) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h4k_pow) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at h1
    have hk1 : ((k : ℝ) * (1 / (k : ℝ))) = 1 := by field_simp
    have hk2 : ((2 : Nat) : ℝ) * (1 / (k : ℝ)) = 2 / (k : ℝ) := by push_cast; ring
    rw [hk1, Real.rpow_one, hk2] at h1
    exact h1
  have hlog_real : ((Nat.log2 s + 1 : Nat) : ℝ) ≤ (s : ℝ) ^ (2 / (k : ℝ)) := by
    have h1 : (((Nat.log2 s + 1 : Nat) : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤
        (((s : ℝ) ^ 2) ^ (1 / (k : ℝ))) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlog_pow) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at h1
    have hk1 : ((k : ℝ) * (1 / (k : ℝ))) = 1 := by field_simp
    have hk2 : ((2 : Nat) : ℝ) * (1 / (k : ℝ)) = 2 / (k : ℝ) := by push_cast; ring
    rw [hk1, Real.rpow_one, hk2] at h1
    exact h1
  have hdep_bound : (ψ.depth : ℝ) ≤ 3 * (s : ℝ) ^ (4 / (k : ℝ)) := by
    have hsz_s : φ.leafSize = s := hsz_min
    have hdep_nat : ψ.depth ≤ 3 * 4 ^ k * (Nat.log2 s + 1) := by
      rwa [hsz_s] at hdepψ
    have hdep_cast : (ψ.depth : ℝ) ≤ 3 * ((4 ^ k : Nat) : ℝ) * ((Nat.log2 s + 1 : Nat) : ℝ) := by
      exact_mod_cast hdep_nat
    have hexp4 : (2 : ℝ) / (k : ℝ) + (2 : ℝ) / (k : ℝ) = 4 / (k : ℝ) := by ring
    calc (ψ.depth : ℝ)
        ≤ 3 * (s : ℝ) ^ (2 / (k : ℝ)) * (s : ℝ) ^ (2 / (k : ℝ)) := by
            have := mul_le_mul h4k_real hlog_real (by positivity) (by positivity)
            nlinarith
      _ = 3 * ((s : ℝ) ^ (2 / (k : ℝ)) * (s : ℝ) ^ (2 / (k : ℝ))) := by ring
      _ = 3 * (s : ℝ) ^ (4 / (k : ℝ)) := by
            rw [← Real.rpow_add hs_pos, hexp4]
  have hdep_p2 : (ψ.depth : ℝ) + 2 ≤ 5 * (s : ℝ) ^ (4 / (k : ℝ)) := by
    have hs4 : (1 : ℝ) ≤ (s : ℝ) ^ (4 / (k : ℝ)) := Real.one_le_rpow hs_ge1 (by positivity)
    linarith
  have hsz_bound : (ψ.leafSize : ℝ) ≤ (s : ℝ) ^ (1 + 1 / (k : ℝ)) := by
    have hsz_s : φ.leafSize = s := hsz_min
    have hszψ' : ψ.leafSize ^ k ≤ s ^ (k + 1) := by rwa [hsz_s] at hszψ
    have h1 : (((ψ.leafSize : ℝ) ^ k) ^ (1 / (k : ℝ))) ≤ (((s : ℝ) ^ (k + 1)) ^ (1 / (k : ℝ))) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hszψ') (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at h1
    have hk1 : ((k : ℝ) * (1 / (k : ℝ))) = 1 := by field_simp
    have hk2 : (((k + 1 : Nat) : ℝ) * (1 / (k : ℝ))) = 1 + 1 / (k : ℝ) := by
      push_cast; field_simp
    rw [hk1, Real.rpow_one, hk2] at h1
    exact h1
  have hsqrt_bound : Real.sqrt (ψ.leafSize : ℝ) ≤ (s : ℝ) ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (ψ.leafSize : ℝ) ^ (1 / 2 : ℝ) ≤ ((s : ℝ) ^ (1 + 1 / (k : ℝ))) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hsz_bound (by norm_num)
    rw [← Real.rpow_mul (le_of_lt hs_pos)] at h1
    have hexp : (1 + 1 / (k : ℝ)) * (1 / 2 : ℝ) = 1 / 2 + 1 / (2 * (k : ℝ)) := by ring
    rwa [hexp] at h1
  have hq01 : (0 : ℝ) ≤ ((q0 * q1 : ℚ) : ℝ) := by exact_mod_cast mul_nonneg hfix.1 hfix.2.1
  have hterm1 : (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((ψ.depth : ℝ) + 2) * (ψ.depth : ℝ) *
      (ψ.leafSize : ℝ) ≤ 45 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (k : ℝ)) := by
    have hmul3 : ((ψ.depth : ℝ) + 2) * (ψ.depth : ℝ) * (ψ.leafSize : ℝ) ≤
        90 * (s : ℝ) ^ (1 + 9 / (k : ℝ)) := by
      have hexp9 : (4 : ℝ) / (k : ℝ) + (4 : ℝ) / (k : ℝ) + (1 + 1 / (k : ℝ)) = 1 + 9 / (k : ℝ) := by
        ring
      calc ((ψ.depth : ℝ) + 2) * (ψ.depth : ℝ) * (ψ.leafSize : ℝ)
          ≤ (5 * (s : ℝ) ^ (4 / (k : ℝ))) * (3 * (s : ℝ) ^ (4 / (k : ℝ))) *
              (s : ℝ) ^ (1 + 1 / (k : ℝ)) := by
              apply mul_le_mul (mul_le_mul hdep_p2 hdep_bound (by positivity) (by positivity))
                hsz_bound (by positivity) (by positivity)
        _ = 15 * (((s : ℝ) ^ (4 / (k : ℝ)) * (s : ℝ) ^ (4 / (k : ℝ))) *
              (s : ℝ) ^ (1 + 1 / (k : ℝ))) := by ring
        _ = 15 * (s : ℝ) ^ (1 + 9 / (k : ℝ)) := by
              rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos, hexp9]
        _ ≤ 90 * (s : ℝ) ^ (1 + 9 / (k : ℝ)) := by
              have : 0 ≤ (s : ℝ) ^ (1 + 9 / (k : ℝ)) := by positivity
              linarith
    have hmul_q := mul_le_mul_of_nonneg_left hmul3 (show 0 ≤ (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) by
      positivity)
    calc (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * ((ψ.depth : ℝ) + 2) * (ψ.depth : ℝ) *
          (ψ.leafSize : ℝ)
        = (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) *
            (((ψ.depth : ℝ) + 2) * (ψ.depth : ℝ) * (ψ.leafSize : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((q0 * q1 : ℚ) : ℝ) * (90 * (s : ℝ) ^ (1 + 9 / (k : ℝ))) := hmul_q
      _ = 45 * ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 + 9 / (k : ℝ)) := by ring
  have hterm2 : Real.sqrt ((q0 * q1 : ℚ) : ℝ) * Real.sqrt (ψ.leafSize : ℝ) ≤
      Real.sqrt ((q0 * q1 : ℚ) : ℝ) * (s : ℝ) ^ (1 / 2 + 1 / (2 * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hsqrt_bound (Real.sqrt_nonneg _)
  linarith

end FixingShrinkage

end PNP.FMT21FormulaBalanceAndFixingCore
