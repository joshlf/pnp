/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MM69BlumMeasureAndHonestyCore

/-!
# McCreight–Meyer Naming / Honesty Theorem and Measured-Set Characterization

This module formalizes **Flagship Theorem 1** of Edward M. McCreight and Albert R. Meyer,
*"Classes of computable functions defined by bounds on computation"*,
*Proceedings of the 1st Annual ACM Symposium on Theory of Computing (STOC '69)*,
pp. 79–88 (1969), `doi:10.1145/800169.805423` (and Meyer & McCreight 1971, *J. ACM*):

## Main Results

1. **Universal Search Honesty (`universal_search_honesty`):**
   - Any family of total functions defined by unbounded minimization `y ↦ min { y | Good e x y }`
     over a uniformly computable predicate `Good` is uniformly `g`-honest for a single fixed
     computable function `g : ℕ × ℕ → ℕ` independent of the index `e`.
2. **Flagship Theorem 1 — McCreight–Meyer Naming / Honesty Theorem
   (`mccreight_meyer_honesty_theorem`):**
   - For every abstract Blum complexity measure `Φ`, there exists a single fixed computable
     function `g : ℕ × ℕ → ℕ` (independent of `t`) such that for every total computable bound
     `t : ℕ → ℕ`, there exists a `g`-honest total computable bound `h : ℕ → ℕ` defining the exact
     same complexity class: `ComplexityClass Φ h = ComplexityClass Φ t`.
   - Proved via the Uniform Recursion Theorem and a self-clocked finite-injury violation watermark
     (`lastViol`).
3. **Exact Blum Measured-Set Characterization & Non-Pathological Naming:**
   - Defines Blum measured sets (`IsMeasuredSet`) and proves `isMeasuredSet_honestSet`,
     `measuredSet_subset_honestSet`, and `measured_set_honest_characterization`.
   - Proves `non_pathological_naming`, showing that every complexity class `ComplexityClass Φ t`
     (including classes named by arbitrarily pathological or Borodin-gap recursive bounds) is
     identically named by a member of a single fixed Blum measured set.
4. **Concrete Step-Count Honesty Witnesses (`stepCountMeasure`):**
   - Proves explicit `Code.evaln` fuel bounds for `Code.const`, `Code.id`, addition, doubling,
     multiplication, linear, polynomial (`x ^ k + c`), and exponential (`2 ^ x`) programs,
     establishing direct `stepCountMeasure` honesty for constant, linear, polynomial, and
     exponential clock bounds without renaming.
-/

namespace PNP.MM69HonestyTheoremCore

open Nat.Partrec (Code)
open PNP.MM69BlumMeasureAndHonestyCore

/-! ## Section 1: Flat-Pairing Computability Helpers & Universal Search Honesty -/

/-- Primitive-recursive boolean less-than-or-equal test on `ℕ`. -/
def natLeBool (a b : ℕ) : Bool :=
  decide (a ≤ b)

/-- Primitive-recursive boolean strict less-than test on `ℕ`. -/
def natLtBool (a b : ℕ) : Bool :=
  decide (a < b)

/-- `natLeBool` is primitive recursive. -/
theorem natLeBool_primrec₂ : Primrec₂ natLeBool := by
  have h : Primrec (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    (Primrec.nat_casesOn Primrec.nat_sub (Primrec.const true) (Primrec.const false).to₂).of_eq
      fun p => by
        rcases hsub : p.1 - p.2 with _ | n
        · simp [hsub, Nat.sub_eq_zero_iff_le.mp hsub]
        · have hlt : p.2 < p.1 := Nat.lt_of_sub_eq_succ hsub
          simp [hsub, Nat.not_le.mpr hlt]
  exact h

/-- `natLtBool` is primitive recursive. -/
theorem natLtBool_primrec₂ : Primrec₂ natLtBool :=
  (natLeBool_primrec₂.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).of_eq fun ⟨a, b⟩ => by
    simp [natLeBool, natLtBool, Nat.succ_le_iff]

/-- Specification of `natLeBool`. -/
@[simp] theorem natLeBool_eq_true (a b : ℕ) : natLeBool a b = true ↔ a ≤ b :=
  decide_eq_true_iff

/-- Specification of `natLtBool`. -/
@[simp] theorem natLtBool_eq_true (a b : ℕ) : natLtBool a b = true ↔ a < b :=
  decide_eq_true_iff

/-- Primitive-recursive projection of the first component of `Nat.unpair`. -/
theorem unpair1_primrec : Primrec (fun n : ℕ => n.unpair.1) :=
  Primrec.fst.comp Primrec.unpair

/-- Primitive-recursive projection of the second component of `Nat.unpair`. -/
theorem unpair2_primrec : Primrec (fun n : ℕ => n.unpair.2) :=
  Primrec.snd.comp Primrec.unpair

/-- Flat-pair computability of `Φ.stepLeCheck` on `ℕ × ℕ` (avoiding nested `Prod` codings). -/
theorem stepLeCheck_flat_computable (Φ : BlumMeasure) :
    Computable (fun p : ℕ × ℕ => Φ.stepLeCheck p.1.unpair.1 p.1.unpair.2 p.2) := by
  have harg : Computable (fun p : ℕ × ℕ => ((p.1.unpair.1, p.1.unpair.2), p.2)) :=
    ((unpair1_primrec.to_comp.comp Computable.fst).pair
      (unpair2_primrec.to_comp.comp Computable.fst)).pair Computable.snd
  exact (Computable.comp (f := fun q : (ℕ × ℕ) × ℕ => Φ.stepLeCheck q.1.1 q.1.2 q.2)
    Φ.stepLeCheck_computable harg).of_eq fun ⟨_, _⟩ => rfl

/-- Flat-pair computability of `Φ.evalIfStepLe` on `ℕ × ℕ`. -/
theorem evalIfStepLe_flat_computable (Φ : BlumMeasure) :
    Computable (fun p : ℕ × ℕ => Φ.evalIfStepLe p.1.unpair.1 p.1.unpair.2 p.2) := by
  have harg : Computable (fun p : ℕ × ℕ => ((p.1.unpair.1, p.1.unpair.2), p.2)) :=
    ((unpair1_primrec.to_comp.comp Computable.fst).pair
      (unpair2_primrec.to_comp.comp Computable.fst)).pair Computable.snd
  exact Φ.evalIfStepLe_computable.comp harg

/-- Flat-pair composition helper for `Φ.stepLeCheck`. -/
theorem stepLeCheck_comp {α : Type*} [Primcodable α] (Φ : BlumMeasure)
    {fe fx fb : α → ℕ} (hfe : Computable fe) (hfx : Computable fx) (hfb : Computable fb) :
    Computable (fun a => Φ.stepLeCheck (fe a) (fx a) (fb a)) := by
  have hpair : Computable (fun a => (Nat.pair (fe a) (fx a), fb a)) :=
    (Computable₂.comp Primrec₂.natPair.to_comp hfe hfx).pair hfb
  exact ((stepLeCheck_flat_computable Φ).comp hpair).of_eq fun a => by simp

/-- Flat-pair composition helper for `Φ.evalIfStepLe`. -/
theorem evalIfStepLe_comp {α : Type*} [Primcodable α] (Φ : BlumMeasure)
    {fe fx fb : α → ℕ} (hfe : Computable fe) (hfx : Computable fx) (hfb : Computable fb) :
    Computable (fun a => Φ.evalIfStepLe (fe a) (fx a) (fb a)) := by
  have hpair : Computable (fun a => (Nat.pair (fe a) (fx a), fb a)) :=
    (Computable₂.comp Primrec₂.natPair.to_comp hfe hfx).pair hfb
  exact ((evalIfStepLe_flat_computable Φ).comp hpair).of_eq fun a => by simp

/-- Checks whether `y` is the least natural number satisfying `Good e x y = true`. -/
def isMinGood (Good : ℕ → ℕ → ℕ → Bool) (e x y : ℕ) : Bool :=
  Good e x y && boundedAll (fun ex : ℕ => fun y' => !Good ex.unpair.1 ex.unpair.2 y')
    (Nat.pair e x) y

/-- `isMinGood Good e x y = true` iff `y` is the output of `Nat.rfind` on `Good e x`. -/
theorem isMinGood_iff_mem_rfind (Good : ℕ → ℕ → ℕ → Bool) (e x y : ℕ) :
    isMinGood Good e x y = true ↔ y ∈ Nat.rfind (fun y' => Part.some (Good e x y')) := by
  have hrf : y ∈ Nat.rfind (fun y' : ℕ => (Part.some (Good e x y') : Part Bool)) ↔
      true ∈ Part.some (Good e x y) ∧
      ∀ {m}, m < y → false ∈ Part.some (Good e x m) :=
    Nat.mem_rfind
  rw [show (y ∈ Nat.rfind fun y' => Part.some (Good e x y')) ↔ _ from hrf]
  unfold isMinGood
  rw [Bool.and_eq_true, boundedAll_eq_true]
  simp only [Nat.unpair_pair, Bool.not_eq_true', Part.mem_some_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun {m} hm => (h2 m hm).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun m hm => (h2 hm).symm⟩

/-- Flat-pair computability of `isMinGood` whenever `Good` is computable on `ℕ × ℕ`. -/
theorem isMinGood_flat_computable {Good : ℕ → ℕ → ℕ → Bool}
    (hGood : Computable (fun p : ℕ × ℕ => Good p.1.unpair.1 p.1.unpair.2 p.2)) :
    Computable (fun p : ℕ × ℕ => isMinGood Good p.1.unpair.1 p.1.unpair.2 p.2) := by
  have hneg : Computable₂ (fun ex : ℕ => fun y' => !Good ex.unpair.1 ex.unpair.2 y') :=
    ((Primrec.dom_bool (!·)).to_comp.comp hGood).of_eq fun ⟨_, _⟩ => rfl
  have hall : Computable (fun p : ℕ × ℕ =>
      boundedAll (fun ex : ℕ => fun y' => !Good ex.unpair.1 ex.unpair.2 y') p.1 p.2) :=
    Computable₂.comp (computable_boundedAll hneg) Computable.fst Computable.snd
  exact (Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp hGood hall).of_eq fun ⟨ex, y⟩ => by
    simp [isMinGood]

/-- Evaluates `Φ.step (codeFam e) x` whenever `isMinGood Good e x y = true`, and returns `0`
otherwise. -/
noncomputable def costIfMinGood (Φ : BlumMeasure) (Good : ℕ → ℕ → ℕ → Bool)
    (codeFam : ℕ → ℕ)
    (hspec : ∀ e x, phi (codeFam e) x = Nat.rfind (fun y => Part.some (Good e x y)))
    (e x y : ℕ) : ℕ :=
  if h : isMinGood Good e x y = true then
    have hdom : (Φ.step (codeFam e) x).Dom :=
      (Φ.dom_iff (codeFam e) x).mp
        (Part.dom_iff_mem.mpr ⟨y, by
          rw [hspec e x]
          exact (isMinGood_iff_mem_rfind Good e x y).mp h⟩)
    (Φ.step (codeFam e) x).get hdom
  else
    0

/-- When `isMinGood Good e x y = true`, `costIfMinGood` returns the exact Blum cost
of `codeFam e` on `x`. -/
theorem costIfMinGood_eq_of_minGood (Φ : BlumMeasure) (Good : ℕ → ℕ → ℕ → Bool)
    (codeFam : ℕ → ℕ)
    (hspec : ∀ e x, phi (codeFam e) x = Nat.rfind (fun y => Part.some (Good e x y)))
    {e x y t : ℕ} (hmin : isMinGood Good e x y = true) (ht : t ∈ Φ.step (codeFam e) x) :
    costIfMinGood Φ Good codeFam hspec e x y = t := by
  simp only [costIfMinGood, hmin, ↓reduceDIte]
  exact Part.get_eq_of_mem ht _

/-- Flat-pair computability of `costIfMinGood` on `ℕ × ℕ`. -/
theorem costIfMinGood_flat_computable (Φ : BlumMeasure) (Good : ℕ → ℕ → ℕ → Bool)
    (codeFam : ℕ → ℕ)
    (hGood : Computable (fun p : ℕ × ℕ => Good p.1.unpair.1 p.1.unpair.2 p.2))
    (hcode : Computable codeFam)
    (hspec : ∀ e x, phi (codeFam e) x = Nat.rfind (fun y => Part.some (Good e x y))) :
    Computable (fun p : ℕ × ℕ =>
      costIfMinGood Φ Good codeFam hspec p.1.unpair.1 p.1.unpair.2 p.2) := by
  have hchk := isMinGood_flat_computable hGood
  have hstep : Partrec (fun p : ℕ × ℕ => Φ.step (codeFam p.1.unpair.1) p.1.unpair.2) :=
    Φ.step_partrec₂.comp (hcode.comp (unpair1_primrec.to_comp.comp Computable.fst))
      (unpair2_primrec.to_comp.comp Computable.fst)
  have hpart : Partrec (fun p : ℕ × ℕ =>
      if isMinGood Good p.1.unpair.1 p.1.unpair.2 p.2 then
        Φ.step (codeFam p.1.unpair.1) p.1.unpair.2
      else Part.some 0) :=
    (Partrec.cond hchk hstep (Computable.const 0)).of_eq fun p => by
      cases isMinGood Good p.1.unpair.1 p.1.unpair.2 p.2 <;> simp
  refine hpart.of_eq_tot fun ⟨ex, y⟩ => ?_
  by_cases hc : isMinGood Good ex.unpair.1 ex.unpair.2 y = true
  · simp only [hc, ↓reduceIte, costIfMinGood, ↓reduceDIte]
    exact Part.get_mem _
  · have hbf : isMinGood Good ex.unpair.1 ex.unpair.2 y = false := Bool.eq_false_iff.mpr hc
    simp [hbf, costIfMinGood]

attribute [irreducible] costIfMinGood

/-- Universal computable honesty overhead function `g(x, y)` for any `rfind`-defined family. -/
noncomputable def universalHonestyBound (Φ : BlumMeasure) (Good : ℕ → ℕ → ℕ → Bool)
    (codeFam : ℕ → ℕ)
    (hspec : ∀ e x, phi (codeFam e) x = Nat.rfind (fun y => Part.some (Good e x y)))
    (p : ℕ × ℕ) : ℕ :=
  boundedMax (fun xy : ℕ => fun e =>
    costIfMinGood Φ Good codeFam hspec e xy.unpair.1 xy.unpair.2) (Nat.pair p.1 p.2) (p.1 + 1)

/-- `universalHonestyBound` is computable on `ℕ × ℕ`. -/
theorem universalHonestyBound_computable (Φ : BlumMeasure) (Good : ℕ → ℕ → ℕ → Bool)
    (codeFam : ℕ → ℕ)
    (hGood : Computable (fun p : ℕ × ℕ => Good p.1.unpair.1 p.1.unpair.2 p.2))
    (hcode : Computable codeFam)
    (hspec : ∀ e x, phi (codeFam e) x = Nat.rfind (fun y => Part.some (Good e x y))) :
    Computable (universalHonestyBound Φ Good codeFam hspec) := by
  have harg : Computable (fun q : ℕ × ℕ => (Nat.pair q.2 q.1.unpair.1, q.1.unpair.2)) :=
    (Computable₂.comp Primrec₂.natPair.to_comp Computable.snd
      (unpair1_primrec.to_comp.comp Computable.fst)).pair
      (unpair2_primrec.to_comp.comp Computable.fst)
  have hbody : Computable₂ (fun xy : ℕ => fun e =>
      costIfMinGood Φ Good codeFam hspec e xy.unpair.1 xy.unpair.2) :=
    ((costIfMinGood_flat_computable Φ Good codeFam hGood hcode hspec).comp harg).of_eq
      fun ⟨xy, e⟩ => by simp
  exact (Computable₂.comp (computable_boundedMax hbody) Primrec₂.natPair.to_comp
    (Computable.succ.comp Computable.fst)).of_eq fun ⟨_, _⟩ => rfl

/-- **Universal Search Honesty Theorem:** Any total function `h` computed by `codeFam e` via
unbounded minimization over a uniformly computable `Good` is `g`-honest for the single fixed
computable overhead `g := universalHonestyBound Φ Good codeFam hspec` (independent of `e` and
`h`). -/
theorem universal_search_honesty (Φ : BlumMeasure) (Good : ℕ → ℕ → ℕ → Bool)
    (codeFam : ℕ → ℕ)
    (hspec : ∀ e x, phi (codeFam e) x = Nat.rfind (fun y => Part.some (Good e x y)))
    {e : ℕ} {h : ℕ → ℕ} (hh : Computes (codeFam e) h) :
    IsGHonest Φ (universalHonestyBound Φ Good codeFam hspec) h := by
  refine ⟨codeFam e, hh, e, fun x hx => ?_⟩
  have hdom_step : (Φ.step (codeFam e) x).Dom :=
    (Φ.dom_iff (codeFam e) x).mp (by rw [hh x]; trivial)
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp hdom_step
  have hmem : h x ∈ Nat.rfind (fun y' => Part.some (Good e x y')) := by
    rw [← hspec e x, hh x]
    exact Part.mem_some (h x)
  have hmin : isMinGood Good e x (h x) = true :=
    (isMinGood_iff_mem_rfind Good e x (h x)).mpr hmem
  have hcost : costIfMinGood Φ Good codeFam hspec e x (h x) = t :=
    costIfMinGood_eq_of_minGood Φ Good codeFam hspec hmin ht
  have hle : t ≤ universalHonestyBound Φ Good codeFam hspec (x, h x) := by
    unfold universalHonestyBound
    have hterm := le_boundedMax (fun xy : ℕ => fun e' =>
      costIfMinGood Φ Good codeFam hspec e' xy.unpair.1 xy.unpair.2)
      (Nat.pair x (h x)) (Nat.lt_succ_of_le hx)
    simpa [hcost] using hterm
  exact Φ.stepLe_of_mem ht hle

/-! ## Section 2: Flagship Theorem 1 — McCreight–Meyer Naming / Honesty Theorem -/

/-- Self-clocked last-violation watermark: returns
`max { z + 1 | z < x, Φ_c(z) ≤ x, ¬ Φ_i(z) ≤ φ_c(z) }` (or `0` if none exists). -/
noncomputable def lastViol (Φ : BlumMeasure) (c x i : ℕ) : ℕ :=
  boundedMax (fun cxi : ℕ => fun z =>
    let c' := cxi.unpair.1
    let x' := cxi.unpair.2.unpair.1
    let i' := cxi.unpair.2.unpair.2
    if Φ.stepLeCheck c' z x' && !Φ.stepLeCheck i' z (Φ.evalIfStepLe c' z x')
    then z + 1 else 0) (Nat.pair c (Nat.pair x i)) x

/-- Flat-pair computability of `lastViol` on `ℕ × ℕ` (where `p.1 = Nat.pair c x`, `p.2 = i`). -/
theorem lastViol_flat_computable (Φ : BlumMeasure) :
    Computable (fun p : ℕ × ℕ => lastViol Φ p.1.unpair.1 p.1.unpair.2 p.2) := by
  have hc' : Computable (fun r : ℕ × ℕ => r.1.unpair.1) :=
    unpair1_primrec.to_comp.comp Computable.fst
  have hx' : Computable (fun r : ℕ × ℕ => r.1.unpair.2.unpair.1) :=
    unpair1_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst)
  have hi' : Computable (fun r : ℕ × ℕ => r.1.unpair.2.unpair.2) :=
    unpair2_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst)
  have hz : Computable (fun r : ℕ × ℕ => r.2) := Computable.snd
  have hc1 := stepLeCheck_comp Φ hc' hz hx'
  have hev := evalIfStepLe_comp Φ hc' hz hx'
  have hc2 : Computable (fun r : ℕ × ℕ =>
      !Φ.stepLeCheck r.1.unpair.2.unpair.2 r.2
        (Φ.evalIfStepLe r.1.unpair.1 r.2 r.1.unpair.2.unpair.1)) :=
    (Primrec.dom_bool (!·)).to_comp.comp (stepLeCheck_comp Φ hi' hz hev)
  have hcond_bool := Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp hc1 hc2
  have hsucc : Computable (fun r : ℕ × ℕ => r.2 + 1) :=
    (Computable.succ.comp Computable.snd).of_eq fun _ => rfl
  have hbody0 := Computable.cond hcond_bool hsucc (Computable.const (0 : ℕ))
  have hbody : Computable₂ (fun cxi : ℕ => fun z =>
      if Φ.stepLeCheck cxi.unpair.1 z cxi.unpair.2.unpair.1 &&
         !Φ.stepLeCheck cxi.unpair.2.unpair.2 z
           (Φ.evalIfStepLe cxi.unpair.1 z cxi.unpair.2.unpair.1)
      then z + 1 else 0) :=
    hbody0.of_eq fun ⟨cxi, z⟩ => by
      dsimp only
      cases Φ.stepLeCheck cxi.unpair.1 z cxi.unpair.2.unpair.1 &&
        !Φ.stepLeCheck cxi.unpair.2.unpair.2 z
          (Φ.evalIfStepLe cxi.unpair.1 z cxi.unpair.2.unpair.1) <;> rfl
  have hkey : Computable (fun p : ℕ × ℕ => Nat.pair p.1.unpair.1 (Nat.pair p.1.unpair.2 p.2)) :=
    Computable₂.comp Primrec₂.natPair.to_comp
      (unpair1_primrec.to_comp.comp Computable.fst)
      (Computable₂.comp Primrec₂.natPair.to_comp
        (unpair2_primrec.to_comp.comp Computable.fst) Computable.snd)
  exact (Computable₂.comp (computable_boundedMax hbody) hkey
    (unpair2_primrec.to_comp.comp Computable.fst)).of_eq fun ⟨_, _⟩ => rfl

/-- Composition helper for `lastViol`. -/
theorem lastViol_comp {α : Type*} [Primcodable α] (Φ : BlumMeasure)
    {fc fx fi : α → ℕ} (hfc : Computable fc) (hfx : Computable fx) (hfi : Computable fi) :
    Computable (fun a => lastViol Φ (fc a) (fx a) (fi a)) := by
  have hpair : Computable (fun a => (Nat.pair (fc a) (fx a), fi a)) :=
    (Computable₂.comp Primrec₂.natPair.to_comp hfc hfx).pair hfi
  exact ((lastViol_flat_computable Φ).comp hpair).of_eq fun a => by simp

/-- If program `i` obeys the bound `f` (computed by `c`) for all `z ≥ z₀`, then
`lastViol Φ c x i ≤ z₀` uniformly for all `x`. -/
theorem lastViol_le_of_forall_stepLe (Φ : BlumMeasure) {c i z₀ : ℕ} {f : ℕ → ℕ}
    (hc : Computes c f) (hbound : ∀ z ≥ z₀, Φ.stepLe i z (f z)) (x : ℕ) :
    lastViol Φ c x i ≤ z₀ := by
  unfold lastViol
  rw [boundedMax_le_iff]
  intro z _
  simp only [Nat.unpair_pair]
  by_cases hcond : (Φ.stepLeCheck c z x && !Φ.stepLeCheck i z (Φ.evalIfStepLe c z x)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hcz : Φ.stepLe c z x := (Φ.stepLeCheck_iff c z x).mp hcond.1
    have hev : Φ.evalIfStepLe c z x = f z := Φ.evalIfStepLe_eq_of_stepLe hcz (hc z)
    rw [hev] at hcond
    have hnot : ¬ Φ.stepLe i z (f z) := by
      intro hs
      have ht := (Φ.stepLeCheck_iff i z (f z)).mpr hs
      rw [ht] at hcond
      exact Bool.noConfusion hcond.2
    have hlt : z < z₀ := by
      by_contra hge
      exact hnot (hbound z (Nat.le_of_not_lt hge))
    exact Nat.succ_le_of_lt hlt
  · simp [hcond]

/-- If program `i` violates `f` (computed by `c`) at input `z` whose evaluation cost is `t_z`,
then for every `x > max z t_z` we have `z + 1 ≤ lastViol Φ c x i`. -/
theorem succ_le_lastViol_of_not_stepLe (Φ : BlumMeasure) {c i z t_z x : ℕ} {f : ℕ → ℕ}
    (hc : Computes c f) (ht : t_z ∈ Φ.step c z) (hviol : ¬ Φ.stepLe i z (f z))
    (hz : z < x) (htx : t_z ≤ x) :
    z + 1 ≤ lastViol Φ c x i := by
  have hcz : Φ.stepLe c z x := Φ.stepLe_of_mem ht htx
  have hck1 : Φ.stepLeCheck c z x = true := (Φ.stepLeCheck_iff c z x).mpr hcz
  have hev : Φ.evalIfStepLe c z x = f z := Φ.evalIfStepLe_eq_of_stepLe hcz (hc z)
  have hck2 : Φ.stepLeCheck i z (f z) = false := by
    cases hb : Φ.stepLeCheck i z (f z) with
    | false => rfl
    | true => exact False.elim (hviol ((Φ.stepLeCheck_iff i z (f z)).mp hb))
  have hcond : (Φ.stepLeCheck c z x && !Φ.stepLeCheck i z (Φ.evalIfStepLe c z x)) = true := by
    simp [hck1, hev, hck2]
  unfold lastViol
  have hterm := le_boundedMax (fun cxi : ℕ => fun z' =>
    let c' := cxi.unpair.1
    let x' := cxi.unpair.2.unpair.1
    let i' := cxi.unpair.2.unpair.2
    if Φ.stepLeCheck c' z' x' && !Φ.stepLeCheck i' z' (Φ.evalIfStepLe c' z' x')
    then z' + 1 else 0) (Nat.pair c (Nat.pair x i)) hz
  simpa [hcond] using hterm

attribute [irreducible] lastViol

/-- Cancellation-protection predicate for the McCreight–Meyer Honesty Theorem: returns `true` iff
candidate output `y` cancels `j` at input `x` while preserving every higher-priority index `i ≤ x`
with `i + lastViol Φ e x i < j + lastViol Φ c_h x j`. -/
noncomputable def honestyCancelFor (Φ : BlumMeasure) (c_h e x y j : ℕ) : Bool :=
  let key := Nat.pair (Nat.pair c_h e) (Nat.pair (Nat.pair x y) j)
  natLtBool (lastViol Φ c_h x j) (lastViol Φ e x j) &&
  !Φ.stepLeCheck j x y &&
  boundedAll (fun k : ℕ => fun i =>
    let c_h' := k.unpair.1.unpair.1
    let e' := k.unpair.1.unpair.2
    let x' := k.unpair.2.unpair.1.unpair.1
    let y' := k.unpair.2.unpair.1.unpair.2
    let j' := k.unpair.2.unpair.2
    !natLtBool (i + lastViol Φ e' x' i) (j' + lastViol Φ c_h' x' j') ||
    Φ.stepLeCheck i x' y') key (x + 1)

/-- Specification of `honestyCancelFor`. -/
theorem honestyCancelFor_eq_true (Φ : BlumMeasure) (c_h e x y j : ℕ) :
    honestyCancelFor Φ c_h e x y j = true ↔
      lastViol Φ c_h x j < lastViol Φ e x j ∧
      ¬ Φ.stepLe j x y ∧
      ∀ i ≤ x, i + lastViol Φ e x i < j + lastViol Φ c_h x j → Φ.stepLe i x y := by
  unfold honestyCancelFor
  simp only [Bool.and_eq_true, Bool.not_eq_true', natLtBool_eq_true, boundedAll_eq_true,
    Bool.or_eq_true, Nat.lt_succ_iff, Nat.unpair_pair]
  have hnot_step : ∀ k, Φ.stepLeCheck k x y = false ↔ ¬ Φ.stepLe k x y := fun k => by
    rw [← Bool.not_eq_true, Φ.stepLeCheck_iff]
  have hnot_lt : ∀ a b, natLtBool a b = false ↔ ¬ a < b := fun a b => by
    rw [← Bool.not_eq_true, natLtBool_eq_true]
  simp only [hnot_step, hnot_lt, Φ.stepLeCheck_iff, ← imp_iff_not_or, and_assoc]

/-- Flat-pair computability of `honestyCancelFor` on `ℕ × ℕ`
(with `p.1 = Nat.pair (Nat.pair c_h e) (Nat.pair x y)` and `p.2 = j`). -/
theorem honestyCancelFor_flat_computable (Φ : BlumMeasure) :
    Computable (fun p : ℕ × ℕ =>
      honestyCancelFor Φ p.1.unpair.1.unpair.1 p.1.unpair.1.unpair.2
        p.1.unpair.2.unpair.1 p.1.unpair.2.unpair.2 p.2) := by
  have hch : Computable (fun p : ℕ × ℕ => p.1.unpair.1.unpair.1) :=
    unpair1_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst)
  have he : Computable (fun p : ℕ × ℕ => p.1.unpair.1.unpair.2) :=
    unpair2_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst)
  have hx : Computable (fun p : ℕ × ℕ => p.1.unpair.2.unpair.1) :=
    unpair1_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst)
  have hy : Computable (fun p : ℕ × ℕ => p.1.unpair.2.unpair.2) :=
    unpair2_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst)
  have hj : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
  have hlvH := lastViol_comp Φ hch hx hj
  have hlvT := lastViol_comp Φ he hx hj
  have h1 := Computable₂.comp natLtBool_primrec₂.to_comp hlvH hlvT
  have h2 := (Primrec.dom_bool (!·)).to_comp.comp (stepLeCheck_comp Φ hj hx hy)
  have hinner : Computable₂ (fun k : ℕ => fun i =>
      !natLtBool (i + lastViol Φ k.unpair.1.unpair.2 k.unpair.2.unpair.1.unpair.1 i)
        (k.unpair.2.unpair.2 +
          lastViol Φ k.unpair.1.unpair.1 k.unpair.2.unpair.1.unpair.1 k.unpair.2.unpair.2) ||
      Φ.stepLeCheck i k.unpair.2.unpair.1.unpair.1 k.unpair.2.unpair.1.unpair.2) := by
    have kch : Computable (fun r : ℕ × ℕ => r.1.unpair.1.unpair.1) :=
      unpair1_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst)
    have ke : Computable (fun r : ℕ × ℕ => r.1.unpair.1.unpair.2) :=
      unpair2_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst)
    have kx : Computable (fun r : ℕ × ℕ => r.1.unpair.2.unpair.1.unpair.1) :=
      unpair1_primrec.to_comp.comp
        (unpair1_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst))
    have ky : Computable (fun r : ℕ × ℕ => r.1.unpair.2.unpair.1.unpair.2) :=
      unpair2_primrec.to_comp.comp
        (unpair1_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst))
    have kj : Computable (fun r : ℕ × ℕ => r.1.unpair.2.unpair.2) :=
      unpair2_primrec.to_comp.comp (unpair2_primrec.to_comp.comp Computable.fst)
    have ki : Computable (fun r : ℕ × ℕ => r.2) := Computable.snd
    have hlhs := Computable₂.comp Primrec.nat_add.to_comp ki (lastViol_comp Φ ke kx ki)
    have hrhs := Computable₂.comp Primrec.nat_add.to_comp kj (lastViol_comp Φ kch kx kj)
    have hnotlt := (Primrec.dom_bool (!·)).to_comp.comp
      (Computable₂.comp natLtBool_primrec₂.to_comp hlhs hrhs)
    have hst := stepLeCheck_comp Φ ki kx ky
    exact (Computable₂.comp (Primrec.dom_bool₂ (· || ·)).to_comp hnotlt hst).of_eq fun ⟨_, _⟩ => rfl
  have hkey : Computable (fun p : ℕ × ℕ =>
      Nat.pair (Nat.pair p.1.unpair.1.unpair.1 p.1.unpair.1.unpair.2)
        (Nat.pair (Nat.pair p.1.unpair.2.unpair.1 p.1.unpair.2.unpair.2) p.2)) :=
    Computable₂.comp Primrec₂.natPair.to_comp
      (Computable₂.comp Primrec₂.natPair.to_comp hch he)
      (Computable₂.comp Primrec₂.natPair.to_comp
        (Computable₂.comp Primrec₂.natPair.to_comp hx hy) hj)
  have h3 := Computable₂.comp (computable_boundedAll hinner) hkey (Computable.succ.comp hx)
  have h12 := Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp h1 h2
  exact (Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp h12 h3).of_eq fun ⟨_, _⟩ => rfl

attribute [irreducible] honestyCancelFor

/-- Total computable acceptance predicate `honestyGood Φ c_h e x y` for McCreight–Meyer's
honest renaming construction. -/
noncomputable def honestyGood (Φ : BlumMeasure) (c_h e x y : ℕ) : Bool :=
  (Φ.stepLeCheck e x y && natLeBool (Φ.evalIfStepLe e x y) y) ||
  boundedAny (fun q : ℕ => fun j =>
    honestyCancelFor Φ q.unpair.1.unpair.1 q.unpair.1.unpair.2
      q.unpair.2.unpair.1 q.unpair.2.unpair.2 j)
    (Nat.pair (Nat.pair c_h e) (Nat.pair x y)) (x + 1)

/-- Specification of `honestyGood`. -/
theorem honestyGood_eq_true (Φ : BlumMeasure) (c_h e x y : ℕ) :
    honestyGood Φ c_h e x y = true ↔
      (Φ.stepLe e x y ∧ Φ.evalIfStepLe e x y ≤ y) ∨
      ∃ j ≤ x,
        lastViol Φ c_h x j < lastViol Φ e x j ∧
        ¬ Φ.stepLe j x y ∧
        ∀ i ≤ x, i + lastViol Φ e x i < j + lastViol Φ c_h x j → Φ.stepLe i x y := by
  unfold honestyGood
  simp only [Bool.or_eq_true, Bool.and_eq_true, Φ.stepLeCheck_iff, natLeBool_eq_true,
    boundedAny_eq_true, Nat.lt_succ_iff, Nat.unpair_pair, honestyCancelFor_eq_true]

/-- Flat-pair computability of `honestyGood` on `ℕ × ℕ`
(with `p.1 = Nat.pair c_h e`, `p.2 = Nat.pair x y`). -/
theorem honestyGood_flat_computable (Φ : BlumMeasure) :
    Computable (fun p : ℕ × ℕ =>
      honestyGood Φ p.1.unpair.1 p.1.unpair.2 p.2.unpair.1 p.2.unpair.2) := by
  have hch : Computable (fun p : ℕ × ℕ => p.1.unpair.1) :=
    unpair1_primrec.to_comp.comp Computable.fst
  have he : Computable (fun p : ℕ × ℕ => p.1.unpair.2) :=
    unpair2_primrec.to_comp.comp Computable.fst
  have hx : Computable (fun p : ℕ × ℕ => p.2.unpair.1) :=
    unpair1_primrec.to_comp.comp Computable.snd
  have hy : Computable (fun p : ℕ × ℕ => p.2.unpair.2) :=
    unpair2_primrec.to_comp.comp Computable.snd
  have h1 := stepLeCheck_comp Φ he hx hy
  have h2 := Computable₂.comp natLeBool_primrec₂.to_comp (evalIfStepLe_comp Φ he hx hy) hy
  have hdir := Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp h1 h2
  have hcanc : Computable₂ (fun q : ℕ => fun j =>
      honestyCancelFor Φ q.unpair.1.unpair.1 q.unpair.1.unpair.2
        q.unpair.2.unpair.1 q.unpair.2.unpair.2 j) :=
    (honestyCancelFor_flat_computable Φ).of_eq fun ⟨_, _⟩ => rfl
  have hkey : Computable (fun p : ℕ × ℕ =>
      Nat.pair (Nat.pair p.1.unpair.1 p.1.unpair.2) (Nat.pair p.2.unpair.1 p.2.unpair.2)) :=
    Computable₂.comp Primrec₂.natPair.to_comp
      (Computable₂.comp Primrec₂.natPair.to_comp hch he)
      (Computable₂.comp Primrec₂.natPair.to_comp hx hy)
  have hany := Computable₂.comp (computable_boundedAny hcanc) hkey (Computable.succ.comp hx)
  exact (Computable₂.comp (Primrec.dom_bool₂ (· || ·)).to_comp hdir hany).of_eq fun ⟨_, _⟩ => rfl

attribute [irreducible] honestyGood

/-- Uniform recursion-theorem fixed point: returns a primitive-recursive code family `c`
such that `phi (c e) x = Nat.rfind (fun y => Part.some (honestyGood Φ (c e) e x y))`. -/
theorem exists_honest_code_family (Φ : BlumMeasure) :
    ∃ c : ℕ → ℕ, Primrec c ∧
      ∀ e x, phi (c e) x = Nat.rfind (fun y => Part.some (honestyGood Φ (c e) e x y)) := by
  have hF_flat : Partrec (fun q : ℕ × ℕ =>
      Nat.rfind (fun y => Part.some (honestyGood Φ q.1.unpair.1 q.1.unpair.2 q.2 y))) := by
    have hg : Computable (fun r : (ℕ × ℕ) × ℕ =>
        honestyGood Φ r.1.1.unpair.1 r.1.1.unpair.2 r.1.2 r.2) := by
      have harg : Computable (fun r : (ℕ × ℕ) × ℕ => (r.1.1, Nat.pair r.1.2 r.2)) :=
        (Computable.fst.comp Computable.fst).pair
          (Computable₂.comp Primrec₂.natPair.to_comp
            (Computable.snd.comp Computable.fst) Computable.snd)
      exact ((honestyGood_flat_computable Φ).comp harg).of_eq fun ⟨⟨_, _⟩, _⟩ => by simp
    exact Partrec.rfind hg
  have hF : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      Nat.rfind (fun y => Part.some (honestyGood Φ p.1.1 p.1.2 p.2 y))) := by
    have hpack : Computable (fun p : (ℕ × ℕ) × ℕ => (Nat.pair p.1.1 p.1.2, p.2)) :=
      (Computable₂.comp Primrec₂.natPair.to_comp
        (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst)).pair Computable.snd
    exact (hF_flat.comp hpack).of_eq fun ⟨⟨_, _⟩, _⟩ => by simp
  exact uniform_recursion_theorem
    (F := fun c_h e x => Nat.rfind (fun y => Part.some (honestyGood Φ c_h e x y))) hF

/-- Helper extracting a finite upper bound on a finitely indexed family of natural numbers. -/
theorem exists_fin_max (N : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) :
    ∃ M : ℕ, ∀ k ≤ N, P k → f k ≤ M := by
  induction N with
  | zero =>
    exact ⟨f 0, fun k hk _ => by
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      subst this
      exact le_rfl⟩
  | succ N ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (f (N + 1)), fun k hk hP => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
    · exact le_trans (hM k (Nat.lt_succ_iff.mp hlt) hP) (le_max_left _ _)
    · exact le_max_right _ _

/-- **Flagship Theorem 1 (McCreight–Meyer Naming / Honesty Theorem, STOC '69 / J. ACM '71):**
For every abstract Blum complexity measure `Φ`, there exists a single fixed computable overhead
function `g : ℕ × ℕ → ℕ` (independent of `t`) such that for every total computable bound
`t : ℕ → ℕ`, there exists a `g`-honest total computable bound `h : ℕ → ℕ` defining the exact
same complexity class: `ComplexityClass Φ h = ComplexityClass Φ t`. -/
theorem mccreight_meyer_honesty_theorem (Φ : BlumMeasure) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧
      ∀ t : ℕ → ℕ, Computable t →
        ∃ h : ℕ → ℕ, Computable h ∧ IsGHonest Φ g h ∧
          ComplexityClass Φ h = ComplexityClass Φ t := by
  classical
  obtain ⟨c, hc_prim, hc_spec⟩ := exists_honest_code_family Φ
  let Good : ℕ → ℕ → ℕ → Bool := fun e x y => honestyGood Φ (c e) e x y
  have hGood_flat : Computable (fun p : ℕ × ℕ => Good p.1.unpair.1 p.1.unpair.2 p.2) := by
    have he : Computable (fun p : ℕ × ℕ => p.1.unpair.1) :=
      unpair1_primrec.to_comp.comp Computable.fst
    have hx : Computable (fun p : ℕ × ℕ => p.1.unpair.2) :=
      unpair2_primrec.to_comp.comp Computable.fst
    have hy : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
    have harg : Computable (fun p : ℕ × ℕ =>
        (Nat.pair (c p.1.unpair.1) p.1.unpair.1, Nat.pair p.1.unpair.2 p.2)) :=
      (Computable₂.comp Primrec₂.natPair.to_comp (hc_prim.to_comp.comp he) he).pair
        (Computable₂.comp Primrec₂.natPair.to_comp hx hy)
    exact ((honestyGood_flat_computable Φ).comp harg).of_eq fun ⟨_, _⟩ => by simp [Good]
  let g := universalHonestyBound Φ Good c hc_spec
  have hg_comp : Computable g :=
    universalHonestyBound_computable Φ Good c hGood_flat hc_prim.to_comp hc_spec
  refine ⟨g, hg_comp, fun t ht_comp => ?_⟩
  obtain ⟨e, he⟩ := exists_index_total ht_comp
  have hex_good : ∀ x, ∃ y, Good e x y = true := by
    intro x
    have hdom : (Φ.step e x).Dom := (Φ.dom_iff e x).mp (by rw [he x]; trivial)
    obtain ⟨s, hs⟩ := Part.dom_iff_mem.mp hdom
    let y₀ := max s (t x)
    refine ⟨y₀, (honestyGood_eq_true Φ (c e) e x y₀).mpr (Or.inl ?_)⟩
    have hstep : Φ.stepLe e x y₀ := Φ.stepLe_of_mem hs (le_max_left _ _)
    refine ⟨hstep, ?_⟩
    rw [Φ.evalIfStepLe_eq_of_stepLe hstep (he x)]
    exact le_max_right _ _
  have hdom_h : ∀ x, (phi (c e) x).Dom := by
    intro x
    let y₀ := Nat.find (hex_good x)
    have hy₀ : Good e x y₀ = true := Nat.find_spec (hex_good x)
    have hmin : ∀ m < y₀, Good e x m = false := fun m hm =>
      Bool.eq_false_iff.mpr (Nat.find_min (hex_good x) hm)
    have hmem : y₀ ∈ phi (c e) x := by
      rw [hc_spec e x, ← isMinGood_iff_mem_rfind]
      unfold isMinGood
      rw [Bool.and_eq_true, boundedAll_eq_true]
      simp only [Nat.unpair_pair, Bool.not_eq_true']
      exact ⟨hy₀, fun m hm => hmin m hm⟩
    exact Part.dom_iff_mem.mpr ⟨y₀, hmem⟩
  let h : ℕ → ℕ := fun x => (phi (c e) x).get (hdom_h x)
  have hh_computes : Computes (c e) h := fun x =>
    Part.eq_some_iff.mpr (Part.get_mem (hdom_h x))
  have hh_comp : Computable h := computes_imp_computable hh_computes
  have hh_honest : IsGHonest Φ g h := universal_search_honesty Φ Good c hc_spec hh_computes
  have hh_good : ∀ x, Good e x (h x) = true := by
    intro x
    have hmem : h x ∈ Nat.rfind (fun y' => Part.some (Good e x y')) := by
      rw [← hc_spec e x, hh_computes x]; exact Part.mem_some _
    have hmin := (isMinGood_iff_mem_rfind Good e x (h x)).mpr hmem
    unfold isMinGood at hmin
    rw [Bool.and_eq_true] at hmin
    exact hmin.1
  have hh_le_of_good : ∀ x y, Good e x y = true → h x ≤ y := by
    intro x y hy
    by_contra hlt
    have hy_lt : y < h x := Nat.lt_of_not_ge hlt
    have hmem : h x ∈ Nat.rfind (fun y' => Part.some (Good e x y')) := by
      rw [← hc_spec e x, hh_computes x]; exact Part.mem_some _
    have hmin := (isMinGood_iff_mem_rfind Good e x (h x)).mpr hmem
    unfold isMinGood at hmin
    rw [Bool.and_eq_true, boundedAll_eq_true] at hmin
    have hf := hmin.2 y hy_lt
    simp only [Nat.unpair_pair, Bool.not_eq_true'] at hf
    rw [hy] at hf
    exact Bool.noConfusion hf
  have hdom_costH : ∀ x, (Φ.step (c e) x).Dom := fun x =>
    (Φ.dom_iff (c e) x).mp (by rw [hh_computes x]; trivial)
  have hdom_costT : ∀ x, (Φ.step e x).Dom := fun x =>
    (Φ.dom_iff e x).mp (by rw [he x]; trivial)
  have hprog_iff : ∀ i : ℕ, AE (fun x => Φ.stepLe i x (t x)) ↔ AE (fun x => Φ.stepLe i x (h x)) := by
    intro i
    constructor
    · rintro ⟨z_i, hz_i⟩
      let M := i + z_i
      have hlastT_le : ∀ x, lastViol Φ e x i ≤ z_i :=
        lastViol_le_of_forall_stepLe Φ he hz_i
      let cutoffOf : ℕ → ℕ := fun j =>
        if hEx : ∃ x₀ ≥ M, ¬ Φ.stepLe j x₀ (h x₀) then
          let x₀ := Classical.choose hEx
          max x₀ ((Φ.step (c e) x₀).get (hdom_costH x₀)) + 1
        else
          0
      obtain ⟨X_cut, hX_cut⟩ := exists_fin_max M (fun _ => True) cutoffOf
      refine ⟨max (max i z_i) (max M X_cut), fun x hx => ?_⟩
      by_contra hnot_i
      have hx_i : i ≤ x := le_trans (le_trans (le_max_left i z_i) (le_max_left _ _)) hx
      have hx_zi : z_i ≤ x := le_trans (le_trans (le_max_right i z_i) (le_max_left _ _)) hx
      have hx_M : M ≤ x := le_trans (le_trans (le_max_left M X_cut) (le_max_right _ _)) hx
      have hx_cut : X_cut ≤ x := le_trans (le_trans (le_max_right M X_cut) (le_max_right _ _)) hx
      have hgood := (honestyGood_eq_true Φ (c e) e x (h x)).mp (hh_good x)
      rcases hgood with ⟨hste, hev_le⟩ | ⟨j, _, _, hnot_j, hprot⟩
      · rw [Φ.evalIfStepLe_eq_of_stepLe hste (he x)] at hev_le
        exact hnot_i (Φ.stepLe_mono (hz_i x hx_zi) hev_le)
      · have hle_M : j + lastViol Φ (c e) x j ≤ M := by
          have hnot_lt : ¬ (i + lastViol Φ e x i < j + lastViol Φ (c e) x j) := fun hlt =>
            hnot_i (hprot i hx_i hlt)
          exact le_trans (Nat.le_of_not_lt hnot_lt) (Nat.add_le_add_left (hlastT_le x) i)
        have hj_le : j ≤ M := le_trans (Nat.le_add_right j _) hle_M
        have hlvj_le : lastViol Φ (c e) x j ≤ M := le_trans (Nat.le_add_left _ j) hle_M
        have hEx : ∃ x₀ ≥ M, ¬ Φ.stepLe j x₀ (h x₀) := ⟨x, hx_M, hnot_j⟩
        let x₀ := Classical.choose hEx
        have hx₀_spec : x₀ ≥ M ∧ ¬ Φ.stepLe j x₀ (h x₀) := Classical.choose_spec hEx
        let t₀ := (Φ.step (c e) x₀).get (hdom_costH x₀)
        have hcut_eq : cutoffOf j = max x₀ t₀ + 1 := by
          simp only [cutoffOf, hEx, ↓reduceDIte, x₀, t₀]
        have hcut_le : max x₀ t₀ + 1 ≤ x := by
          rw [← hcut_eq]
          exact le_trans (hX_cut j hj_le trivial) hx_cut
        have hlt_x₀ : x₀ < x := lt_of_le_of_lt (le_max_left x₀ t₀) (Nat.lt_of_succ_le hcut_le)
        have ht₀_le : t₀ ≤ x := le_trans (le_max_right x₀ t₀) (le_trans (Nat.le_succ _) hcut_le)
        have hlv_gt : x₀ + 1 ≤ lastViol Φ (c e) x j :=
          succ_le_lastViol_of_not_stepLe Φ hh_computes (Part.get_mem (hdom_costH x₀))
            hx₀_spec.2 hlt_x₀ ht₀_le
        have : M + 1 ≤ M := le_trans (Nat.succ_le_succ hx₀_spec.1) (le_trans hlv_gt hlvj_le)
        omega
    · intro hh_ae
      by_contra hnot_t
      rw [not_AE_iff] at hnot_t
      obtain ⟨x₁, hx₁⟩ := hh_ae
      have hlastH_le : ∀ x, lastViol Φ (c e) x i ≤ x₁ :=
        lastViol_le_of_forall_stepLe Φ hh_computes hx₁
      let B := i + x₁
      let zIn : ℕ → ℕ := fun k =>
        if hIn : AE (fun z => Φ.stepLe k z (t z)) then Classical.choose hIn else 0
      let xOut : ℕ → ℕ := fun k =>
        if hOut : ¬ AE (fun z => Φ.stepLe k z (t z)) then
          have hEx : ∃ w ≥ B, ¬ Φ.stepLe k w (t w) := (not_AE_iff.mp hOut) B
          let w := Classical.choose hEx
          max w ((Φ.step e w).get (hdom_costT w)) + 1
        else
          0
      obtain ⟨Z_in, hZ_in⟩ := exists_fin_max B (fun k => AE (fun z => Φ.stepLe k z (t z))) zIn
      obtain ⟨X_out, hX_out⟩ := exists_fin_max B (fun k => ¬ AE (fun z => Φ.stepLe k z (t z))) xOut
      obtain ⟨w_i, hw_i_ge, hw_i_viol⟩ := hnot_t x₁
      let t_wi := (Φ.step e w_i).get (hdom_costT w_i)
      let X_i := max w_i t_wi + 1
      let X_big := max (max i x₁) (max Z_in (max X_out X_i))
      obtain ⟨x, hx_big, hx_viol⟩ := hnot_t X_big
      have hx_i : i ≤ x := le_trans (le_trans (le_max_left i x₁) (le_max_left _ _)) hx_big
      have hx_x1 : x₁ ≤ x := le_trans (le_trans (le_max_right i x₁) (le_max_left _ _)) hx_big
      have hx_Zin : Z_in ≤ x := le_trans (le_trans (le_max_left Z_in _) (le_max_right _ _)) hx_big
      have hx_Xout : X_out ≤ x :=
        le_trans (le_trans (le_max_left X_out X_i) (le_trans (le_max_right _ _) (le_max_right _ _)))
          hx_big
      have hx_Xi : X_i ≤ x :=
        le_trans (le_trans (le_max_right X_out X_i) (le_trans (le_max_right _ _) (le_max_right _ _)))
          hx_big
      have hgood_tx : Good e x (t x) = true := by
        refine (honestyGood_eq_true Φ (c e) e x (t x)).mpr (Or.inr ⟨i, hx_i, ?_, hx_viol, ?_⟩)
        · have hlt_wi : w_i < x := lt_of_le_of_lt (le_max_left w_i t_wi) (Nat.lt_of_succ_le hx_Xi)
          have ht_wi_le : t_wi ≤ x := le_trans (le_max_right w_i t_wi) (le_trans (Nat.le_succ _) hx_Xi)
          have hlv_ge : w_i + 1 ≤ lastViol Φ e x i :=
            succ_le_lastViol_of_not_stepLe Φ he (Part.get_mem (hdom_costT w_i))
              hw_i_viol hlt_wi ht_wi_le
          have h1 : lastViol Φ (c e) x i ≤ x₁ := hlastH_le x
          omega
        · intro k _ hprio
          have hB_lt : k + lastViol Φ e x k < B :=
            lt_of_lt_of_le hprio (Nat.add_le_add_left (hlastH_le x) i)
          have hk_le_B : k ≤ B := le_of_lt (lt_of_le_of_lt (Nat.le_add_right k _) hB_lt)
          by_cases hk_in : AE (fun z => Φ.stepLe k z (t z))
          · have hz_spec : ∀ z ≥ Classical.choose hk_in, Φ.stepLe k z (t z) :=
              Classical.choose_spec hk_in
            have hz_le : Classical.choose hk_in ≤ Z_in := by
              have hzeq : zIn k = Classical.choose hk_in := by simp only [zIn, hk_in, ↓reduceDIte]
              rw [← hzeq]
              exact hZ_in k hk_le_B hk_in
            exact hz_spec x (le_trans hz_le hx_Zin)
          · have hEx : ∃ w ≥ B, ¬ Φ.stepLe k w (t w) := (not_AE_iff.mp hk_in) B
            let w := Classical.choose hEx
            have hw_spec : w ≥ B ∧ ¬ Φ.stepLe k w (t w) := Classical.choose_spec hEx
            let tw := (Φ.step e w).get (hdom_costT w)
            have hxout_eq : xOut k = max w tw + 1 := by
              dsimp only [xOut, w, tw]
              exact dite_eq_left_of_eq_true (eq_true hk_in)
            have hxout_le : max w tw + 1 ≤ x := by
              rw [← hxout_eq]
              exact le_trans (hX_out k hk_le_B hk_in) hx_Xout
            have hlt_w : w < x := lt_of_le_of_lt (le_max_left w tw) (Nat.lt_of_succ_le hxout_le)
            have htw_le : tw ≤ x := le_trans (le_max_right w tw) (le_trans (Nat.le_succ _) hxout_le)
            have hlv_ge : w + 1 ≤ lastViol Φ e x k :=
              succ_le_lastViol_of_not_stepLe Φ he (Part.get_mem (hdom_costT w))
                hw_spec.2 hlt_w htw_le
            omega
      have hh_le_tx : h x ≤ t x := hh_le_of_good x (t x) hgood_tx
      exact hx_viol (Φ.stepLe_mono (hx₁ x hx_x1) hh_le_tx)
  refine ⟨h, hh_comp, hh_honest, ?_⟩
  ext f
  simp only [ComplexityClass, Set.mem_ofPred_eq]
  exact exists_congr fun i => and_congr_right fun _ => (hprog_iff i).symm

/-! ## Section 3: Exact Measured-Set Characterization and Non-Pathological Naming -/

/-- The set of all `g`-honest total functions with respect to Blum complexity measure `Φ`. -/
def HonestSet (Φ : BlumMeasure) (g : ℕ × ℕ → ℕ) : Set (ℕ → ℕ) :=
  { t | IsGHonest Φ g t }

/-- A set `S` of total functions `ℕ → ℕ` is a **Blum measured set** if there exists a family
`γ : ℕ → ℕ →. ℕ` whose ternary graph `y ∈ γ i x` is decided by a computable boolean checker
`chk` and whose total members are precisely `S`. -/
def IsMeasuredSet (S : Set (ℕ → ℕ)) : Prop :=
  ∃ (γ : ℕ → ℕ →. ℕ) (chk : ℕ → ℕ → ℕ → Bool),
    Computable (fun p : ℕ × ℕ => chk p.1.unpair.1 p.1.unpair.2 p.2) ∧
    (∀ i x y, chk i x y = true ↔ y ∈ γ i x) ∧
    S = { f | ∃ i, ∀ x, γ i x = Part.some (f x) }

/-- Decidable graph predicate for the Blum measured set realizing `HonestSet Φ g`:
unpacks `i` into `(e, (x₀, M))`, checks `Φ.stepLe e x (if x < x₀ then M else g (x, y))`,
and verifies that `phi e x` outputs `y`. -/
noncomputable def honestMeasuredCheck (Φ : BlumMeasure) (g : ℕ × ℕ → ℕ) (i x y : ℕ) : Bool :=
  let e := i.unpair.1
  let x₀ := i.unpair.2.unpair.1
  let M := i.unpair.2.unpair.2
  let bound := if natLtBool x x₀ then M else g (x, y)
  Φ.stepLeCheck e x bound && (Φ.evalIfStepLe e x bound == y)

/-- Flat-pair computability of `honestMeasuredCheck` on `ℕ × ℕ`. -/
theorem honestMeasuredCheck_flat_computable (Φ : BlumMeasure) {g : ℕ × ℕ → ℕ} (hg : Computable g) :
    Computable (fun p : ℕ × ℕ => honestMeasuredCheck Φ g p.1.unpair.1 p.1.unpair.2 p.2) := by
  have he : Computable (fun p : ℕ × ℕ => p.1.unpair.1.unpair.1) :=
    unpair1_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst)
  have hx0 : Computable (fun p : ℕ × ℕ => p.1.unpair.1.unpair.2.unpair.1) :=
    unpair1_primrec.to_comp.comp
      (unpair2_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst))
  have hM : Computable (fun p : ℕ × ℕ => p.1.unpair.1.unpair.2.unpair.2) :=
    unpair2_primrec.to_comp.comp
      (unpair2_primrec.to_comp.comp (unpair1_primrec.to_comp.comp Computable.fst))
  have hx : Computable (fun p : ℕ × ℕ => p.1.unpair.2) :=
    unpair2_primrec.to_comp.comp Computable.fst
  have hy : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
  have hlt := Computable₂.comp natLtBool_primrec₂.to_comp hx hx0
  have hgxy := hg.comp (hx.pair hy)
  have hbound : Computable (fun p : ℕ × ℕ =>
      if natLtBool p.1.unpair.2 p.1.unpair.1.unpair.2.unpair.1 then
        p.1.unpair.1.unpair.2.unpair.2
      else g (p.1.unpair.2, p.2)) :=
    (Computable.cond hlt hM hgxy).of_eq fun p => by
      cases natLtBool p.1.unpair.2 p.1.unpair.1.unpair.2.unpair.1 <;> rfl
  have hc1 := stepLeCheck_comp Φ he hx hbound
  have hev := evalIfStepLe_comp Φ he hx hbound
  have hc2 := Computable₂.comp Primrec.beq.to_comp hev hy
  exact (Computable₂.comp (Primrec.dom_bool₂ (· && ·)).to_comp hc1 hc2).of_eq fun ⟨_, _⟩ => rfl

/-- Specification of `honestMeasuredCheck`. -/
theorem honestMeasuredCheck_iff (Φ : BlumMeasure) (g : ℕ × ℕ → ℕ) (i x y : ℕ) :
    honestMeasuredCheck Φ g i x y = true ↔
      Φ.stepLe i.unpair.1 x (if x < i.unpair.2.unpair.1 then i.unpair.2.unpair.2 else g (x, y)) ∧
      phi i.unpair.1 x = Part.some y := by
  unfold honestMeasuredCheck
  simp only [Bool.and_eq_true, beq_iff_eq, Φ.stepLeCheck_iff]
  have hcond : (if natLtBool x i.unpair.2.unpair.1 = true then i.unpair.2.unpair.2 else g (x, y)) =
      (if x < i.unpair.2.unpair.1 then i.unpair.2.unpair.2 else g (x, y)) := by
    by_cases hlt : x < i.unpair.2.unpair.1 <;> simp [hlt]
  rw [hcond]
  constructor
  · rintro ⟨hstep, hev⟩
    refine ⟨hstep, ?_⟩
    have hdom := Φ.stepLe_dom_phi hstep
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
    have hzeq : phi i.unpair.1 x = Part.some z := Part.eq_some_iff.mpr hz
    rw [Φ.evalIfStepLe_eq_of_stepLe hstep hzeq] at hev
    rw [hzeq, hev]
  · rintro ⟨hstep, hphi⟩
    exact ⟨hstep, Φ.evalIfStepLe_eq_of_stepLe hstep hphi⟩

/-- For every computable `g : ℕ × ℕ → ℕ`, `HonestSet Φ g` is a Blum measured set. -/
theorem isMeasuredSet_honestSet (Φ : BlumMeasure) {g : ℕ × ℕ → ℕ} (hg : Computable g) :
    IsMeasuredSet (HonestSet Φ g) := by
  let chk := honestMeasuredCheck Φ g
  let γ : ℕ → ℕ →. ℕ := fun i x => Nat.rfind (fun y => Part.some (chk i x y))
  have hchk_uniq : ∀ i x y₁ y₂, chk i x y₁ = true → chk i x y₂ = true → y₁ = y₂ := by
    intro i x y₁ y₂ h1 h2
    have hp1 := ((honestMeasuredCheck_iff Φ g i x y₁).mp h1).2
    have hp2 := ((honestMeasuredCheck_iff Φ g i x y₂).mp h2).2
    exact Part.some_inj.mp (hp1.symm.trans hp2)
  have hchk_iff : ∀ i x y, chk i x y = true ↔ y ∈ γ i x := by
    intro i x y
    change chk i x y = true ↔ y ∈ Nat.rfind (fun y' => Part.some (chk i x y'))
    rw [← isMinGood_iff_mem_rfind]
    unfold isMinGood
    rw [Bool.and_eq_true, boundedAll_eq_true]
    simp only [Nat.unpair_pair, Bool.not_eq_true']
    constructor
    · intro h
      refine ⟨h, fun m hm => ?_⟩
      cases hb : chk i x m with
      | false => rfl
      | true => exact False.elim (Nat.ne_of_lt hm (hchk_uniq i x m y hb h))
    · exact And.left
  refine ⟨γ, chk, honestMeasuredCheck_flat_computable Φ hg, hchk_iff, ?_⟩
  ext f
  simp only [HonestSet, IsGHonest, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, ⟨x₀, hx₀⟩⟩
    have hdom : ∀ x, (Φ.step e x).Dom := fun x => (Φ.dom_iff e x).mp (by rw [he x]; trivial)
    let costE : ℕ → ℕ := fun x => (Φ.step e x).get (hdom x)
    let M := boundedMax (fun _ : Unit => costE) () x₀
    let i := Nat.pair e (Nat.pair x₀ M)
    refine ⟨i, fun x => ?_⟩
    rw [Part.eq_some_iff, ← hchk_iff, honestMeasuredCheck_iff]
    simp only [i, Nat.unpair_pair]
    refine ⟨?_, he x⟩
    by_cases hlt : x < x₀
    · simp only [hlt, ↓reduceIte]
      exact Φ.stepLe_of_mem (Part.get_mem (hdom x))
        (le_boundedMax (fun _ : Unit => costE) () hlt)
    · simp only [hlt, ↓reduceIte]
      exact hx₀ x (Nat.le_of_not_lt hlt)
  · rintro ⟨i, hi⟩
    refine ⟨i.unpair.1, fun x => ?_, i.unpair.2.unpair.1, fun x hx => ?_⟩
    · have hc : chk i x (f x) = true :=
        (hchk_iff i x (f x)).mpr (by rw [hi x]; exact Part.mem_some _)
      exact ((honestMeasuredCheck_iff Φ g i x (f x)).mp hc).2
    · have hc : chk i x (f x) = true :=
        (hchk_iff i x (f x)).mpr (by rw [hi x]; exact Part.mem_some _)
      have hs := ((honestMeasuredCheck_iff Φ g i x (f x)).mp hc).1
      have hnotlt : ¬ x < i.unpair.2.unpair.1 := Nat.not_lt.mpr hx
      simpa [hnotlt] using hs

/-- Every Blum measured set `S` is uniformly `g`-honest for a single computable `g : ℕ × ℕ → ℕ`. -/
theorem measuredSet_subset_honestSet (Φ : BlumMeasure) {S : Set (ℕ → ℕ)} (hS : IsMeasuredSet S) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧ S ⊆ HonestSet Φ g := by
  obtain ⟨γ, chk, hchk_comp, hchk_iff, hSeq⟩ := hS
  have hγ_part : Partrec (fun ix : ℕ => γ ix.unpair.1 ix.unpair.2) := by
    have hr : Partrec (fun ix : ℕ => Nat.rfind (fun y => Part.some (chk ix.unpair.1 ix.unpair.2 y))) :=
      Partrec.rfind hchk_comp
    refine hr.of_eq fun ix => Part.ext fun y => ?_
    change y ∈ Nat.rfind (fun y' => Part.some (chk ix.unpair.1 ix.unpair.2 y')) ↔
      y ∈ γ ix.unpair.1 ix.unpair.2
    rw [← isMinGood_iff_mem_rfind, ← hchk_iff]
    unfold isMinGood
    rw [Bool.and_eq_true, boundedAll_eq_true]
    simp only [Nat.unpair_pair, Bool.not_eq_true']
    constructor
    · exact And.left
    · intro h
      refine ⟨h, fun m hm => ?_⟩
      cases hb : chk ix.unpair.1 ix.unpair.2 m with
      | false => rfl
      | true =>
        exact False.elim (Nat.ne_of_lt hm
          (Part.mem_unique ((hchk_iff _ _ m).mp hb) ((hchk_iff _ _ y).mp h)))
  obtain ⟨e_γ, he_γ⟩ := exists_index hγ_part
  let codeFam : ℕ → ℕ := fun i => smn e_γ i
  have hcode_comp : Computable codeFam :=
    Computable₂.comp smn_primrec₂.to_comp (Computable.const e_γ) Computable.id
  have hspec : ∀ i x, phi (codeFam i) x = Nat.rfind (fun y => Part.some (chk i x y)) := by
    intro i x
    rw [phi_smn, congrFun he_γ (Nat.pair i x)]
    simp only [Nat.unpair_pair]
    refine Part.ext fun y => ?_
    change y ∈ γ i x ↔ y ∈ Nat.rfind (fun y' => Part.some (chk i x y'))
    rw [← isMinGood_iff_mem_rfind, ← hchk_iff]
    unfold isMinGood
    rw [Bool.and_eq_true, boundedAll_eq_true]
    simp only [Nat.unpair_pair, Bool.not_eq_true']
    constructor
    · intro h
      refine ⟨h, fun m hm => ?_⟩
      cases hb : chk i x m with
      | false => rfl
      | true =>
        exact False.elim (Nat.ne_of_lt hm
          (Part.mem_unique ((hchk_iff i x m).mp hb) ((hchk_iff i x y).mp h)))
    · exact And.left
  refine ⟨universalHonestyBound Φ chk codeFam hspec,
    universalHonestyBound_computable Φ chk codeFam hchk_comp hcode_comp hspec, ?_⟩
  intro f hf
  rw [hSeq] at hf
  obtain ⟨i, hi⟩ := hf
  have hcomp_i : Computes (codeFam i) f := fun x => by
    rw [phi_smn, congrFun he_γ (Nat.pair i x)]
    simpa using hi x
  exact universal_search_honesty Φ chk codeFam hspec hcomp_i

/-- **Exact Measured-Set / Self-Naming Characterization:** A family `S` of total functions is
contained in a Blum measured set iff there exists a computable `g : ℕ × ℕ → ℕ` such that every
`f ∈ S` is `g`-honest; moreover, each `HonestSet Φ g` is itself a Blum measured set. -/
theorem measured_set_honest_characterization (Φ : BlumMeasure) (S : Set (ℕ → ℕ)) :
    (∃ M : Set (ℕ → ℕ), IsMeasuredSet M ∧ S ⊆ M) ↔
      ∃ g : ℕ × ℕ → ℕ, Computable g ∧ ∀ f ∈ S, IsGHonest Φ g f := by
  constructor
  · rintro ⟨M, hM, hSM⟩
    obtain ⟨g, hg, hMg⟩ := measuredSet_subset_honestSet Φ hM
    exact ⟨g, hg, fun f hf => hMg (hSM hf)⟩
  · rintro ⟨g, hg, hSg⟩
    exact ⟨HonestSet Φ g, isMeasuredSet_honestSet Φ hg, fun f hf => hSg f hf⟩

/-- **Non-Pathological Naming (Eliminating Borodin Gap Pathologies):**
There exists a single fixed Blum measured set `M` (consisting entirely of uniformly `g`-honest
functions) such that every complexity class `ComplexityClass Φ t` named by an arbitrary total
computable bound `t` (regardless of how pathological or gap-inducing `t` is) equals
`ComplexityClass Φ h` for some well-behaved name `h ∈ M`. -/
theorem non_pathological_naming (Φ : BlumMeasure) :
    ∃ (g : ℕ × ℕ → ℕ) (M : Set (ℕ → ℕ)),
      Computable g ∧ IsMeasuredSet M ∧ M = HonestSet Φ g ∧
      ∀ t : ℕ → ℕ, Computable t →
        ∃ h ∈ M, Computable h ∧ ComplexityClass Φ h = ComplexityClass Φ t := by
  obtain ⟨g, hg, hhon⟩ := mccreight_meyer_honesty_theorem Φ
  refine ⟨g, HonestSet Φ g, hg, isMeasuredSet_honestSet Φ hg, rfl, fun t ht => ?_⟩
  obtain ⟨h, hh_comp, hh_hon, hh_eq⟩ := hhon t ht
  exact ⟨h, hh_hon, hh_comp, hh_eq⟩

/-! ## Section 4: Concrete Step-Count Honesty Witnesses (`stepCountMeasure`) -/

/-- Elementary inequality `n < (n + 1) ^ 2` for every natural number `n`. -/
theorem lt_succ_sq (n : ℕ) : n < (n + 1) ^ 2 := by
  have h1 : 1 * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.succ_pos n)
  rw [sq]
  omega

/-- Upper bound on Cantor pairing: `Nat.pair a b < (a + b + 1) ^ 2`. -/
theorem pair_lt_sq (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  have hsq_expand : ∀ n : ℕ, (n + 1) * (n + 1) = n * n + 2 * n + 1 := fun n => by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  unfold Nat.pair
  split_ifs with h
  · have h1 : b * b + a < (b + 1) * (b + 1) := by
      rw [hsq_expand b]
      omega
    have h2 : (b + 1) * (b + 1) ≤ (a + b + 1) * (a + b + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq]
    exact lt_of_lt_of_le h1 h2
  · have hba : b ≤ a := Nat.le_of_not_lt h
    have h1 : a * a + a + b < (a + 1) * (a + 1) := by
      rw [hsq_expand a]
      omega
    have h2 : (a + 1) * (a + 1) ≤ (a + b + 1) * (a + b + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq]
    exact lt_of_lt_of_le h1 h2

/-- Fuel sufficiency for `Code.zero`. -/
theorem evaln_zero_of_lt {k n : ℕ} (h : n < k) : Code.evaln k Code.zero n = some 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hle : n ≤ k' := Nat.lt_succ_iff.mp h
  simp [Code.evaln, hle]

/-- Fuel sufficiency for `Code.succ`. -/
theorem evaln_succ_of_lt {k n : ℕ} (h : n < k) : Code.evaln k Code.succ n = some (n + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hle : n ≤ k' := Nat.lt_succ_iff.mp h
  simp [Code.evaln, hle]

/-- Fuel sufficiency for `Code.left`. -/
theorem evaln_left_of_lt {k n : ℕ} (h : n < k) : Code.evaln k Code.left n = some n.unpair.1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hle : n ≤ k' := Nat.lt_succ_iff.mp h
  simp [Code.evaln, hle]

/-- Fuel sufficiency for `Code.right`. -/
theorem evaln_right_of_lt {k n : ℕ} (h : n < k) :
    Code.evaln k Code.right n = some n.unpair.2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hle : n ≤ k' := Nat.lt_succ_iff.mp h
  simp [Code.evaln, hle]

/-- Fuel sufficiency for `Code.pair`. -/
theorem evaln_pair_of_eq {k : ℕ} {cf cg : Code} {n y z : ℕ} (h : n < k)
    (hf : Code.evaln k cf n = some y) (hg : Code.evaln k cg n = some z) :
    Code.evaln k (Code.pair cf cg) n = some (Nat.pair y z) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hle : n ≤ k' := Nat.lt_succ_iff.mp h
  simp [Code.evaln, hle, hf, hg]

/-- Fuel sufficiency for `Code.comp`. -/
theorem evaln_comp_of_eq {k : ℕ} {cf cg : Code} {n y z : ℕ} (h : n < k)
    (hg : Code.evaln k cg n = some y) (hf : Code.evaln k cf y = some z) :
    Code.evaln k (Code.comp cf cg) n = some z := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hle : n ≤ k' := Nat.lt_succ_iff.mp h
  simp [Code.evaln, hle, hg, hf]

/-- Fuel sufficiency for `Code.id`: succeeds for any `k > n`. -/
theorem evaln_id_of_lt {k n : ℕ} (h : n < k) : Code.evaln k Code.id n = some n := by
  simpa [Code.id] using evaln_pair_of_eq h (evaln_left_of_lt h) (evaln_right_of_lt h)

/-- Fuel sufficiency for `Code.const c`: succeeds for any `k > max n c`. -/
theorem evaln_const_of_lt {c k n : ℕ} (hn : n < k) (hc : c < k) :
    Code.evaln k (Code.const c) n = some c := by
  induction c with
  | zero => exact evaln_zero_of_lt hn
  | succ c ih =>
    have ih' := ih (lt_trans (Nat.lt_succ_self c) hc)
    exact evaln_comp_of_eq hn ih' (evaln_succ_of_lt (lt_trans (Nat.lt_succ_self c) hc))

/-- Generic fuel sufficiency for primitive recursion `Code.prec cf cg`. -/
theorem evaln_prec_of_bound {cf cg : Code} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ} {a : ℕ} :
    ∀ {m k : ℕ},
      (∀ k', k - m ≤ k' → Code.evaln k' cf a = some (f a)) →
      (∀ y < m, ∀ k', k - (m - 1 - y) ≤ k' →
        Code.evaln k' cg
          (Nat.pair a (Nat.pair y (Nat.rec (motive := fun _ => ℕ) (f a) (fun j ih => g a j ih) y)))
          = some (g a y (Nat.rec (motive := fun _ => ℕ) (f a) (fun j ih => g a j ih) y))) →
      (∀ y ≤ m, Nat.pair a y < k - (m - y)) →
      Code.evaln k (Code.prec cf cg) (Nat.pair a m) =
        some (Nat.rec (motive := fun _ => ℕ) (f a) (fun j ih => g a j ih) m)
  | 0, k, hcf, _, hpair => by
    have hp : Nat.pair a 0 < k := by simpa using hpair 0 (le_refl 0)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hle : Nat.pair a 0 ≤ k' := Nat.lt_succ_iff.mp hp
    simp [Code.evaln, hle, hcf (k' + 1) (by omega)]
  | m + 1, k, hcf, hcg, hpair => by
    have hp : Nat.pair a (m + 1) < k := by simpa using hpair (m + 1) (le_refl _)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hle : Nat.pair a (m + 1) ≤ k' := Nat.lt_succ_iff.mp hp
    have hrec : Code.evaln k' (Code.prec cf cg) (Nat.pair a m) =
        some (Nat.rec (motive := fun _ => ℕ) (f a) (fun j ih => g a j ih) m) := by
      apply evaln_prec_of_bound
      · intro k'' hk''; exact hcf k'' (by omega)
      · intro y hy k'' hk''; exact hcg y (Nat.lt_succ_of_lt hy) k'' (by omega)
      · intro y hy
        have := hpair y (Nat.le_succ_of_le hy)
        omega
    have hstep := hcg m (Nat.lt_succ_self m) (k' + 1) (by omega)
    simp [Code.evaln, hle, hrec, hstep]

/-- Explicit `Code` program computing paired addition `(a, b) ↦ a + b`. -/
def addPairCode : Code :=
  Code.prec Code.id (Code.comp Code.succ (Code.comp Code.right Code.right))

/-- Explicit polynomial fuel sufficient for `addPairCode` on `Nat.pair a b`. -/
def addPairFuel (a b : ℕ) : ℕ :=
  (a + (b + (a + b) + 1) ^ 2 + 1) ^ 2 + b + 2

/-- Fuel sufficiency and exact correctness of `addPairCode`. -/
theorem evaln_addPairCode (a b k : ℕ) (hk : addPairFuel a b ≤ k) :
    Code.evaln k addPairCode (Nat.pair a b) = some (a + b) := by
  have hrec_eq : ∀ y, Nat.rec (motive := fun _ => ℕ) a (fun _ ih => ih + 1) y = a + y := by
    intro y; induction y with | zero => simp | succ y ih => simp [ih, Nat.add_assoc]
  have hres := evaln_prec_of_bound (cf := Code.id)
    (cg := Code.comp Code.succ (Code.comp Code.right Code.right))
    (f := fun z => z) (g := fun _ _ ih => ih + 1) (a := a) (m := b) (k := k)
    (fun k' hk' => by
      have ha_lt : a < (a + (b + (a + b) + 1) ^ 2 + 1) ^ 2 :=
        lt_of_le_of_lt (by omega) (lt_succ_sq (a + (b + (a + b) + 1) ^ 2))
      unfold addPairFuel at hk
      exact evaln_id_of_lt (by omega))
    (fun y hy k' hk' => by
      rw [hrec_eq y]
      have hp1 : Nat.pair y (a + y) < (b + (a + b) + 1) ^ 2 := by
        have := pair_lt_sq y (a + y)
        have hle : y + (a + y) + 1 ≤ b + (a + b) + 1 := by omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_left hle 2)
      have hp2 : Nat.pair a (Nat.pair y (a + y)) < (a + (b + (a + b) + 1) ^ 2 + 1) ^ 2 := by
        have := pair_lt_sq a (Nat.pair y (a + y))
        have hle : a + Nat.pair y (a + y) + 1 ≤ a + (b + (a + b) + 1) ^ 2 + 1 := by omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_left hle 2)
      have hk_big : (a + (b + (a + b) + 1) ^ 2 + 1) ^ 2 < k' := by
        unfold addPairFuel at hk; omega
      have h1 : Nat.pair a (Nat.pair y (a + y)) < k' := lt_trans hp2 hk_big
      have h2 : Nat.pair y (a + y) < k' := lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _) hp2) hk_big
      have h3 : a + y < k' := lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _)
        (lt_of_le_of_lt (Nat.right_le_pair _ _) hp2)) hk_big
      have hr1 : Code.evaln k' Code.right (Nat.pair a (Nat.pair y (a + y))) =
          some (Nat.pair y (a + y)) := by
        simpa using evaln_right_of_lt h1
      have hr2 : Code.evaln k' Code.right (Nat.pair y (a + y)) = some (a + y) := by
        simpa using evaln_right_of_lt h2
      exact evaln_comp_of_eq h1 (evaln_comp_of_eq h1 hr1 hr2) (evaln_succ_of_lt h3))
    (fun y hy => by
      have hp := pair_lt_sq a y
      have hy_sq : y < (b + (a + b) + 1) ^ 2 :=
        lt_of_le_of_lt (by omega) (lt_succ_sq (b + (a + b)))
      have h1 : a + y + 1 ≤ a + (b + (a + b) + 1) ^ 2 + 1 := by omega
      have h2 : (a + y + 1) ^ 2 ≤ (a + (b + (a + b) + 1) ^ 2 + 1) ^ 2 :=
        Nat.pow_le_pow_left h1 2
      unfold addPairFuel at hk
      omega)
  simpa [addPairCode, hrec_eq b] using hres

/-- Explicit `Code` program computing `x ↦ 2 * x`. -/
def doubleCode : Code :=
  Code.comp addPairCode (Code.pair Code.id Code.id)

/-- Fuel sufficiency for `doubleCode`. -/
theorem evaln_doubleCode (x k : ℕ) (hk : addPairFuel x x ≤ k) :
    Code.evaln k doubleCode x = some (2 * x) := by
  have hx : x < k := by
    have hlt := lt_succ_sq (x + (x + (x + x) + 1) ^ 2)
    unfold addPairFuel at hk
    omega
  have hp := evaln_pair_of_eq hx (evaln_id_of_lt hx) (evaln_id_of_lt hx)
  have hadd := evaln_addPairCode x x k hk
  simpa [doubleCode, two_mul] using evaln_comp_of_eq hx hp hadd

/-- Explicit `Code` program computing paired multiplication `(a, b) ↦ a * b`. -/
def mulPairCode : Code :=
  Code.prec Code.zero
    (Code.comp addPairCode (Code.pair Code.left (Code.comp Code.right Code.right)))

/-- Explicit polynomial fuel sufficient for `mulPairCode` on `Nat.pair a b`. -/
def mulPairFuel (a b : ℕ) : ℕ :=
  addPairFuel a (a * b) + (a + (b + a * b + 1) ^ 2 + 1) ^ 2 + b + 2

/-- Fuel sufficiency and exact correctness of `mulPairCode`. -/
theorem evaln_mulPairCode (a b k : ℕ) (hk : mulPairFuel a b ≤ k) :
    Code.evaln k mulPairCode (Nat.pair a b) = some (a * b) := by
  have hrec_eq : ∀ y, Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => a + ih) y = a * y := by
    intro y
    induction y with
    | zero => simp
    | succ y ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  have hres := evaln_prec_of_bound (cf := Code.zero)
    (cg := Code.comp addPairCode (Code.pair Code.left (Code.comp Code.right Code.right)))
    (f := fun _ => 0) (g := fun z _ ih => z + ih) (a := a) (m := b) (k := k)
    (fun k' hk' => by
      have ha_lt : a < (a + (b + a * b + 1) ^ 2 + 1) ^ 2 :=
        lt_of_le_of_lt (by omega) (lt_succ_sq (a + (b + a * b + 1) ^ 2))
      unfold mulPairFuel at hk
      exact evaln_zero_of_lt (by omega))
    (fun y hy k' hk' => by
      rw [hrec_eq y]
      have hay_le : a * y ≤ a * b := Nat.mul_le_mul_left a (le_of_lt hy)
      have hp1 : Nat.pair y (a * y) < (b + a * b + 1) ^ 2 := by
        have := pair_lt_sq y (a * y)
        exact lt_of_lt_of_le this (Nat.pow_le_pow_left (by omega) 2)
      have hp2 : Nat.pair a (Nat.pair y (a * y)) < (a + (b + a * b + 1) ^ 2 + 1) ^ 2 := by
        have := pair_lt_sq a (Nat.pair y (a * y))
        exact lt_of_lt_of_le this (Nat.pow_le_pow_left (by omega) 2)
      have hk_big : (a + (b + a * b + 1) ^ 2 + 1) ^ 2 < k' := by
        unfold mulPairFuel at hk; omega
      have h1 : Nat.pair a (Nat.pair y (a * y)) < k' := lt_trans hp2 hk_big
      have h2 : Nat.pair y (a * y) < k' :=
        lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _) hp2) hk_big
      have hl : Code.evaln k' Code.left (Nat.pair a (Nat.pair y (a * y))) = some a := by
        simpa using evaln_left_of_lt h1
      have hr1 : Code.evaln k' Code.right (Nat.pair a (Nat.pair y (a * y))) =
          some (Nat.pair y (a * y)) := by
        simpa using evaln_right_of_lt h1
      have hr2 : Code.evaln k' Code.right (Nat.pair y (a * y)) = some (a * y) := by
        simpa using evaln_right_of_lt h2
      have hpr := evaln_pair_of_eq h1 hl (evaln_comp_of_eq h1 hr1 hr2)
      have hadd_fuel : addPairFuel a (a * y) ≤ k' := by
        have hmono : addPairFuel a (a * y) ≤ addPairFuel a (a * b) := by
          unfold addPairFuel
          have hsq1 : (a * y + (a + a * y) + 1) ^ 2 ≤ (a * b + (a + a * b) + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          have hsq2 : (a + (a * y + (a + a * y) + 1) ^ 2 + 1) ^ 2 ≤
              (a + (a * b + (a + a * b) + 1) ^ 2 + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          omega
        unfold mulPairFuel at hk
        omega
      exact evaln_comp_of_eq h1 hpr (evaln_addPairCode a (a * y) k' hadd_fuel))
    (fun y hy => by
      have hp := pair_lt_sq a y
      have hy_sq : y < (b + a * b + 1) ^ 2 :=
        lt_of_le_of_lt (by omega) (lt_succ_sq (b + a * b))
      have h1 : a + y + 1 ≤ a + (b + a * b + 1) ^ 2 + 1 := by omega
      have h2 : (a + y + 1) ^ 2 ≤ (a + (b + a * b + 1) ^ 2 + 1) ^ 2 :=
        Nat.pow_le_pow_left h1 2
      unfold mulPairFuel at hk
      omega)
  simpa [mulPairCode, hrec_eq b] using hres

/-- Explicit `Code` program computing `x ↦ x ^ k`. -/
def powCode : ℕ → Code
  | 0 => Code.const 1
  | k + 1 => Code.comp mulPairCode (Code.pair Code.id (powCode k))

/-- Explicit `Code` program computing `x ↦ x ^ k + c`. -/
def polyCode (k c : ℕ) : Code :=
  Code.comp addPairCode (Code.pair (powCode k) (Code.const c))

/-- Explicit `Code` program computing `x ↦ a * x + b`. -/
def linearCode (a b : ℕ) : Code :=
  Code.comp addPairCode (Code.pair (Code.comp mulPairCode (Code.pair (Code.const a) Code.id))
    (Code.const b))

/-- Explicit `Code` program computing `x ↦ 2 ^ x`. -/
def exp2Code : Code :=
  Code.comp (Code.prec (Code.const 1) (Code.comp doubleCode (Code.comp Code.right Code.right)))
    (Code.pair Code.zero Code.id)

/-- Explicit elementary polynomial overhead `stepClockOverhead (x, y)` witnessing direct
`stepCountMeasure` honesty (without renaming) for constant, linear, polynomial, and exponential
resource clocks simultaneously. -/
def stepClockOverhead (p : ℕ × ℕ) : ℕ :=
  mulPairFuel (p.1 + p.2 + 2) (p.1 + p.2 + 2) +
  addPairFuel (p.1 + p.2 + 2) (p.1 + p.2 + 2) +
  (p.1 + p.2 + 2 + (p.1 + p.2 + 2 + (p.1 + p.2 + 2) + 1) ^ 2 + 1) ^ 2 +
  (p.1 + p.2 + 2) + 4

/-- `stepClockOverhead` is monotone in `y`. -/
theorem stepClockOverhead_mono_snd (x : ℕ) {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    stepClockOverhead (x, y₁) ≤ stepClockOverhead (x, y₂) := by
  have hM : x + y₁ + 2 ≤ x + y₂ + 2 := by omega
  have hadd_mono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → addPairFuel a₁ b₁ ≤ addPairFuel a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    unfold addPairFuel
    have h1 : (b₁ + (a₁ + b₁) + 1) ^ 2 ≤ (b₂ + (a₂ + b₂) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (a₁ + (b₁ + (a₁ + b₁) + 1) ^ 2 + 1) ^ 2 ≤
        (a₂ + (b₂ + (a₂ + b₂) + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have hmul_mono : ∀ a₁ a₂, a₁ ≤ a₂ → mulPairFuel a₁ a₁ ≤ mulPairFuel a₂ a₂ := by
    intro a₁ a₂ ha
    unfold mulPairFuel
    have hsq : a₁ * a₁ ≤ a₂ * a₂ := Nat.mul_le_mul ha ha
    have hf := hadd_mono a₁ a₂ (a₁ * a₁) (a₂ * a₂) ha hsq
    have h1 : (a₁ + a₁ * a₁ + 1) ^ 2 ≤ (a₂ + a₂ * a₂ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (a₁ + (a₁ + a₁ * a₁ + 1) ^ 2 + 1) ^ 2 ≤
        (a₂ + (a₂ + a₂ * a₂ + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  dsimp only [stepClockOverhead]
  have h1 := hmul_mono _ _ hM
  have h2 := hadd_mono _ _ _ _ hM hM
  have h3 : (x + y₁ + 2 + (x + y₁ + 2 + (x + y₁ + 2) + 1) ^ 2 + 1) ^ 2 ≤
      (x + y₂ + 2 + (x + y₂ + 2 + (x + y₂ + 2) + 1) ^ 2 + 1) ^ 2 := by
    have ha : (x + y₁ + 2 + (x + y₁ + 2) + 1) ^ 2 ≤ (x + y₂ + 2 + (x + y₂ + 2) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact Nat.pow_le_pow_left (by omega) 2
  omega

/-- Helper: `addPairFuel a b ≤ stepClockOverhead (x, y)` whenever `a, b ≤ x + y + 2`. -/
theorem addPairFuel_le_overhead {a b x y : ℕ} (ha : a ≤ x + y + 2) (hb : b ≤ x + y + 2) :
    addPairFuel a b ≤ stepClockOverhead (x, y) := by
  have hmono : addPairFuel a b ≤ addPairFuel (x + y + 2) (x + y + 2) := by
    unfold addPairFuel
    have h1 : (b + (a + b) + 1) ^ 2 ≤ (x + y + 2 + (x + y + 2 + (x + y + 2)) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (a + (b + (a + b) + 1) ^ 2 + 1) ^ 2 ≤
        (x + y + 2 + (x + y + 2 + (x + y + 2 + (x + y + 2)) + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  dsimp only [stepClockOverhead]
  omega

/-- Helper: `mulPairFuel a b ≤ stepClockOverhead (x, y)` whenever `a, b ≤ x + y + 2`. -/
theorem mulPairFuel_le_overhead {a b x y : ℕ} (ha : a ≤ x + y + 2) (hb : b ≤ x + y + 2) :
    mulPairFuel a b ≤ stepClockOverhead (x, y) := by
  have hmono : mulPairFuel a b ≤ mulPairFuel (x + y + 2) (x + y + 2) := by
    unfold mulPairFuel
    have hab : a * b ≤ (x + y + 2) * (x + y + 2) := Nat.mul_le_mul ha hb
    have hadd : addPairFuel a (a * b) ≤
        addPairFuel (x + y + 2) ((x + y + 2) * (x + y + 2)) := by
      unfold addPairFuel
      have h1 : (a * b + (a + a * b) + 1) ^ 2 ≤
          ((x + y + 2) * (x + y + 2) + (x + y + 2 + (x + y + 2) * (x + y + 2)) + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h2 : (a + (a * b + (a + a * b) + 1) ^ 2 + 1) ^ 2 ≤
          (x + y + 2 + ((x + y + 2) * (x + y + 2) +
            (x + y + 2 + (x + y + 2) * (x + y + 2)) + 1) ^ 2 + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
    have h1 : (b + a * b + 1) ^ 2 ≤ (x + y + 2 + (x + y + 2) * (x + y + 2) + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (a + (b + a * b + 1) ^ 2 + 1) ^ 2 ≤
        (x + y + 2 + (x + y + 2 + (x + y + 2) * (x + y + 2) + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  dsimp only [stepClockOverhead]
  omega

/-- Helper: `stepClockOverhead (x, y)` strictly exceeds `x + y + 2`. -/
theorem lt_stepClockOverhead (x y : ℕ) : x + y + 2 < stepClockOverhead (x, y) := by
  dsimp only [stepClockOverhead]
  omega

/-- Direct honesty witness in `stepCountMeasure` for any constant clock `fun _ => c`. -/
theorem stepCount_const_honest (c : ℕ) :
    IsGHonest stepCountMeasure stepClockOverhead (fun _ => c) := by
  refine ⟨idxOf (Code.const c), fun x => by simp [phi, Code.eval_const], 0, fun x _ => ?_⟩
  dsimp only
  rw [stepCountMeasure_stepLe_iff, codeOf_idxOf]
  have hk := lt_stepClockOverhead x c
  rw [evaln_const_of_lt (by omega) (by omega)]
  rfl

/-- Direct honesty witness in `stepCountMeasure` for any linear clock `fun x => a * x + b`. -/
theorem stepCount_linear_honest (a b : ℕ) :
    IsGHonest stepCountMeasure stepClockOverhead (fun x => a * x + b) := by
  have hcomp_lin : Computes (idxOf (linearCode a b)) (fun x => a * x + b) := by
    intro x
    simp only [phi, codeOf_idxOf]
    let K := stepClockOverhead (max a b + x, a * x + b)
    have hbig : (max a b + x) + (a * x + b) + 2 < K :=
      lt_stepClockOverhead (max a b + x) (a * x + b)
    have ha : a ≤ (max a b + x) + (a * x + b) + 2 := by omega
    have hxx : x ≤ (max a b + x) + (a * x + b) + 2 := by omega
    have hax : a * x ≤ (max a b + x) + (a * x + b) + 2 := by omega
    have hb : b ≤ (max a b + x) + (a * x + b) + 2 := by omega
    have hc_a := evaln_const_of_lt (c := a) (n := x) (k := K) (by omega) (by omega)
    have hc_b := evaln_const_of_lt (c := b) (n := x) (k := K) (by omega) (by omega)
    have hid := evaln_id_of_lt (n := x) (k := K) (by omega)
    have hp1 := evaln_pair_of_eq (by omega) hc_a hid
    have hmul := evaln_mulPairCode a x K (mulPairFuel_le_overhead ha hxx)
    have hcomp1 := evaln_comp_of_eq (by omega) hp1 hmul
    have hp2 := evaln_pair_of_eq (by omega) hcomp1 hc_b
    have hadd := evaln_addPairCode (a * x) b K (addPairFuel_le_overhead hax hb)
    have hres := evaln_comp_of_eq (by omega) hp2 hadd
    exact Part.eq_some_iff.mpr (Code.evaln_sound (Option.mem_def.mpr hres))
  refine ⟨idxOf (linearCode a b), hcomp_lin, max a b, fun x hx => ?_⟩
  dsimp only
  rw [stepCountMeasure_stepLe_iff, codeOf_idxOf]
  let K := stepClockOverhead (x, a * x + b)
  have ha : a ≤ x + (a * x + b) + 2 := by omega
  have hxx : x ≤ x + (a * x + b) + 2 := by omega
  have hax : a * x ≤ x + (a * x + b) + 2 := by omega
  have hb : b ≤ x + (a * x + b) + 2 := by omega
  have hbig : x + (a * x + b) + 2 < K := lt_stepClockOverhead x (a * x + b)
  have hc_a := evaln_const_of_lt (c := a) (n := x) (k := K) (by omega) (by omega)
  have hc_b := evaln_const_of_lt (c := b) (n := x) (k := K) (by omega) (by omega)
  have hid := evaln_id_of_lt (n := x) (k := K) (by omega)
  have hp1 := evaln_pair_of_eq (by omega) hc_a hid
  have hmul := evaln_mulPairCode a x K (mulPairFuel_le_overhead ha hxx)
  have hcomp1 := evaln_comp_of_eq (by omega) hp1 hmul
  have hp2 := evaln_pair_of_eq (by omega) hcomp1 hc_b
  have hadd := evaln_addPairCode (a * x) b K (addPairFuel_le_overhead hax hb)
  have hres := evaln_comp_of_eq (by omega) hp2 hadd
  change (Code.evaln K (linearCode a b) x).isSome = true
  unfold linearCode
  rw [hres]
  rfl

/-- Fuel sufficiency for `powCode k` on any input `x`: succeeds within
`stepClockOverhead (x, x ^ k)` whenever `1 ≤ x`. -/
theorem evaln_powCode (k x : ℕ) (hx : 1 ≤ x) :
    Code.evaln (stepClockOverhead (x, x ^ k)) (powCode k) x = some (x ^ k) := by
  induction k with
  | zero =>
    have hbig := lt_stepClockOverhead x 1
    simpa [powCode] using evaln_const_of_lt (c := 1) (n := x) (k := stepClockOverhead (x, 1))
      (by omega) (by omega)
  | succ k ih =>
    have hpow_le : x ^ k ≤ x ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right (x ^ k) (by omega)
    have hmono := stepClockOverhead_mono_snd x hpow_le
    let K := stepClockOverhead (x, x ^ (k + 1))
    have ih' : Code.evaln K (powCode k) x = some (x ^ k) :=
      Option.mem_def.mp (Code.evaln_mono hmono (Option.mem_def.mpr ih))
    have hbig : x + x ^ (k + 1) + 2 < K := lt_stepClockOverhead x (x ^ (k + 1))
    have hx_lt : x < K := by omega
    have hid := evaln_id_of_lt (n := x) (k := K) hx_lt
    have hp := evaln_pair_of_eq hx_lt hid ih'
    have hmul := evaln_mulPairCode x (x ^ k) K
      (mulPairFuel_le_overhead (by omega) (by omega))
    have hres := evaln_comp_of_eq hx_lt hp hmul
    change Code.evaln K (powCode (k + 1)) x = some (x ^ (k + 1))
    rw [powCode, hres, pow_succ, Nat.mul_comm]

/-- Exact evaluation of `powCode k` on every natural number `x` (including `x = 0`). -/
theorem eval_powCode (k x : ℕ) : (powCode k).eval x = Part.some (x ^ k) := by
  by_cases hx : 1 ≤ x
  · exact Part.eq_some_iff.mpr (Code.evaln_sound (Option.mem_def.mpr (evaln_powCode k x hx)))
  · have hx0 : x = 0 := by omega
    subst hx0
    cases k with
    | zero => simp [powCode, Code.eval_const]
    | succ k' =>
      have h0 : ∀ m, Code.evaln (stepClockOverhead (0, 1)) (powCode (m + 1)) 0 = some 0 := by
        intro m
        let K := stepClockOverhead (0, 1)
        have hbig : 0 + 1 + 2 < K := lt_stepClockOverhead 0 1
        have hid := evaln_id_of_lt (n := 0) (k := K) (by omega)
        induction m with
        | zero =>
          have hc := evaln_const_of_lt (c := 1) (n := 0) (k := K) (by omega) (by omega)
          have hp := evaln_pair_of_eq (by omega) hid hc
          have hm := evaln_mulPairCode 0 1 K (mulPairFuel_le_overhead (by omega) (by omega))
          exact evaln_comp_of_eq (by omega) hp hm
        | succ m ihm =>
          have hp := evaln_pair_of_eq (by omega) hid ihm
          have hm := evaln_mulPairCode 0 0 K (mulPairFuel_le_overhead (by omega) (by omega))
          exact evaln_comp_of_eq (by omega) hp hm
      simpa using Part.eq_some_iff.mpr (Code.evaln_sound (Option.mem_def.mpr (h0 k')))

/-- Direct honesty witness in `stepCountMeasure` for any polynomial clock `fun x => x ^ k + c`. -/
theorem stepCount_poly_honest (k c : ℕ) :
    IsGHonest stepCountMeasure stepClockOverhead (fun x => x ^ k + c) := by
  have hcomp : Computes (idxOf (polyCode k c)) (fun x => x ^ k + c) := by
    intro x
    simp only [phi, codeOf_idxOf]
    have hpow := eval_powCode k x
    obtain ⟨m₁, hm₁⟩ := Code.evaln_complete.mp (Part.eq_some_iff.mp hpow)
    let K := max m₁ (addPairFuel (x ^ k) c + max x c + 2)
    have hpow' : Code.evaln K (powCode k) x = some (x ^ k) :=
      Option.mem_def.mp (Code.evaln_mono (le_max_left _ _) hm₁)
    have hc' := evaln_const_of_lt (c := c) (n := x) (k := K) (by omega) (by omega)
    have hp := evaln_pair_of_eq (by omega) hpow' hc'
    have hadd := evaln_addPairCode (x ^ k) c K (by omega)
    have hres := evaln_comp_of_eq (by omega) hp hadd
    exact Part.eq_some_iff.mpr (Code.evaln_sound (Option.mem_def.mpr hres))
  refine ⟨idxOf (polyCode k c), hcomp, 1, fun x hx => ?_⟩
  dsimp only
  rw [stepCountMeasure_stepLe_iff, codeOf_idxOf]
  let K := stepClockOverhead (x, x ^ k + c)
  have hmono := stepClockOverhead_mono_snd x (Nat.le_add_right (x ^ k) c)
  have hpow : Code.evaln K (powCode k) x = some (x ^ k) :=
    Option.mem_def.mp (Code.evaln_mono hmono (Option.mem_def.mpr (evaln_powCode k x hx)))
  have hbig : x + (x ^ k + c) + 2 < K := lt_stepClockOverhead x (x ^ k + c)
  have hc' := evaln_const_of_lt (c := c) (n := x) (k := K) (by omega) (by omega)
  have hp := evaln_pair_of_eq (by omega) hpow hc'
  have hadd := evaln_addPairCode (x ^ k) c K (addPairFuel_le_overhead (by omega) (by omega))
  have hres := evaln_comp_of_eq (by omega) hp hadd
  change (Code.evaln K (polyCode k c) x).isSome = true
  unfold polyCode
  rw [hres]
  rfl

/-- Direct honesty witness in `stepCountMeasure` for the exponential clock `fun x => 2 ^ x`. -/
theorem stepCount_exp2_honest :
    IsGHonest stepCountMeasure stepClockOverhead (fun x => 2 ^ x) := by
  have hevaln_exp : ∀ x,
      Code.evaln (stepClockOverhead (x, 2 ^ x)) exp2Code x = some (2 ^ x) := by
    intro x
    have h2x : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    have hbig := lt_stepClockOverhead x (2 ^ x)
    have hrec_eq : ∀ y, Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => 2 * ih) y = 2 ^ y := by
      intro y
      induction y with
      | zero => rfl
      | succ y ih =>
        show 2 * Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => 2 * ih) y = 2 ^ (y + 1)
        rw [ih, pow_succ, Nat.mul_comm]
    have hprec : Code.evaln (stepClockOverhead (x, 2 ^ x))
        (Code.prec (Code.const 1) (Code.comp doubleCode (Code.comp Code.right Code.right)))
        (Nat.pair 0 x) = some (2 ^ x) := by
      have hres := evaln_prec_of_bound (cf := Code.const 1)
        (cg := Code.comp doubleCode (Code.comp Code.right Code.right))
        (f := fun _ => 1) (g := fun _ _ ih => 2 * ih) (a := 0) (m := x)
        (k := stepClockOverhead (x, 2 ^ x))
        (fun k' hk' => by
          dsimp only [stepClockOverhead] at hk'
          exact evaln_const_of_lt (by omega) (by omega))
        (fun y hy k' hk' => by
          rw [hrec_eq y]
          have hpow_le : 2 ^ y ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (le_of_lt hy)
          have hp1 : Nat.pair y (2 ^ y) < (x + 2 ^ x + 2 + (x + 2 ^ x + 2) + 1) ^ 2 := by
            have := pair_lt_sq y (2 ^ y)
            exact lt_of_lt_of_le this (Nat.pow_le_pow_left (by omega) 2)
          have hp2 : Nat.pair 0 (Nat.pair y (2 ^ y)) <
              (x + 2 ^ x + 2 + (x + 2 ^ x + 2 + (x + 2 ^ x + 2) + 1) ^ 2 + 1) ^ 2 := by
            have := pair_lt_sq 0 (Nat.pair y (2 ^ y))
            exact lt_of_lt_of_le this (Nat.pow_le_pow_left (by omega) 2)
          have hk_big :
              (x + 2 ^ x + 2 + (x + 2 ^ x + 2 + (x + 2 ^ x + 2) + 1) ^ 2 + 1) ^ 2 < k' := by
            dsimp only [stepClockOverhead] at hk'; omega
          have h1 : Nat.pair 0 (Nat.pair y (2 ^ y)) < k' := lt_trans hp2 hk_big
          have h2 : Nat.pair y (2 ^ y) < k' :=
            lt_trans (lt_of_le_of_lt (Nat.right_le_pair _ _) hp2) hk_big
          have hr1 : Code.evaln k' Code.right (Nat.pair 0 (Nat.pair y (2 ^ y))) =
              some (Nat.pair y (2 ^ y)) := by
            simpa using evaln_right_of_lt h1
          have hr2 : Code.evaln k' Code.right (Nat.pair y (2 ^ y)) = some (2 ^ y) := by
            simpa using evaln_right_of_lt h2
          have hdbl_fuel : addPairFuel (2 ^ y) (2 ^ y) ≤ k' := by
            have hmono : addPairFuel (2 ^ y) (2 ^ y) ≤
                addPairFuel (x + 2 ^ x + 2) (x + 2 ^ x + 2) := by
              unfold addPairFuel
              have ha1 : (2 ^ y + (2 ^ y + 2 ^ y) + 1) ^ 2 ≤
                  (x + 2 ^ x + 2 + (x + 2 ^ x + 2 + (x + 2 ^ x + 2)) + 1) ^ 2 :=
                Nat.pow_le_pow_left (by omega) 2
              have ha2 : (2 ^ y + (2 ^ y + (2 ^ y + 2 ^ y) + 1) ^ 2 + 1) ^ 2 ≤
                  (x + 2 ^ x + 2 +
                    (x + 2 ^ x + 2 + (x + 2 ^ x + 2 + (x + 2 ^ x + 2)) + 1) ^ 2 + 1) ^ 2 :=
                Nat.pow_le_pow_left (by omega) 2
              omega
            dsimp only [stepClockOverhead] at hk'
            omega
          exact evaln_comp_of_eq h1 (evaln_comp_of_eq h1 hr1 hr2)
            (evaln_doubleCode (2 ^ y) k' hdbl_fuel))
        (fun y hy => by
          have hp := pair_lt_sq 0 y
          have hy_sq : y < (x + 2 ^ x + 2 + (x + 2 ^ x + 2) + 1) ^ 2 :=
            lt_of_le_of_lt (by omega) (lt_succ_sq (x + 2 ^ x + 2 + (x + 2 ^ x + 2)))
          have h1 : 0 + y + 1 ≤
              x + 2 ^ x + 2 + (x + 2 ^ x + 2 + (x + 2 ^ x + 2) + 1) ^ 2 + 1 := by omega
          have h2 : (0 + y + 1) ^ 2 ≤
              (x + 2 ^ x + 2 + (x + 2 ^ x + 2 + (x + 2 ^ x + 2) + 1) ^ 2 + 1) ^ 2 :=
            Nat.pow_le_pow_left h1 2
          dsimp only [stepClockOverhead]
          omega)
      simpa [hrec_eq x] using hres
    have hx_lt : x < stepClockOverhead (x, 2 ^ x) :=
      lt_of_le_of_lt (Nat.le_add_right x (2 ^ x + 2)) (by simpa [Nat.add_assoc] using hbig)
    have hz := evaln_zero_of_lt (n := x) (k := stepClockOverhead (x, 2 ^ x)) hx_lt
    have hid := evaln_id_of_lt (n := x) (k := stepClockOverhead (x, 2 ^ x)) hx_lt
    have hp := evaln_pair_of_eq hx_lt hz hid
    exact evaln_comp_of_eq hx_lt hp hprec
  refine ⟨idxOf exp2Code, fun x => ?_, 0, fun x _ => ?_⟩
  · simp only [phi, codeOf_idxOf]
    exact Part.eq_some_iff.mpr (Code.evaln_sound (Option.mem_def.mpr (hevaln_exp x)))
  · dsimp only
    rw [stepCountMeasure_stepLe_iff, codeOf_idxOf, hevaln_exp x]
    rfl

end PNP.MM69HonestyTheoremCore
