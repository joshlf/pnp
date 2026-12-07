/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Borodin (1972) Gap Theorem: Blum Complexity Measures, Gap Operators & Finite Pigeonhole

This module establishes the abstract and concrete foundations for Allan Borodin's complexity gap
theorem (*Computational Complexity and the Existence of Complexity Gaps*, *Journal of the ACM*
19(1):158–174, 1972, `doi:10.1145/321679.321691`; independently discovered by B. A. Trakhtenbrot,
1967):

1. **Concrete Blum Complexity Measures over `Nat.Partrec.Code` (`BlumMeasure`):**
   - Uses Mathlib's concrete acceptable Gödel numbering `phi i x := (Nat.Partrec.Code.ofNatCode i).eval x`.
   - Axiomatizes Blum's two axioms directly:
     * **Blum Axiom 1 (`dom_iff`):** `(cost i x).Dom ↔ (phi i x).Dom`.
     * **Blum Axiom 2 (`check_eq_iff`, `check_computable`):** a total computable Boolean step
       predicate `check i x s = true ↔ s ∈ cost i x`.
   - Derives the computable bounded-cost test `leCheck` (`∃ s ≤ b, s ∈ cost i x`) and bounded
     interval-hit test `inRangeCheck` (`∃ s ∈ cost i x, lo ≤ s ∧ s ≤ hi`), together with their
     `Computable` witnesses.

2. **Verified Concrete Instantiation (`evalnMeasure`):**
   - Instantiates `BlumMeasure` concretely with zero axioms or stubs using `Nat.Partrec.Code.evaln`
     step-fuel cost: `evalnCost i x` is the least fuel `k` for which `(evaln k (ofNatCode i) x).isSome`,
     with primitive-recursive step predicate `evalnCheck`.

3. **Complexity Classes (`ComplexityClass` and `StrictComplexityClass`):**
   - Defines both the standard almost-everywhere complexity class `C_Φ(t)` (`∀^∞ x, Φ_e(x) ≤ t(x)`)
     and the strict everywhere variant `C_Φ^strict(t)` (`∀ x, Φ_e(x) ≤ t(x)`), proves monotonicity
     and `StrictComplexityClass M t ⊆ ComplexityClass M t`, and proves the gap-collapse lemma
     `complexityClass_eq_of_hasGap`: any bound `t` satisfying `HasGap M t r` collapses
     `ComplexityClass M t = ComplexityClass M (fun x => r (x, t x))`.

4. **Monotone Recursive Gap Operators & Exact Finite Pigeonhole (`exists_gap_level`):**
   - Defines inflationary/monotone gap operators `r : ℕ × ℕ → ℕ` (`r (x, y) ≥ y`), the local
     empty-interval predicate `HasGapAt`, and the global predicate `HasGap`.
   - Proves the exact finite pigeonhole existence lemma `exists_gap_level`: for any `x`, any floor
     `floor`, and any `r` with `∀ y, y ≤ r (x, y)`, iterating `k ↦ r (x, k) + 1` at most `x + 2`
     times (`m ∈ {0, ..., x + 1}`) produces `y_m ≥ floor` such that zero programs `i ≤ x` have
     runtime in `[y_m, r (x, y_m)]`.
   - Provides the directly kernel-executable bounded search `findGapLevel` together with its exact
     correctness and computability theorems.
-/

namespace PNP.Borodin72GapOperatorCore

open Nat.Partrec (Code)

/-! ## Section 1: Concrete Gödel Numbering and Blum Complexity Measures -/

/-- The `i`-th partial recursive function in Mathlib's concrete `Nat.Partrec.Code` numbering. -/
def phi (i x : ℕ) : Part ℕ :=
  (Code.ofNatCode i).eval x

/-- Bounded existential quantifier over `{0, ..., n - 1}` for a Boolean predicate, defined by
primitive recursion for direct kernel reduction and `Computable`/`Primrec` proofs. -/
def existsBelow {α : Type} (p : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => false
  | n + 1 => existsBelow p a n || p a n

/-- Specification of `existsBelow`: `existsBelow p a n = true` iff `∃ k < n, p a k = true`. -/
theorem existsBelow_eq_true_iff {α : Type} (p : α → ℕ → Bool) (a : α) :
    ∀ n : ℕ, existsBelow p a n = true ↔ ∃ k < n, p a k = true
  | 0 => by simp [existsBelow]
  | n + 1 => by
    simp only [existsBelow, Bool.or_eq_true, existsBelow_eq_true_iff p a n]
    constructor
    · rintro (⟨k, hk, hp⟩ | hp)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · rintro ⟨k, hk, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hp⟩
      · exact Or.inr hp

/-- `existsBelow` preserves `Computable` whenever the predicate and bound are computable. -/
theorem computable_existsBelow {α : Type} [Primcodable α] {p : α → ℕ → Bool} {n : α → ℕ}
    (hp : Computable₂ p) (hn : Computable n) :
    Computable (fun a => existsBelow p a (n a)) := by
  have hstep : Computable₂ (fun (a : α) (q : ℕ × Bool) => q.2 || p a q.1) :=
    (Primrec.or.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hn (Computable.const false) hstep).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simpa [existsBelow] using congrArg (· || p a k) ih

/-- Bounded universal quantifier over `{0, ..., n - 1}` for a Boolean predicate. -/
def forallBelow {α : Type} (p : α → ℕ → Bool) (a : α) (n : ℕ) : Bool :=
  !existsBelow (fun a k => !p a k) a n

/-- Specification of `forallBelow`: `forallBelow p a n = true` iff `∀ k < n, p a k = true`. -/
theorem forallBelow_eq_true_iff {α : Type} (p : α → ℕ → Bool) (a : α) (n : ℕ) :
    forallBelow p a n = true ↔ ∀ k < n, p a k = true := by
  unfold forallBelow
  rw [Bool.not_eq_true']
  constructor
  · intro h k hk
    cases hpk : p a k with
    | true => rfl
    | false =>
      have hex : existsBelow (fun a k => !p a k) a n = true :=
        (existsBelow_eq_true_iff (fun a k => !p a k) a n).mpr ⟨k, hk, by simp [hpk]⟩
      rw [h] at hex
      cases hex
  · intro h
    cases hex : existsBelow (fun a k => !p a k) a n with
    | false => rfl
    | true =>
      obtain ⟨k, hk, hnp⟩ := (existsBelow_eq_true_iff (fun a k => !p a k) a n).mp hex
      have hpk := h k hk
      rw [hpk] at hnp
      cases hnp

/-- `forallBelow` preserves `Computable` whenever the predicate and bound are computable. -/
theorem computable_forallBelow {α : Type} [Primcodable α] {p : α → ℕ → Bool} {n : α → ℕ}
    (hp : Computable₂ p) (hn : Computable n) :
    Computable (fun a => forallBelow p a (n a)) := by
  have hnotp : Computable₂ (fun a k => !p a k) :=
    (Primrec.not.to_comp.comp (hp.comp Computable.fst Computable.snd)).to₂
  exact Primrec.not.to_comp.comp (computable_existsBelow hnotp hn)

/-- Concrete Blum complexity measure `(phi, cost)` over `Nat.Partrec.Code`:
`cost i x` is the abstract resource consumption `Φ_i(x)`, satisfying Blum's two axioms. -/
structure BlumMeasure where
  -- Abstract resource consumption `Φ_i(x)` of program index `i` on input `x`.
  cost : ℕ → ℕ → Part ℕ
  -- Blum Axiom 1: `Φ_i(x)` halts iff `φ_i(x)` halts.
  dom_iff : ∀ i x, (cost i x).Dom ↔ (phi i x).Dom
  -- Blum Axiom 2 (decidable witness): total Boolean predicate deciding `Φ_i(x) = s`.
  check : ℕ → ℕ → ℕ → Bool
  -- Soundness and completeness of `check`: `check i x s = true ↔ s ∈ cost i x`.
  check_eq_iff : ∀ i x s, check i x s = true ↔ s ∈ cost i x
  -- Computability of `check` (Blum Axiom 2).
  check_computable : Computable (fun p : (ℕ × ℕ) × ℕ => check p.1.1 p.1.2 p.2)

/-- Resource bound predicate: program `i` halts on input `x` with cost `≤ b`. -/
def costLe (M : BlumMeasure) (i x b : ℕ) : Prop :=
  ∃ s ∈ M.cost i x, s ≤ b

/-- Interval-hit predicate: program `i` halts on input `x` with cost inside `[lo, hi]`. -/
def costInInterval (M : BlumMeasure) (i x lo hi : ℕ) : Prop :=
  ∃ s ∈ M.cost i x, lo ≤ s ∧ s ≤ hi

/-- Boolean test for `∃ s ≤ b, check i x s = true`, executable by `rfl`/`decide`. -/
def leCheckOf (check : ℕ → ℕ → ℕ → Bool) (i x b : ℕ) : Bool :=
  existsBelow (fun p s => check p.1 p.2 s) (i, x) (b + 1)

/-- Boolean test for `∃ s ∈ [lo, hi], check i x s = true`, executable by `rfl`/`decide`. -/
def inRangeCheckOf (check : ℕ → ℕ → ℕ → Bool) (i x lo hi : ℕ) : Bool :=
  if lo ≤ hi then
    existsBelow (fun p d => check p.1.1 p.1.2 (p.2 + d)) ((i, x), lo) (hi + 1 - lo)
  else
    false

/-- Exact specification of `leCheckOf M.check`: agrees with `costLe M`. -/
theorem leCheckOf_eq_true_iff (M : BlumMeasure) (i x b : ℕ) :
    leCheckOf M.check i x b = true ↔ costLe M i x b := by
  simp only [leCheckOf, existsBelow_eq_true_iff, M.check_eq_iff, costLe]
  constructor
  · rintro ⟨s, hs, hmem⟩
    exact ⟨s, hmem, Nat.lt_succ_iff.mp hs⟩
  · rintro ⟨s, hmem, hs⟩
    exact ⟨s, Nat.lt_succ_of_le hs, hmem⟩

/-- Exact specification of `inRangeCheckOf M.check`: agrees with `costInInterval M`. -/
theorem inRangeCheckOf_eq_true_iff (M : BlumMeasure) (i x lo hi : ℕ) :
    inRangeCheckOf M.check i x lo hi = true ↔ costInInterval M i x lo hi := by
  by_cases hle : lo ≤ hi
  · simp only [inRangeCheckOf, hle, ↓reduceIte, existsBelow_eq_true_iff, M.check_eq_iff,
      costInInterval]
    constructor
    · rintro ⟨d, hd, hmem⟩
      exact ⟨lo + d, hmem, Nat.le_add_right lo d, by omega⟩
    · rintro ⟨s, hmem, hlo, hhi⟩
      refine ⟨s - lo, by omega, ?_⟩
      simpa [Nat.add_sub_of_le hlo] using hmem
  · simp only [inRangeCheckOf, hle, ↓reduceIte, Bool.false_eq_true, false_iff, costInInterval,
      not_exists, not_and]
    intro s _ hlo hhi
    omega

/-- `leCheckOf M.check` is computable as a function of `((i, x), b)`. -/
theorem computable_leCheckOf (M : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × ℕ => leCheckOf M.check p.1.1 p.1.2 p.2) := by
  have hp : Computable₂ (fun p : (ℕ × ℕ) × ℕ => fun s : ℕ => M.check p.1.1 p.1.2 s) :=
    (M.check_computable.comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have hn : Computable (fun p : (ℕ × ℕ) × ℕ => p.2 + 1) :=
    Primrec.succ.to_comp.comp Computable.snd
  exact (computable_existsBelow hp hn).of_eq fun p => by
    simp only [leCheckOf]
    induction p.2 + 1 with
    | zero => rfl
    | succ k ih => simp [existsBelow, ih]

/-- `inRangeCheckOf M.check` is computable as a function of `((i, x), (lo, hi))`. -/
theorem computable_inRangeCheckOf (M : BlumMeasure) :
    Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => inRangeCheckOf M.check p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hcond : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 ≤ p.2.2)) :=
    ((Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).decide).to_comp
  have hp : Computable₂ (fun p : (ℕ × ℕ) × (ℕ × ℕ) => fun d : ℕ =>
      M.check p.1.1 p.1.2 (p.2.1 + d)) := by
    have harg : Computable (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (q.1.1, q.1.2.1 + q.2)) :=
      (Computable.fst.comp Computable.fst).pair
        (Primrec.nat_add.to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
    exact (M.check_computable.comp harg).to₂
  have hn : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2 + 1 - p.2.1) :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd)
  have hex : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      existsBelow (fun q d => M.check q.1.1 q.1.2 (q.2.1 + d)) p (p.2.2 + 1 - p.2.1)) :=
    computable_existsBelow hp hn
  refine (Computable.cond hcond hex (Computable.const false)).of_eq fun p => ?_
  by_cases hle : p.2.1 ≤ p.2.2
  · simp only [inRangeCheckOf, hle, decide_true, Bool.cond_true, ↓reduceIte]
    induction p.2.2 + 1 - p.2.1 with
    | zero => rfl
    | succ k ih => simp [existsBelow, ih]
  · simp [inRangeCheckOf, hle]

/-- Monotonicity of `costLe` in the upper bound `b`. -/
theorem costLe_mono {M : BlumMeasure} {i x b₁ b₂ : ℕ} (h : costLe M i x b₁) (hle : b₁ ≤ b₂) :
    costLe M i x b₂ :=
  let ⟨s, hs, hsb⟩ := h
  ⟨s, hs, le_trans hsb hle⟩

/-- In any Blum measure, `M.cost i x` is recoverable as a partial recursive function via `Nat.rfind`. -/
theorem cost_eq_rfind (M : BlumMeasure) (i x : ℕ) :
    M.cost i x = Nat.rfind (fun s => (Part.some (M.check i x s) : Part Bool)) := by
  apply Part.ext
  intro s
  have hrf := @Nat.mem_rfind (fun s => Part.some (M.check i x s)) s
  rw [hrf]
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · simp [(M.check_eq_iff i x s).mpr hs]
    · intro m hm
      simp only [Part.mem_some_iff]
      cases hcm : M.check i x m with
      | false => rfl
      | true =>
        have hm' : m ∈ M.cost i x := (M.check_eq_iff i x m).mp hcm
        have heq : m = s := Part.mem_unique hm' hs
        omega
  · rintro ⟨hs, _⟩
    simp only [Part.mem_some_iff] at hs
    exact (M.check_eq_iff i x s).mp hs.symm

/-- In any Blum measure, `cost` is binary partial recursive (`Partrec₂ M.cost`). -/
theorem cost_partrec (M : BlumMeasure) : Partrec₂ M.cost := by
  have hp : Partrec₂ (fun p : ℕ × ℕ => fun s : ℕ => Part.some (M.check p.1 p.2 s)) :=
    M.check_computable.partrec.to₂
  have hrf : Partrec (fun p : ℕ × ℕ => Nat.rfind (fun s => Part.some (M.check p.1 p.2 s))) :=
    Partrec.rfind hp
  exact (hrf.of_eq fun p => (cost_eq_rfind M p.1 p.2).symm).to₂

/-! ## Section 2: Concrete Verified Blum Measure (`evalnMeasure`) -/

/-- Concrete primitive-recursive step predicate for `Nat.Partrec.Code.evaln`:
returns `true` iff `s` is the least fuel `k` at which `evaln k (ofNatCode i) x` halts. -/
def evalnCheck (i x s : ℕ) : Bool :=
  match s with
  | 0 => false
  | s' + 1 =>
    let c := Code.ofNatCode i
    (Code.evaln (s' + 1) c x).isSome && !(Code.evaln s' c x).isSome

/-- Exact step-fuel cost `Φ_i(x)` for `Nat.Partrec.Code.evaln`: the least `k` such that
`(evaln k (ofNatCode i) x).isSome`, defined via `Nat.rfind` on `evalnCheck`. -/
def evalnCost (i x : ℕ) : Part ℕ :=
  Nat.rfind (fun s => Part.some (evalnCheck i x s))

/-- `evaln 0 c x` is always `none` because `evaln_bound` requires `x < k`. -/
theorem evaln_zero_isSome_false (c : Code) (x : ℕ) : (Code.evaln 0 c x).isSome = false := by
  cases h : Code.evaln 0 c x with
  | none => rfl
  | some v =>
    have hb := Code.evaln_bound (k := 0) (c := c) (n := x) (x := v) h
    omega

/-- Monotonicity of `(Code.evaln k c x).isSome` in the fuel `k`. -/
theorem evaln_isSome_mono {k₁ k₂ : ℕ} {c : Code} {x : ℕ} (hle : k₁ ≤ k₂)
    (h : (Code.evaln k₁ c x).isSome = true) : (Code.evaln k₂ c x).isSome = true := by
  rw [Option.isSome_iff_exists] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨v, Code.evaln_mono hle hv⟩

/-- Uniqueness of the minimal fuel witness: `evalnCheck i x s = true` for at most one `s`. -/
theorem evalnCheck_unique {i x s₁ s₂ : ℕ}
    (h₁ : evalnCheck i x s₁ = true) (h₂ : evalnCheck i x s₂ = true) : s₁ = s₂ := by
  cases s₁ with
  | zero => simp [evalnCheck] at h₁
  | succ a =>
    cases s₂ with
    | zero => simp [evalnCheck] at h₂
    | succ b =>
      simp only [evalnCheck, Bool.and_eq_true, Bool.not_eq_true'] at h₁ h₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : a + 1 ≤ b := by omega
        have := evaln_isSome_mono hle h₁.1
        rw [h₂.2] at this
        cases this
      · have hle : b + 1 ≤ a := by omega
        have := evaln_isSome_mono hle h₂.1
        rw [h₁.2] at this
        cases this

/-- Exact characterization of `evalnCheck`: `true` iff `s ∈ evalnCost i x`. -/
theorem evalnCheck_eq_true_iff (i x s : ℕ) :
    evalnCheck i x s = true ↔ s ∈ evalnCost i x := by
  have hrf := @Nat.mem_rfind (fun s => Part.some (evalnCheck i x s)) s
  rw [evalnCost, hrf]
  constructor
  · intro hs
    refine ⟨by simp [hs], ?_⟩
    intro m hm
    simp only [Part.mem_some_iff]
    cases hcm : evalnCheck i x m with
    | false => rfl
    | true =>
      have := evalnCheck_unique hcm hs
      omega
  · rintro ⟨hs, _⟩
    simpa using hs

/-- Blum Axiom 1 for `evalnCost`: `(evalnCost i x).Dom ↔ (phi i x).Dom`. -/
theorem evalnCost_dom_iff (i x : ℕ) : (evalnCost i x).Dom ↔ (phi i x).Dom := by
  constructor
  · intro hdom
    have hmem : (evalnCost i x).get hdom ∈ evalnCost i x := Part.get_mem hdom
    have hchk : evalnCheck i x ((evalnCost i x).get hdom) = true :=
      (evalnCheck_eq_true_iff i x _).mpr hmem
    cases hs : (evalnCost i x).get hdom with
    | zero =>
      rw [hs] at hchk
      simp [evalnCheck] at hchk
    | succ s' =>
      rw [hs] at hchk
      simp only [evalnCheck, Bool.and_eq_true, Option.isSome_iff_exists] at hchk
      obtain ⟨v, hv⟩ := hchk.1
      exact Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩
  · intro hdom
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hv
    have hex : ∃ s, (Code.evaln s (Code.ofNatCode i) x).isSome = true :=
      ⟨k, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩
    classical
    let s := Nat.find hex
    have hs : (Code.evaln s (Code.ofNatCode i) x).isSome = true := Nat.find_spec hex
    cases hs_eq : s with
    | zero =>
      rw [hs_eq, evaln_zero_isSome_false] at hs
      cases hs
    | succ s' =>
      have hmin : (Code.evaln s' (Code.ofNatCode i) x).isSome = false := by
        have hlt : s' < s := by omega
        have hnot := Nat.find_min hex hlt
        cases hval : (Code.evaln s' (Code.ofNatCode i) x).isSome with
        | false => rfl
        | true => exact False.elim (hnot hval)
      have hchk : evalnCheck i x (s' + 1) = true := by
        simp [evalnCheck, hs_eq ▸ hs, hmin]
      exact Part.dom_iff_mem.mpr ⟨s' + 1, (evalnCheck_eq_true_iff i x (s' + 1)).mp hchk⟩

/-- Primitive recursiveness of `evalnCheck` over `((i, x), s)`. -/
theorem evalnCheck_primrec :
    Primrec (fun p : (ℕ × ℕ) × ℕ => evalnCheck p.1.1 p.1.2 p.2) := by
  have hofNat : Primrec (fun p : (ℕ × ℕ) × ℕ => Code.ofNatCode p.1.1) := by
    have h1 : Primrec (fun i : ℕ => Denumerable.ofNat Code i) := Primrec.ofNat Code
    exact (h1.comp (Primrec.fst.comp Primrec.fst)).of_eq fun p => Code.ofNatCode_eq ▸ rfl
  have hevaln_cur : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (Code.evaln p.2 (Code.ofNatCode p.1.1) p.1.2).isSome) :=
    Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.snd.pair hofNat).pair (Primrec.snd.comp Primrec.fst)))
  have hevaln_pred : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (Code.evaln (p.2 - 1) (Code.ofNatCode p.1.1) p.1.2).isSome) :=
    Primrec.option_isSome.comp
      (Code.primrec_evaln.comp
        (((Primrec.pred.comp Primrec.snd).pair hofNat).pair (Primrec.snd.comp Primrec.fst)))
  have hpos : Primrec (fun p : (ℕ × ℕ) × ℕ => decide (0 < p.2)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide
  have hcomb : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      decide (0 < p.2) &&
        ((Code.evaln p.2 (Code.ofNatCode p.1.1) p.1.2).isSome &&
          !(Code.evaln (p.2 - 1) (Code.ofNatCode p.1.1) p.1.2).isSome)) :=
    Primrec.and.comp hpos (Primrec.and.comp hevaln_cur (Primrec.not.comp hevaln_pred))
  refine hcomb.of_eq fun ⟨⟨i, x⟩, s⟩ => ?_
  cases s with
  | zero => simp [evalnCheck]
  | succ s' => simp [evalnCheck]

/-- Verified concrete Blum complexity measure built directly on `Nat.Partrec.Code.evaln`
with zero axioms or stubs. -/
def evalnMeasure : BlumMeasure where
  cost := evalnCost
  dom_iff := evalnCost_dom_iff
  check := evalnCheck
  check_eq_iff := evalnCheck_eq_true_iff
  check_computable := evalnCheck_primrec.to_comp

/-! ## Section 3: Complexity Classes and Gap Predicates -/

/-- A program index `i` computes a total function `f : ℕ → ℕ`. -/
def ComputesTotal (i : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, phi i x = Part.some (f x)

/-- Almost-everywhere complexity class `C_Φ(t)` of total computable functions `f : ℕ → ℕ`
admitting an index `e` with `Φ_e(x) ≤ t(x)` for all sufficiently large `x`. -/
def ComplexityClass (M : BlumMeasure) (t : ℕ → ℕ) : Set (ℕ → ℕ) :=
  { f | ∃ e : ℕ, ComputesTotal e f ∧ ∃ N : ℕ, ∀ x ≥ N, costLe M e x (t x) }

/-- Strict (everywhere) complexity class `C_Φ^strict(t)` requiring `Φ_e(x) ≤ t(x)` on all `x`. -/
def StrictComplexityClass (M : BlumMeasure) (t : ℕ → ℕ) : Set (ℕ → ℕ) :=
  { f | ∃ e : ℕ, ComputesTotal e f ∧ ∀ x : ℕ, costLe M e x (t x) }

/-- Every strictly bounded function belongs to the standard almost-everywhere complexity class. -/
theorem strictComplexityClass_subset (M : BlumMeasure) (t : ℕ → ℕ) :
    StrictComplexityClass M t ⊆ ComplexityClass M t := by
  rintro f ⟨e, hcomp, hstrict⟩
  exact ⟨e, hcomp, 0, fun x _ => hstrict x⟩

/-- Monotonicity of `ComplexityClass` under eventually-dominating resource bounds. -/
theorem complexityClass_mono_ae {M : BlumMeasure} {t₁ t₂ : ℕ → ℕ}
    (hle : ∃ N₀ : ℕ, ∀ x ≥ N₀, t₁ x ≤ t₂ x) :
    ComplexityClass M t₁ ⊆ ComplexityClass M t₂ := by
  obtain ⟨N₀, hN₀⟩ := hle
  rintro f ⟨e, hcomp, N, hN⟩
  refine ⟨e, hcomp, max N N₀, fun x hx => ?_⟩
  exact costLe_mono (hN x (le_trans (le_max_left _ _) hx)) (hN₀ x (le_trans (le_max_right _ _) hx))

/-- Monotonicity of `ComplexityClass` under pointwise resource dominance. -/
theorem complexityClass_mono {M : BlumMeasure} {t₁ t₂ : ℕ → ℕ} (hle : ∀ x, t₁ x ≤ t₂ x) :
    ComplexityClass M t₁ ⊆ ComplexityClass M t₂ :=
  complexityClass_mono_ae ⟨0, fun x _ => hle x⟩

/-- Monotonicity of `StrictComplexityClass` under pointwise resource dominance. -/
theorem strictComplexityClass_mono {M : BlumMeasure} {t₁ t₂ : ℕ → ℕ} (hle : ∀ x, t₁ x ≤ t₂ x) :
    StrictComplexityClass M t₁ ⊆ StrictComplexityClass M t₂ := by
  rintro f ⟨e, hcomp, hstrict⟩
  exact ⟨e, hcomp, fun x => costLe_mono (hstrict x) (hle x)⟩

/-- Monotone recursive gap operator `r : ℕ × ℕ → ℕ`: inflationary (`r (x, y) ≥ y`),
non-decreasing in its second argument, and total computable. -/
structure MonotoneGapOp where
  -- Underlying gap blowup function `(x, y) ↦ r(x, y)`.
  fn : ℕ × ℕ → ℕ
  -- Inflationary: `y ≤ fn (x, y)` for all `x, y`.
  le_self : ∀ x y, y ≤ fn (x, y)
  -- Non-decreasing in the resource argument `y`.
  mono_snd : ∀ x y₁ y₂, y₁ ≤ y₂ → fn (x, y₁) ≤ fn (x, y₂)
  -- Total computability of the gap operator.
  computable : Computable fn

/-- Local empty-gap predicate at input `x` and candidate bound `y`:
no program index `i ≤ x` has halting cost falling inside the closed interval `[y, r (x, y)]`. -/
def HasGapAt (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ i ≤ x, ∀ s ∈ M.cost i x, s < y ∨ r (x, y) < s

/-- Global empty-gap predicate for a bound `t : ℕ → ℕ` relative to gap function `r`:
at every input `x`, no index `i ≤ x` has runtime inside `[t x, r (x, t x)]`. -/
def HasGap (M : BlumMeasure) (t : ℕ → ℕ) (r : ℕ × ℕ → ℕ) : Prop :=
  ∀ x, HasGapAt M r x (t x)

/-- Equivalent interval-avoidance characterization of `HasGapAt`. -/
theorem hasGapAt_iff_not_costInInterval (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (x y : ℕ) :
    HasGapAt M r x y ↔ ∀ i ≤ x, ¬ costInInterval M i x y (r (x, y)) := by
  constructor
  · intro hgap i hi ⟨s, hs, hlo, hhi⟩
    rcases hgap i hi s hs with hlt | hgt <;> omega
  · intro hnot i hi s hs
    by_contra hmid
    push Not at hmid
    exact hnot i hi ⟨s, hs, hmid.1, hmid.2⟩

/-- Core gap-collapse theorem: if `t` has an empty `r`-gap (`HasGap M t r`) and `r` is
inflationary (`y ≤ r (x, y)`), then `C_Φ(t) = C_Φ(fun x => r (x, t x))`.
For each index `e`, the almost-everywhere quantifier absorbs the finite prefix `x < e`, and for
all `x ≥ max N e` the empty gap forces `Φ_e(x) ≤ r(x, t(x)) → Φ_e(x) < t(x) ≤ t(x)`. -/
theorem complexityClass_eq_of_hasGap {M : BlumMeasure} {t : ℕ → ℕ} {r : ℕ × ℕ → ℕ}
    (hr : ∀ x y, y ≤ r (x, y)) (hgap : HasGap M t r) :
    ComplexityClass M t = ComplexityClass M (fun x => r (x, t x)) := by
  apply Set.Subset.antisymm
  · exact complexityClass_mono (fun x => hr x (t x))
  · rintro f ⟨e, hcomp, N, hN⟩
    refine ⟨e, hcomp, max N e, fun x hx => ?_⟩
    obtain ⟨s, hs, hsr⟩ := hN x (le_trans (le_max_left _ _) hx)
    have hxe : e ≤ x := le_trans (le_max_right _ _) hx
    rcases hgap x e hxe s hs with hlt | hgt
    · exact ⟨s, hs, Nat.le_of_lt hlt⟩
    · exact False.elim (not_lt_of_ge hsr hgt)

/-- Single-program version of gap collapse: for any index `e` bounded by `r(x, t(x))` on `[N, ∞)`,
its runtime actually drops strictly below `t(x)` on `[max N e, ∞)`. -/
theorem single_program_gap_drop {M : BlumMeasure} {t : ℕ → ℕ} {r : ℕ × ℕ → ℕ}
    (hgap : HasGap M t r) {e N : ℕ} (hN : ∀ x ≥ N, costLe M e x (r (x, t x))) :
    ∀ x ≥ max N e, ∃ s ∈ M.cost e x, s < t x := by
  intro x hx
  obtain ⟨s, hs, hsr⟩ := hN x (le_trans (le_max_left _ _) hx)
  rcases hgap x e (le_trans (le_max_right _ _) hx) s hs with hlt | hgt
  · exact ⟨s, hs, hlt⟩
  · exact False.elim (not_lt_of_ge hsr hgt)

/-! ## Section 4: Exact Finite Pigeonhole Lemma (`exists_gap_level`) & Executable Gap Finder -/

/-- Iterative gap-level sequence starting at `floor`:
`gapIter r x floor 0 = floor` and `gapIter r x floor (m + 1) = r (x, gapIter r x floor m) + 1`. -/
def gapIter (r : ℕ × ℕ → ℕ) (x floor : ℕ) : ℕ → ℕ
  | 0 => floor
  | m + 1 => r (x, gapIter r x floor m) + 1

/-- Every iterate `gapIter r x floor m` lies at or above `floor` when `r` is inflationary. -/
theorem gapIter_ge_floor {r : ℕ × ℕ → ℕ} {x : ℕ} (floor : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) : ∀ m : ℕ, floor ≤ gapIter r x floor m
  | 0 => le_rfl
  | m + 1 => by
    have ih := gapIter_ge_floor floor hr m
    have hstep := hr (gapIter r x floor m)
    simp only [gapIter]
    omega

/-- Consecutive iterates are strictly separated across `[y_m, r (x, y_m)]`:
if `m₁ < m₂`, then `r (x, gapIter r x floor m₁) < gapIter r x floor m₂`. -/
theorem gapIter_strict_sep {r : ℕ × ℕ → ℕ} {x : ℕ} (floor : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) :
    ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → r (x, gapIter r x floor m₁) < gapIter r x floor m₂ := by
  intro m₁ m₂ hlt
  induction m₂ with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have hprev := ih hlt'
      have hinf := hr (gapIter r x floor k)
      simp only [gapIter]
      omega
    · simp only [gapIter]
      omega

/-- Disjointness of distinct iterate intervals `[y_{m₁}, r (x, y_{m₁})]` and
`[y_{m₂}, r (x, y_{m₂})]` for `m₁ ≠ m₂`. -/
theorem gapIter_intervals_disjoint {r : ℕ × ℕ → ℕ} {x floor m₁ m₂ s : ℕ}
    (hr : ∀ y, y ≤ r (x, y)) (hne : m₁ ≠ m₂)
    (h₁ : gapIter r x floor m₁ ≤ s ∧ s ≤ r (x, gapIter r x floor m₁))
    (h₂ : gapIter r x floor m₂ ≤ s ∧ s ≤ r (x, gapIter r x floor m₂)) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := gapIter_strict_sep floor hr hlt
    omega
  · have := gapIter_strict_sep floor hr hgt
    omega

/-- **Exact Finite Pigeonhole Existence Lemma (`exists_gap_level`):**
For any Blum measure `M`, input `x`, lower floor `floor`, and inflationary `r` (`∀ y, y ≤ r (x, y)`),
among the `x + 2` pairwise disjoint intervals `[y_m, r (x, y_m)]` (`m = 0, 1, ..., x + 1`),
at least one is completely empty of all runtimes `{Φ_i(x) | i ≤ x}`. -/
theorem exists_gap_level (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (x floor : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) :
    ∃ m ≤ x + 1, floor ≤ gapIter r x floor m ∧ HasGapAt M r x (gapIter r x floor m) := by
  by_contra hall
  push Not at hall
  have hhit : ∀ m : ℕ, ∃ i : ℕ, m < x + 2 →
      i ∈ Finset.range (x + 1) ∧
      costInInterval M i x (gapIter r x floor m) (r (x, gapIter r x floor m)) := by
    intro m
    by_cases hm : m < x + 2
    · have hm_le : m ≤ x + 1 := Nat.lt_succ_iff.mp hm
      have hnotgap : ¬ HasGapAt M r x (gapIter r x floor m) :=
        hall m hm_le (gapIter_ge_floor floor hr m)
      rw [hasGapAt_iff_not_costInInterval] at hnotgap
      push Not at hnotgap
      obtain ⟨i, hi, hci⟩ := hnotgap
      exact ⟨i, fun _ => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hci⟩⟩
    · exact ⟨0, fun h => False.elim (hm h)⟩
  choose f hf using hhit
  have hcard : (Finset.range (x + 1)).card < (Finset.range (x + 2)).card := by
    simp
  have hmaps : ∀ m ∈ Finset.range (x + 2), f m ∈ Finset.range (x + 1) :=
    fun m hm => (hf m (Finset.mem_range.mp hm)).1
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨s₁, hs₁_mem, hs₁_int⟩ := (hf m₁ (Finset.mem_range.mp hm₁)).2
  obtain ⟨s₂, hs₂_mem, hs₂_int⟩ := (hf m₂ (Finset.mem_range.mp hm₂)).2
  rw [hfeq] at hs₁_mem
  have hseq : s₁ = s₂ := Part.mem_unique hs₁_mem hs₂_mem
  subst hseq
  exact gapIter_intervals_disjoint hr hne hs₁_int hs₂_int

/-- Decidable Boolean check for `HasGapAt` against an arbitrary step-predicate table `check`:
returns `true` iff no `i ≤ x` has a step witness `s ∈ [y, r (x, y)]`. -/
def gapFreeBool (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (x y : ℕ) : Bool :=
  forallBelow (fun p i => !inRangeCheckOf check i p.1 p.2 (r (p.1, p.2))) (x, y) (x + 1)

/-- Exact equivalence between `gapFreeBool M.check r x y = true` and `HasGapAt M r x y`. -/
theorem gapFreeBool_eq_true_iff (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (x y : ℕ) :
    gapFreeBool M.check r x y = true ↔ HasGapAt M r x y := by
  rw [gapFreeBool, forallBelow_eq_true_iff, hasGapAt_iff_not_costInInterval]
  constructor
  · intro h i hi hci
    have hlt : i < x + 1 := Nat.lt_succ_of_le hi
    have hnot := h i hlt
    simp only [Bool.not_eq_true'] at hnot
    have htrue := (inRangeCheckOf_eq_true_iff M i x y (r (x, y))).mpr hci
    rw [hnot] at htrue
    cases htrue
  · intro h i hi
    have hle : i ≤ x := Nat.lt_succ_iff.mp hi
    simp only [Bool.not_eq_true']
    cases hval : inRangeCheckOf M.check i x y (r (x, y)) with
    | false => rfl
    | true =>
      exact False.elim (h i hle ((inRangeCheckOf_eq_true_iff M i x y (r (x, y))).mp hval))

/-- `gapFreeBool M.check r` is computable whenever `r` is computable. -/
theorem computable_gapFreeBool (M : BlumMeasure) {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (fun p : ℕ × ℕ => gapFreeBool M.check r p.1 p.2) := by
  have harg : Computable (fun q : (ℕ × ℕ) × ℕ => ((q.2, q.1.1), (q.1.2, r q.1))) :=
    (Computable.snd.pair (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp Computable.fst).pair (hr.comp Computable.fst))
  have hp : Computable₂ (fun p : ℕ × ℕ => fun i : ℕ =>
      !inRangeCheckOf M.check i p.1 p.2 (r (p.1, p.2))) :=
    (Primrec.not.to_comp.comp ((computable_inRangeCheckOf M).comp harg)).to₂
  have hn : Computable (fun p : ℕ × ℕ => p.1 + 1) :=
    Primrec.succ.to_comp.comp Computable.fst
  exact (computable_forallBelow hp hn).of_eq fun p => rfl

/-- Bounded linear search for the least `k < bound` satisfying a Boolean predicate `p`,
returning `bound` if none satisfies `p`. Directly kernel-executable by `rfl`/`decide`. -/
def findFirstBelow {α : Type} (p : α → ℕ → Bool) (a : α) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let prev := findFirstBelow p a n
    if prev < n then prev else if p a n then n else n + 1

/-- `findFirstBelow p a n ≤ n` always holds. -/
theorem findFirstBelow_le {α : Type} (p : α → ℕ → Bool) (a : α) :
    ∀ n : ℕ, findFirstBelow p a n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    simp only [findFirstBelow]
    split_ifs <;> omega

/-- If `∃ k < n, p a k = true`, then `findFirstBelow p a n < n`, satisfies `p`, and is minimal. -/
theorem findFirstBelow_spec {α : Type} (p : α → ℕ → Bool) (a : α) :
    ∀ n : ℕ, (∃ k < n, p a k = true) →
      findFirstBelow p a n < n ∧
      p a (findFirstBelow p a n) = true ∧
      ∀ j < findFirstBelow p a n, p a j = false
  | 0, ⟨k, hk, _⟩ => by omega
  | n + 1, hex => by
    by_cases hprev : ∃ k < n, p a k = true
    · obtain ⟨hlt, hp, hmin⟩ := findFirstBelow_spec p a n hprev
      have heq : findFirstBelow p a (n + 1) = findFirstBelow p a n := by
        simp [findFirstBelow, hlt]
      rw [heq]
      exact ⟨Nat.lt_succ_of_lt hlt, hp, hmin⟩
    · have hpn : p a n = true := by
        obtain ⟨k, hk, hpk⟩ := hex
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact False.elim (hprev ⟨k, hlt, hpk⟩)
        · exact hpk
      have hge : ¬ findFirstBelow p a n < n := by
        intro hlt
        have hsat : p a (findFirstBelow p a n) = true := by
          clear hpn hex hprev
          induction n with
          | zero => omega
          | succ m ih =>
            simp only [findFirstBelow] at hlt ⊢
            split_ifs at hlt ⊢ with h1 h2
            · exact ih h1
            · exact h2
            · omega
        exact hprev ⟨findFirstBelow p a n, hlt, hsat⟩
      have heq : findFirstBelow p a (n + 1) = n := by
        simp [findFirstBelow, hge, hpn]
      rw [heq]
      refine ⟨Nat.lt_succ_self n, hpn, fun j hj => ?_⟩
      cases hpj : p a j with
      | false => rfl
      | true => exact False.elim (hprev ⟨j, hj, hpj⟩)

/-- `findFirstBelow` preserves `Computable`. -/
theorem computable_findFirstBelow {α : Type} [Primcodable α] {p : α → ℕ → Bool} {n : α → ℕ}
    (hp : Computable₂ p) (hn : Computable n) :
    Computable (fun a => findFirstBelow p a (n a)) := by
  have hlt : Computable (fun q : α × ℕ × ℕ => decide (q.2.2 < q.2.1)) :=
    ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).decide).to_comp
  have hpk : Computable (fun q : α × ℕ × ℕ => p q.1 q.2.1) :=
    hp.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hinner : Computable (fun q : α × ℕ × ℕ =>
      cond (p q.1 q.2.1) q.2.1 (q.2.1 + 1)) :=
    Computable.cond hpk (Computable.fst.comp Computable.snd)
      (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
  have hstep : Computable₂ (fun (a : α) (q : ℕ × ℕ) =>
      cond (decide (q.2 < q.1)) q.2 (cond (p a q.1) q.1 (q.1 + 1))) :=
    (Computable.cond hlt (Computable.snd.comp Computable.snd) hinner).to₂
  refine (Computable.nat_rec hn (Computable.const 0) hstep).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    simp only [findFirstBelow, ih]
    by_cases h1 : findFirstBelow p a k < k
    · simp [h1]
    · cases h2 : p a k <;> simp [h1]

/-- Executable gap-level iteration index: finds the least `m ≤ x + 1` such that
`gapFreeBool check r x (gapIter r x floor m) = true`. -/
def findGapIndex (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (x floor : ℕ) : ℕ :=
  findFirstBelow (fun p m => gapFreeBool check r p.1 (gapIter r p.1 p.2 m)) (x, floor) (x + 2)

/-- Executable gap-level finder: returns `gapIter r x floor (findGapIndex check r x floor)`.
Guaranteed to terminate in at most `x + 2` iterations and directly kernel-reducible via `rfl`/`decide`. -/
def findGapLevel (check : ℕ → ℕ → ℕ → Bool) (r : ℕ × ℕ → ℕ) (x floor : ℕ) : ℕ :=
  gapIter r x floor (findGapIndex check r x floor)

/-- Correctness of `findGapIndex` and `findGapLevel` for any Blum measure `M`:
finds `m ≤ x + 1` with `floor ≤ findGapLevel` and `HasGapAt M r x (findGapLevel ...)`. -/
theorem findGapLevel_spec (M : BlumMeasure) (r : ℕ × ℕ → ℕ) (x floor : ℕ)
    (hr : ∀ y, y ≤ r (x, y)) :
    findGapIndex M.check r x floor ≤ x + 1 ∧
    floor ≤ findGapLevel M.check r x floor ∧
    HasGapAt M r x (findGapLevel M.check r x floor) := by
  obtain ⟨m, hm, _, hgap⟩ := exists_gap_level M r x floor hr
  have hex : ∃ k < x + 2, gapFreeBool M.check r x (gapIter r x floor k) = true :=
    ⟨m, Nat.lt_succ_of_le hm, (gapFreeBool_eq_true_iff M r x _).mpr hgap⟩
  obtain ⟨hlt, hsat, _⟩ :=
    findFirstBelow_spec (fun p k => gapFreeBool M.check r p.1 (gapIter r p.1 p.2 k)) (x, floor)
      (x + 2) hex
  refine ⟨Nat.lt_succ_iff.mp hlt, gapIter_ge_floor floor hr _, ?_⟩
  exact (gapFreeBool_eq_true_iff M r x _).mp hsat

/-- `gapIter r` is computable as a function of `((x, floor), m)` whenever `r` is computable. -/
theorem computable_gapIter {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (fun p : (ℕ × ℕ) × ℕ => gapIter r p.1.1 p.1.2 p.2) := by
  have hstep : Computable₂ (fun (p : (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) => r (p.1.1, q.2) + 1) :=
    (Primrec.succ.to_comp.comp
      (hr.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.snd)))).to₂
  refine (Computable.nat_rec Computable.snd (Computable.snd.comp Computable.fst) hstep).of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih => simpa [gapIter] using congrArg (fun v => r (p.1.1, v) + 1) ih

/-- `findGapLevel M.check r` is computable as a function of `(x, floor)` whenever `r` is computable. -/
theorem computable_findGapLevel (M : BlumMeasure) {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable (fun p : ℕ × ℕ => findGapLevel M.check r p.1 p.2) := by
  have harg : Computable (fun q : (ℕ × ℕ) × ℕ => (q.1.1, gapIter r q.1.1 q.1.2 q.2)) :=
    (Computable.fst.comp Computable.fst).pair (computable_gapIter hr)
  have hp : Computable₂ (fun p : ℕ × ℕ => fun m : ℕ =>
      gapFreeBool M.check r p.1 (gapIter r p.1 p.2 m)) :=
    ((computable_gapFreeBool M hr).comp harg).to₂
  have hidx : Computable (fun p : ℕ × ℕ => findGapIndex M.check r p.1 p.2) :=
    computable_findFirstBelow hp (Primrec.nat_add.to_comp.comp
      Computable.fst (Computable.const 2))
  exact (computable_gapIter hr).comp (Computable.id.pair hidx)

end PNP.Borodin72GapOperatorCore
