/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Prod.Lex
import PNP.IPSGeneralizedMonotoneCore

/-!
# Monotone Threshold Sweeps, Unique Jump Variables, and Exact Overlap Counting

This module develops the deterministic combinatorial core of the Impagliazzo–Paturi–Saks
random-restriction analysis (*Size-depth tradeoffs for threshold circuits*, STOC 1993,
`doi:10.1145/167088.167233`; *SIAM J. Comput.* 26(3):693–715, 1997,
`doi:10.1137/S0097539792282965`) for generalized monotone (unate) functions.

1. **Coarse sweeps and lexicographic micro-steps (`Section 1`).** Given integer variable
   thresholds `m : Fin n → Int`, the coarse sweep `alphaSweep pol m τ` flips every coordinate `j`
   with `m j < τ` upward (`pol j`) and keeps all other coordinates downward (`!pol j`). Refining
   ties by coordinate index via `varKey m j := toLex (m j, j)` produces the micro-step sweep
   `microAssign pol m v`. For every non-constant `GenMonotoneFn n`, the set of triggering
   coordinates `triggerSet f m` has a unique lexicographic minimum `(t*, j*)` returned by
   `jumpPairOpt f m`, satisfying the exact threshold equivalence
   `f.eval (alphaSweep f.pol m τ) = true ↔ t* < τ` (`eval_alphaSweep_iff_lt`). Consequently,
   `f` transitions across the width-`H` window `[t, t + H)` iff `t ≤ t* < t + H`
   (`alphaSweep_nonConst_iff`).
2. **Three-case jump dichotomy for coordinate variation (`Section 2`).** Fixing a coordinate
   `i ∈ f.supp` upward or downward yields extended thresholds `t1 = jumpThresh (f.fixCoord i (f.pol i)) m`
   and `t0 = jumpThresh (f.fixCoord i !(f.pol i)) m` that depend only on `m` off `i`
   (`jumpThresh_congr`). Whenever `m i` lies strictly between `t1` and `t0`, the unique jump
   variable must be `i` itself (`j* = i`). Hence whenever `jumpPairOpt f m = some (t*, j*)`
   with `j* ≠ i`, either `m i` sits below `t1` (forcing `t* = t1`), above `t0` (forcing `t* = t0`),
   or on one of the two boundary points `m i = t1` or `m i = t0` (`jumpPairOpt_cases_of_ne`).
3. **Exact finite interval-overlap counting (`Section 3`).** When `m : Fin M → Int` is injective,
   the four non-interior branches map injectively into `(Fin H × Fin H) ⊕ Fin H` (split by
   `x < y`, `y < x`, `x = y`, and the second summand), yielding the exact combinatorial bound
   `count ≤ H * (H + 1)` on the number of pairs `(t, u) ∈ Fin R × Fin M` at which `i` is free,
   `f` is non-constant across `[t, t + H)`, and `j* ≠ i` (`bad_pair_card_le_jump`).

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

set_option autoImplicit false

namespace PNP.IPSRandomRestrictionCore

open PNP.IPSGeneralizedMonotoneCore

/-! ## Section 1: Coarse Sweeps, Micro-Steps, and the Unique Jump Variable -/

section MonotoneSweep

variable {n : Nat}

/-- Lexicographic sweep key `(m j, j)` on `Fin n`, breaking equal integer thresholds by variable
index. -/
def varKey (m : Fin n → Int) (j : Fin n) : Lex (Int × Fin n) :=
  toLex (m j, j)

/-- `varKey m` is injective because the second component is `j` itself. -/
theorem varKey_injective (m : Fin n → Int) : Function.Injective (varKey m) := by
  intro a b h
  have h' : (m a, a) = (m b, b) := congrArg ofLex h
  exact (Prod.mk.inj h').2

/-- Order characterization of `varKey m a ≤ varKey m b`. -/
theorem varKey_le_iff (m : Fin n → Int) (a b : Fin n) :
    varKey m a ≤ varKey m b ↔ m a < m b ∨ (m a = m b ∧ a ≤ b) :=
  Prod.Lex.toLex_le_toLex

/-- Strict order characterization of `varKey m a < varKey m b`. -/
theorem varKey_lt_iff (m : Fin n → Int) (a b : Fin n) :
    varKey m a < varKey m b ↔ m a < m b ∨ (m a = m b ∧ a < b) :=
  Prod.Lex.toLex_lt_toLex

/-- First-component monotonicity of `varKey`. -/
theorem fst_le_of_varKey_le {m : Fin n → Int} {a b : Fin n} (h : varKey m a ≤ varKey m b) :
    m a ≤ m b := by
  rcases (varKey_le_iff m a b).mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- The coarse monotone sweep assignment at threshold `τ : Int`: coordinate `j` is set upward
(`pol j`) when `m j < τ` and downward (`!pol j`) otherwise. -/
def alphaSweep (pol : Fin n → Bool) (m : Fin n → Int) (τ : Int) : Fin n → Bool :=
  fun j => if m j < τ then pol j else !(pol j)

/-- The lexicographic micro-step assignment at key `v : Lex (Int × Fin n)`: coordinate `j` is set
upward (`pol j`) when `varKey m j ≤ v` and downward (`!pol j`) otherwise. -/
def microAssign (pol : Fin n → Bool) (m : Fin n → Int) (v : Lex (Int × Fin n)) : Fin n → Bool :=
  fun j => if varKey m j ≤ v then pol j else !(pol j)

/-- `alphaSweep` is polarity-monotone in `τ`. -/
theorem alphaSweep_polLeOn_mono (supp : Finset (Fin n)) (pol : Fin n → Bool) (m : Fin n → Int)
    {τ₁ τ₂ : Int} (h : τ₁ ≤ τ₂) :
    PolLeOn supp pol (alphaSweep pol m τ₁) (alphaSweep pol m τ₂) := by
  intro j _ h1
  unfold alphaSweep at h1 ⊢
  by_cases hlt1 : m j < τ₁
  · simp [lt_of_lt_of_le hlt1 h]
  · simp only [hlt1, ↓reduceIte] at h1
    cases hp : pol j <;> simp [hp] at h1

/-- `microAssign` is polarity-monotone in `v`. -/
theorem microAssign_polLeOn_mono (supp : Finset (Fin n)) (pol : Fin n → Bool) (m : Fin n → Int)
    {v₁ v₂ : Lex (Int × Fin n)} (h : v₁ ≤ v₂) :
    PolLeOn supp pol (microAssign pol m v₁) (microAssign pol m v₂) := by
  intro j _ h1
  unfold microAssign at h1 ⊢
  by_cases hle1 : varKey m j ≤ v₁
  · simp [le_trans hle1 h]
  · simp only [hle1, ↓reduceIte] at h1
    cases hp : pol j <;> simp [hp] at h1

/-- Whenever `m j < τ`, the micro-step assignment at `varKey m j` lies polarity-below
`alphaSweep pol m τ`. -/
theorem microAssign_polLeOn_alphaSweep (supp : Finset (Fin n)) (pol : Fin n → Bool)
    (m : Fin n → Int) {j : Fin n} {τ : Int} (h : m j < τ) :
    PolLeOn supp pol (microAssign pol m (varKey m j)) (alphaSweep pol m τ) := by
  intro j' _ h1
  unfold microAssign at h1
  unfold alphaSweep
  by_cases hle : varKey m j' ≤ varKey m j
  · simp [lt_of_le_of_lt (fst_le_of_varKey_le hle) h]
  · simp only [hle, ↓reduceIte] at h1
    cases hp : pol j' <;> simp [hp] at h1

/-- If every coordinate in `supp` with `m j' < τ` satisfies `varKey m j' ≤ v`, then
`alphaSweep pol m τ` lies polarity-below `microAssign pol m v`. -/
theorem alphaSweep_polLeOn_microAssign (supp : Finset (Fin n)) (pol : Fin n → Bool)
    (m : Fin n → Int) {τ : Int} {v : Lex (Int × Fin n)}
    (h : ∀ j' ∈ supp, m j' < τ → varKey m j' ≤ v) :
    PolLeOn supp pol (alphaSweep pol m τ) (microAssign pol m v) := by
  intro j' hj' h1
  unfold alphaSweep at h1
  unfold microAssign
  by_cases hlt : m j' < τ
  · simp [h j' hj' hlt]
  · simp only [hlt, ↓reduceIte] at h1
    cases hp : pol j' <;> simp [hp] at h1

/-- The set of support coordinates `j` at whose micro-step `f` has already reached `true`. -/
def triggerSet (f : GenMonotoneFn n) (m : Fin n → Int) : Finset (Fin n) :=
  f.supp.filter fun j => f.eval (microAssign f.pol m (varKey m j)) = true

/-- Membership characterization of `triggerSet`. -/
@[simp] theorem mem_triggerSet {f : GenMonotoneFn n} {m : Fin n → Int} {j : Fin n} :
    j ∈ triggerSet f m ↔ j ∈ f.supp ∧ f.eval (microAssign f.pol m (varKey m j)) = true := by
  simp [triggerSet]

/-- If `f` is non-constant, then `triggerSet f m` is nonempty (its lexicographically largest
support coordinate triggers `f`). -/
theorem triggerSet_nonempty_of_nonConst (f : GenMonotoneFn n) (m : Fin n → Int)
    (hd : f.eval (allDown f.pol) = false) (hu : f.eval (allUp f.pol) = true) :
    (triggerSet f m).Nonempty := by
  have hsupp : f.supp.Nonempty := f.supp_nonempty_of_nonConst hd hu
  obtain ⟨jMax, hjMax_mem, hjMax_ge⟩ := Finset.exists_max_image f.supp (varKey m) hsupp
  refine ⟨jMax, mem_triggerSet.mpr ⟨hjMax_mem, ?_⟩⟩
  have hEq : f.eval (microAssign f.pol m (varKey m jMax)) = f.eval (allUp f.pol) := by
    apply f.eval_congr
    intro j hj
    unfold microAssign allUp
    simp [hjMax_ge j hj]
  rw [hEq, hu]

/-- If `f` is identically `false` (i.e., `f.eval (allUp f.pol) = false`), then `triggerSet f m`
is empty. -/
theorem triggerSet_empty_of_allUp_false (f : GenMonotoneFn n) (m : Fin n → Int)
    (hu : f.eval (allUp f.pol) = false) : triggerSet f m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  have htrue := (mem_triggerSet.mp hj).2
  have hfalse := f.eval_eq_false_of_allUp hu (microAssign f.pol m (varKey m j))
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-- The unique jump pair `(t*, j*)` of `f` along thresholds `m`: returns `none` if `f` is
constant, and `some (m j*, j*)` where `j*` is the lexicographically first triggering variable
when `f` is non-constant. -/
def jumpPairOpt (f : GenMonotoneFn n) (m : Fin n → Int) : Option (Int × Fin n) :=
  if f.eval (allDown f.pol) = true then none
  else if h : ((triggerSet f m).image (varKey m)).Nonempty then
    some (ofLex (((triggerSet f m).image (varKey m)).min' h))
  else none

/-- `jumpPairOpt` returns `none` when `f` is identically `true`. -/
theorem jumpPairOpt_eq_none_of_allDown_true (f : GenMonotoneFn n) (m : Fin n → Int)
    (hd : f.eval (allDown f.pol) = true) : jumpPairOpt f m = none := by
  simp [jumpPairOpt, hd]

/-- `jumpPairOpt` returns `none` when `f` is identically `false`. -/
theorem jumpPairOpt_eq_none_of_allUp_false (f : GenMonotoneFn n) (m : Fin n → Int)
    (hu : f.eval (allUp f.pol) = false) : jumpPairOpt f m = none := by
  unfold jumpPairOpt
  split_ifs with hd hne
  · rfl
  · exfalso
    rw [triggerSet_empty_of_allUp_false f m hu, Finset.image_empty] at hne
    exact Finset.not_nonempty_empty hne
  · rfl

/-- Specification of `jumpPairOpt f m = some (t*, j*)`: `f` is non-constant, `t* = m j*`,
`j* ∈ triggerSet f m`, and `j*` minimizes `varKey m` over `triggerSet f m`. -/
theorem jumpPairOpt_spec {f : GenMonotoneFn n} {m : Fin n → Int} {tStar : Int} {jStar : Fin n}
    (h : jumpPairOpt f m = some (tStar, jStar)) :
    f.eval (allDown f.pol) = false ∧
    tStar = m jStar ∧
    jStar ∈ f.supp ∧
    f.eval (microAssign f.pol m (varKey m jStar)) = true ∧
    ∀ j ∈ f.supp, varKey m j < varKey m jStar →
      f.eval (microAssign f.pol m (varKey m j)) = false := by
  unfold jumpPairOpt at h
  cases hd : f.eval (allDown f.pol) with
  | true =>
    simp [hd] at h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hne : ((triggerSet f m).image (varKey m)).Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
      set vMin := ((triggerSet f m).image (varKey m)).min' hne
      have hvMem : vMin ∈ (triggerSet f m).image (varKey m) := Finset.min'_mem _ hne
      obtain ⟨j0, hj0_trig, hj0_eq⟩ := Finset.mem_image.mp hvMem
      have hof : ofLex vMin = (m j0, j0) := by
        rw [← hj0_eq]
        rfl
      rw [hof] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨hj0_supp, hj0_eval⟩ := mem_triggerSet.mp hj0_trig
      refine ⟨rfl, rfl, hj0_supp, hj0_eval, ?_⟩
      intro j hj_supp hlt
      cases hev : f.eval (microAssign f.pol m (varKey m j)) with
      | false => rfl
      | true =>
        exfalso
        have hj_img : varKey m j ∈ (triggerSet f m).image (varKey m) :=
          Finset.mem_image.mpr ⟨j, mem_triggerSet.mpr ⟨hj_supp, hev⟩, rfl⟩
        have hle : vMin ≤ varKey m j := Finset.min'_le _ _ hj_img
        rw [← hj0_eq] at hle
        exact not_lt_of_ge hle hlt
    · simp [hne] at h

/-- Characterization of `jumpPairOpt` when `f` is non-constant: it returns `some (m j*, j*)` for
some `j*`. -/
theorem jumpPairOpt_isSome_of_nonConst (f : GenMonotoneFn n) (m : Fin n → Int)
    (hd : f.eval (allDown f.pol) = false) (hu : f.eval (allUp f.pol) = true) :
    ∃ tStar jStar, jumpPairOpt f m = some (tStar, jStar) := by
  have hne : ((triggerSet f m).image (varKey m)).Nonempty :=
    (triggerSet_nonempty_of_nonConst f m hd hu).image (varKey m)
  refine ⟨(ofLex (((triggerSet f m).image (varKey m)).min' hne)).1,
    (ofLex (((triggerSet f m).image (varKey m)).min' hne)).2, ?_⟩
  unfold jumpPairOpt
  simp [hd, hne]

/-- Uniqueness of the lexicographic jump variable: if `j0 ∈ f.supp` triggers `f` and no strictly
smaller key in `f.supp` triggers `f` (with `f(allDown) = false`), then
`jumpPairOpt f m = some (m j0, j0)`. -/
theorem jumpPairOpt_eq_some_of_min {f : GenMonotoneFn n} {m : Fin n → Int} {j0 : Fin n}
    (hd : f.eval (allDown f.pol) = false)
    (hj0_supp : j0 ∈ f.supp)
    (hj0_true : f.eval (microAssign f.pol m (varKey m j0)) = true)
    (hmin : ∀ j ∈ f.supp, varKey m j < varKey m j0 →
      f.eval (microAssign f.pol m (varKey m j)) = false) :
    jumpPairOpt f m = some (m j0, j0) := by
  have hj0_trig : j0 ∈ triggerSet f m := mem_triggerSet.mpr ⟨hj0_supp, hj0_true⟩
  have hne : ((triggerSet f m).image (varKey m)).Nonempty :=
    ⟨varKey m j0, Finset.mem_image.mpr ⟨j0, hj0_trig, rfl⟩⟩
  have hvEq : ((triggerSet f m).image (varKey m)).min' hne = varKey m j0 := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j0, hj0_trig, rfl⟩)
    · apply Finset.le_min'
      intro v hv
      obtain ⟨j, hj_trig, rfl⟩ := Finset.mem_image.mp hv
      by_contra hnot
      rw [not_le] at hnot
      obtain ⟨hj_supp, hj_true⟩ := mem_triggerSet.mp hj_trig
      have hj_false := hmin j hj_supp hnot
      rw [hj_false] at hj_true
      exact Bool.noConfusion hj_true
  unfold jumpPairOpt
  simp only [hd, Bool.false_eq_true, ↓reduceIte, hne, hvEq]
  rfl

/-- **Fundamental threshold-sweep equivalence (`eval_alphaSweep_iff_lt`).** If
`jumpPairOpt f m = some (t*, j*)`, then for every integer threshold `τ`,
`f.eval (alphaSweep f.pol m τ) = true ↔ t* < τ`. -/
theorem eval_alphaSweep_iff_lt {f : GenMonotoneFn n} {m : Fin n → Int}
    {tStar : Int} {jStar : Fin n} (h : jumpPairOpt f m = some (tStar, jStar)) (τ : Int) :
    f.eval (alphaSweep f.pol m τ) = true ↔ tStar < τ := by
  obtain ⟨hd, rfl, _, hjStar_true, hjStar_min⟩ := jumpPairOpt_spec h
  constructor
  · intro heval
    by_contra hnot
    rw [not_lt] at hnot
    let S := f.supp.filter fun j => m j < τ
    by_cases hS : S.Nonempty
    · obtain ⟨j0, hj0_mem, hj0_ge⟩ := Finset.exists_max_image S (varKey m) hS
      have hj0_supp : j0 ∈ f.supp := (Finset.mem_filter.mp hj0_mem).1
      have hj0_lt : m j0 < τ := (Finset.mem_filter.mp hj0_mem).2
      have hkey_lt : varKey m j0 < varKey m jStar := by
        rw [varKey_lt_iff]
        exact Or.inl (lt_of_lt_of_le hj0_lt hnot)
      have hfalse := hjStar_min j0 hj0_supp hkey_lt
      have hle : PolLeOn f.supp f.pol (alphaSweep f.pol m τ)
          (microAssign f.pol m (varKey m j0)) := by
        apply alphaSweep_polLeOn_microAssign
        intro j' hj' hlt'
        exact hj0_ge j' (Finset.mem_filter.mpr ⟨hj', hlt'⟩)
      have hcontr := f.mono _ _ hle heval
      rw [hfalse] at hcontr
      exact Bool.noConfusion hcontr
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hEq : f.eval (alphaSweep f.pol m τ) = f.eval (allDown f.pol) := by
        apply f.eval_congr
        intro j hj
        have hnotlt : ¬ m j < τ := by
          intro hlt
          have hmem : j ∈ S := Finset.mem_filter.mpr ⟨hj, hlt⟩
          rw [hS] at hmem
          exact Finset.notMem_empty j hmem
        simp [alphaSweep, allDown, hnotlt]
      rw [hEq, hd] at heval
      exact Bool.noConfusion heval
  · intro hlt
    exact f.mono _ _ (microAssign_polLeOn_alphaSweep f.supp f.pol m hlt) hjStar_true

/-- **Window transition equivalence (`alphaSweep_nonConst_iff`).** For any generalized monotone
function `f`, thresholds `m`, and integers `t, H`, `f` transitions from `false` at `t` to `true`
at `t + H` iff `jumpPairOpt f m = some (t*, j*)` with `t ≤ t* < t + H`. -/
theorem alphaSweep_nonConst_iff (f : GenMonotoneFn n) (m : Fin n → Int) (t H : Int) :
    (f.eval (alphaSweep f.pol m t) = false ∧ f.eval (alphaSweep f.pol m (t + H)) = true) ↔
      ∃ tStar jStar, jumpPairOpt f m = some (tStar, jStar) ∧ t ≤ tStar ∧ tStar < t + H := by
  constructor
  · rintro ⟨hf, ht⟩
    have hd : f.eval (allDown f.pol) = false := by
      cases h : f.eval (allDown f.pol) with
      | false => rfl
      | true =>
        have := f.eval_eq_true_of_allDown h (alphaSweep f.pol m t)
        rw [hf] at this
        exact Bool.noConfusion this
    have hu : f.eval (allUp f.pol) = true := by
      cases h : f.eval (allUp f.pol) with
      | true => rfl
      | false =>
        have := f.eval_eq_false_of_allUp h (alphaSweep f.pol m (t + H))
        rw [ht] at this
        exact Bool.noConfusion this
    obtain ⟨tStar, jStar, hjump⟩ := jumpPairOpt_isSome_of_nonConst f m hd hu
    refine ⟨tStar, jStar, hjump, ?_, ?_⟩
    · by_contra hnot
      rw [not_le] at hnot
      have := (eval_alphaSweep_iff_lt hjump t).mpr hnot
      rw [hf] at this
      exact Bool.noConfusion this
    · exact (eval_alphaSweep_iff_lt hjump (t + H)).mp ht
  · rintro ⟨tStar, jStar, hjump, hle, hlt⟩
    constructor
    · cases hf : f.eval (alphaSweep f.pol m t) with
      | false => rfl
      | true =>
        have := (eval_alphaSweep_iff_lt hjump t).mp hf
        exact absurd this (not_lt_of_ge hle)
    · exact (eval_alphaSweep_iff_lt hjump (t + H)).mpr hlt

end MonotoneSweep

/-! ## Section 2: Extended Thresholds and the Three-Case Jump Dichotomy -/

section JumpDichotomy

variable {n : Nat}

/-- Extended jump threshold of a generalized monotone function along `m`: either identically
`true` (`-∞`), a finite integer jump threshold `z`, or identically `false` (`+∞`). -/
inductive ExtThresh : Type where
  -- Function is identically `true`.
  | alwaysTrue : ExtThresh
  -- Function transitions from `false` to `true` across `z`.
  | finite : Int → ExtThresh
  -- Function is identically `false`.
  | alwaysFalse : ExtThresh
  deriving DecidableEq

/-- The extended jump threshold of `f` along thresholds `m`. -/
def jumpThresh (f : GenMonotoneFn n) (m : Fin n → Int) : ExtThresh :=
  if f.eval (allDown f.pol) = true then .alwaysTrue
  else match jumpPairOpt f m with
    | some (tStar, _) => .finite tStar
    | none => .alwaysFalse

/-- Evaluation of `alphaSweep` when `jumpThresh f m = .alwaysTrue`. -/
theorem eval_alphaSweep_of_alwaysTrue {f : GenMonotoneFn n} {m : Fin n → Int}
    (h : jumpThresh f m = .alwaysTrue) (τ : Int) :
    f.eval (alphaSweep f.pol m τ) = true := by
  unfold jumpThresh at h
  split_ifs at h with hd
  · exact f.eval_eq_true_of_allDown hd _
  · cases hopt : jumpPairOpt f m <;> simp [hopt] at h

/-- Evaluation of `alphaSweep` when `jumpThresh f m = .alwaysFalse`. -/
theorem eval_alphaSweep_of_alwaysFalse {f : GenMonotoneFn n} {m : Fin n → Int}
    (h : jumpThresh f m = .alwaysFalse) (τ : Int) :
    f.eval (alphaSweep f.pol m τ) = false := by
  unfold jumpThresh at h
  cases hd : f.eval (allDown f.pol) with
  | true =>
    simp [hd] at h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    cases hopt : jumpPairOpt f m with
    | some p => simp [hopt] at h
    | none =>
      cases hu : f.eval (allUp f.pol) with
      | false => exact f.eval_eq_false_of_allUp hu _
      | true =>
        exfalso
        obtain ⟨tStar, jStar, hsome⟩ := jumpPairOpt_isSome_of_nonConst f m hd hu
        rw [hopt] at hsome
        cases hsome

/-- Evaluation of `alphaSweep` when `jumpThresh f m = .finite z`. -/
theorem eval_alphaSweep_of_finite {f : GenMonotoneFn n} {m : Fin n → Int} {z : Int}
    (h : jumpThresh f m = .finite z) (τ : Int) :
    f.eval (alphaSweep f.pol m τ) = true ↔ z < τ := by
  unfold jumpThresh at h
  cases hd : f.eval (allDown f.pol) with
  | true =>
    simp [hd] at h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    cases hopt : jumpPairOpt f m with
    | none => simp [hopt] at h
    | some p =>
      rcases p with ⟨tStar, jStar⟩
      simp only [hopt, ExtThresh.finite.injEq] at h
      subst h
      exact eval_alphaSweep_iff_lt hopt τ

/-- `jumpThresh f m` depends only on the values of `m` on `f.supp`. -/
theorem jumpThresh_congr (f : GenMonotoneFn n) {m₁ m₂ : Fin n → Int}
    (h : ∀ j ∈ f.supp, m₁ j = m₂ j) : jumpThresh f m₁ = jumpThresh f m₂ := by
  have halpha : ∀ τ : Int,
      f.eval (alphaSweep f.pol m₁ τ) = f.eval (alphaSweep f.pol m₂ τ) := by
    intro τ
    apply f.eval_congr
    intro j hj
    simp [alphaSweep, h j hj]
  cases h1 : jumpThresh f m₁ with
  | alwaysTrue =>
    cases h2 : jumpThresh f m₂ with
    | alwaysTrue => rfl
    | alwaysFalse =>
      have a := eval_alphaSweep_of_alwaysTrue h1 0
      have b := eval_alphaSweep_of_alwaysFalse h2 0
      rw [halpha 0, b] at a
      exact Bool.noConfusion a
    | finite z =>
      have a := eval_alphaSweep_of_alwaysTrue h1 z
      have b := (eval_alphaSweep_of_finite h2 z).mp (by rw [← halpha z]; exact a)
      exact absurd b (lt_irrefl z)
  | alwaysFalse =>
    cases h2 : jumpThresh f m₂ with
    | alwaysFalse => rfl
    | alwaysTrue =>
      have a := eval_alphaSweep_of_alwaysFalse h1 0
      have b := eval_alphaSweep_of_alwaysTrue h2 0
      rw [halpha 0, b] at a
      exact Bool.noConfusion a
    | finite z =>
      have a := eval_alphaSweep_of_alwaysFalse h1 (z + 1)
      have b := (eval_alphaSweep_of_finite h2 (z + 1)).mpr (by omega)
      rw [halpha (z + 1), b] at a
      exact Bool.noConfusion a
  | finite z1 =>
    cases h2 : jumpThresh f m₂ with
    | alwaysTrue =>
      have b := eval_alphaSweep_of_alwaysTrue h2 z1
      have a := (eval_alphaSweep_of_finite h1 z1).mp (by rw [halpha z1]; exact b)
      exact absurd a (lt_irrefl z1)
    | alwaysFalse =>
      have b := eval_alphaSweep_of_alwaysFalse h2 (z1 + 1)
      have a := (eval_alphaSweep_of_finite h1 (z1 + 1)).mpr (by omega)
      rw [halpha (z1 + 1), b] at a
      exact Bool.noConfusion a
    | finite z2 =>
      congr 1
      have h12 : z1 < z2 + 1 := (eval_alphaSweep_of_finite h1 (z2 + 1)).mp
        (by rw [halpha (z2 + 1)]; exact (eval_alphaSweep_of_finite h2 (z2 + 1)).mpr (by omega))
      have h21 : z2 < z1 + 1 := (eval_alphaSweep_of_finite h2 (z1 + 1)).mp
        (by rw [← halpha (z1 + 1)]; exact (eval_alphaSweep_of_finite h1 (z1 + 1)).mpr (by omega))
      omega

/-- For `τ ≤ m i`, coordinate `i` in `alphaSweep f.pol m τ` is downward, so `f` agrees with
`f.fixCoord i !(f.pol i)`. -/
theorem eval_alphaSweep_eq_fixDown (f : GenMonotoneFn n) (m : Fin n → Int) (i : Fin n)
    {τ : Int} (h : τ ≤ m i) :
    f.eval (alphaSweep f.pol m τ) =
      (f.fixCoord i !(f.pol i)).eval (alphaSweep f.pol m τ) := by
  simp only [GenMonotoneFn.fixCoord_eval]
  apply f.eval_congr
  intro j _
  by_cases hji : j = i
  · subst hji
    simp [alphaSweep, not_lt_of_ge h]
  · simp [Function.update_of_ne hji]

/-- For `m i < τ`, coordinate `i` in `alphaSweep f.pol m τ` is upward, so `f` agrees with
`f.fixCoord i (f.pol i)`. -/
theorem eval_alphaSweep_eq_fixUp (f : GenMonotoneFn n) (m : Fin n → Int) (i : Fin n)
    {τ : Int} (h : m i < τ) :
    f.eval (alphaSweep f.pol m τ) =
      (f.fixCoord i (f.pol i)).eval (alphaSweep f.pol m τ) := by
  simp only [GenMonotoneFn.fixCoord_eval]
  apply f.eval_congr
  intro j _
  by_cases hji : j = i
  · subst hji
    simp [alphaSweep, h]
  · simp [Function.update_of_ne hji]

/-- Helper: when `f` has a finite jump pair, `f.fixCoord i (f.pol i)` cannot be identically
`false`. -/
theorem fixUp_jumpThresh_ne_alwaysFalse {f : GenMonotoneFn n} {m : Fin n → Int}
    {tStar : Int} {jStar : Fin n} (h : jumpPairOpt f m = some (tStar, jStar)) (i : Fin n) :
    jumpThresh (f.fixCoord i (f.pol i)) m ≠ .alwaysFalse := by
  intro hfalse
  let τ := max (tStar + 1) (m i + 1)
  have ht1 : tStar < τ := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have ht2 : m i < τ := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have htrue := (eval_alphaSweep_iff_lt h τ).mpr ht1
  rw [eval_alphaSweep_eq_fixUp f m i ht2] at htrue
  have hf := eval_alphaSweep_of_alwaysFalse hfalse τ
  rw [GenMonotoneFn.fixCoord_pol] at hf
  rw [hf] at htrue
  exact Bool.noConfusion htrue

/-- Helper: when `f` has a finite jump pair, `f.fixCoord i !(f.pol i)` cannot be identically
`true`. -/
theorem fixDown_jumpThresh_ne_alwaysTrue {f : GenMonotoneFn n} {m : Fin n → Int}
    {tStar : Int} {jStar : Fin n} (h : jumpPairOpt f m = some (tStar, jStar)) (i : Fin n) :
    jumpThresh (f.fixCoord i !(f.pol i)) m ≠ .alwaysTrue := by
  intro htrue
  let τ := min tStar (m i)
  have ht1 : τ ≤ tStar := min_le_left _ _
  have ht2 : τ ≤ m i := min_le_right _ _
  have hfalse : f.eval (alphaSweep f.pol m τ) = false := by
    cases hev : f.eval (alphaSweep f.pol m τ) with
    | false => rfl
    | true => exact absurd ((eval_alphaSweep_iff_lt h τ).mp hev) (not_lt_of_ge ht1)
  rw [eval_alphaSweep_eq_fixDown f m i ht2] at hfalse
  have ht := eval_alphaSweep_of_alwaysTrue htrue τ
  rw [GenMonotoneFn.fixCoord_pol] at ht
  rw [ht] at hfalse
  exact Bool.noConfusion hfalse

/-- **Three-case jump dichotomy (`jumpPairOpt_cases_of_ne`).** Fix `i ∈ f.supp` and thresholds `m`.
Let `t1 := jumpThresh (f.fixCoord i (f.pol i)) m` and `t0 := jumpThresh (f.fixCoord i !(f.pol i)) m`.
If `jumpPairOpt f m = some (t*, j*)` and `j* ≠ i`, then `m i` cannot lie strictly between `t1`
and `t0`: one of the four outer or boundary cases must hold. -/
theorem jumpPairOpt_cases_of_ne {f : GenMonotoneFn n} {m : Fin n → Int} {i : Fin n}
    (hi : i ∈ f.supp) {tStar : Int} {jStar : Fin n}
    (hjump : jumpPairOpt f m = some (tStar, jStar)) (hne : jStar ≠ i) :
    let t1 := jumpThresh (f.fixCoord i (f.pol i)) m
    let t0 := jumpThresh (f.fixCoord i !(f.pol i)) m
    (∃ a : Int, t1 = .finite a ∧ m i < a ∧ tStar = a) ∨
    (∃ a : Int, t1 = .finite a ∧ m i = a) ∨
    (∃ b : Int, t0 = .finite b ∧ m i = b) ∨
    (∃ b : Int, t0 = .finite b ∧ b < m i ∧ tStar = b) := by
  intro t1 t0
  have ht1_ne : t1 ≠ .alwaysFalse := fixUp_jumpThresh_ne_alwaysFalse hjump i
  have ht0_ne : t0 ≠ .alwaysTrue := fixDown_jumpThresh_ne_alwaysTrue hjump i
  -- Check whether `m i` lies strictly above `t1`.
  have hGtT1_or : (∀ τ : Int, m i ≤ τ → (f.fixCoord i (f.pol i)).eval (alphaSweep f.pol m τ) = true) ∨
      (∃ a : Int, t1 = .finite a ∧ m i ≤ a) := by
    cases ht1 : t1 with
    | alwaysFalse => exact absurd ht1 ht1_ne
    | alwaysTrue =>
      left
      intro τ _
      have := eval_alphaSweep_of_alwaysTrue ht1 τ
      simpa using this
    | finite a =>
      by_cases hlt : a < m i
      · left
        intro τ hτ
        have := (eval_alphaSweep_of_finite ht1 τ).mpr (lt_of_lt_of_le hlt hτ)
        simpa using this
      · right
        exact ⟨a, rfl, le_of_not_gt hlt⟩
  -- Check whether `m i` lies strictly below `t0`.
  have hLtT0_or : (∀ τ : Int, τ ≤ m i + 1 →
        (f.fixCoord i !(f.pol i)).eval (alphaSweep f.pol m τ) = false) ∨
      (∃ b : Int, t0 = .finite b ∧ b ≤ m i) := by
    cases ht0 : t0 with
    | alwaysTrue => exact absurd ht0 ht0_ne
    | alwaysFalse =>
      left
      intro τ _
      have := eval_alphaSweep_of_alwaysFalse ht0 τ
      simpa using this
    | finite b =>
      by_cases hlt : m i < b
      · left
        intro τ hτ
        cases hev : (f.fixCoord i !(f.pol i)).eval (alphaSweep f.pol m τ) with
        | false => rfl
        | true =>
          have hblt : b < τ := (eval_alphaSweep_of_finite ht0 τ).mp (by simpa using hev)
          omega
      · right
        exact ⟨b, rfl, le_of_not_gt hlt⟩
  rcases hGtT1_or with hGt1 | ⟨a, ha_eq, ha_le⟩
  · rcases hLtT0_or with hLt0 | ⟨b, hb_eq, hb_le⟩
    · -- Strict interior: prove `jStar = i`, contradicting `hne`.
      exfalso
      have hd : f.eval (allDown f.pol) = false := (jumpPairOpt_spec hjump).1
      -- Step 1: `i` triggers `f` at `varKey m i`.
      have hi_trig : f.eval (microAssign f.pol m (varKey m i)) = true := by
        have hup : (f.fixCoord i (f.pol i)).eval (alphaSweep f.pol m (m i)) = true :=
          hGt1 (m i) le_rfl
        simp only [GenMonotoneFn.fixCoord_eval] at hup
        apply f.mono _ _ _ hup
        intro j _ hj
        by_cases hji : j = i
        · subst hji
          simp [microAssign]
        · rw [Function.update_of_ne hji] at hj
          unfold alphaSweep at hj
          unfold microAssign
          by_cases hlt : m j < m i
          · have hle : varKey m j ≤ varKey m i := (varKey_le_iff m j i).mpr (Or.inl hlt)
            simp [hle]
          · simp only [hlt, ↓reduceIte] at hj
            cases hp : f.pol j <;> simp [hp] at hj
      -- Step 2: every `j ∈ f.supp` with `varKey m j < varKey m i` evaluates to `false`.
      have hi_min : ∀ j ∈ f.supp, varKey m j < varKey m i →
          f.eval (microAssign f.pol m (varKey m j)) = false := by
        intro j _ hkey_lt
        have hdown : (f.fixCoord i !(f.pol i)).eval (alphaSweep f.pol m (m i + 1)) = false :=
          hLt0 (m i + 1) le_rfl
        simp only [GenMonotoneFn.fixCoord_eval] at hdown
        apply f.mono_false _ hdown
        intro j' _ hj'
        by_cases hji' : j' = i
        · rw [hji'] at hj'
          unfold microAssign at hj'
          have hnotle : ¬ varKey m i ≤ varKey m j := not_le_of_gt hkey_lt
          simp only [hnotle, ↓reduceIte] at hj'
          cases hp : f.pol i <;> simp [hp] at hj'
        · rw [Function.update_of_ne hji']
          unfold microAssign at hj'
          unfold alphaSweep
          by_cases hle : varKey m j' ≤ varKey m j
          · have hm_le : m j' ≤ m i :=
              le_trans (fst_le_of_varKey_le hle) (fst_le_of_varKey_le (le_of_lt hkey_lt))
            have hlt : m j' < m i + 1 := by omega
            simp [hlt]
          · simp only [hle, ↓reduceIte] at hj'
            cases hp : f.pol j' <;> simp [hp] at hj'
      have hEq : jumpPairOpt f m = some (m i, i) :=
        jumpPairOpt_eq_some_of_min hd hi hi_trig hi_min
      rw [hjump] at hEq
      exact hne (Prod.mk.inj (Option.some.inj hEq)).2
    · -- Outer/boundary case for `t0`: `b ≤ m i`.
      rcases lt_or_eq_of_le hb_le with hlt | heq
      · right; right; right
        refine ⟨b, hb_eq, hlt, ?_⟩
        -- At `τ = b ≤ m i`: `f(alpha b) = false`, so `b ≤ tStar`.
        have hle1 : b ≤ tStar := by
          by_contra hnot
          rw [not_le] at hnot
          have htrue := (eval_alphaSweep_iff_lt hjump b).mpr hnot
          rw [eval_alphaSweep_eq_fixDown f m i (le_of_lt hlt)] at htrue
          have hltb := (eval_alphaSweep_of_finite hb_eq b).mp (by simpa using htrue)
          exact lt_irrefl b hltb
        -- At `τ = b + 1 ≤ m i`: `f(alpha (b + 1)) = true`, so `tStar < b + 1`.
        have hle2 : tStar < b + 1 := by
          apply (eval_alphaSweep_iff_lt hjump (b + 1)).mp
          rw [eval_alphaSweep_eq_fixDown f m i (by omega)]
          have := (eval_alphaSweep_of_finite hb_eq (b + 1)).mpr (by omega)
          simpa using this
        omega
      · right; right; left
        exact ⟨b, hb_eq, heq.symm⟩
  · -- Outer/boundary case for `t1`: `m i ≤ a`.
    rcases lt_or_eq_of_le ha_le with hlt | heq
    · left
      refine ⟨a, ha_eq, hlt, ?_⟩
      -- At `τ = a > m i`: `f(alpha a) = false`, so `a ≤ tStar`.
      have hle1 : a ≤ tStar := by
        by_contra hnot
        rw [not_le] at hnot
        have htrue := (eval_alphaSweep_iff_lt hjump a).mpr hnot
        rw [eval_alphaSweep_eq_fixUp f m i hlt] at htrue
        have hlta := (eval_alphaSweep_of_finite ha_eq a).mp (by simpa using htrue)
        exact lt_irrefl a hlta
      -- At `τ = a + 1 > m i`: `f(alpha (a + 1)) = true`, so `tStar < a + 1`.
      have hle2 : tStar < a + 1 := by
        apply (eval_alphaSweep_iff_lt hjump (a + 1)).mp
        rw [eval_alphaSweep_eq_fixUp f m i (by omega)]
        have := (eval_alphaSweep_of_finite ha_eq (a + 1)).mpr (by omega)
        simpa using this
      omega
    · right; left
      exact ⟨a, ha_eq, heq⟩

end JumpDichotomy

/-! ## Section 3: Exact Finite Interval-Overlap Counting Lemma -/

section OverlapCounting

/-- Extract the integer value of a finite `ExtThresh` (defaulting to `0` for `alwaysTrue`/`alwaysFalse`). -/
def ExtThresh.getInt : ExtThresh → Int
  | .finite z => z
  | _ => 0

/-- Helper: integer difference `z - t` in `[0, H)` converts to a `Fin H` preserving exact value. -/
private theorem toNat_lt_of_int_bounds {t z : Int} {H : Nat} (hle : t ≤ z) (hlt : z < t + H) :
    (z - t).toNat < H := by
  omega

/-- **Abstract 4-branch interval-overlap counting bound (`bad_pair_card_le_general`).**
Let `m : Fin M → Int` be injective and let `P : Fin R → Fin M → Prop` hold only when
`m u` and `tStar u` both lie inside `[t, t + H)` and one of the four outer/boundary conditions
relative to fixed `t1, t0 : ExtThresh` holds. Then the number of pairs `(t, u)` satisfying `P` is
at most `H * (H + 1)`. -/
theorem bad_pair_card_le_general {R M H : Nat}
    (m : Fin M → Int) (hm : Function.Injective m)
    (tStar : Fin M → Option Int) (t1 t0 : ExtThresh)
    (P : Fin R → Fin M → Prop) [DecidablePred fun p : Fin R × Fin M => P p.1 p.2]
    (hcases : ∀ (t : Fin R) (u : Fin M), P t u →
      (∃ a : Int, t1 = .finite a ∧ m u < a ∧ tStar u = some a) ∨
      (∃ a : Int, t1 = .finite a ∧ m u = a) ∨
      (∃ b : Int, t0 = .finite b ∧ m u = b) ∨
      (∃ b : Int, t0 = .finite b ∧ b < m u ∧ tStar u = some b))
    (hwin : ∀ (t : Fin R) (u : Fin M), P t u →
      ((t.val : Int) ≤ m u ∧ m u < (t.val : Int) + H) ∧
      (∃ ts : Int, tStar u = some ts ∧ (t.val : Int) ≤ ts ∧ ts < (t.val : Int) + H)) :
    (Finset.univ.filter fun p : Fin R × Fin M => P p.1 p.2).card ≤ H * (H + 1) := by
  classical
  let S := Finset.univ.filter fun p : Fin R × Fin M => P p.1 p.2
  have hcardTarget : (Finset.univ : Finset ((Fin H × Fin H) ⊕ Fin H)).card = H * (H + 1) := by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← hcardTarget]
  by_cases hH : H = 0
  · subst hH
    have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hw := (hwin p.1 p.2 (Finset.mem_filter.mp hp).2).1
      omega
    change S.card ≤ _
    rw [hSempty]
    simp
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    let a0 : Int := t1.getInt
    let b0 : Int := t0.getInt
    let C1 : Fin M → Prop := fun u => t1 = .finite a0 ∧ m u < a0 ∧ tStar u = some a0
    let C4 : Fin M → Prop := fun u => t0 = .finite b0 ∧ b0 < m u ∧ tStar u = some b0
    let C2 : Fin M → Prop := fun u => t1 = .finite a0 ∧ m u = a0
    let C3 : Fin M → Prop := fun u => t0 = .finite b0 ∧ m u = b0
    have hcases' : ∀ (t : Fin R) (u : Fin M), P t u → C1 u ∨ C4 u ∨ C2 u ∨ C3 u := by
      intro t u hp
      rcases hcases t u hp with ⟨a, ha1, ha2, ha3⟩ | ⟨a, ha1, ha2⟩ | ⟨b, hb1, hb2⟩ | ⟨b, hb1, hb2, hb3⟩
      · have hEq : a0 = a := by simp [a0, ha1, ExtThresh.getInt]
        left; exact ⟨by rw [hEq]; exact ha1, by rw [hEq]; exact ha2, by rw [hEq]; exact ha3⟩
      · have hEq : a0 = a := by simp [a0, ha1, ExtThresh.getInt]
        right; right; left; exact ⟨by rw [hEq]; exact ha1, by rw [hEq]; exact ha2⟩
      · have hEq : b0 = b := by simp [b0, hb1, ExtThresh.getInt]
        right; right; right; exact ⟨by rw [hEq]; exact hb1, by rw [hEq]; exact hb2⟩
      · have hEq : b0 = b := by simp [b0, hb1, ExtThresh.getInt]
        right; left; exact ⟨by rw [hEq]; exact hb1, by rw [hEq]; exact hb2, by rw [hEq]; exact hb3⟩
    -- Define the 4-branch map `φ : Fin R × Fin M → (Fin H × Fin H) ⊕ Fin H`.
    -- Branch 1 (`C1`): `inl (m u - t, a0 - t)` with `x < y`.
    -- Branch 4 (`C4`): `inl (m u - t, b0 - t)` with `y < x`.
    -- Branch 2 (`C2`): `inl (a0 - t, a0 - t)` with `x = y`.
    -- Branch 3 (`C3`): `inr (b0 - t)`.
    let mkFin : (t z : Int) → t ≤ z → z < t + H → Fin H :=
      fun t z hle hlt => ⟨(z - t).toNat, toNat_lt_of_int_bounds hle hlt⟩
    let φ : Fin R × Fin M → (Fin H × Fin H) ⊕ Fin H := fun p =>
      if hp : P p.1 p.2 then
        let t : Int := (p.1.val : Int)
        let hw := hwin p.1 p.2 hp
        if h1 : C1 p.2 then
          have ha : t ≤ a0 ∧ a0 < t + H := by
            obtain ⟨ts, hts, hle, hlt⟩ := hw.2
            rw [h1.2.2] at hts
            have := Option.some.inj hts
            subst this; exact ⟨hle, hlt⟩
          Sum.inl (mkFin t (m p.2) hw.1.1 hw.1.2, mkFin t a0 ha.1 ha.2)
        else if h4 : C4 p.2 then
          have hb : t ≤ b0 ∧ b0 < t + H := by
            obtain ⟨ts, hts, hle, hlt⟩ := hw.2
            rw [h4.2.2] at hts
            have := Option.some.inj hts
            subst this; exact ⟨hle, hlt⟩
          Sum.inl (mkFin t (m p.2) hw.1.1 hw.1.2, mkFin t b0 hb.1 hb.2)
        else if h2 : C2 p.2 then
          have ha : t ≤ a0 ∧ a0 < t + H := by rw [← h2.2]; exact hw.1
          Sum.inl (mkFin t a0 ha.1 ha.2, mkFin t a0 ha.1 ha.2)
        else
          have h3 : C3 p.2 := by
            rcases hcases' p.1 p.2 hp with c1 | c4 | c2 | c3
            · exact absurd c1 h1
            · exact absurd c4 h4
            · exact absurd c2 h2
            · exact c3
          have hb : t ≤ b0 ∧ b0 < t + H := by rw [← h3.2]; exact hw.1
          Sum.inr (mkFin t b0 hb.1 hb.2)
      else Sum.inr ⟨0, hHpos⟩
    -- Prove a unified decoding specification for `φ p` whenever `p ∈ S`.
    have hspec : ∀ p ∈ S,
        (∃ x y : Fin H, φ p = Sum.inl (x, y) ∧
          ((x.val < y.val ∧ (p.1.val : Int) = a0 - y.val ∧ m p.2 = a0 - y.val + x.val) ∨
           (y.val < x.val ∧ (p.1.val : Int) = b0 - y.val ∧ m p.2 = b0 - y.val + x.val) ∨
           (x.val = y.val ∧ (p.1.val : Int) = a0 - x.val ∧ m p.2 = a0))) ∨
        (∃ x : Fin H, φ p = Sum.inr x ∧
          (p.1.val : Int) = b0 - x.val ∧ m p.2 = b0) := by
      intro p hp
      have hPp : P p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hw := hwin p.1 p.2 hPp
      dsimp only [φ]
      simp only [hPp, ↓reduceDIte]
      by_cases h1 : C1 p.2
      · simp only [h1, ↓reduceDIte]
        left
        obtain ⟨ts, hts, hle, hlt⟩ := hw.2
        rw [h1.2.2] at hts
        have hEq := Option.some.inj hts
        have ha : (p.1.val : Int) ≤ a0 ∧ a0 < (p.1.val : Int) + H := by rw [hEq]; exact ⟨hle, hlt⟩
        refine ⟨mkFin _ (m p.2) hw.1.1 hw.1.2, mkFin _ a0 ha.1 ha.2, rfl, Or.inl ?_⟩
        have hlt_m : m p.2 < a0 := h1.2.1
        dsimp only [mkFin]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · simp only [h1, ↓reduceDIte]
        by_cases h4 : C4 p.2
        · simp only [h4, ↓reduceDIte]
          left
          obtain ⟨ts, hts, hle, hlt⟩ := hw.2
          rw [h4.2.2] at hts
          have hEq := Option.some.inj hts
          have hb : (p.1.val : Int) ≤ b0 ∧ b0 < (p.1.val : Int) + H := by rw [hEq]; exact ⟨hle, hlt⟩
          refine ⟨mkFin _ (m p.2) hw.1.1 hw.1.2, mkFin _ b0 hb.1 hb.2, rfl, Or.inr (Or.inl ?_)⟩
          have hlt_m : b0 < m p.2 := h4.2.1
          dsimp only [mkFin]
          refine ⟨?_, ?_, ?_⟩ <;> omega
        · simp only [h4, ↓reduceDIte]
          by_cases h2 : C2 p.2
          · simp only [h2, ↓reduceDIte]
            left
            have ha : (p.1.val : Int) ≤ a0 ∧ a0 < (p.1.val : Int) + H := by rw [← h2.2]; exact hw.1
            refine ⟨mkFin _ a0 ha.1 ha.2, mkFin _ a0 ha.1 ha.2, rfl, Or.inr (Or.inr ?_)⟩
            have hmEq : m p.2 = a0 := h2.2
            dsimp only [mkFin]
            refine ⟨rfl, ?_, hmEq⟩
            omega
          · simp only [h2, ↓reduceDIte]
            right
            have h3 : C3 p.2 := by
              rcases hcases' p.1 p.2 hPp with c1 | c4 | c2 | c3
              · exact absurd c1 h1
              · exact absurd c4 h4
              · exact absurd c2 h2
              · exact c3
            have hb : (p.1.val : Int) ≤ b0 ∧ b0 < (p.1.val : Int) + H := by rw [← h3.2]; exact hw.1
            refine ⟨mkFin _ b0 hb.1 hb.2, rfl, ?_, h3.2⟩
            dsimp only [mkFin]
            omega
    apply Finset.card_le_card_of_injOn φ
    · intro p _
      exact Finset.mem_univ _
    · intro p hp q hq heq
      have mkEq : (p.1.val : Int) = (q.1.val : Int) → m p.2 = m q.2 → p = q := by
        intro ht hmEq
        exact Prod.ext (Fin.ext (by omega)) (hm hmEq)
      rcases hspec p hp with ⟨xp, yp, hφp, hdp⟩ | ⟨xp, hφp, htp, hmp⟩
      · rcases hspec q hq with ⟨xq, yq, hφq, hdq⟩ | ⟨xq, hφq, _, _⟩
        · rw [hφp, hφq] at heq
          have hpair := Sum.inl.inj heq
          have hx : xp = xq := (Prod.mk.inj hpair).1
          have hy : yp = yq := (Prod.mk.inj hpair).2
          subst hx; subst hy
          rcases hdp with ⟨h1, htp, hmp⟩ | ⟨h1, htp, hmp⟩ | ⟨h1, htp, hmp⟩ <;>
            rcases hdq with ⟨h2, htq, hmq⟩ | ⟨h2, htq, hmq⟩ | ⟨h2, htq, hmq⟩ <;>
            (try (exfalso; omega))
          · exact mkEq (htp.trans htq.symm) (hmp.trans hmq.symm)
          · exact mkEq (htp.trans htq.symm) (hmp.trans hmq.symm)
          · exact mkEq (htp.trans htq.symm) (hmp.trans hmq.symm)
        · rw [hφp, hφq] at heq
          cases heq
      · rcases hspec q hq with ⟨xq, yq, hφq, _⟩ | ⟨xq, hφq, htq, hmq⟩
        · rw [hφp, hφq] at heq
          cases heq
        · rw [hφp, hφq] at heq
          have hx : xp = xq := Sum.inr.inj heq
          subst hx
          exact mkEq (htp.trans htq.symm) (hmp.trans hmq.symm)

/-- **Exact counting bound for the IPS bad deletion event (`bad_pair_card_le_jump`).**
Fix a generalized monotone function `f : GenMonotoneFn n`, a support coordinate `i ∈ f.supp`,
background thresholds `mOther : Fin n → Int`, and an injective family `m : Fin M → Int` for
coordinate `i`. Setting `mOf u := Function.update mOther i (m u)`, the number of pairs
`(t, u) ∈ Fin R × Fin M` such that:
1. `t ≤ m u < t + H` (coordinate `i` lies in the width-`H` free window),
2. `f` transitions across `[t, t + H)` along `mOf u`, and
3. the unique jump variable of `f` along `mOf u` is not `i`,
is at most `H * (H + 1)`. -/
theorem bad_pair_card_le_jump {n R M H : Nat} (f : GenMonotoneFn n) {i : Fin n}
    (hi : i ∈ f.supp) (mOther : Fin n → Int) (m : Fin M → Int) (hm : Function.Injective m)
    [DecidablePred fun p : Fin R × Fin M =>
      ((p.1.val : Int) ≤ m p.2 ∧ m p.2 < (p.1.val : Int) + H) ∧
      ∃ tStar jStar, jumpPairOpt f (Function.update mOther i (m p.2)) = some (tStar, jStar) ∧
        (p.1.val : Int) ≤ tStar ∧ tStar < (p.1.val : Int) + H ∧ jStar ≠ i] :
    (Finset.univ.filter fun p : Fin R × Fin M =>
      ((p.1.val : Int) ≤ m p.2 ∧ m p.2 < (p.1.val : Int) + H) ∧
      ∃ tStar jStar, jumpPairOpt f (Function.update mOther i (m p.2)) = some (tStar, jStar) ∧
        (p.1.val : Int) ≤ tStar ∧ tStar < (p.1.val : Int) + H ∧ jStar ≠ i).card ≤
      H * (H + 1) := by
  let mOf : Fin M → Fin n → Int := fun u => Function.update mOther i (m u)
  let P : Fin R → Fin M → Prop := fun t u =>
    ((t.val : Int) ≤ m u ∧ m u < (t.val : Int) + H) ∧
    ∃ tStar jStar, jumpPairOpt f (mOf u) = some (tStar, jStar) ∧
      (t.val : Int) ≤ tStar ∧ tStar < (t.val : Int) + H ∧ jStar ≠ i
  let t1 := jumpThresh (f.fixCoord i (f.pol i)) mOther
  let t0 := jumpThresh (f.fixCoord i !(f.pol i)) mOther
  let tStarFn : Fin M → Option Int := fun u => (jumpPairOpt f (mOf u)).map Prod.fst
  apply bad_pair_card_le_general m hm tStarFn t1 t0 P
  · intro t u hP
    obtain ⟨_, ts, js, hjump, _, _, hne⟩ := hP
    have ht1_eq : jumpThresh (f.fixCoord i (f.pol i)) (mOf u) = t1 := by
      apply jumpThresh_congr
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Function.update_of_ne hji _ _
    have ht0_eq : jumpThresh (f.fixCoord i !(f.pol i)) (mOf u) = t0 := by
      apply jumpThresh_congr
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Function.update_of_ne hji _ _
    have hmi : mOf u i = m u := Function.update_self i (m u) mOther
    have hts_eq : tStarFn u = some ts := by simp [tStarFn, hjump]
    have hdic := jumpPairOpt_cases_of_ne hi hjump hne
    rw [ht1_eq, ht0_eq, hmi] at hdic
    rcases hdic with ⟨a, ha1, ha2, ha3⟩ | ⟨a, ha1, ha2⟩ | ⟨b, hb1, hb2⟩ | ⟨b, hb1, hb2, hb3⟩
    · left; exact ⟨a, ha1, ha2, by rw [hts_eq, ha3]⟩
    · right; left; exact ⟨a, ha1, ha2⟩
    · right; right; left; exact ⟨b, hb1, hb2⟩
    · right; right; right; exact ⟨b, hb1, hb2, by rw [hts_eq, hb3]⟩
  · intro t u hP
    obtain ⟨h1, ts, js, hjump, hle, hlt, _⟩ := hP
    exact ⟨h1, ts, by simp [tStarFn, hjump], hle, hlt⟩

end OverlapCounting

end PNP.IPSRandomRestrictionCore
